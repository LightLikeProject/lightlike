#!/usr/bin/env python3
"""Numerical evidence for the example vector geometry of Lightlike/Asymptotics/EPRL/VectorGeometry.lean.

The example (`vgA`, `vgK` there) has edge vectors A_e = k_e v_e at the edges 01, 02, 03, 04, 12, 13,
14, 23, 24, 34, boundary data with Bloch vector v_e at the source node and -v_e at the target node,
and the spins n = 4k, m = 2k. Lean proves that it is a vector geometry, that (45) has a solution
U = 1, and the parity conditions. This script checks the two remaining hypotheses of
`eprlCoh_vectorGeometry` numerically (numerical evidence, not proof):

1. One solution class of (45). In the gauge R_4 = 1 the rotations R_0..R_3 are fixed up to an
   angle about one axis each; the pair equation of the edges 01 reduces to A cos t + B sin t + C = 0
   for the angle t of node 0 (at most two roots), and each root fixes the other angles. So the
   enumeration below finds every solution in SO(3); solution classes of (45) in SU(2) correspond to
   them one to one (the left action that keeps U_4 = ±1 is Y = ±1).
2. det(-H) != 0 for the Hessian H = F^-1 d^2 F of F = prod_e prop_e^n_e in the chart of the Lean
   definition `hessAmp` (X_a -> X_a exp((i/2) theta_a . sigma), a = 0..3), at X = 1. The elements
   g_e of SU(2) are any lifts of the Bloch vectors: two lifts differ by a right diagonal phase, which
   multiplies prop_e by a constant phase and does not change H.

Wrong-input controls:
* the boundary data of a non-degenerate 4-simplex (a 4-geometry) must give two solutions in step 1;
* the 15 x 15 Hessian that also moves node 4 must be singular (the diagonal SU(2) action);
* spins that break closure (n_0 changed) must give a nonzero gradient at X = 1.
"""
import sys

import mpmath as mp
import numpy as np

SRC = [0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
TGT = [1, 2, 3, 4, 2, 3, 4, 3, 4, 4]
A = [(-3, 6, -2), (4, 2, -4), (0, 0, 2), (-1, -8, 4), (0, 6, 0), (0, -6, -8), (-3, 6, 6),
     (1, 4, 8), (3, 4, -12), (1, -2, 2)]
K = [7, 6, 2, 9, 6, 10, 9, 9, 13, 3]
FAIL = []


def check(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        FAIL.append(msg)


# ---------- step 0: the Lean data -------------------------------------------------------------
check(all(sum(x * x for x in A[e]) == K[e] ** 2 for e in range(10)), "|A_e| = k_e for all ten edges")
for a in range(5):
    s = [sum((A[e][i] if SRC[e] == a else -A[e][i] if TGT[e] == a else 0) for e in range(10))
         for i in range(3)]
    check(s == [0, 0, 0], f"closure at node {a}: sum_e ±A_e = {s}")
V = [np.array(A[e], float) / K[e] for e in range(10)]


# ---------- step 1: solutions of (45) ---------------------------------------------------------
def rot(w, t):
    w = w / np.linalg.norm(w)
    W = np.array([[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]])
    return np.eye(3) + np.sin(t) * W + (1 - np.cos(t)) * W @ W


def rot_taking(x, y):
    """A rotation taking the unit vector x to the unit vector y."""
    c = np.cross(x, y)
    s, d = np.linalg.norm(c), float(x @ y)
    if s < 1e-12:
        if d > 0:
            return np.eye(3)
        p = np.cross(x, [1.0, 0, 0])
        if np.linalg.norm(p) < 1e-6:
            p = np.cross(x, [0, 1.0, 0])
        return rot(p, np.pi)
    return rot(c, np.arctan2(s, d))


def solutions(nv):
    """All (R_0..R_4) in SO(3)^5 with R_4 = 1 and R_a nv[a][e] = -R_b nv[b][e] for every edge e = ab.
    nv[a][e] is the unit vector of edge e at node a."""
    edge = {(SRC[e], TGT[e]): e for e in range(10)}
    w, R0 = {}, {}
    for a in range(4):
        e = edge[(a, 4)]
        w[a] = -nv[4][e]
        R0[a] = rot_taking(nv[a][e], w[a])

    def pair(a, b):
        e = edge[(a, b)]
        return R0[a] @ nv[a][e], -(R0[b] @ nv[b][e])

    x, y = pair(0, 1)
    w0, w1 = w[0], w[1]
    cA = x @ w1 - (w0 @ x) * (w0 @ w1)
    cB = np.cross(w0, x) @ w1
    cC = (w0 @ x) * (w0 @ w1) - y @ w1
    r = np.hypot(cA, cB)
    if r < 1e-9:
        raise RuntimeError("degenerate pair equation")
    phi = np.arctan2(cB, cA)
    q = np.clip(-cC / r, -1.0, 1.0)
    roots = {round(float((phi + s * np.arccos(q)) % (2 * np.pi)), 12) for s in (1, -1)}
    found = []
    for t0 in roots:
        R = {4: np.eye(3), 0: rot(w0, t0) @ R0[0]}
        for b in (1, 2, 3):
            xb, yb = pair(0, b)
            z = R[0] @ nv[0][edge[(0, b)]]       # = rot(w_b, t_b) yb is required
            wb = w[b] / np.linalg.norm(w[b])
            u, v = yb - (yb @ wb) * wb, z - (z @ wb) * wb
            tb = np.arctan2(np.cross(u, v) @ wb, u @ v)
            R[b] = rot(wb, tb) @ R0[b]
        res = max(np.linalg.norm(R[SRC[e]] @ nv[SRC[e]][e] + R[TGT[e]] @ nv[TGT[e]][e]) for e in range(10))
        if res < 1e-9:
            found.append(R)
    return found


nv_vg = [{e: (V[e] if SRC[e] == a else -V[e]) for e in range(10) if a in (SRC[e], TGT[e])} for a in range(5)]
sols = solutions(nv_vg)
check(len(sols) == 1 and all(np.allclose(sols[0][a], np.eye(3)) for a in range(5)),
      f"example: (45) has exactly one solution with R_4 = 1 (found {len(sols)}), R_a = 1")


def simplex_data(seed):
    """Boundary data of a random non-degenerate 4-simplex: unit face normals in each tetrahedron's
    frame (R^3 = the hyperplane orthogonal to its outward normal, rotated to e_0^perp)."""
    rng = np.random.default_rng(seed)
    P = rng.normal(size=(5, 4))
    nv = [dict() for _ in range(5)]
    for a in range(5):
        others = [i for i in range(5) if i != a]
        M = np.array([P[i] - P[others[0]] for i in others[1:]])
        N = np.linalg.svd(M)[2][-1]
        if N @ (P[others[0]] - P[a]) < 0:
            N = -N
        Q = np.linalg.qr(np.column_stack([N, rng.normal(size=(4, 3))]))[0]
        if Q[:, 0] @ N < 0:
            Q[:, 0] = -Q[:, 0]
        if np.linalg.det(Q) < 0:
            Q[:, 1] = -Q[:, 1]
        for e in range(10):
            if a not in (SRC[e], TGT[e]):
                continue
            b = TGT[e] if SRC[e] == a else SRC[e]
            face = [i for i in range(5) if i not in (a, b)]
            F = np.array([P[face[1]] - P[face[0]], P[face[2]] - P[face[0]], N])
            m = np.linalg.svd(F)[2][-1]
            if m @ (P[face[0]] - P[b]) < 0:
                m = -m
            nv[a][e] = (Q.T @ m)[1:]
    return nv


ctrl = solutions(simplex_data(7))
check(len(ctrl) == 2, f"control: the boundary data of a 4-simplex give two solutions (found {len(ctrl)})")

# ---------- step 2: the Hessian ---------------------------------------------------------------
mp.mp.dps = 60
EPS = mp.matrix([[0, -1], [1, 0]])


def lift(v):
    x, y, z = (mp.mpf(c) for c in v)
    if z <= -1 + mp.mpf(10) ** -40:
        return mp.matrix([[0, -1], [1, 0]])
    al = mp.sqrt((1 + z) / 2)
    be = (x + 1j * y) / (2 * al)
    return mp.matrix([[al, -mp.conj(be)], [be, mp.conj(al)]])


def bloch(g):
    a, b = g[0, 0], g[1, 0]
    return [2 * mp.re(mp.conj(a) * b), 2 * mp.im(mp.conj(a) * b), abs(a) ** 2 - abs(b) ** 2]


Avec = [[mp.mpf(c) / K[e] for c in A[e]] for e in range(10)]
G = [(lift(Avec[e]), lift([-c for c in Avec[e]])) for e in range(10)]
check(all(max(abs(p - q) for p, q in zip(bloch(G[e][s]), [(1 - 2 * s) * c for c in Avec[e]])) < mp.mpf(10) ** -50
          for e in range(10) for s in (0, 1)), "the lifts have the Bloch vectors ±v_e")


def gen(t):
    t0, t1, t2 = t
    return (0.5j) * mp.matrix([[t2, t0 - 1j * t1], [t0 + 1j * t1, -t2]])


def F(n, theta, nodes):
    X = [mp.expm(gen(theta[3 * a:3 * a + 3])) if a < nodes else mp.eye(2) for a in range(5)]
    out = mp.mpc(1)
    for e in range(10):
        a, b = SRC[e], TGT[e]
        p = ((G[e][0] * EPS).H * X[a].H * X[b] * G[e][1])[0, 0]
        out *= p ** n[e]
    return out


def grad_hess(n, nodes):
    d = 3 * nodes
    h = mp.mpf(10) ** -14
    z = [mp.mpf(0)] * d
    f0 = F(n, z, nodes)

    def at(*steps):
        t = list(z)
        for i, s in steps:
            t[i] += s
        return F(n, t, nodes)

    gr = [(at((i, h)) - at((i, -h))) / (2 * h) / f0 for i in range(d)]
    H = mp.matrix(d, d)
    for i in range(d):
        for j in range(i, d):
            if i == j:
                v = (at((i, h)) - 2 * f0 + at((i, -h))) / h ** 2
            else:
                v = (at((i, h), (j, h)) - at((i, h), (j, -h)) - at((i, -h), (j, h)) + at((i, -h), (j, -h))) / (4 * h * h)
            H[i, j] = H[j, i] = v / f0
    return f0, gr, H


def sv(M):
    return sorted(mp.svd_c(M, compute_uv=False))


for r in (4, 2):
    n = [r * k for k in K]
    f0, gr, H = grad_hess(n, 4)
    check(abs(abs(f0) - 1) < mp.mpf(10) ** -40, f"n = {r}k: |F(1)| = 1")
    check(max(abs(g) for g in gr) < mp.mpf(10) ** -20, f"n = {r}k: gradient at 1 vanishes (max {mp.nstr(max(abs(g) for g in gr), 3)})")
    s = sv(-H)
    det = mp.det(-H)
    check(s[0] > mp.mpf(10) ** -3 * s[-1],
          f"n = {r}k: det(-H) = {mp.nstr(det, 8)}, singular values {mp.nstr(s[0], 6)} .. {mp.nstr(s[-1], 6)}")
    if r == 2:
        det2 = det
    else:
        det4 = det
check(abs(det4 / det2 - mp.mpf(2) ** 12) < mp.mpf(10) ** -15, "det scales as r^12 (H linear in n at the critical point)")

f0, gr, H15 = grad_hess([2 * k for k in K], 5)
s15 = sv(-H15)
check(s15[2] < mp.mpf(10) ** -20 * s15[-1] and s15[3] > mp.mpf(10) ** -3 * s15[-1],
      f"control: the 15 x 15 Hessian has a 3-dimensional kernel (singular values {mp.nstr(s15[0], 3)}, "
      f"{mp.nstr(s15[2], 3)}, next {mp.nstr(s15[3], 6)})")
nbad = [2 * k for k in K]
nbad[0] += 2
f0, gr, _ = grad_hess(nbad, 4)
check(max(abs(g) for g in gr) > mp.mpf(10) ** -3, f"control: spins without closure give gradient {mp.nstr(max(abs(g) for g in gr), 4)} != 0")

print("FAILED" if FAIL else "ALL PASS")
sys.exit(1 if FAIL else 0)
