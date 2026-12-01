"""Linking numbers in the 1-skeleton of the small 3-sphere triangulations of forward_search.py, and the
relabelling obstruction of the note (section 3).

Usage: python3 -I linking.py [--only NAME] [--seed S] [--samples N] [--lengths 3,4] [--list] [--wu | --g1wu]   (needs numpy)

Each sphere is the boundary of a convex 4-polytope (a simplex, a bipyramid, a free sum of two polygons, the
cross-polytope). Edges are straight segments on the boundary, mapped radially to the unit 3-sphere and
stereographically to R^3, sampled finely; linking numbers are Gauss linking numbers of the resulting
polygons (sum of signed solid angles over pairs of segments), rounded, with the distance to the nearest
integer reported.

Relabelling obstruction: if X and phi X (phi a permutation of the vertices) have a common forward
descendant, there is a homeomorphism h of |X| with h(e) = phi^{-1}(e) for every edge e of both X and phi X,
so lk(phi^{-1} C, phi^{-1} D) = eps lk(C, D) for one sign eps and all disjoint cycles C, D using such edges.
"""
import math
import os
import random
import sys
from itertools import combinations, permutations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # run with -I: import the sibling script
import forward_search as fs  # noqa: E402


def polygon(k, plane):
    pts = []
    for i in range(k):
        v = [0.0] * 4
        v[plane[0]] = math.cos(2 * math.pi * i / k)
        v[plane[1]] = math.sin(2 * math.pi * i / k)
        pts.append(v)
    return pts


def coordinates():
    """Vertex coordinates in R^4 (labels as in forward_search.complexes)."""
    s5 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    s5 = [[x - 0.2 for x in v] + [0.0] for v in s5] + [[-0.2, -0.2, -0.2, -0.2, 1.0]]
    # a regular 4-simplex: 5 points of the hyperplane sum = 1 in R^5, then an orthonormal basis of it
    basis = []
    for i in range(4):
        w = [1.0 if j == i else 0.0 for j in range(5)]
        w = [x - 0.2 for x in w]
        for b in basis:
            c = sum(x * y for x, y in zip(w, b))
            w = [x - c * y for x, y in zip(w, b)]
        n = math.sqrt(sum(x * x for x in w))
        basis.append([x / n for x in w])
    simplex = []
    for i in range(5):
        p = [1.0 if j == i else 0.0 for j in range(5)]
        p = [x - 0.2 for x in p]
        simplex.append([sum(x * y for x, y in zip(p, b)) for b in basis])
    tet = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    return {
        "bd-4-simplex": simplex,
        "susp-bd-tet": [v + [0.0] for v in tet] + [[0, 0, 0, 1.0], [0, 0, 0, -1.0]],
        "C3*C3": polygon(3, (0, 1)) + polygon(3, (2, 3)),
        "C3*C4": polygon(3, (0, 1)) + polygon(4, (2, 3)),
        "susp-octahedron": [[s if j == i else 0.0 for j in range(4)] for i in range(4) for s in (1.0, -1.0)],
        "C3*C5": polygon(3, (0, 1)) + polygon(5, (2, 3)),
    }


def check_convex_boundary(X, P):
    """Every tetrahedron of X spans a supporting hyperplane of the vertex set (so X is the boundary of
    the convex hull), checked numerically."""
    for t in X:
        q = [P[v] for v in sorted(t)]
        M = [[q[i][j] - q[0][j] for j in range(4)] for i in range(1, 4)]
        # normal vector: generalised cross product
        nrm = []
        for j in range(4):
            minor = [[M[r][c] for c in range(4) if c != j] for r in range(3)]
            det = (minor[0][0] * (minor[1][1] * minor[2][2] - minor[1][2] * minor[2][1])
                   - minor[0][1] * (minor[1][0] * minor[2][2] - minor[1][2] * minor[2][0])
                   + minor[0][2] * (minor[1][0] * minor[2][1] - minor[1][1] * minor[2][0]))
            nrm.append((-1) ** j * det)
        side = [sum(nrm[j] * (P[v][j] - q[0][j]) for j in range(4)) for v in range(len(P)) if v not in t]
        if not (all(x < -1e-9 for x in side) or all(x > 1e-9 for x in side)):
            return False
    return True


LIST = False  # with --list, print every obstructed relabelling


class Embedding:
    def __init__(self, P, seed=1, samples=24):
        rnd = random.Random(seed)
        p = [rnd.gauss(0, 1) for _ in range(4)]
        n = math.sqrt(sum(x * x for x in p))
        self.pole = [x / n for x in p]
        self.P, self.samples = P, samples

    def to_r3(self, x):
        n = math.sqrt(sum(y * y for y in x))
        u = [y / n for y in x]
        # rotate so that the pole is e4 (Householder), then stereographic projection from e4
        e = [0, 0, 0, 1.0]
        w = [a - b for a, b in zip(self.pole, e)]
        wn = sum(y * y for y in w)
        if wn > 1e-12:
            c = 2 * sum(a * b for a, b in zip(u, w)) / wn
            u = [a - c * b for a, b in zip(u, w)]
        return [u[i] / (1 - u[3]) for i in range(3)]

    def path(self, cyc):
        pts = []
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            A, B = self.P[a], self.P[b]
            for k in range(self.samples):
                s = k / self.samples
                pts.append(self.to_r3([A[i] + s * (B[i] - A[i]) for i in range(4)]))
        return pts


def lk(emb, C, D):
    """Gauss linking number of the polygons of the cycles C and D: the sum over pairs of segments of
    the signed solid angle of their quadrilateral, divided by 4 pi (exact for polygons)."""
    import numpy as np
    p, q = np.array(emb.path(list(C))), np.array(emb.path(list(D)))
    a0, a1 = p[:, None, :], np.roll(p, -1, axis=0)[:, None, :]
    b0, b1 = q[None, :, :], np.roll(q, -1, axis=0)[None, :, :]
    r = [b0 - a0, b1 - a0, b1 - a1, b0 - a1]
    def unit(u):
        n = np.linalg.norm(u, axis=-1, keepdims=True)
        return u / np.where(n > 0, n, 1)
    nn = [unit(np.cross(r[i], r[(i + 1) % 4])) for i in range(4)]
    om = sum(np.arcsin(np.clip(np.sum(nn[i] * nn[(i + 1) % 4], axis=-1), -1, 1)) for i in range(4))
    sgn = np.sum(np.cross(b1 - b0, a1 - a0) * r[0], axis=-1)
    return float(np.sum(np.copysign(om, sgn)) / (4 * np.pi))


def cycles(E, vs, lengths=(3, 4)):
    """Simple cycles of the given lengths in the graph E, one orientation each (starting at the least
    vertex, second vertex less than the last)."""
    out = []
    for k in lengths:
        for c in combinations(sorted(vs), k):
            a = c[0]
            for rest in permutations(c[1:]):
                if rest[0] > rest[-1]:
                    continue
                cyc = (a,) + rest
                if all(frozenset((cyc[i], cyc[(i + 1) % k])) in E for i in range(k)):
                    out.append(cyc)
    return out


def analyse(name, X, P, lengths=(3, 4), seed=1, samples=24):
    E = fs.edges(X)
    vs = sorted(fs.verts(X))
    emb = Embedding(P, seed, samples)
    tri = cycles(E, vs, lengths)
    memo, worst = {}, 0.0

    def L(C, D):
        nonlocal worst
        key = (C, D)
        if key not in memo:
            x = lk(emb, C, D)
            worst = max(worst, abs(x - round(x)))
            memo[key] = round(x)
        return memo[key]
    linked = [(C, D) for C, D in combinations(tri, 2) if not set(C) & set(D) and L(C, D) != 0]
    print(f"{name}: convex boundary {check_convex_boundary(X, P)}, cycles of lengths {lengths} in the "
          f"1-skeleton {len(tri)}, linked disjoint pairs {len(linked)}: {[(C, D, L(C, D)) for C, D in linked][:12]}")
    perms = [("transposition", {a: b, b: a}) for a, b in combinations(vs, 2)]
    perms += [("3-cycle", {a: b, b: c, c: a}) for a, b, c in combinations(vs, 3)]
    perms += [("3-cycle", {a: c, c: b, b: a}) for a, b, c in combinations(vs, 3)]
    res, examples, obstructed = {}, {}, []
    for kind, p in perms:
        phi = lambda x: p.get(x, x)
        inv = {v: k for k, v in p.items()}
        phinv = lambda x: inv.get(x, x)
        Y = frozenset(frozenset(phi(x) for x in t) for t in X)
        Eboth = E & fs.edges(Y)
        T2 = cycles(Eboth, vs, lengths)
        ok = {1: True, -1: True}
        for C, D in combinations(T2, 2):
            if set(C) & set(D):
                continue
            a = L(C, D)
            # phi^{-1} C as an oriented cycle; lk is computed on the cycle in the given vertex order
            b = L(tuple(phinv(x) for x in C), tuple(phinv(x) for x in D))
            for eps in (1, -1):
                if b != eps * a:
                    ok[eps] = False
        verdict = "obstructed" if not (ok[1] or ok[-1]) else ("automorphism" if Y == X else "no obstruction")
        res[(kind, verdict)] = res.get((kind, verdict), 0) + 1
        examples.setdefault((kind, verdict), p)
        if verdict == "obstructed":
            obstructed.append((kind, p))
    print(f"    relabellings: {sorted(res.items())}; largest distance of a computed linking number from an "
          f"integer {worst:.2e}")
    print(f"    one relabelling of each kind: {sorted(examples.items())}")
    if LIST:
        for kind, p in obstructed:
            print(f"    obstructed: {kind} {p}")
    return res



# --- The Wu invariant (finer than linking numbers) --------------------------------------------------
#
# For a spatial graph f and a diagram of it, l(e, e') = sum of the signs of the crossings between the
# disjoint edges e and e' (edges oriented from the smaller label to the larger). The class of l in
# Z^{disjoint pairs} modulo the vertex moves b(v, e) = sum over edges e' at v disjoint from e of
# s(e', v) [e, e'] (s = +1 if e' leaves v, -1 if it enters) is an ambient isotopy invariant (the Wu
# invariant; for two disjoint cycles it gives twice their linking number); a mirror image changes its
# sign. Lemma C then says: if X and phi X have a common forward descendant, the Wu class of the graph G'
# of common edges equals, up to one sign, the class of e, e' -> l(phi^{-1} e, phi^{-1} e').


def crossings(emb, E, rot_seed=3):
    """l(e, e') for all pairs of disjoint edges, from a generic projection of the embedded 1-skeleton."""
    import numpy as np
    rnd = np.random.default_rng(rot_seed)
    Q, _ = np.linalg.qr(rnd.normal(size=(3, 3)))
    poly = {}
    for e in E:
        a, b = sorted(e)
        pts = np.array([emb.to_r3([emb.P[a][i] + s / emb.samples * (emb.P[b][i] - emb.P[a][i]) for i in range(4)])
                        for s in range(emb.samples + 1)]) @ Q.T
        poly[(a, b)] = pts
    keys = sorted(poly)
    lval = {}
    for i, e in enumerate(keys):
        for e2 in keys[i + 1:]:
            if set(e) & set(e2):
                continue
            P1, P2 = poly[e], poly[e2]
            tot = 0
            for s in range(len(P1) - 1):
                p, r = P1[s][:2], P1[s + 1][:2] - P1[s][:2]
                for t in range(len(P2) - 1):
                    q, u = P2[t][:2], P2[t + 1][:2] - P2[t][:2]
                    den = r[0] * u[1] - r[1] * u[0]
                    if abs(den) < 1e-14:
                        continue
                    w = q - p
                    lam = (w[0] * u[1] - w[1] * u[0]) / den
                    mu = (w[0] * r[1] - w[1] * r[0]) / den
                    if 0 <= lam < 1 and 0 <= mu < 1:
                        z1 = P1[s][2] + lam * (P1[s + 1][2] - P1[s][2])
                        z2 = P2[t][2] + mu * (P2[t + 1][2] - P2[t][2])
                        # sign of the crossing: orientation of (over, under) in the plane
                        ov, un = (r, u) if z1 > z2 else (u, r)
                        tot += 1 if ov[0] * un[1] - ov[1] * un[0] > 0 else -1
            lval[(e, e2)] = tot
    return lval


def wu_obstructed(E, lval, p):
    """True if the Wu class of the graph of edges common to X and phi X is not carried to itself (up to
    sign) by phi^{-1}, so that X and phi X have no common forward descendant (rational test)."""
    import numpy as np
    inv = {v: k for k, v in p.items()}
    ph = lambda x: inv.get(x, x)
    EX = {tuple(sorted(e)) for e in E}
    Ephi = {tuple(sorted((p.get(a, a), p.get(b, b)))) for a, b in EX}
    G = sorted(EX & Ephi)
    pairs = [(e, f) for i, e in enumerate(G) for f in G[i + 1:] if not set(e) & set(f)]
    idx = {pr: k for k, pr in enumerate(pairs)}

    def val(e, f):
        key = (e, f) if (e, f) in lval else (f, e)
        return lval[key]

    w1 = np.array([val(e, f) for e, f in pairs], dtype=float)
    w2 = []
    for e, f in pairs:
        e2, f2 = (ph(e[0]), ph(e[1])), (ph(f[0]), ph(f[1]))
        sgn = (1 if e2[0] < e2[1] else -1) * (1 if f2[0] < f2[1] else -1)
        w2.append(sgn * val(tuple(sorted(e2)), tuple(sorted(f2))))
    w2 = np.array(w2, dtype=float)
    verts = sorted({x for e in G for x in e})
    B = []
    for v in verts:
        for e in G:
            if v in e:
                continue
            col = np.zeros(len(pairs))
            for f in G:
                if v in f and not set(f) & set(e):
                    s = 1 if f[0] == v else -1
                    col[idx[(e, f) if (e, f) in idx else (f, e)]] += s
            B.append(col)
    B = np.array(B).T if B else np.zeros((len(pairs), 0))
    r = np.linalg.matrix_rank(B) if B.size else 0

    def in_span(x):
        return np.linalg.matrix_rank(np.column_stack([B, x])) == r if B.size else not x.any()
    return not (in_span(w2 - w1) or in_span(w2 + w1))


def wu_analyse(name, X, P, seed=1, samples=24):
    E = fs.edges(X)
    vs = sorted(fs.verts(X))
    emb = Embedding(P, seed, samples)
    lval = crossings(emb, E)
    perms = [("transposition", {a: b, b: a}) for a, b in combinations(vs, 2)]
    perms += [("3-cycle", {a: b, b: c, c: a}) for a, b, c in combinations(vs, 3)]
    perms += [("3-cycle", {a: c, c: b, b: a}) for a, b, c in combinations(vs, 3)]
    res = {}
    for kind, p in perms:
        Y = frozenset(frozenset(p.get(x, x) for x in t) for t in X)
        v = "automorphism" if Y == X else ("Wu-obstructed" if wu_obstructed(E, lval, p) else "no obstruction")
        res[(kind, v)] = res.get((kind, v), 0) + 1
        if LIST and v == "Wu-obstructed":
            print(f"    Wu-obstructed: {kind} {p}")
    print(f"{name} (Wu invariant): {sorted(res.items())}")
    return res


# --- The Wu invariant for G1 -------------------------------------------------------------------------
#
# A one-step forward descendant Y of X is drawn on the same polytope boundary: an edge of X is its
# segment; the new edge de of a 2-3 move through the triangle abc runs from d to the barycentre of abc
# to e (inside the two tetrahedra of the move); a new vertex of a 1-4 move sits at the barycentre of its
# tetrahedron, joined straight to its corners. By Lemma B, if Y1 and Y2 have a common forward descendant,
# the two drawings of the graph of their common labelled edges have the same Wu class up to sign.


def crossings_poly(emb, polys, rot_seed=3):
    """l(e, e') for disjoint edges, from polylines in R^4 (edge -> list of corner points)."""
    import numpy as np
    rnd = np.random.default_rng(rot_seed)
    Q, _ = np.linalg.qr(rnd.normal(size=(3, 3)))
    poly = {}
    for e, corners in polys.items():
        pts = []
        for A, B in zip(corners, corners[1:]):
            for k in range(emb.samples):
                pts.append(emb.to_r3([A[i] + k / emb.samples * (B[i] - A[i]) for i in range(4)]))
        pts.append(emb.to_r3(corners[-1]))
        poly[e] = np.array(pts) @ Q.T
    keys = sorted(poly)
    lval = {}
    for i, e in enumerate(keys):
        for e2 in keys[i + 1:]:
            if set(e) & set(e2):
                continue
            P1, P2 = poly[e], poly[e2]
            a0, a1 = P1[:-1, None, :], P1[1:, None, :]
            b0, b1 = P2[None, :-1, :], P2[None, 1:, :]
            r, u, w = a1 - a0, b1 - b0, b0 - a0
            den = r[..., 0] * u[..., 1] - r[..., 1] * u[..., 0]
            ok = np.abs(den) > 1e-14
            dd = np.where(ok, den, 1)
            lam = (w[..., 0] * u[..., 1] - w[..., 1] * u[..., 0]) / dd
            mu = (w[..., 0] * r[..., 1] - w[..., 1] * r[..., 0]) / dd
            hit = ok & (lam >= 0) & (lam < 1) & (mu >= 0) & (mu < 1)
            z1 = a0[..., 2] + lam * r[..., 2]
            z2 = b0[..., 2] + mu * u[..., 2]
            cr = r[..., 0] * u[..., 1] - r[..., 1] * u[..., 0]
            sign = np.where(z1 > z2, np.sign(cr), -np.sign(cr))
            lval[(e, e2)] = int(np.sum(np.where(hit, sign, 0)))
    return lval


def drawing(X, P, move):
    """Polylines (in R^4) of the edges of the one-step descendant of X given by `move`."""
    kind, f, x = move
    pts = {v: list(P[v]) for v in fs.verts(X)}
    polys = {tuple(sorted(e)): [pts[min(e)], pts[max(e)]] for e in fs.edges(X)}
    if kind == "23":
        bc = [sum(pts[v][i] for v in f) / 3 for i in range(4)]
        d, e = x
        polys[(d, e)] = [pts[d], bc, pts[e]]
    else:
        bc = [sum(pts[v][i] for v in f) / 4 for i in range(4)]
        for v in f:
            polys[tuple(sorted((v, x)))] = [bc, pts[v]] if x > v else [bc, pts[v]][::-1]
    return polys


def wu_classes_differ(polys1, polys2, l1, l2):
    """True if the drawings disagree (up to sign) on the Wu class of the graph of common edges."""
    import numpy as np
    G = sorted(set(polys1) & set(polys2))
    pairs = [(e, f) for i, e in enumerate(G) for f in G[i + 1:] if not set(e) & set(f)]
    idx = {pr: k for k, pr in enumerate(pairs)}
    w1 = np.array([l1[pr] for pr in pairs], dtype=float)
    w2 = np.array([l2[pr] for pr in pairs], dtype=float)
    B = []
    for v in sorted({x for e in G for x in e}):
        for e in G:
            if v in e:
                continue
            col = np.zeros(len(pairs))
            for f in G:
                if v in f and not set(f) & set(e):
                    col[idx[(e, f) if (e, f) in idx else (f, e)]] += 1 if f[0] == v else -1
            B.append(col)
    B = np.array(B).T
    r = np.linalg.matrix_rank(B)
    return all(np.linalg.matrix_rank(np.column_stack([B, x])) > r for x in (w2 - w1, w2 + w1))


def g1_wu(name, X, P, seed=1, samples=16, report=None):
    """Wu-class test for the one-step pairs of forward_search.g1; `report` maps pair -> joined depth."""
    emb = Embedding(P, seed, samples)
    fixed = fs.verts(X)
    ms = [m for m, _ in fs.moves(X, fixed)]
    z0 = ms[-1][2]
    extra = [("14", tuple(sorted(t)), z0 + 1) for t in X]
    pairs = list(combinations(ms, 2)) + [(a, b) for a in ms if a[0] == "14" for b in extra if a[1] == b[1]]
    draw, lv = {}, {}
    for m in set(ms) | set(extra):
        draw[m] = drawing(X, P, m)
        lv[m] = crossings_poly(emb, draw[m])
    res = {}
    for m1, m2 in pairs:
        G = set(draw[m1]) & set(draw[m2])
        sub1 = {k: v for k, v in draw[m1].items() if k in G}
        sub2 = {k: v for k, v in draw[m2].items() if k in G}
        ob = wu_classes_differ(sub1, sub2, {k: v for k, v in lv[m1].items() if k[0] in G and k[1] in G},
                               {k: v for k, v in lv[m2].items() if k[0] in G and k[1] in G})
        cat = fs.category(m1, m2)
        res[(cat, ob)] = res.get((cat, ob), 0) + 1
        if LIST and ob:
            print(f"    Wu-obstructed: {m1} vs {m2}")
    print(f"{name} (G1, Wu invariant): " + "; ".join(
        f"{c}: {res.get((c, True), 0)} obstructed of {res.get((c, True), 0) + res.get((c, False), 0)}"
        for c in sorted({c for c, _ in res})))
    return res


if __name__ == "__main__":
    cx = fs.complexes()
    a = sys.argv
    LIST = "--list" in a
    only = a[a.index("--only") + 1] if "--only" in a else None
    seed = int(a[a.index("--seed") + 1]) if "--seed" in a else 1
    samples = int(a[a.index("--samples") + 1]) if "--samples" in a else 24
    lengths = tuple(int(x) for x in a[a.index("--lengths") + 1].split(",")) if "--lengths" in a else (3, 4)
    print(f"projection pole seed {seed}, {samples} sample points per edge")
    for name, P in coordinates().items():
        if only is None or name == only:
            if "--g1wu" in a:
                g1_wu(name, cx[name], P, seed=seed, samples=min(samples, 16))
            elif "--wu" in a:
                wu_analyse(name, cx[name], P, seed=seed, samples=samples)
            else:
                analyse(name, cx[name], P, lengths=lengths, seed=seed, samples=samples)
            sys.stdout.flush()
