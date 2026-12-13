"""Numerical check (not a proof): at a uniform finite cutoff the gauge-fixed Ooguri state sum is not
constant along Pachner moves; with the cutoffs of GFStep4 (Lightlike/SpinFoam/GaugeChain.lean) it is.

The state sum is `amplitudeGF K T cut` of Lightlike/SpinFoam/Ooguri.lean: colours `<= cut f` on the
triangles and tetrahedra not in T, colour 0 on T, weight the product of (col + 1) over the triangles
and of the vertex amplitude `ampP` (`vertex_check.amp_closed`, exact 3j symbols of `exact3j.py`) over
the 4-simplices. Each tetrahedron carries one virtual spin, shared by the two 4-simplices that contain
it; the sum over the virtual spins is a tensor contraction (variable elimination).

Complex and gauge set: those of `gauge_manifold_check.py` (a closed 4-sphere with 24 4-simplices, the
collapsible gauge set T of 25 triangles that forces 38 of the 62 triangles).

Cases (uniform cutoff: doubled spin <= 2 on every triangle, virtual spin <= 4 on every tetrahedron):
* 3-3 move removing the triangle {1, 2, 5} (not in T) and adding {0, 4, 8}, gauge set unchanged (the
  move33 step of GFStep4): the state sum is 3.5 before and 1 after.
* 2-4 move on the tetrahedron {0, 1, 2, 4} with the new edge {5, 7} and the prescribed gauge triangle
  {0, 5, 7} (the move24 step): the state sum is 3.5 before and 4.19444... (151/36 to 1e-12) after.
Controls, the same moves with cutoffs that satisfy the GFStep4 hypotheses (old triangles 2; for 3-3
the cutoff 6 on the removed and the added triangle and 12 on the six tetrahedra that contain one of
them; for 2-4 the cutoffs 24, 48, 48 on the three new triangles that are summed and 144 on the six new
tetrahedra; other tetrahedra 4): the state sum is the same on both sides (1 and 1 for 3-3; 3.5 and 3.5
for 2-4), as amplitudeGF_eqvGen4 proves. So "constant along every chain of Pachner moves" holds with
cutoffs re-chosen per move as in GFStep4, and fails for a uniform cutoff. Floating point, tolerance
1e-9; the differences are at least 0.69. Takes a few seconds.
"""
import collections
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exact3j
import gauge_manifold_check as G
import vertex_check as vc

vc.threej = exact3j.threej_exact
vc.fourj.cache_clear()


def faces(simp, k):
    return G.faces(simp, k)


def cutoff(c, f):
    return c(f) if callable(c) else c


def virtual_spins(t, col, cut):
    s = [col[g] for g in G.legs(t)]
    return [k for k in range(cutoff(cut, t) + 1) if G.tri(s[0], s[1], k) and G.tri(k, s[2], s[3])]


def contract(tensors):
    """Sum over every index of a list of (indices, array); every index occurs in two arrays."""
    tensors = list(tensors)
    while any(ax for ax, _ in tensors):
        best = None
        for i in {i for ax, _ in tensors for i in ax}:
            grp = [n for n, (ax, _) in enumerate(tensors) if i in ax]
            dims = {a: d for n in grp for a, d in zip(tensors[n][0], tensors[n][1].shape)}
            out = sorted(set(dims) - {i}, key=sorted)
            size = int(np.prod([dims[a] for a in out])) if out else 1
            if best is None or size < best[0]:
                best = (size, grp, out)
        _, grp, out = best
        sym = {}
        for n in grp:
            for a in tensors[n][0]:
                sym.setdefault(a, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"[len(sym)])
        spec = ",".join("".join(sym[a] for a in tensors[n][0]) for n in grp) + "->" + "".join(
            sym[a] for a in out)
        res = np.einsum(spec, *[tensors[n][1] for n in grp])
        tensors = [t for n, t in enumerate(tensors) if n not in grp] + [(tuple(out), res)]
    tot = 1.0
    for _, a in tensors:
        tot *= float(a)
    return tot


def amplitude_gf(simp, T, cut):
    """amplitudeGF K T cut; `cut` is a number (uniform) or a function of the face."""
    simp = [tuple(sorted(s)) for s in simp]
    tris, tets = faces(simp, 3), sorted(faces(simp, 4), key=sorted)
    free = sorted(tris - T, key=sorted)
    pos = {g: n for n, g in enumerate(free)}
    check_at = collections.defaultdict(list)
    col = {g: 0 for g in T}
    for t in tets:
        ps = [pos[g] for g in G.legs(t) if g in pos]
        if ps:
            check_at[max(ps)].append(t)
        elif not virtual_spins(t, col, cut):
            return 0.0
    cols = []

    def rec(n):
        if n == len(free):
            cols.append(dict(col))
            return
        for x in range(cutoff(cut, free[n]) + 1):
            col[free[n]] = x
            if all(virtual_spins(t, col, cut) for t in check_at[n]):
                rec(n + 1)
        del col[free[n]]

    rec(0)
    tot = 0.0
    for c in cols:
        w = float(np.prod([c[g] + 1 for g in tris]))
        ks = {t: virtual_spins(t, c, cut) for t in tets}
        tens = []
        for sm in simp:
            J = {frozenset((a, b)): c[frozenset(sm) - {sm[a], sm[b]}]
                 for a, b in itertools.combinations(range(5), 2)}
            tt = [frozenset(sm) - {sm[i]} for i in range(5)]
            arr = np.zeros([len(ks[t]) for t in tt])
            for ii in itertools.product(*[range(len(ks[t])) for t in tt]):
                arr[ii] = vc.amp_closed(J, [ks[tt[i]][ii[i]] for i in range(5)])
            tens.append((tuple(tt), arr))
        tot += w * contract(tens)
    return tot


def is_gauge(simp, T):
    V, E, tris = faces(simp, 1), faces(simp, 2), faces(simp, 3)
    return T <= tris and len(T) == len(E) - len(V) + 1 and G.collapsible(V | E | T)


def move33(simp, sg, tau):
    new = [s for s in simp if not (sg <= set(s) and len(set(s) & tau) == 2)]
    assert len(new) == len(simp) - 3
    return new + [tuple(sorted(tau | (sg - {a}))) for a in sg]


def move24(simp, t, p, q):
    new = [s for s in simp if not t <= set(s)]
    assert len(new) == len(simp) - 2
    return new + [tuple(sorted((t - {x}) | {p, q})) for x in t]


def main():
    simp = [tuple(s) for s in G.SIMP]
    T = {frozenset(t) for t in G.T0}
    assert is_gauge(simp, T)
    ok = True

    def report(name, a, b, equal):
        nonlocal ok
        good = (abs(a - b) < 1e-9) == equal
        ok &= good
        print(f"{name}: before {a:.12g}, after {b:.12g} ({'equal' if equal else 'different'} expected)"
              f" {'ok' if good else 'FAIL'}", flush=True)
        return a, b

    # 3-3, sigma = {1, 2, 5} not in T, gauge set unchanged
    sg, tau = frozenset({1, 2, 5}), frozenset({0, 4, 8})
    assert sg not in T and tau not in faces(simp, 3)
    s33 = move33(simp, sg, tau)
    assert is_gauge(s33, T)
    u = lambda f: 2 if len(f) == 3 else 4
    a, b = report("3-3 uniform cutoff", amplitude_gf(simp, T, u), amplitude_gf(s33, T, u), False)
    ok &= abs(a - 3.5) < 1e-9 and abs(b - 1) < 1e-9
    tets33 = {sg | {x} for x in tau} | {tau | {x} for x in sg}

    def c33(f):
        f = frozenset(f)
        return 6 if f in (sg, tau) else 2 if len(f) == 3 else 12 if f in tets33 else 4
    report("3-3 GFStep4 cutoffs", amplitude_gf(simp, T, c33), amplitude_gf(s33, T, c33), True)

    # 2-4 on the tetrahedron {0, 1, 2, 4}, new edge {5, 7}, gauge triangle {0, 5, 7}
    t, p, q = frozenset({0, 1, 2, 4}), 5, 7
    s24 = move24(simp, t, p, q)
    T24 = T | {frozenset({min(t), p, q})}
    assert is_gauge(s24, T24)
    a, b = report("2-4 uniform cutoff", amplitude_gf(simp, T, u), amplitude_gf(s24, T24, u), False)
    ok &= abs(a - 3.5) < 1e-9 and abs(b - 151 / 36) < 1e-9
    sd = sorted(t)
    outer = [f for f in faces(simp, 3) if f <= t | {p, q} and not f <= t and not {p, q} <= f]
    S = 2 * len(outer)
    new_tri = {frozenset({sd[3], p, q}): S, frozenset({sd[2], p, q}): 2 * S, frozenset({sd[1], p, q}): 2 * S}

    def c24(f):
        f = frozenset(f)
        if len(f) == 3:
            return new_tri.get(f, 2)
        return 4 * 2 if f == t else 6 * S if {p, q} <= f else 4
    report("2-4 GFStep4 cutoffs", amplitude_gf(simp, T, c24), amplitude_gf(s24, T24, c24), True)
    print("OK" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
