"""Ordering independence of the Crane-Yetter state sum of a closed complex, numerically (QU2, owner item A).

Z(K, <) = sum over colourings of triangles and tetrahedra of prod Delta(triangle) * prod tetw(tet) * prod vertex(4-simplex),
with the vertex and tetrahedron weights of cy_moves_check (the Lean conventions), the vertex conjugated on 4-simplices
whose orientation disagrees with the order. A global vertex order < is given by a rank map; the complex is relabelled by
the ranks and the orientation of each 4-simplex is transported.

Complexes:
  S4   = boundary of the 5-simplex. Every order of S4 is carried to every other by an automorphism of the complex, so
         invariance is a tautology up to the orientation bookkeeping: a CONTROL of the harness, not evidence.
  S4_15 = S4 after a 1-5 move on the facet 01234 (new vertex 6): 7 vertices, 10 four-simplices; the orders are not all
         related by automorphisms (42 classes), so this is a real test.
Usage: python3 -I ordering_independence.py scripts/oscillatory r [orders] [seed]
"""
import itertools, math, random, sys, time
sys.path.insert(0, sys.argv[1])
import cy_moves_check as cm

r = int(sys.argv[2]); NORD = int(sys.argv[3]) if len(sys.argv) > 3 else 6; SEED = int(sys.argv[4]) if len(sys.argv) > 4 else 1
M = cm.make(r)


def perm_sign(seq):
    s = 1; a = list(seq)
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if a[i] > a[j]: s = -s
    return s


def s4():
    """Oriented facets of the boundary of the 5-simplex: (-1)^i (0..^i..5)."""
    return [(tuple(v for v in range(6) if v != i), (-1) ** i) for i in range(6)]


def s4_15():
    out = []
    for tup, s in s4():
        if set(tup) == {0, 1, 2, 3, 4}:
            for j in range(5):
                t = list(tup); t[j] = 6; out.append((tuple(t), s))
        else:
            out.append((tup, s))
    return out


def Z(simps, rank):
    """State sum of the oriented 4-simplices `simps` under the vertex order given by `rank` (vertex -> 0..n-1)."""
    rs = []
    for tup, s in simps:
        rt = tuple(rank[v] for v in tup)
        rs.append((frozenset(rt), s * perm_sign(rt)))
    tris = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 3)}, key=sorted)
    tets = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 4)}, key=sorted)
    order = []; seen = set()
    for t in tets:  # each tetrahedron right after its triangles, so its theta factors prune early
        for f in sorted((t - {v} for v in t), key=sorted):
            if f not in seen: seen.add(f); order.append(f)
        seen.add(t); order.append(t)
    fs = [(frozenset([f]), (lambda f: lambda c: M['delta'](c[f]))(f)) for f in tris]
    fs += [(frozenset([t] + [t - {v} for v in t]), (lambda t: lambda c: M['tetw'](c, t))(t)) for t in tets]
    fs += [(frozenset(cm.faces_in(sm)), (lambda sm, o: lambda c: M['vat'](c, sm, o))(sm, o)) for sm, o in rs]
    return cm.dfs(r, {}, order, fs)


def orders(n, k, rnd):
    ident = list(range(n)); rev = ident[::-1]
    out = [ident, rev]
    while len(out) < k + 2:
        p = ident[:]; rnd.shuffle(p)
        if p not in out: out.append(p)
    return [{v: p.index(v) for v in range(n)} for p in out]


def report(name, simps, n):
    rnd = random.Random(SEED)
    vals = []
    for rank in orders(n, NORD, rnd):
        t0 = time.time(); z = Z(simps, rank); dt = time.time() - t0
        vals.append(z)
        print(f'  {name} r={r} order {"".join(str(v) for v in sorted(rank, key=rank.get))}: Z = {z.real:+.12e} '
              f'{z.imag:+.12e}i  ({dt:.1f}s)', flush=True)
    a = [abs(z) for z in vals]; ref = vals[0]
    spread_abs = (max(a) - min(a)) / max(a) if max(a) > 0 else 0.0
    spread = max(abs(z - ref) for z in vals) / max(a) if max(a) > 0 else 0.0
    ph = max(abs(math.remainder((__import__('cmath').phase(z) - __import__('cmath').phase(ref)), 2 * math.pi))
             for z in vals) if min(a) > 1e-14 else float('nan')
    print(f'{name} r={r}: {len(vals)} orders, |Z| = {max(a):.6e}, max rel spread of |Z| {spread_abs:.1e}, '
          f'max |Z - Z_id|/|Z| {spread:.1e}, max phase spread {ph:.1e} rad', flush=True)
    return spread


if __name__ == '__main__':
    which = sys.argv[5].split(',') if len(sys.argv) > 5 else ['S4', 'S4_15']
    if 'S4' in which: report('S4', s4(), 6)
    if 'S4_15' in which: report('S4_15', s4_15(), 7)
