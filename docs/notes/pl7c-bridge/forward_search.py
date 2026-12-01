"""Search for common forward descendants (2-3 and 1-4 moves) of small closed 3-manifold triangulations.

Usage: python3 -I forward_search.py [g1|g2|all] [--depth D] [--deep D2] [--only NAME]
(--deep searches the pairs not joined at depth D again at depth D2; outputs: results-g1.txt, results-g2.txt)

A complex is a frozenset of tetrahedra (frozensets of 4 integer labels). A forward step is a 2-3 move (a
triangle in exactly two tetrahedra whose apexes are not joined by an edge) or a 1-4 move (a tetrahedron
starred at a label not used by the complex: any fixed label it does not use, or one free label). Two complexes are joined at depth d when each reaches one and
the same complex in at most d steps. Labels used by either complex are fixed; labels used by neither are
free, so complexes are compared after renaming free labels canonically (a common descendant may pick its
new labels at will).
"""
import sys
import time
from itertools import combinations, permutations


def join(*cycles_or_sets):
    """Simplicial join of complexes given by their facets (lists of tuples)."""
    out = [()]
    for facets in cycles_or_sets:
        out = [a + tuple(f) for a in out for f in facets]
    return frozenset(frozenset(t) for t in out)


def cycle(vs):
    return [(vs[i], vs[(i + 1) % len(vs)]) for i in range(len(vs))]


def boundary_simplex(vs):
    return [tuple(c) for c in combinations(vs, len(vs) - 1)]


def product_sphere_circle(k):
    """S^2 x S^1: the boundary of a tetrahedron (labels 0..3) times a k-cycle, staircase triangulation."""
    tets = []
    for i in range(k):
        j = (i + 1) % k
        for p, q, r in combinations(range(4), 3):
            lab = lambda v, s: 4 * s + v
            tets += [(lab(p, i), lab(q, i), lab(r, i), lab(r, j)),
                     (lab(p, i), lab(q, i), lab(q, j), lab(r, j)),
                     (lab(p, i), lab(p, j), lab(q, j), lab(r, j))]
    return frozenset(frozenset(t) for t in tets)


def complexes():
    # the suspended octahedron is also the join C4 * C4 of two 4-cycles (0,2,1,3) and (4,6,5,7)
    oct_facets = [(a, b, c) for a in (0, 1) for b in (2, 3) for c in (4, 5)]  # octahedron on 0..5
    return {
        "bd-4-simplex": frozenset(frozenset(t) for t in combinations(range(5), 4)),
        "susp-bd-tet": join(boundary_simplex([0, 1, 2, 3]), [(4,), (5,)]),
        "C3*C3": join(cycle([0, 1, 2]), cycle([3, 4, 5])),
        "C3*C4": join(cycle([0, 1, 2]), cycle([3, 4, 5, 6])),
        "susp-octahedron": join(oct_facets, [(6,), (7,)]),
        "C3*C5": join(cycle([0, 1, 2]), cycle([3, 4, 5, 6, 7])),
        "S2xS1": product_sphere_circle(3),
    }


def verts(T):
    return set().union(*T)


def edges(T):
    return {frozenset(e) for t in T for e in combinations(t, 2)}


def is_closed_3manifold(T):
    """Every triangle in two tetrahedra; every vertex link a connected surface of Euler characteristic 2."""
    tri = {}
    for t in T:
        for f in combinations(sorted(t), 3):
            tri.setdefault(frozenset(f), []).append(t)
    if any(len(v) != 2 for v in tri.values()):
        return False
    for v in verts(T):
        L = [t - {v} for t in T if v in t]
        lv = set().union(*L)
        le = {frozenset(e) for f in L for e in combinations(f, 2)}
        if len(lv) - len(le) + len(L) != 2:
            return False
        seen, st = set(), [next(iter(lv))]
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            st += [y for e in le if x in e for y in e if y != x]
        if seen != lv:
            return False
    return True


def euler(T):
    tri = {frozenset(f) for t in T for f in combinations(t, 3)}
    return len(verts(T)) - len(edges(T)) + len(tri) - len(T)


def moves(T, fixed):
    """All forward steps from T, as (description, result). A 1-4 move uses a label of `fixed` that T does
    not use, or the smallest label outside `fixed` and T (free labels are interchangeable up to renaming)."""
    tri = {}
    for t in T:
        for x in t:
            tri.setdefault(t - {x}, []).append(x)
    E = edges(T)
    out = []
    for f, ap in tri.items():
        if len(ap) == 2:
            d, e = ap
            if frozenset((d, e)) not in E:
                a, b, c = sorted(f)
                new = {frozenset((a, b, d, e)), frozenset((b, c, d, e)), frozenset((c, a, d, e))}
                out.append((("23", tuple(sorted(f)), tuple(sorted((d, e)))),
                            frozenset((T - {f | {d}, f | {e}}) | new)))
    vt = verts(T)
    used = vt | fixed
    z = 0
    while z in used:
        z += 1
    labels = sorted(fixed - vt) + [z]  # fixed labels the complex does not use, and one free label
    for t in T:
        for z in labels:
            new = {frozenset((t - {x}) | {z}) for x in t}
            out.append((("14", tuple(sorted(t)), z), frozenset((T - {t}) | new)))
    return out


def canon(T, fixed):
    """Canonical form of T up to renaming the labels outside `fixed`."""
    free = sorted(verts(T) - fixed)
    base = max(fixed) + 1
    best = None
    for p in permutations(range(len(free))):
        m = {v: base + p[i] for i, v in enumerate(free)}
        key = tuple(sorted(tuple(sorted(m.get(x, x) for x in t)) for t in T))
        if best is None or key < best:
            best = key
    return best


def reach(T, fixed, depth):
    """For every complex reached from T in at most `depth` forward steps, the hash of its canonical form
    mapped to the least number of steps (breadth-first). A hash collision could only report a join that is
    not there; joins found at small depth are confirmed by the 2-3/1-4 control counts in the note."""
    layer = {hash(canon(T, fixed)): T}
    seen = {c: 0 for c in layer}
    for k in range(1, depth + 1):
        nxt = {}
        for Y in layer.values():
            for _, Z in moves(Y, fixed):
                c = hash(canon(Z, fixed))  # 64-bit hashes of the canonical forms, to save memory
                if c not in seen:
                    seen[c] = k
                    if k < depth:
                        nxt[c] = Z
        layer = nxt
    return seen


def joined_depth(A, B, fixed, depth, cache):
    """Least d <= depth such that A and B reach one complex in at most d steps each, or None."""
    def r(T):
        key = (T, frozenset(fixed), depth)
        if key not in cache:
            cache[key] = reach(T, fixed, depth)
        return cache[key]
    ra, rb = r(A), r(B)
    if len(ra) > len(rb):
        ra, rb = rb, ra
    ds = [max(k, rb[c]) for c, k in ra.items() if c in rb]
    return min(ds) if ds else None


def same_edge_obstruction(X, m1, m2):
    """The obstruction of pl7c-bridge.md, section 2: two different 2-3 moves on X adding the same edge
    de, through triangles f1 != f2, with d and e joined by a path in the 1-skeleton of X avoiding the
    vertices of f1. Valid when |X| is a rational homology 3-sphere."""
    if m1[0] != "23" or m2[0] != "23" or m1[2] != m2[2] or m1[1] == m2[1]:
        return False
    d, e = m1[2]
    E = edges(X)
    avoid = set(m1[1])
    seen, st = set(), [d]
    while st:
        x = st.pop()
        if x in seen or x in avoid:
            continue
        seen.add(x)
        st += [y for ed in E if x in ed for y in ed if y != x]
    return e in seen


SPHERES = {"bd-4-simplex", "susp-bd-tet", "C3*C3", "C3*C4", "susp-octahedron", "C3*C5"}  # joins and
# suspensions of spheres are spheres; S2xS1 is not, and the linking obstruction does not apply to it


def category(m1, m2):
    if m1[0] == m2[0] == "23":
        return "2-3/2-3 same new edge" if m1[2] == m2[2] else "2-3/2-3 different new edges"
    if m1[0] == m2[0] == "14":
        return "1-4/1-4 same tet, two labels" if m1[1] == m2[1] else "1-4/1-4 same label, two tets"
    return "2-3/1-4"


def g1(name, X, depth, deep=0):
    fixed = verts(X)
    ms = moves(X, fixed)
    # one extra family: 1-4 moves on the same tetrahedron with two different new labels
    z0 = ms[-1][0][2]
    extra = [(("14", tuple(sorted(t)), z0 + 1), frozenset((X - {t}) | {frozenset((t - {x}) | {z0 + 1}) for x in t}))
             for t in X]
    pairs = list(combinations(ms, 2)) + [(a, b) for a in ms if a[0][0] == "14" for b in extra if a[0][1] == b[0][1]]
    t0 = time.time()
    cache, deep_cache = {}, {}
    hist, unjoined = {}, []
    for (m1, Y1), (m2, Y2) in pairs:
        fx = fixed | verts(Y1) | verts(Y2)
        d = joined_depth(Y1, Y2, fx, depth, cache)
        if d is None and deep > depth:  # the pairs not joined at `depth`, searched again at `deep`
            d = joined_depth(Y1, Y2, fx, deep, deep_cache)
        hist[d] = hist.get(d, 0) + 1
        if d is None:
            unjoined.append((m1, m2, name in SPHERES and same_edge_obstruction(X, m1, m2)))
    n23 = sum(1 for m, _ in ms if m[0] == "23")
    print(f"[G1] {name}: tets {len(X)}, one-step moves {len(ms)} ({n23} 2-3, {len(ms) - n23} 1-4), "
          f"pairs {len(pairs)}, depth <= {max(depth, deep)}: joined at depth {sorted((k, v) for k, v in hist.items() if k is not None)}, "
          f"not joined {hist.get(None, 0)} ({sum(o for *_, o in unjoined)} with the linking obstruction), "
          f"{time.time() - t0:.0f}s")
    cats = {}
    for m1, m2, o in unjoined:
        k = (category(m1, m2), o)
        cats[k] = cats.get(k, 0) + 1
    allc = {}
    for (m1, Y1), (m2, Y2) in pairs:
        allc[category(m1, m2)] = allc.get(category(m1, m2), 0) + 1
    for c in sorted(allc):
        print(f"    {c}: pairs {allc[c]}, not joined {cats.get((c, False), 0) + cats.get((c, True), 0)}"
              f" (linking obstruction {cats.get((c, True), 0)})")
    for m1, m2, o in unjoined:
        print(f"    not joined: {m1} vs {m2}  obstruction: {'linking' if o else 'none found'}")
    return hist, unjoined


def g2(name, X, depth, deep=0):
    fixed = verts(X)
    vs = sorted(fixed)
    perms = [("transposition", {a: b, b: a}) for a, b in combinations(vs, 2)]
    perms += [("3-cycle", {a: b, b: c, c: a}) for a, b, c in combinations(vs, 3)]
    perms += [("3-cycle", {a: c, c: b, b: a}) for a, b, c in combinations(vs, 3)]
    t0 = time.time()
    hist, unjoined, cache, deep_cache = {}, [], {}, {}
    for kind, p in perms:
        Y = frozenset(frozenset(p.get(x, x) for x in t) for t in X)
        d = 0 if Y == X else joined_depth(X, Y, fixed, depth, cache)
        if d is None and deep > depth:  # the relabellings not joined at `depth`, searched again at `deep`
            d = joined_depth(X, Y, fixed, deep, deep_cache)
        hist[(kind, d)] = hist.get((kind, d), 0) + 1
        if d is None:
            unjoined.append((kind, p))
    print(f"[G2] {name}: relabellings {len(perms)}, depth <= {max(depth, deep)}: "
          f"{sorted(((k, d), v) for (k, d), v in hist.items() if d is not None)}, "
          f"not joined {sum(v for (k, d), v in hist.items() if d is None)}, {time.time() - t0:.0f}s")
    for kind, p in unjoined:
        print(f"    not joined: {kind} {p}")
    return hist, unjoined


if __name__ == "__main__":
    args = sys.argv[1:]
    what = args[0] if args and not args[0].startswith("--") else "all"
    depth = int(args[args.index("--depth") + 1]) if "--depth" in args else 2
    only = args[args.index("--only") + 1] if "--only" in args else None
    deep = int(args[args.index("--deep") + 1]) if "--deep" in args else 0
    for name, X in complexes().items():
        if only and name != only:
            continue
        print(f"{name}: tets {len(X)}, vertices {len(verts(X))}, Euler characteristic {euler(X)}, "
              f"closed 3-manifold: {is_closed_3manifold(X)}")
        if what in ("g1", "all"):
            g1(name, X, depth, deep)
        if what in ("g2", "all"):
            g2(name, X, depth, deep)
        sys.stdout.flush()
