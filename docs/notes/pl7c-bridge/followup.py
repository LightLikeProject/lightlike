"""PL7 follow-up experiments E1-E4 of followup-plan.md (forward confluence up to relabelling).

Usage: python3 -u -I followup.py [e1|e2|e3|e4|all]   (e4 needs numpy, through linking.py)

Reuses forward_search.py (moves, labelled canonical forms, labelled joins) and linking.py (the Wu test).
New here: a canonical form up to isomorphism (colour refinement and individualisation), stellar
subdivisions, the 3-2 and 4-1 moves, and an enumeration of small 3-spheres by bistellar moves.
A watchdog stops the run if its peak resident memory passes 8 GB.
"""
import os
import resource
import sys
import time
from itertools import combinations, permutations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # run with -I: import the sibling scripts
import forward_search as fs  # noqa: E402

LIMIT = 8 * 1024 ** 3
T0 = time.time()


def watchdog():
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss  # bytes on macOS, KiB on Linux
    if sys.platform != "darwin":
        rss *= 1024
    if rss > LIMIT:
        print(f"WATCHDOG: peak RSS {rss / 1e9:.1f} GB > 8 GB, stopping", flush=True)
        sys.exit(3)


def log(msg):
    print(f"[{time.time() - T0:7.1f}s] {msg}", flush=True)


# --- canonical form up to isomorphism ----------------------------------------------------------------

def _refine(T, col):
    while True:
        sig = {v: (col[v], tuple(sorted(tuple(sorted(col[u] for u in t if u != v)) for t in T if v in t)))
               for v in col}
        keys = sorted(set(sig.values()))
        new = {v: keys.index(sig[v]) for v in col}
        if len(keys) == len(set(col.values())):
            return new
        col = new


def iso_canon(T):
    """The least sorted tetrahedron list over all relabellings consistent with colour refinement."""
    V = sorted(fs.verts(T))
    best = [None]

    def search(col):
        col = _refine(T, col)
        cells = {}
        for v, c in col.items():
            cells.setdefault(c, []).append(v)
        big = [c for c in sorted(cells) if len(cells[c]) > 1]
        if not big:
            key = tuple(sorted(tuple(sorted(col[x] for x in t)) for t in T))
            if best[0] is None or key < best[0]:
                best[0] = key
            return
        c = big[0]
        for v in cells[c]:
            search({u: (2 * col[u] if u != v else 2 * col[u] - 1) for u in col})

    search({v: 0 for v in V})
    return best[0]


# --- moves -------------------------------------------------------------------------------------------

def stellar(T, s, v):
    """Stellar subdivision of the simplex s at the new label v."""
    s = frozenset(s)
    out = set()
    for t in T:
        if s <= t:
            out |= {frozenset((t - {x}) | {v}) for x in s}
        else:
            out.add(t)
    return frozenset(out)


def legal23(T, f, d, e):
    f = frozenset(f)
    inside = [t for t in T if f <= t]
    return sorted(inside, key=sorted) == sorted([f | {d}, f | {e}], key=sorted) and \
        frozenset((d, e)) not in fs.edges(T)


def apply23(T, f, d, e):
    a, b, c = sorted(f)
    new = {frozenset((a, b, d, e)), frozenset((b, c, d, e)), frozenset((c, a, d, e))}
    return frozenset((T - {frozenset(f) | {d}, frozenset(f) | {e}}) | new)


def legal32(T, ab):
    ab = frozenset(ab)
    inside = [t for t in T if ab <= t]
    if len(inside) != 3:
        return None
    tri = frozenset().union(*inside) - ab
    if len(tri) != 3 or any(tri <= t for t in T):
        return None
    return tri


def apply32(T, ab):
    tri = legal32(T, ab)
    a, b = sorted(ab)
    return frozenset((T - {t for t in T if frozenset(ab) <= t}) | {tri | {a}, tri | {b}})


def link_cycle(T, ab):
    """The link of the edge ab as an ordered cycle of vertices."""
    ab = frozenset(ab)
    pairs = [tuple(sorted(t - ab)) for t in T if ab <= t]
    nb = {}
    for x, y in pairs:
        nb.setdefault(x, []).append(y)
        nb.setdefault(y, []).append(x)
    start = min(nb)
    cyc, prev = [start], None
    while True:
        cur = cyc[-1]
        nxt = [y for y in nb[cur] if y != prev]
        if prev is None:
            nxt = sorted(nb[cur])
        y = nxt[0]
        if y == start:
            break
        prev = cur
        cyc.append(y)
    return cyc


def edge_chain(T, ab, v):
    """The claimed chain for starring the edge ab at v: (W before the final 3-2, the result, legal?)."""
    a, b = sorted(ab)
    c = link_cycle(T, ab)
    k = len(c)
    t0 = frozenset((a, b, c[0], c[1]))
    if v in fs.verts(T):
        return None, None, False
    X = (T - {t0}) | {frozenset((t0 - {x}) | {v}) for x in t0}
    ok = True
    for j in range(1, k - 1):  # 2-3 on the triangle a b c_j (0-based j = 1..k-2), apexes v, c_{j+1}
        f = (a, b, c[j])
        if not legal23(X, f, v, c[j + 1]):
            ok = False
            break
        X = apply23(X, f, v, c[j + 1])
    W = X
    if not ok or legal32(W, ab) is None:
        return W, None, False
    return W, apply32(W, ab), True


def moves_iso(T):
    """Forward moves up to labels: 2-3 moves and 1-4 moves with one fresh label."""
    return [Z for _, Z in fs.moves(T, set())]


def bistellar_all(T):
    """All bistellar moves 1-4, 4-1, 2-3, 3-2 of a closed 3-manifold triangulation."""
    out = moves_iso(T)
    E = fs.edges(T)
    for ab in E:
        if legal32(T, ab) is not None:
            out.append(apply32(T, ab))
    for v in fs.verts(T):
        star = [t for t in T if v in t]
        if len(star) == 4:
            base = frozenset().union(*star) - {v}
            if len(base) == 4 and base not in T:
                out.append(frozenset((T - set(star)) | {base}))
    return out


def relabel(T):
    vs = sorted(fs.verts(T))
    m = {x: i for i, x in enumerate(vs)}
    return frozenset(frozenset(m[x] for x in t) for t in T)


def small_spheres(max_v=7, via=8):
    """3-spheres with at most max_v vertices, up to isomorphism, by bistellar moves from the boundary of
    the 4-simplex through complexes with at most `via` vertices."""
    start = relabel(fs.complexes()["bd-4-simplex"])
    seen = {iso_canon(start): start}
    frontier = [start]
    while frontier:
        nxt = []
        for T in frontier:
            for Z in bistellar_all(T):
                if len(fs.verts(Z)) > via:
                    continue
                k = iso_canon(Z)
                if k not in seen:
                    seen[k] = relabel(Z)
                    nxt.append(seen[k])
        frontier = nxt
        watchdog()
        log(f"  enumeration: {len(seen)} classes found")
    return sorted((T for T in seen.values() if len(fs.verts(T)) <= max_v),
                  key=lambda T: (len(fs.verts(T)), len(T), iso_canon(T)))


# --- E1 ----------------------------------------------------------------------------------------------

def e1():
    log("E1: the reduction")
    sph = {n: X for n, X in fs.complexes().items() if n in fs.SPHERES}
    for name, X in sph.items():
        v = max(fs.verts(X)) + 1
        good_t = sum(stellar(X, t, v) == frozenset((X - {t}) | {frozenset((t - {x}) | {v}) for x in t})
                     for t in X)
        tris = {frozenset(f) for t in X for f in combinations(t, 3)}
        good_f = 0
        for f in tris:
            d, e = [min(t - f) for t in X if f <= t]
            t0 = f | {d}
            Y = (X - {t0}) | {frozenset((t0 - {x}) | {v}) for x in t0}
            ok = legal23(Y, f, v, e)
            good_f += ok and apply23(Y, f, v, e) == stellar(X, f, v)
        log(f"  {name}: tetrahedra {good_t}/{len(X)} match; triangles {good_f}/{len(tris)} match")
    for k in (3, 4, 5, 6):
        X = fs.join(fs.cycle(list(range(k))), fs.cycle(list(range(k, 2 * k))))
        v = 2 * k
        cases = good = control_fail = 0
        for ab in sorted(fs.edges(X), key=sorted):
            if len(link_cycle(X, ab)) != k:
                continue
            cases += 1
            W, S, ok = edge_chain(X, ab, v)
            good += ok and S == stellar(X, ab, v)
            control_fail += W != stellar(X, ab, v)
        log(f"  C{k}*C{k}: edges with link length {k}: {cases}; chain legal and = stellar: {good}; "
            f"control (no final 3-2) differs: {control_fail}")


# --- E2 ----------------------------------------------------------------------------------------------

def e2_complexes():
    cx = {n: X for n, X in fs.complexes().items() if n in fs.SPHERES}
    so = cx["susp-octahedron"]
    tri = {}
    for t in so:
        for x in t:
            tri.setdefault(t - {x}, []).append(x)
    faces = sorted([f for f, ap in tri.items() if sorted(ap) == [6, 7]], key=sorted)
    cx["Y_f (susp-oct)"] = apply23(so, faces[0], 6, 7)
    cx["Y_f' (susp-oct)"] = apply23(so, faces[1], 6, 7)
    c33 = cx["C3*C3"]
    cx["phi C3*C3, phi=(0 3)"] = frozenset(frozenset({0: 3, 3: 0}.get(x, x) for x in t) for t in c33)
    for i, T in enumerate(small_spheres(7, 8)):
        cx[f"sphere{len(fs.verts(T))}v{len(T)}t#{i}"] = T
    return cx


def e2():
    log("E2: the local question")
    cx = e2_complexes()
    counts = {}
    for name, T in cx.items():
        if name.startswith("sphere"):
            n = int(name[6:name.index("v")])
            counts[n] = counts.get(n, 0) + 1
    log(f"  3-spheres with <= 7 vertices up to isomorphism: {sorted(counts.items())} (expected 5:1, 6:2, 7:5)")
    if counts != {5: 1, 6: 2, 7: 5}:
        log("  ENUMERATION INVALID: stopping E2")
        return
    total = ok_all = ctrl_all = 0
    for name, K in cx.items():
        v = max(fs.verts(K)) + 1
        n = ok = ctrl = 0
        cache = {}
        for ab in sorted(fs.edges(K), key=sorted):
            W, S, legal = edge_chain(K, ab, v)
            n += 1
            if not legal or S != stellar(K, ab, v):
                log(f"  {name}: edge {sorted(ab)}: chain not legal or not stellar")
                continue
            fixed = fs.verts(K) | {v}
            d = fs.joined_depth(W, S, fixed, 1, cache)
            ok += d is not None
            ctrl += frozenset(ab) in fs.edges(W) and frozenset(ab) not in fs.edges(S) and \
                frozenset(ab) in fs.edges(K)
        watchdog()
        total += n
        ok_all += ok
        ctrl_all += ctrl
        log(f"  {name}: edges {n}; W and S joined at depth 1: {ok}; control (S lacks the edge ab of K): {ctrl}")
    log(f"  E2 total: {ok_all}/{total} joined; control failed in {ctrl_all}/{total}")


# --- E3 ----------------------------------------------------------------------------------------------

def reach_iso(T, depth):
    layer = {iso_canon(T): T}
    seen = {k: 0 for k in layer}
    for d in range(1, depth + 1):
        nxt = {}
        for Y in layer.values():
            for Z in moves_iso(Y):
                k = iso_canon(Z)
                if k not in seen:
                    seen[k] = d
                    if d < depth:
                        nxt[k] = Z
        layer = nxt
        watchdog()
    return seen


def e3():
    log("E3: conjecture (a), up to isomorphism")
    sp = small_spheres(7, 8)
    cx = fs.complexes()
    groups = {}
    for T in sp:
        groups.setdefault(len(fs.verts(T)), []).append(T)
    groups[8] = [relabel(cx["susp-octahedron"]), relabel(cx["C3*C5"])]
    for n, Ts in sorted(groups.items()):
        pairs = list(combinations(range(len(Ts)), 2))
        joined = ctrl = 0
        reach = {}
        for i, j in pairs:
            for x in (i, j):
                if x not in reach:
                    reach[x] = reach_iso(Ts[x], 3)
            common = [max(reach[i][k], reach[j][k]) for k in reach[i] if k in reach[j]]
            d = min(common) if common else None
            if d is None:
                r4i, r4j = reach_iso(Ts[i], 4), reach_iso(Ts[j], 4)
                common = [max(r4i[k], r4j[k]) for k in r4i if k in r4j]
                d = min(common) if common else None
                log(f"  {n} vertices, pair {i},{j}: not joined at depth 3; at depth 4: {d}")
            joined += d is not None
            lab = fs.joined_depth(Ts[i], Ts[j], fs.verts(Ts[i]) | fs.verts(Ts[j]), 3, {})
            ctrl += lab is None
            log(f"  {n} vertices, pair {i},{j}: joined up to isomorphism at depth {d}; labelled join: {lab}")
        log(f"  level {n}: pairs {len(pairs)}, joined up to isomorphism {joined}, control (labelled) failed {ctrl}"
            + ("" if ctrl >= 5 else "  [non-discriminating level]"))


def e3b():
    log("E3b: conjecture (a) on all 8-vertex spheres")
    Ts = [T for T in small_spheres(8, 8) if len(fs.verts(T)) == 8]
    log(f"  8-vertex spheres: {len(Ts)} (expected 39)")
    reach = {}
    for i, T in enumerate(Ts):
        reach[i] = reach_iso(T, 3)
        if i % 5 == 0:
            log(f"  reach sets {i + 1}/{len(Ts)}")
    pairs = list(combinations(range(len(Ts)), 2))
    joined = ctrl = 0
    lab_cache = {}
    for n, (i, j) in enumerate(pairs):
        common = [max(reach[i][k], reach[j][k]) for k in reach[i] if k in reach[j]]
        d = min(common) if common else None
        if d is None:
            r4i, r4j = reach_iso(Ts[i], 4), reach_iso(Ts[j], 4)
            common = [max(r4i[k], r4j[k]) for k in r4i if k in r4j]
            d = min(common) if common else None
            log(f"  pair {i},{j}: not joined at depth 3; at depth 4: {d}")
        joined += d is not None
        ctrl += fs.joined_depth(Ts[i], Ts[j], set(range(8)), 3, lab_cache) is None
        if n % 50 == 0:
            watchdog()
            log(f"  pairs {n + 1}/{len(pairs)}: joined {joined}, control failed {ctrl}")
    log(f"  level 8 (all): pairs {len(pairs)}, joined up to isomorphism {joined}, control (labelled) failed {ctrl}"
        + ("" if ctrl >= 5 else "  [non-discriminating level]"))


def e3c():
    log("E3c: conjecture (a), the 13 pairs open after E3b")
    Ts = [T for T in small_spheres(8, 8) if len(fs.verts(T)) == 8]
    here = os.path.dirname(os.path.abspath(__file__))
    pairs = []
    for line in open(os.path.join(here, "open-pairs-e3b.txt")):
        f = line.split()
        if line.strip().endswith("open at the bound"):
            pairs.append((int(f[0]), int(f[1])))
    log(f"  open pairs: {len(pairs)} (expected 13)")
    joined = ctrl = capped = 0
    for i, j in pairs:
        A, B = (Ts[i], Ts[j]) if len(Ts[i]) <= len(Ts[j]) else (Ts[j], Ts[i])
        delta = len(B) - len(A)
        rB = reach_iso(B, 2)
        start = time.time()
        layer = {iso_canon(A): A}
        seen = set(layer)
        hit = 0 if any(k in rB for k in layer) else None
        d = 0
        while hit is None and d < delta + 2 and layer:
            d += 1
            nxt = {}
            for Y in layer.values():
                for Z in moves_iso(Y):
                    if len(fs.verts(Z)) > 10:
                        continue
                    k = iso_canon(Z)
                    if k in seen:
                        continue
                    seen.add(k)
                    if k in rB:
                        hit = d
                        break
                    nxt[k] = Z
                if hit is not None or time.time() - start > 3600:
                    break
            watchdog()
            log(f"    pair {i},{j}: depth {d} on A done, {len(nxt)} new states, {time.time() - start:.0f}s")
            if time.time() - start > 3600 and hit is None:
                break
            layer = nxt
        lab = fs.joined_depth(Ts[i], Ts[j], set(range(8)), 3, {})
        ctrl += lab is None
        if hit is not None:
            joined += 1
            verdict = f"joined up to isomorphism: depth {hit} on A, at most 2 on B"
        elif time.time() - start > 3600:
            capped += 1
            verdict = "cap reached"
        else:
            verdict = f"NOT joined within depth {delta + 2} on A and 2 on B"
        log(f"  pair {i},{j} (tetrahedra {len(A)}, {len(B)}, delta {delta}): {verdict}; labelled join at depth 3: {lab}")
    log(f"  E3c: pairs {len(pairs)}, joined {joined}, cap reached {capped}, control (labelled) failed {ctrl}"
        + ("" if ctrl >= 5 else "  [non-discriminating level]"))


def search_pair(A, B, dB, cap=3600):
    """Least depth on A (at most dB + delta) at which A meets the dB-reach of B up to isomorphism, or
    None; 'cap' if the time cap is hit. States of A that cannot reach the size of any B-state are pruned."""
    delta = len(B) - len(A)
    rB = reach_iso(B, dB)
    sizes = {(len(fs.verts(B)) + 0, len(B))}
    layerB = {iso_canon(B): B}
    seenB = set(layerB)
    for _ in range(dB):  # the sizes (vertices, tetrahedra) of B's reach
        nxt = {}
        for Y in layerB.values():
            for Z in moves_iso(Y):
                k = iso_canon(Z)
                if k not in seenB:
                    seenB.add(k)
                    nxt[k] = Z
                    sizes.add((len(fs.verts(Z)), len(Z)))
        layerB = nxt

    def feasible(T, left):
        v, t = len(fs.verts(T)), len(T)
        for vs, ts in sizes:
            a = vs - v
            b = ts - t - 3 * a
            if a >= 0 and b >= 0 and a + b <= left:
                return True
        return False

    dA = dB + delta
    start = time.time()
    layer = {iso_canon(A): A}
    seen = set(layer)
    if any(k in rB for k in layer):
        return 0
    for d in range(1, dA + 1):
        nxt = {}
        for Y in layer.values():
            for Z in moves_iso(Y):
                k = iso_canon(Z)
                if k in seen:
                    continue
                seen.add(k)
                if k in rB:
                    return d
                if feasible(Z, dA - d):
                    nxt[k] = Z
            if time.time() - start > cap:
                return "cap"
        watchdog()
        log(f"      depth {d}/{dA} on A: {len(nxt)} states kept, {time.time() - start:.0f}s")
        layer = nxt
    return None


def e3d():
    log("E3d: conjecture (a), the 9 pairs E3c left unjoined")
    Ts = [T for T in small_spheres(8, 8) if len(fs.verts(T)) == 8]
    here = os.path.dirname(os.path.abspath(__file__))
    pairs = []
    for line in open(os.path.join(here, "results-followup-e3c.txt")):
        if "NOT joined" in line:
            i, j = line.split("pair ")[1].split(" ")[0].split(",")
            pairs.append((int(i), int(j)))
    log(f"  pairs: {len(pairs)} (expected 9)")
    open_pairs = list(pairs)
    all_in_caps = True
    for dB in (4, 5):
        if dB == 5 and (not all_in_caps or not open_pairs):
            log("  tier 2 not run" + ("" if open_pairs else ": nothing left"))
            break
        log(f"  tier d_B = {dB}")
        still = []
        for i, j in open_pairs:
            A, B = (Ts[i], Ts[j]) if len(Ts[i]) <= len(Ts[j]) else (Ts[j], Ts[i])
            delta = len(B) - len(A)
            r = search_pair(A, B, dB)
            if r == "cap":
                all_in_caps = False
                still.append((i, j))
                log(f"  pair {i},{j}: cap reached at bound ({dB}, {dB + delta})")
            elif r is None:
                still.append((i, j))
                log(f"  pair {i},{j}: unjoined within bound ({dB}, {dB + delta})")
            else:
                log(f"  pair {i},{j}: joined up to isomorphism, depth {r} on the smaller side, at most {dB} on the larger")
        open_pairs = still
    ctrl = sum(fs.joined_depth(Ts[i], Ts[j], set(range(8)), 3, {}) is None for i, j in pairs)
    log(f"  E3d: pairs {len(pairs)}, joined {len(pairs) - len(open_pairs)}, unjoined {len(open_pairs)}, "
        f"control (labelled) failed {ctrl}" + ("" if ctrl >= 5 else "  [non-discriminating level]"))


def e3e():
    log("E3e: conjecture (a), the 47 pairs E3b excluded by counting")
    Ts = [T for T in small_spheres(8, 8) if len(fs.verts(T)) == 8]
    here = os.path.dirname(os.path.abspath(__file__))
    pairs = []
    for line in open(os.path.join(here, "open-pairs-e3b.txt")):
        if line.strip().endswith("excluded by counting"):
            f = line.split()
            i, j = int(f[0]), int(f[1])
            pairs.append((abs(len(Ts[i]) - len(Ts[j])), i, j))
    pairs.sort()
    log(f"  pairs: {len(pairs)} (expected 47)")
    joined = unjoined = unresolved = ctrl = 0
    for n, (delta, i, j) in enumerate(pairs):
        A, B = (Ts[i], Ts[j]) if len(Ts[i]) <= len(Ts[j]) else (Ts[j], Ts[i])
        r = search_pair(A, B, 4)
        if r == "cap":
            unresolved += 1
            verdict = f"unresolved within cap at bound (4, {4 + delta})"
        elif r is None:
            unjoined += 1
            verdict = f"unjoined within bound (4, {4 + delta})"
        else:
            joined += 1
            verdict = f"joined up to isomorphism, depth {r} on the smaller side, at most 4 on the larger"
        ctrl += fs.joined_depth(Ts[i], Ts[j], set(range(8)), 3, {}) is None
        log(f"  [{n + 1}/{len(pairs)}] pair {i},{j} (delta {delta}): {verdict}")
    log(f"  E3e: pairs {len(pairs)}, joined {joined}, unjoined {unjoined}, unresolved {unresolved}, "
        f"control (labelled) failed {ctrl}" + ("" if ctrl >= 5 else "  [non-discriminating level]"))


def homology(T):
    """Integral homology H_0..H_3 of the complex T: (rank, torsion coefficients) per degree (Smith normal
    form over the integers, with sympy)."""
    from sympy import Matrix, ZZ
    from sympy.matrices.normalforms import smith_normal_form
    simp = {k: sorted({tuple(sorted(f)) for t in T for f in combinations(t, k + 1)}) for k in range(4)}
    idx = {k: {f: i for i, f in enumerate(simp[k])} for k in range(4)}
    ranks, tors = {}, {}
    for k in range(1, 4):  # boundary d_k : C_k -> C_{k-1}
        M = [[0] * len(simp[k]) for _ in simp[k - 1]]
        for j, f in enumerate(simp[k]):
            for r in range(k + 1):
                M[idx[k - 1][f[:r] + f[r + 1:]]][j] = (-1) ** r
        D = smith_normal_form(Matrix(M), domain=ZZ)
        diag = [abs(D[i, i]) for i in range(min(D.shape)) if D[i, i] != 0]
        ranks[k] = len(diag)
        tors[k - 1] = [x for x in diag if x != 1]
    n = {k: len(simp[k]) for k in range(4)}
    out = []
    for k in range(4):
        z = n[k] - (ranks[k] if k >= 1 else 0)
        b = ranks.get(k + 1, 0)
        out.append((z - b, tors.get(k, [])))
    return out


def s2s1_family(max_v=11, via=12):
    """Triangulations of S^2 x S^1 with at most max_v vertices, up to isomorphism, by bistellar moves from
    the 12-vertex staircase triangulation (forward_search.complexes()['S2xS1']) through complexes with at
    most `via` vertices; the search is cut at 20000 classes."""
    start = relabel(fs.complexes()["S2xS1"])
    seen = {iso_canon(start): start}
    frontier = [start]
    while frontier and len(seen) < 20000:
        nxt = []
        for T in frontier:
            for Z in bistellar_all(T):
                if len(fs.verts(Z)) > via:
                    continue
                k = iso_canon(Z)
                if k not in seen:
                    seen[k] = relabel(Z)
                    nxt.append(seen[k])
        # explore the smaller complexes first, to reach the minimal ones quickly
        frontier = sorted(nxt, key=lambda T: (len(fs.verts(T)), len(T)))[:2000]
        watchdog()
        by_v = {}
        for T in seen.values():
            by_v[len(fs.verts(T))] = by_v.get(len(fs.verts(T)), 0) + 1
        log(f"  S2xS1 classes by vertices: {sorted(by_v.items())}")
    return sorted((T for T in seen.values() if len(fs.verts(T)) <= max_v),
                  key=lambda T: (len(fs.verts(T)), len(T), iso_canon(T)))


def reduce_random(T, seed, steps=4000):
    """Randomised bistellar simplification (in the spirit of Lutz's BISTELLAR): a 4-1 move when one
    exists, else a 3-2 move, else a random 2-3 move; the complexes with fewest vertices seen are kept."""
    import random
    rnd = random.Random(seed)
    best = {}
    for _ in range(steps):
        moves41, moves32 = [], []
        for v in fs.verts(T):
            star = [t for t in T if v in t]
            if len(star) == 4:
                base = frozenset().union(*star) - {v}
                if len(base) == 4 and base not in T:
                    moves41.append(frozenset((T - set(star)) | {base}))
        if moves41:
            T = rnd.choice(moves41)
        else:
            for ab in fs.edges(T):
                if legal32(T, ab) is not None:
                    moves32.append(apply32(T, ab))
            if moves32 and rnd.random() < 0.9:
                T = rnd.choice(moves32)
            else:
                ups = [Z for d, Z in fs.moves(T, set()) if d[0] == "23"]
                if not ups:
                    break
                T = rnd.choice(ups)
        n = len(fs.verts(T))
        if n <= 11:
            best.setdefault(iso_canon(T), relabel(T))
    return list(best.values())


def s2s1_reduced(seeds=range(40)):
    start = relabel(fs.complexes()["S2xS1"])
    found = {}
    for sd in seeds:
        for T in reduce_random(start, sd):
            found.setdefault(iso_canon(T), T)
        watchdog()
        by_v = {}
        for T in found.values():
            by_v[len(fs.verts(T))] = by_v.get(len(fs.verts(T)), 0) + 1
        log(f"  seed {sd}: classes with <= 11 vertices by vertices: {sorted(by_v.items())}")
    return sorted(found.values(), key=lambda T: (len(fs.verts(T)), len(T), iso_canon(T)))


def reach_iso_capped(T, depth, cap=3600):
    start = time.time()
    layer = {iso_canon(T): T}
    seen = {k: 0 for k in layer}
    for d in range(1, depth + 1):
        nxt = {}
        for Y in layer.values():
            for Z in moves_iso(Y):
                k = iso_canon(Z)
                if k not in seen:
                    seen[k] = d
                    if d < depth:
                        nxt[k] = Z
            if time.time() - start > cap:
                return None
        layer = nxt
        watchdog()
        log(f"      depth {d}: {len(seen)} classes, {time.time() - start:.0f}s")
    return seen


def e5():
    import ast
    log("E5: conjecture (a) on S^2 x S^1")
    here = os.path.dirname(os.path.abspath(__file__))
    Ts = []
    for line in open(os.path.join(here, "s2s1-complexes.txt")):
        p = line.split(" ", 1)
        if p[0].isdigit():
            Ts.append(frozenset(frozenset(t) for t in ast.literal_eval(p[1])))
    log(f"  complexes: {len(Ts)} (expected 10)")
    for T in Ts:
        assert fs.is_closed_3manifold(T) and homology(T) == [(1, [])] * 4
    pairs = list(combinations(range(len(Ts)), 2))
    status = {pr: "open" for pr in pairs}
    in_caps = True
    for d in (3, 4):
        todo = [pr for pr in pairs if status[pr] != "joined"]
        if not todo or (d == 4 and not in_caps):
            log(f"  tier d = {d} not run")
            break
        log(f"  tier d = {d}: {len(todo)} pairs")
        need = sorted({x for pr in todo for x in pr})
        reach = {}
        for x in need:
            log(f"    complex {x}")
            reach[x] = reach_iso_capped(Ts[x], d)
            if reach[x] is None:
                in_caps = False
        for i, j in todo:
            if reach[i] is None or reach[j] is None:
                status[(i, j)] = f"unresolved within cap at bound ({d}, {d})"
                continue
            common = [max(reach[i][k], reach[j][k]) for k in reach[i] if k in reach[j]]
            if common:
                status[(i, j)] = "joined"
                log(f"  pair {i},{j}: joined up to isomorphism at depth {min(common)}")
            else:
                status[(i, j)] = f"unjoined within bound ({d}, {d})"
    lab_cache = {}
    ctrl = 0
    for i, j in pairs:
        ctrl += fs.joined_depth(Ts[i], Ts[j], fs.verts(Ts[i]) | fs.verts(Ts[j]), 2, lab_cache) is None
    for pr in pairs:
        if status[pr] != "joined":
            log(f"  pair {pr[0]},{pr[1]}: {status[pr]}")
    j = sum(v == "joined" for v in status.values())
    u = sum(v.startswith("unjoined") for v in status.values())
    r = sum(v.startswith("unresolved") for v in status.values())
    log(f"  E5: pairs {len(pairs)}, joined {j}, unjoined {u}, unresolved {r}, control (labelled) failed {ctrl}"
        + ("" if ctrl >= 5 else "  [non-discriminating level]"))


# --- E4 ----------------------------------------------------------------------------------------------

def e4():
    log("E4: conjecture (b), all relabellings against the Wu test")
    import linking as lk
    cx = fs.complexes()
    P = lk.coordinates()
    for name in ("susp-bd-tet", "C3*C3", "C3*C4"):
        X = cx[name]
        vs = sorted(fs.verts(X))
        E = fs.edges(X)
        emb = lk.Embedding(P[name], 1, 24)
        lval = lk.crossings(emb, E)
        seen = {}
        for perm in permutations(vs):
            p = dict(zip(vs, perm))
            Y = frozenset(frozenset(p[x] for x in t) for t in X)
            if Y not in seen:
                seen[Y] = p
        joined_ob = joined_un = unj_ob = unj_un = 0
        cache = {}
        for idx, (Y, p) in enumerate(seen.items()):
            ob = lk.wu_obstructed(E, lval, {a: b for a, b in p.items() if a != b})
            d = 0 if Y == X else fs.joined_depth(X, Y, set(vs), 3, cache)
            if d is None:
                unj_ob += ob
                unj_un += not ob
                if not ob:
                    log(f"  {name}: UNOBSTRUCTED BUT NOT JOINED: {p}")
            else:
                joined_ob += ob
                joined_un += not ob
                if ob:
                    log(f"  {name}: OBSTRUCTED BUT JOINED (bug): {p}")
            if idx % 10 == 0:
                watchdog()
                log(f"  {name}: {idx + 1}/{len(seen)} relabelled complexes done")
        log(f"  {name}: distinct phi X {len(seen)}; joined: {joined_un} unobstructed + {joined_ob} obstructed; "
            f"not joined: {unj_ob} obstructed + {unj_un} unobstructed; control (Wu obstructs) {unj_ob + joined_ob}"
            + ("" if unj_ob + joined_ob >= 5 else "  [non-discriminating level]"))


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    for name, fn in (("e1", e1), ("e2", e2), ("e3", e3), ("e3b", e3b), ("e3c", e3c), ("e3d", e3d), ("e3e", e3e), ("e4", e4), ("e5", e5)):
        if which in (name, "all"):
            fn()
    log("done")
