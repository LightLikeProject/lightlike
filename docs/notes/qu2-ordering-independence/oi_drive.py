"""Driver for oi_sum.c: the closed Crane-Yetter sum of S4 / S4 + 1-5 under global vertex orders, with
the complexes, orientation transport and weights of ordering_independence.py / cy_moves_check.py.
Usage: python3 -I oi_drive.py scripts/oscillatory docs/notes/qu2-ordering-independence r S4|S4_15 n_orders seed
(compile first: cc -O2 -o oi_sum oi_sum.c -lm, in this folder)"""
import sys, itertools, subprocess, time, random, os
cydir, notes, r, cx, norders, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
sys.path.insert(0, cydir); sys.path.insert(0, notes)
sys.argv = ['x', cydir, str(r)]
import cy_moves_check as cm
import ordering_independence as oi
M = cm.make(r)
HERE = os.path.dirname(os.path.abspath(__file__))
LX = 2 * (r - 2) + 1
def tables():
    import math
    out = [f'{r} {LX}']
    out.append(' '.join(repr(float(M['delta'](i))) for i in range(LX)))
    out.append(' '.join(repr(float(M['theta'](a, b, c))) for a in range(LX) for b in range(LX) for c in range(LX)))
    out.append(' '.join(repr(float(M['tet'](A, B, E, C, D, F))) for A in range(LX) for B in range(LX) for E in range(LX)
                        for C in range(LX) for D in range(LX) for F in range(LX)))
    out.append(' '.join(f'{M["rbr"](a, b, c).real!r} {M["rbr"](a, b, c).imag!r}' for a in range(LX) for b in range(LX)
                        for c in range(LX)))
    return '\n'.join(out)
TAB = tables()
def structure(simps, rank):
    rs = []
    for tup, s in simps:
        rt = tuple(rank[v] for v in tup)
        rs.append((frozenset(rt), s * oi.perm_sign(rt)))
    tris = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 3)}, key=sorted)
    tets = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 4)}, key=sorted)
    order = []; seen = set()
    for t in tets:
        for f in sorted((t - {v} for v in t), key=sorted):
            if f not in seen: seen.add(f); order.append(f)
        seen.add(t); order.append(t)
    idx = {f: k for k, f in enumerate(order)}
    facs = []
    for f in tris:
        facs.append((0, idx[f], [idx[f]] + [0] * 15))
    for t in tets:
        v = sorted(t)
        d = [idx[t], idx[t - {v[0]}], idx[t - {v[1]}], idx[t - {v[2]}], idx[t - {v[3]}]]
        facs.append((1, max(d), d + [0] * 11))
    for sm, o in rs:
        v = sorted(sm)
        Jl = [idx[frozenset(v[k] for k in F)] for F in itertools.combinations(range(5), 3)]
        Il = [idx[sm - {v[m]}] for m in range(5)]
        d = Jl + Il + [o]
        facs.append((2, max(d[:15]), d))
    lines = [f'{len(order)} {len(facs)}']
    lines += [f'{k} {r - 1}' for k in range(len(order))]
    lines += [f'{t} {lvl} ' + ' '.join(map(str, d)) for t, lvl, d in facs]
    return '\n'.join(lines)
simps = oi.s4() if cx == 'S4' else oi.s4_15()
n = 6 if cx == 'S4' else 7
rnd = random.Random(seed)
for rank in oi.orders(n, norders, rnd):
    data = TAB + '\n' + structure(simps, rank) + '\n'
    t0 = time.time()
    res = subprocess.run([os.path.join(HERE, 'oi_sum')], input=data, capture_output=True, text=True)
    dt = time.time() - t0
    re_, im_, nodes = res.stdout.split()
    print(f'{cx} r={r} order {"".join(str(v) for v in sorted(rank, key=rank.get))}: Z = {float(re_):+.12e} {float(im_):+.12e}i'
          f'  nodes {int(nodes):.3e}  {dt:.1f}s', flush=True)
