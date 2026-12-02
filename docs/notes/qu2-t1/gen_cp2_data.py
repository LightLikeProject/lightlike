"""Data for the Lean support/parametrisation of cp2_9 at r = 3 (vertices 0..8). Faces: 84 triangles then 90 tetrahedra,
lexicographic. Relations: per tetrahedron j, kind 0 = {t, t - v0, t - v2}, kind 1 = {t, t - v1, t - v3}. Free: 29
triangles (peeling). For every face v: S_v (free coordinates) and a certificate (set of relations) whose symmetric
difference is {v} + the free faces of S_v. Gauge vectors g_e (free part of the edge move) for 28 edges, a completion z,
the matrix M = [z | g_1 .. g_28] over GF(2) and its inverse."""
import itertools, sys, json, random
sys.path.insert(0, '.')
import cp2_9
F = sorted(tuple(sorted(v - 1 for v in f)) for f in cp2_9.F)
tris = sorted({x for f in F for x in itertools.combinations(f, 3)})
tets = sorted({x for f in F for x in itertools.combinations(f, 4)})
faces = tris + tets; ix = {f: k for k, f in enumerate(faces)}
nT = len(tris)
rels = []  # (j, kind) -> triple of face indices
for j, t in enumerate(tets):
    v = list(t)
    fc = [tuple(x for x in t if x != v[k]) for k in range(4)]
    rels.append((ix[t], ix[fc[0]], ix[fc[2]])); rels.append((ix[t], ix[fc[1]], ix[fc[3]]))
# peeling on triangles with tetra relations f0+f1+f2+f3 = 0 (= rel(j,0) xor rel(j,1))
rel4 = [[ix[tuple(x for x in t if x != t[k])] for k in range(4)] for t in tets]
def peel(rnd):
    known = set(); frees = []; steps = []
    order = list(range(nT)); rnd.shuffle(order)
    while len(known) < nT:
        prog = True
        while prog:
            prog = False
            for j, rl in enumerate(rel4):
                unk = [x for x in rl if x not in known]
                if len(unk) == 1: known.add(unk[0]); steps.append((unk[0], j)); prog = True
        if len(known) < nT:
            x = next(y for y in order if y not in known); known.add(x); frees.append(x)
    return frees, steps
rnd = random.Random(0)
while True:
    frees, steps = peel(rnd)
    if len(frees) == 29: break
frees = sorted(frees); fk = {x: k for k, x in enumerate(frees)}
S = {}; C = {}
for x in frees: S[x] = {fk[x]}; C[x] = set()
for x, j in steps:
    s = set(); c = {2 * j, 2 * j + 1}
    for y in rel4[j]:
        if y != x: s ^= S[y]; c ^= C[y]
    S[x] = s; C[x] = c
for j, t in enumerate(tets):
    a, b, c_ = rels[2 * j]
    S[a] = S[b] ^ S[c_]; C[a] = {2 * j} ^ C[b] ^ C[c_]
# check certificates
for v in range(len(faces)):
    acc = set()
    for r in C[v]: acc ^= set(rels[r])
    want = ({v} | {frees[k] for k in S[v]}) if v not in fk else set()
    if v in fk: assert C[v] == set()
    else: assert acc == want, v
# every relation holds on ext: S of its three faces xor to empty
for (a, b, c_) in rels: assert S[a] ^ S[b] ^ S[c_] == set()
# gauge vectors
edges = sorted({x for f in F for x in itertools.combinations(f, 2)})
def gvec(e): return [1 if set(e) <= set(faces[frees[k]]) else 0 for k in range(29)]
def rank2(rows):
    rows = [int(''.join(map(str, r)), 2) for r in rows]; rk = 0
    for b in reversed(range(29)):
        p = next((x for x in rows if x >> b & 1), None)
        if p is None: continue
        rows = [x ^ p if (x >> b & 1) and x != p else x for x in rows if x != p]; rk += 1
    return rk
chosen = []
for e in edges:
    if rank2([gvec(x) for x in chosen] + [gvec(e)]) == len(chosen) + 1: chosen.append(e)
    if len(chosen) == 28: break
assert len(chosen) == 28
z = next([1 if k == i else 0 for k in range(29)] for i in range(29)
         if rank2([gvec(x) for x in chosen] + [[1 if k == i else 0 for k in range(29)]]) == 29)
cols = [z] + [gvec(e) for e in chosen]
Mrows = [[cols[j][i] for j in range(29)] for i in range(29)]
# inverse over GF(2)
A = [row[:] + [1 if i == j else 0 for j in range(29)] for i, row in enumerate(Mrows)]
for c in range(29):
    p = next(r for r in range(c, 29) if A[r][c]); A[c], A[p] = A[p], A[c]
    for r in range(29):
        if r != c and A[r][c]: A[r] = [(x + y) % 2 for x, y in zip(A[r], A[c])]
Minv = [row[29:] for row in A]
assert all(sum(Mrows[i][k] * Minv[k][j] for k in range(29)) % 2 == (i == j) for i in range(29) for j in range(29))
print('faces', len(faces), 'relations', len(rels), 'free', len(frees), 'max cert', max(len(c) for c in C.values()),
      'total cert', sum(len(c) for c in C.values()), 'max |S|', max(len(s) for s in S.values()))
json.dump({'faces': faces, 'rels': rels, 'frees': frees, 'S': {v: sorted(S[v]) for v in S}, 'C': {v: sorted(C[v]) for v in C},
           'chosen': chosen, 'z': z, 'M': Mrows, 'Minv': Minv}, open('cp2_data.json', 'w'))
