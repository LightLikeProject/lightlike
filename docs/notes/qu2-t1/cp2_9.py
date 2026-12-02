"""The 9-vertex triangulation CP2_9 (Kuhnel-Banchoff), from arXiv:2205.00595 section 4 (12 base 4-simplices and
their orbits under S = (147)(258)(369)); checks: closed pseudomanifold, f-vector, Euler characteristic, orientability
(a coherent orientation of the 36 facets), vertex links are 3-spheres (Euler characteristic 0 and pseudomanifold)."""
import itertools
base = ["15289", "12389", "13689", "45289", "42389", "43689", "14256", "14356", "14259", "14368", "14726", "14768"]
S = {1: 4, 4: 7, 7: 1, 2: 5, 5: 8, 8: 2, 3: 6, 6: 9, 9: 3}
def facets():
    out = set()
    for f in base:
        t = tuple(int(c) for c in f)
        for _ in range(3):
            out.add(frozenset(t)); t = tuple(S[v] for v in t)
    return sorted(out, key=sorted)
F = facets()
def faces(k):
    return {frozenset(c) for f in F for c in itertools.combinations(sorted(f), k)}
fv = [len(faces(k)) for k in range(1, 6)]
chi = fv[0] - fv[1] + fv[2] - fv[3] + fv[4]
tets = faces(4)
pseudo = all(sum(1 for f in F if t <= f) == 2 for t in tets)
# orientation: sign s_f such that each tet gets opposite induced orientations
def perm_sign(seq):
    seq = list(seq); s = 1
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if seq[i] > seq[j]: s = -s
    return s
def induced(f, sf, t):
    v = sorted(f); w = (set(f) - set(t)).pop(); i = v.index(w)
    return sf * (-1) ** i
sign = {F[0]: 1}; todo = [F[0]]; ok = True
while todo:
    f = todo.pop()
    for t in (frozenset(c) for c in itertools.combinations(sorted(f), 4)):
        g = [h for h in F if t <= h and h != f][0]
        sg = -induced(f, sign[f], t) * induced(g, 1, t)
        if g in sign:
            if sign[g] != sg: ok = False
        else:
            sign[g] = sg; todo.append(g)
def link_ok(v):
    L = [f - {v} for f in F if v in f]
    tri = {frozenset(c) for l in L for c in itertools.combinations(sorted(l), 3)}
    pm = all(sum(1 for l in L if t <= l) == 2 for t in tri)
    vs = {x for l in L for x in l}; es = {frozenset(c) for l in L for c in itertools.combinations(sorted(l), 2)}
    return pm and len(vs) - len(es) + len(tri) - len(L) == 0
if __name__ == '__main__':
    print('facets', len(F), 'f-vector', fv, 'chi', chi, 'closed pseudomanifold', pseudo, 'orientable', ok,
          'vertex links pseudomanifold with chi 0', all(link_ok(v) for v in range(1, 10)))
