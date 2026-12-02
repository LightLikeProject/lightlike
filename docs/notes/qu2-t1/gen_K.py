"""K table for the r = 3 edge-gauge lemma, from main's tables (vtx3Sg, vtx3E in CraneYetterThreeModel.lean, theta3Z).
Local frame of a 4-simplex: bits n (simpBits order: triangles 012, 013, 014, 023, 024, 034); the other triangles by the
cocycle rule. K(ib, p, d), ib = 0 for induced orientation +1 and 1 for -1, p = positions of the edge in the
tetrahedron (bitmask), d = face colours of the tetrahedron in its sorted order (bitmask). Usage: python3 -I gen_K.py <lean file>"""
import sys, itertools, json, collections
src = open(sys.argv[1]).read()
def tab(name):
    i = src.index('def ' + name); j = src.index('[', i); k = src.index(']', j); return eval(src[j:k + 1])
SG, EX = tab('vtx3Sg'), tab('vtx3E')
T6 = [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4)]
def tcol(n, F):
    F = tuple(sorted(F))
    if F[0] == 0: return (n >> T6.index(F)) & 1
    a, b, c = F
    return (tcol(n, (0, a, b)) + tcol(n, (0, a, c)) + tcol(n, (0, b, c))) % 2
def vph(o, n):
    tot = (0 if SG[n] == 1 else 6) + o * EX[n]
    assert tot % 3 == 0; return (tot // 3) % 4
def theta3Z(a, b, c): return 1 if a == b == c == 0 else (-1 if a + b + c == 2 else 0)
def tph(d):
    f = [(d >> k) & 1 for k in range(4)]; c = (f[0] + f[2]) % 2
    v = (-1) ** c * theta3Z(c, f[0], f[2]) * theta3Z(c, f[1], f[3]); assert v in (1, -1); return 0 if v == 1 else 2
def tetinfo(n, m, eps):
    l = [v for v in range(5) if v != m]
    d = sum(tcol(n, set(l) - {l[k]}) << k for k in range(4))
    p = sum((1 << i) for i in range(4) if l[i] in eps)
    return p, d
edges = list(itertools.combinations(range(5), 2))
def mask(eps): return sum(1 << k for k, T in enumerate(T6) if set(eps) <= set(T))
unk = {}; rows = []
def key(ib, p, d):
    k = (ib, p, d)
    if k not in unk: unk[k] = len(unk)
    return unk[k]
for o in (1, -1):
    for eps in edges:
        for n in range(64):
            row = collections.Counter()
            for m in range(5):
                if m in eps: continue
                iota = o * (-1) ** m; p, d = tetinfo(n, m, eps)
                row[key(0 if iota == 1 else 1, p, d)] += 1
            rows.append((row, (vph(o, n ^ mask(eps)) - vph(o, n)) % 4))
nu = len(unk)
# Z4 elimination preferring unit pivots (as covar.py) and back substitution
eqs = [([row.get(k, 0) % 4 for k in range(nu)], rv) for row, rv in rows]; piv = []
for col in range(nu):
    p = next((i for i, (a, _) in enumerate(eqs) if a[col] % 2 == 1), None)
    two = False
    if p is None:
        p = next((i for i, (a, _) in enumerate(eqs) if a[col] == 2), None); two = True
    if p is None: continue
    a, rv = eqs.pop(p)
    if not two:
        inv = 1 if a[col] == 1 else 3; a = [(x * inv) % 4 for x in a]; rv = (rv * inv) % 4
        eqs = [([(x - a2[col] * y) % 4 for x, y in zip(a2, a)], (r2 - a2[col] * rv) % 4) for a2, r2 in eqs]
    else:
        eqs = [([(x - y) % 4 for x, y in zip(a2, a)], (r2 - rv) % 4) if a2[col] == 2 else (a2, r2) for a2, r2 in eqs]
    piv.append((col, a, rv))
u = [0] * nu
for _ in range(4):
    for col, a, rv in reversed(piv):
        need = (rv - sum(a[k] * u[k] for k in range(nu) if k != col)) % 4
        if a[col] % 2: u[col] = (need * (1 if a[col] == 1 else 3)) % 4
        elif need % 2 == 0: u[col] = need // 2
viol = sum(1 for row, rv in rows if sum(c * u[k] for k, c in row.items()) % 4 != rv)
K = {k: u[v] for k, v in unk.items()}
pairs = collections.Counter()
for (ib, p, d) in K:
    if ib == 0 and (1, p, d) in K:
        d2 = d ^ (~p & 15)
        pairs[(K[0, p, d] + K[1, p, d] + tph(d2) - tph(d)) % 4] += 1
print('unknowns', nu, 'equations', len(rows), 'violated', viol, '; K(+)+K(-)+T:', dict(pairs))
table = [K.get((ib, p, d), 0) for d in range(16) for p in range(16) for ib in range(2)]  # idx = ib + 2 (p + 16 d)
json.dump(table, open('gen_K_table.json', 'w'))
print('table length', len(table))
