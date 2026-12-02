"""Min-fill / min-degree elimination width of the CP2_9 colouring factor graph (variables: triangles, tetrahedra;
cliques: 4-simplices (15), tetrahedra (5)), optionally with the tetrahedron variables summed first."""
import itertools, random, sys
sys.path.insert(0, '.')
import cp2_9
F = [frozenset(f) for f in cp2_9.F]
tris = sorted({frozenset(x) for f in F for x in itertools.combinations(sorted(f), 3)}, key=sorted)
tets = sorted({frozenset(x) for f in F for x in itertools.combinations(sorted(f), 4)}, key=sorted)
def graph():
    G = {v: set() for v in tris + tets}
    def clique(vs):
        for a in vs:
            G[a] |= set(vs) - {a}
    for f in F:
        clique([frozenset(x) for x in itertools.combinations(sorted(f), 3)] + [frozenset(x) for x in itertools.combinations(sorted(f), 4)])
    for t in tets:
        clique([t] + [frozenset(x) for x in itertools.combinations(sorted(t), 3)])
    return G
def width(rule, rnd):
    G = graph(); w = 0
    while G:
        def fill(v):
            nb = list(G[v]); return sum(1 for a, b in itertools.combinations(nb, 2) if b not in G[a])
        key = (lambda v: (fill(v), len(G[v]), rnd.random())) if rule == 'fill' else (lambda v: (len(G[v]), rnd.random()))
        v = min(G, key=key); nb = G[v]; w = max(w, len(nb))
        for a in nb:
            G[a] |= nb - {a}; G[a].discard(v)
        del G[v]
    return w
rnd = random.Random(1)
print('min-degree widths', sorted(width('deg', rnd) for _ in range(5)))
print('min-fill widths', sorted(width('fill', rnd) for _ in range(3)))
