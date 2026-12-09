"""Generated before/after networks of the 4D Pachner moves on six star vertices, as band words and maps.

A placement is the set sigma of positions among the six star vertices 0..5 (3-3: |sigma| = 3, 2-4: 4, 1-5: 5). The
side before the move is the set of 4-simplices S6 - {v}, v not in sigma; the side after, S6 - {u}, u in sigma. A side's
Crane-Yetter local sum (cy_moves.side: vertex amplitudes, inner-face loop values, inner-tet weights, summed over the
inner colours) is written as one closed network on the boundary colours, by uniform steps:
 1. each 4-simplex s: the 15j band word at its reversed frame (net15j.py), direct crossings when its orientation
    sign osign * (-1)^(missing vertex) is +1, inverted when -1 (MEASURED: equal to cyVertexAt, resp. its conjugate, at
    a = exp(-i pi / 2r));
 2. a spanning tree of the inner tetrahedra (breadth first from a root simplex, tets in sorted order; the root is
    the first simplex in side order for which steps 3-4 complete): each a glue
    (the two dumbbells removed, the four legs joined through), redrawing a guest from behind when its leg order needs it;
 3. each remaining inner tetrahedron t paired with an inner face f inside t (3-3: the one face): fusion along f, then
    along the tet edge of t, crossings on the edges slid past the end vertex;
 4. a bubble of a tet edge and an unused inner face is removed (factor N); inner faces left unpaired (2-4 after: 1; 1-5 after: 4) are closed loops; each lifts off when it lies entirely over
    or under what it crosses and does not cross itself (sum of Delta_f^2 = N, cancelling N^dN), else the side stops;
 5. the map drawn as a band word by a sweep (netmap.draw), checked to have an isomorphic map.
No step reads the placement except through these rules. Standard library only.

Uses beyond QU2: the same steps build the closed network of any shellable ball of 4-simplices.
"""
import itertools
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import netmap as NM
from net15j import net15j_word, face

S6 = frozenset(range(6))
BUDGET = 3000   # fusion attempts per spanning-tree root


def side_data(sigma, which):
    sigma = frozenset(sigma)
    tau = S6 - sigma
    miss, core, osign = (sorted(tau), sigma, 1) if which == 'before' else (sorted(sigma), tau, -1)
    simps = [tuple(sorted(S6 - {m})) for m in miss]
    orient = [osign * (-1) ** m for m in miss]
    inner_tets = sorted({frozenset(t) for s in simps for t in itertools.combinations(s, 4) if core <= frozenset(t)},
                        key=sorted)
    inner_tris = sorted({frozenset(f) for s in simps for f in itertools.combinations(s, 3) if core <= frozenset(f)},
                        key=sorted)
    return simps, orient, inner_tets, inner_tris


def build_side(sigma, which):
    """(map, steps) of one side; raises NotImplementedError / ValueError where a step does not apply"""
    simps, orient, tets, tris = side_data(sigma, which)
    steps = []
    maps = {}
    for s, o in zip(simps, orient):
        maps[s] = NM.NetMap.from_word(net15j_word(tuple(reversed(s)), o == 1))
        steps.append('15j %s frame %s %s' % (face(s), ''.join(map(str, reversed(s))), 'direct' if o == 1 else 'inverted'))
    def attempt(root):
        steps = []
        budget = [BUDGET]
        # spanning tree, breadth first
        M = maps[root]
        inside = {root}
        used = set()
        changed = True
        while changed:
            changed = False
            for t in tets:
                if t in used:
                    continue
                ss = [s for s in simps if t <= frozenset(s)]
                a, b = ss
                if (a in inside) != (b in inside):
                    new = b if a in inside else a
                    M, how = NM.glue(M, maps[new], face(t))
                    steps.append('glue %s with %s (%s)' % (face(t), face(new), how))
                    inside.add(new)
                    used.add(t)
                    changed = True
        nontree = [t for t in tets if t not in used]
        free = list(tris)

        def options(M, nontree, free):
            """the (tet, face) pairs in sorted order whose face edge joins the two dumbbells of the tet"""
            out = []
            for t in nontree:
                tn = face(t)
                dbs = NM.dumbbells(M, tn)
                assert len(dbs) == 2
                for f, dbo in [(f, o) for f in free if f <= t for o in (dbs, dbs[::-1])]:
                    fn = face(f)
                    ends = []
                    for db in dbo:
                        us = [n for n in db if fn in [M.name[d] for d in M.nodes[n]['darts']]]
                        ends.append(us[0] if us else None)
                    if None in ends:
                        continue
                    dA = [d for d in M.nodes[ends[0]]['darts'] if M.name[d] == fn][0]
                    end, _ = NM.strand_path(M, dA)
                    if M.node[end] == ends[1]:
                        out.append((t, f, dA, [n for n in dbo[0] if n != ends[0]][0]))
            return out

        def search(M, nontree, free, depth=0):
            """depth-first over the fusion choices (first found in sorted order); free loops lifted at the end"""
            if not nontree:
                M = M.copy()
                st = []
                for f in free:
                    k = NM.remove_free_loop(M, face(f))
                    st.append('free loop %s lifted off (%d crossings): factor N, cancelling N^dN' % (face(f), k))
                return M, st
            last = None
            for t, f, dA, wA in options(M, nontree, free):
                budget[0] -= 1
                if budget[0] < 0:
                    raise NotImplementedError('search budget of %d fusion attempts used up' % BUDGET)
                M2 = M.copy()
                try:
                    k1 = NM.fuse(M2, dA, 'fuse %s' % face(f))
                    dT = [d for d in M2.nodes[wA]['darts'] if M2.name[d] == face(t)][0]
                    free2 = [x for x in free if x != f]
                    try:
                        k2 = NM.fuse(M2, dT, 'fuse %s' % face(t))
                        tail = 'then %s (%d slides)' % (face(t), k2)
                    except ValueError as e:
                        # a bubble of the tet edge and a still unused inner face: removed with the factor N
                        if 'closes a loop' not in str(e):
                            raise
                        k2 = 0
                        while M2.nodes[M2.node[M2.mate[dT]]]['kind'] == 'X':
                            end, _ = NM.strand_path(M2, dT)
                            NM.slide_step(M2, end)
                            k2 += 1
                        h = NM.remove_bubble(M2, dT)
                        hf = [x for x in free2 if face(x) == h]
                        if not hf:
                            raise
                        free2.remove(hf[0])
                        tail = 'then the bubble of %s and %s removed (%d slides): factor N, cancelling N^dN' % (face(t), h, k2)
                    res = search(M2, [x for x in nontree if x != t], free2, depth + 1)
                except NotImplementedError as e:
                    if 'budget' in str(e):
                        raise
                    last = e
                    continue
                except (ValueError, AssertionError) as e:
                    last = e
                    continue
                return res[0], ['fuse %s (%d slides), %s' % (face(f), k1, tail)] + res[1]
            raise NotImplementedError('no fusion order from %s (last: %s)' % ([face(t) for t in nontree], last))

        M, st = search(M, nontree, free)
        steps += st
        return M, steps

    errors = []
    for root in simps:
        try:
            M, st = attempt(root)
        except (NotImplementedError, ValueError, AssertionError) as e:
            errors.append('root %s: %s' % (face(root), str(e)[:200]))
            continue
        return M, steps + ['tree root %s' % face(root)] + st
    raise NotImplementedError('no root works: ' + ' | '.join(errors))



def self_test():
    """the before and after maps of one placement of each kind (012, 0123, 01234) are one abstract graph, planar, with
    the free-face count -dN; control: the before maps of two placements (012, 013) are not the same graph"""
    for sig, dn in (([0, 1, 2], 0), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 4)):
        B, sb = build_side(sig, 'before')
        A, sa = build_side(sig, 'after')
        assert B.euler() == 2 and A.euler() == 2
        assert NM.same_graph_rotation(B, A)[0], sig
        assert sum(1 for s in sa if 'free loop' in s or 'bubble' in s) == dn, (sig, sa)
    B2, _ = build_side([0, 1, 3], 'before')
    return not NM.same_graph_rotation(build_side([0, 1, 2], 'before')[0], B2)[0]


if __name__ == '__main__':
    ok = self_test()
    print('pachner_cases self-test', 'PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)
