"""Turn the vertices of a band word to prescribed frames by inserting bends (the box turns of a vertex).

    python3 -I scripts/diagram/align.py            # self-test

A vertex box of a band word has a frame: its kind (V, one band in; W, two bands in) and its port 0. The band word's
map (BWord.map) records the frame, so two words of one network whose vertices face differently are not strictly
isomorphic. Each vertex can be turned by one of four rewrites that replace one generator by two, in apply order:

    turn 'V1': ('W', i, y) on bands x e      ->  ('V', i + 1, x, y), ('cap', i)
    turn 'V2': ('W', i, x) on bands e y      ->  ('V', i, x, y), ('cap', i + 1)
    turn 'W1': ('V', i, x, e) on band y      ->  ('cup', i, x), ('W', i + 1, e)
    turn 'W2': ('V', i, e, y) on band x      ->  ('cup', i + 1, y), ('W', i, e)

(the instances V1, V2, W1, W2 of the band-box rewrites, read from the single box to the bent one). The bands after the
pair are the bands after the original generator, so no other generator moves. align_vertices turns every vertex of a
word to the frame it has in a reference word, with the fewest turns, and returns the word with the list of turns.

A crossing is turned a quarter, its sense flipped (BWord.eval_crossQuarter), by

    turn 'Q':  ('X', i, d) on bands b e    ->  ('cup', i, e), ('X', i + 1, not d), ('cap', i + 2)

align_crossings turns crossings, a quarter at a time, while that lowers the number of crossings whose frame (sense,
the two bands and the vertex each band leads to) differs from the reference word's; bands in skip are not compared.

Uses beyond QU2: putting two drawings of one network into the same vertex frames before comparing their maps.
"""
import collections, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bandword as BW
import netmap as NM


def turn(w, j, kind):
    """the word w with the turn kind applied to its generator j"""
    tr, _ = BW.bands_trace(w)
    g, bs = w[j], tr[j]
    i = g[1]
    if kind == 'V1' and g[0] == 'W':
        new = [('V', i + 1, bs[i], g[2]), ('cap', i)]
    elif kind == 'V2' and g[0] == 'W':
        new = [('V', i, g[2], bs[i + 1]), ('cap', i + 1)]
    elif kind == 'W1' and g[0] == 'V':
        new = [('cup', i, g[2]), ('W', i + 1, g[3])]
    elif kind == 'W2' and g[0] == 'V':
        new = [('cup', i + 1, g[3]), ('W', i, g[2])]
    else:
        raise ValueError('turn %s does not apply to %r' % (kind, g))
    return w[:j] + new + w[j + 1:], j + (0 if kind in ('V1', 'V2') else 1)


def lean_step(w, j, kind):
    """the turn as BTurn.at reads it: (kind, list position in Lean order, the vertex bands (x, y, e))"""
    tr, _ = BW.bands_trace(w)
    g, bs = w[j], tr[j]
    i = g[1]
    v = {'V1': lambda: (bs[i], g[2], bs[i + 1]), 'V2': lambda: (g[2], bs[i + 1], bs[i]),
         'W1': lambda: (g[2], bs[i], g[3]), 'W2': lambda: (bs[i], g[3], g[2])}[kind]()
    return kind, len(w) - 1 - j, v


def quarter(w, j):
    """the word w with its crossing j turned a quarter, and the new position of the crossing"""
    tr, _ = BW.bands_trace(w)
    g = w[j]
    if g[0] != 'X':
        raise ValueError('not a crossing: %r' % (g,))
    _, i, d = g
    return w[:j] + [('cup', i, tr[j][i + 1]), ('X', i + 1, not d), ('cap', i + 2)] + w[j + 1:], j + 1


def _tail(M, d):
    """the vertex (sorted band names) reached from dart d straight through crossings"""
    for _ in range(4 * len(M.mate) + 4):
        e = M.mate[d]
        n = M.node[e]
        if M.nodes[n]['kind'] in 'VW':
            return tuple(sorted(M.name[x] for x in M.nodes[n]['darts']))
        d = M.nodes[n]['darts'][(M.port(e) + 2) % 4]
    return None


def crossing_frames(w, skip=()):
    """multiset of crossing frames (sense, band at port 0, its vertex, band at port 1, its vertex) per band pair"""
    M = NM.NetMap.from_word(w)
    out = collections.defaultdict(collections.Counter)
    for n, v in M.nodes.items():
        if v['kind'] != 'X':
            continue
        ds = v['darts']
        a, b = M.name[ds[0]], M.name[ds[1]]
        if a in skip or b in skip:
            continue
        out[frozenset((a, b))][(M.over[n], a, _tail(M, ds[0]), b, _tail(M, ds[1]))] += 1
    return out


def crossing_mismatch(w, ref, skip=()):
    """the number of crossings of w (bands not in skip) whose frame has no partner in ref"""
    cw, cr = crossing_frames(w, skip), crossing_frames(ref, skip)
    return sum(min(sum(cw[p].values()), sum(cr[p].values())) - sum((cw[p] & cr[p]).values()) for p in set(cw) | set(cr))


def align_crossings(w, ref, skip=()):
    """w with crossings turned (quarter turns, up to three at one crossing) while that lowers crossing_mismatch;
    (word, steps as BWord.turnChain steps, remaining mismatch)"""
    x = crossing_mismatch(w, ref, skip)
    steps = []
    improved = True
    while x > 0 and improved:
        improved = False
        for j in [j for j, g in enumerate(w) if g[0] == 'X']:
            cur, jj, st = w, j, []
            for _ in range(3):
                st.append(('Q', len(cur) - 1 - jj, None))
                cur, jj = quarter(cur, jj)
                xx = crossing_mismatch(cur, ref, skip)
                if xx < x:
                    w, x, improved = cur, xx, True
                    steps += st
                    break
            if improved:
                break
    return w, steps, x


def frames(w):
    """vertex key (sorted band names) -> (kind, names in port order, generator index)"""
    out = {}
    tr, _ = BW.bands_trace(w)
    for j, (g, bs) in enumerate(zip(w, tr)):
        if g[0] == 'V':
            seq = [bs[g[1]], g[3], g[2]]
        elif g[0] == 'W':
            seq = [bs[g[1]], bs[g[1] + 1], g[2]]
        else:
            continue
        out[tuple(sorted(seq))] = (g[0], seq, j)
    return out


def _turn_plan(w, key, target):
    """the fewest turns (at most 4) taking the frame of the vertex key in w to target = (kind, names in port order),
    found by applying the turns to the word itself; None if none reaches it"""
    frontier = [(w, [])]
    seen = set()
    for _ in range(5):
        nxt = []
        for word, plan in frontier:
            k, seq, j = frames(word)[key]
            if (k, list(seq)) == (target[0], list(target[1])):
                return plan
            if (k, tuple(seq)) in seen:
                continue
            seen.add((k, tuple(seq)))
            for t in (('V1', 'V2') if k == 'W' else ('W1', 'W2')):
                nxt.append((turn(word, j, t)[0], plan + [t]))
        frontier = nxt
    return None


def align_vertices(w, ref):
    """w with every vertex turned to its frame in ref (a word of the same network); (word, turns, unmatched), the turns
    as BWord.turnChain steps (kind, Lean position, vertex bands)"""
    fr = frames(ref)
    turns, unmatched = [], []
    for key in sorted(frames(w)):
        if key not in fr:
            unmatched.append(key)
            continue
        plan = _turn_plan(w, key, fr[key][:2])
        if plan is None:
            unmatched.append(key)
            continue
        for t in plan:
            j = frames(w)[key][2]
            turns.append(lean_step(w, j, t))
            w, _ = turn(w, j, t)
    return w, turns, unmatched


def self_test():
    """each turn keeps the network (loosely isomorphic map) and changes the frame as stated; the aligner brings a
    turned word back to strict isomorphism; control: without the turns it is not strictly isomorphic"""
    w = [('cup', 0, 'a'), ('V', 1, 'b', 'c'), ('W', 0, 'd'), ('cap', 0)]   # a theta: cup, V, W, cap
    base = NM.NetMap.from_word(w)
    for j, g in enumerate(w):
        for t in (('V1', 'V2') if g[0] == 'W' else ('W1', 'W2') if g[0] == 'V' else ()):
            w2, j2 = turn(w, j, t)
            BW.bands_trace(w2)
            assert NM.isomorphic_loose(NM.NetMap.from_word(w2), base) is not None, (t, w2)
            assert NM.isomorphic(NM.NetMap.from_word(w2), base) is None, (t, w2)
            key = [k for k in frames(w) if frames(w)[k][2] == j][0]
            k2, s2, _ = frames(w2)[key]
            assert k2 != g[0] and sorted(s2) == sorted(frames(w)[key][1]), (t, k2, s2)
            back, turns, um = align_vertices(w2, w)
            assert not um and NM.isomorphic(NM.NetMap.from_word(back), base) is not None, (t, back)
    # a crossing: turned a quarter it is not strictly isomorphic; the aligner turns it back (three more quarters)
    wx = [('cup', 0, 'a'), ('V', 1, 'b', 'c'), ('V', 0, 'd', 'e'), ('X', 1, True), ('W', 2, 'f'), ('W', 0, 'g'),
          ('cap', 0)]   # four distinct vertices, one crossing of b and e
    BW.bands_trace(wx)
    q1, _ = quarter(wx, 3)
    BW.bands_trace(q1)
    assert NM.isomorphic_loose(NM.NetMap.from_word(q1), NM.NetMap.from_word(wx)) is not None
    assert NM.isomorphic(NM.NetMap.from_word(q1), NM.NetMap.from_word(wx)) is None
    assert crossing_mismatch(q1, wx) == 1 and crossing_mismatch(wx, wx) == 0
    back, steps, left = align_crossings(q1, wx)
    assert left == 0 and len(steps) == 3, (steps, left)
    assert NM.isomorphic(NM.NetMap.from_word(back), NM.NetMap.from_word(wx)) is not None
    print('align self-test PASS')


if __name__ == '__main__':
    self_test()
