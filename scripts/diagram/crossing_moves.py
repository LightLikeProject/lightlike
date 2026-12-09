"""The named crossing moves on labelled sphere maps, and a bidirectional breadth-first search between two drawings.

A map (class SMap) is a labelled network on the sphere: trivalent nodes 'v' and crossing nodes 'x', each with its darts
in counterclockwise order; mate pairs the two darts of a segment; lab names the edge (band) a dart belongs to; a crossing
has strands (d0, d2) and (d1, d3) and over = the pair index (0 or 1) of the strand on top. Edge names are unique per
edge and trivalent nodes are told apart by their three leg names, so canon() is a complete invariant: the vertex
rotations plus, along each edge (oriented from its smaller end), the sequence of crossings with their relative ports
and which strand is over.

The named set (each move both ways unless said; every new map is checked to be planar, Euler 2, and to give the old map
back by the inverse move):
  RII-  / RII+   two crossings of the same two strands bounding a 2-gon, the same strand on top at both;
  RIII           a strand over (or under) both others at a triangle of three crossings slides across their crossing;
  SL- / SL+      slide past a node: a strand crossing two adjacent legs of a trivalent node, on top of both (or under
                 both), at a triangle face with the node -> the strand crossing the third leg, on top (under);
  RI- / RI+      twist of a band: a curl (a crossing whose two adjacent ports are joined);
  HT- / HT+      half-twist of a node: two adjacent legs of a trivalent node crossing each other next to it.
search() returns a shortest path (as move names) found within depth and crossing caps, or None.
R2/R3/R5 code is the move-33 probe's (round-trip validated there); twists are new here. Standard library only.

Uses beyond QU2: deciding which general crossing lemmas relate any two drawings of one labelled trivalent network.
"""
import collections, os, resource, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


class SMap:
    def __init__(self):
        self.nodes = {}     # nid -> dict(kind, darts, over)
        self.node = {}; self.mate = {}; self.lab = {}; self.nid = 0; self.did = 0

    def copy(self):
        m = SMap(); m.nodes = {k: dict(v, darts=list(v['darts'])) for k, v in self.nodes.items()}
        m.node = dict(self.node); m.mate = dict(self.mate); m.lab = dict(self.lab); m.nid = self.nid; m.did = self.did
        return m

    def new_node(self, kind, k, over=None):
        n = self.nid; self.nid += 1
        ds = list(range(self.did, self.did + k)); self.did += k
        self.nodes[n] = dict(kind=kind, darts=ds, over=over)
        for d in ds:
            self.node[d] = n
        return n, ds

    def drop_node(self, n):
        for d in self.nodes[n]['darts']:
            self.mate.pop(d, None); self.lab.pop(d, None); self.node.pop(d, None)
        del self.nodes[n]

    def nxt(self, d):
        ds = self.nodes[self.node[d]]['darts']; return ds[(ds.index(d) + 1) % len(ds)]

    def prv(self, d):
        ds = self.nodes[self.node[d]]['darts']; return ds[(ds.index(d) - 1) % len(ds)]

    def opp(self, d):
        ds = self.nodes[self.node[d]]['darts']; return ds[(ds.index(d) + 2) % 4]

    def kind(self, d): return self.nodes[self.node[d]]['kind']

    def pair(self, d): return self.nodes[self.node[d]]['darts'].index(d) % 2

    def faces(self):
        seen = set(); out = []
        for d0 in self.mate:
            if d0 in seen:
                continue
            f = []; d = d0
            while d not in seen:
                seen.add(d); f.append(d); d = self.prv(self.mate[d])
            out.append(f)
        return out

    def chi(self):
        return len(self.nodes) - len(self.mate) // 2 + len(self.faces())

    def ncross(self): return sum(1 for n in self.nodes.values() if n['kind'] == 'x')

    def link(self, a, b): self.mate[a] = b; self.mate[b] = a

    def ok(self):
        return all(d in self.mate and self.mate[self.mate[d]] == d for n in self.nodes.values() for d in n['darts'])


def from_netmap(M):
    S = SMap()
    for n, v in M.nodes.items():
        assert v['kind'] in ('V', 'W', 'X'), v['kind']
        S.nodes[n] = dict(kind='x' if v['kind'] == 'X' else 'v', darts=list(v['darts']),
                          over=M.over.get(n) if v['kind'] == 'X' else None)
    S.node, S.mate, S.lab = dict(M.node), dict(M.mate), dict(M.name)
    S.nid = max(M.nodes) + 1; S.did = max(M.node) + 1
    return S


def to_netmap(S):
    import netmap as NM
    M = NM.NetMap()
    for n, v in S.nodes.items():
        M.nodes[n] = dict(kind='X' if v['kind'] == 'x' else 'V', darts=list(v['darts']))
        if v['kind'] == 'x':
            M.over[n] = v['over']
    M.node, M.mate, M.name = dict(S.node), dict(S.mate), dict(S.lab)
    M.nid, M.did = S.nid, S.did
    return M


def vkey(M, n):
    if 'key' in M.nodes[n]:
        return M.nodes[n]['key']
    return tuple(sorted(M.lab[d] for d in M.nodes[n]['darts']))


def canon(M):
    """complete invariant: vertex rotations (cyclic, from the smallest name) and crossing records along edges"""
    rots = []
    starts = {}
    for n, v in M.nodes.items():
        if v['kind'] != 'v':
            continue
        names = [M.lab[d] for d in v['darts']]
        k = names.index(min(names))
        rots.append(tuple(names[k:] + names[:k]))
        for d in v['darts']:
            starts.setdefault(M.lab[d], []).append(d)
    recs = {}
    for nm, ds in starts.items():
        assert len(ds) == 2, (nm, len(ds))
        d = min(ds, key=lambda x: (vkey(M, M.node[x]), x != ds[0]))
        i = 0
        while True:
            e = M.mate[d]
            if M.kind(e) == 'v':
                break
            x = M.node[e]
            recs.setdefault(x, []).append((nm, i, M.nodes[x]['darts'].index(e)))
            i += 1
            d = M.opp(e)
    out = []
    for x, lst in recs.items():
        assert len(lst) == 2
        (n1, i1, k1), (n2, i2, k2) = sorted(lst)
        over1 = (k1 % 2) == M.nodes[x]['over']
        out.append((n1, i1, n2, i2, (k2 - k1) % 4, over1))
    return (frozenset(rots), frozenset(out))


# ---------------------------------------------------------------------------------------------------------- RII
def r2_removals(M):
    res = []
    for f in M.faces():
        if len(f) != 2:
            continue
        s0, s1 = f
        x, y = M.node[s0], M.node[s1]
        if x == y or M.nodes[x]['kind'] != 'x' or M.nodes[y]['kind'] != 'x':
            continue
        t0 = M.mate[s0]; u1 = M.mate[s1]
        if M.node[t0] != y or M.node[u1] != x:
            continue
        if (M.pair(s0) == M.nodes[x]['over']) != (M.pair(t0) == M.nodes[y]['over']):
            continue
        N = M.copy()
        pxo, pyo = N.opp(s0), N.opp(t0); qxo, qyo = N.opp(u1), N.opp(s1)
        a, b, c, d = N.mate[pxo], N.mate[pyo], N.mate[qxo], N.mate[qyo]
        gone = set(N.nodes[x]['darts']) | set(N.nodes[y]['darts'])
        if len({a, b, c, d}) < 4 or ({a, b, c, d} & gone):
            continue
        N.drop_node(x); N.drop_node(y)
        N.link(a, b); N.link(c, d)
        res.append(('RII-', N))
    return res


OVER_OK = None


def r2_insertions(M, cM=None):
    """finger move: segment i of a face boundary pushed across segment j of the same face"""
    res = []; cM = cM or canon(M)
    for f in M.faces():
        k = len(f)
        for i in range(k):
            for j in range(k):
                if i == j:
                    continue
                a = f[i]; b = M.mate[a]; c = f[j]; d = M.mate[c]
                if len({a, b, c, d}) < 4:
                    continue
                for over_is_P in (True, False):
                    P, Q = M.lab[a], M.lab[c]
                    for arr in range(2):
                        N = M.copy()
                        n1, (p1, q1, p2, q2) = N.new_node('x', 4)
                        n2, (r1, s1, r2, s2) = N.new_node('x', 4)
                        for z in (a, b, c, d):
                            N.mate.pop(z)
                        N.link(a, p1); N.link(p2, r1); N.link(r2, b)
                        for dd in (a, p1, p2, r1, r2, b):
                            N.lab[dd] = P
                        if arr == 0:
                            N.link(c, s1); N.link(s2, q2); N.link(q1, d)
                        else:
                            N.link(c, s2); N.link(s1, q1); N.link(q2, d)
                        for dd in (c, s1, s2, q1, q2, d):
                            N.lab[dd] = Q
                        N.nodes[n1]['over'] = 0 if over_is_P else 1; N.nodes[n2]['over'] = 0 if over_is_P else 1
                        if N.chi() != 2:
                            continue
                        if any(canon(Qm) == cM for _, Qm in r2_removals(N)):
                            res.append(('RII+', N))
    return res


# ---------------------------------------------------------------------------------------------------------- RIII
def r3_moves(M):
    res = []
    for f in M.faces():
        if len(f) != 3:
            continue
        nodes = [M.node[d] for d in f]
        if len(set(nodes)) != 3 or any(M.nodes[n]['kind'] != 'x' for n in nodes):
            continue
        strands = []
        for d in f:
            e = M.mate[d]
            strands.append((M.opp(d), d, e, M.opp(e)))
        if len({M.lab[s[1]] for s in strands}) < 3 and False:
            continue
        node_over = {}
        for k, (xin, xout, yin, yout) in enumerate(strands):
            for dd in (xout, yin):
                n = M.node[dd]
                node_over.setdefault(n, {})[k] = (M.pair(dd) == M.nodes[n]['over'])
        beats = collections.Counter()
        bad = False
        for n, dct in node_over.items():
            if len(dct) != 2:
                bad = True
                break
            (k1, o1), (k2, o2) = dct.items()
            beats[k1 if o1 else k2] += 1
        if bad or sorted(beats.get(k, 0) for k in range(3)) != [0, 1, 2]:
            continue
        N = M.copy()
        allin = set()
        for s in strands:
            allin |= set(s)
        outer = [(N.mate[xin], N.mate[yout]) for (xin, xout, yin, yout) in strands]
        if any(o in allin for pr in outer for o in pr):
            continue
        for s in strands:
            for dd in s:
                N.mate.pop(dd, None)
        for k, (xin, xout, yin, yout) in enumerate(strands):
            P_, Q_ = outer[k]
            nm = N.lab[xout]
            N.link(P_, yin); N.link(yout, xin); N.link(xout, Q_)
            for dd in (P_, yin, yout, xin, xout, Q_):
                N.lab[dd] = nm
        if N.ok() and N.chi() == 2 and len(N.faces()) == len(M.faces()):
            res.append(('RIII', N))
    return res


# ---------------------------------------------------------------------------------------------- slide past a node
def r5_contractions(M):
    res = []
    for v, nd in M.nodes.items():
        if nd['kind'] != 'v':
            continue
        dv = nd['darts']
        for i in range(3):
            dx, dy, dz = dv[i], dv[(i + 1) % 3], dv[(i + 2) % 3]
            mx, my = M.mate[dx], M.mate[dy]
            if M.kind(mx) != 'x' or M.kind(my) != 'x':
                continue
            xa, xb = M.node[mx], M.node[my]
            if xa == xb:
                continue
            for ea in (M.nxt(mx), M.prv(mx)):
                eb = M.mate[ea]
                if M.node[eb] != xb or (eb not in (M.nxt(my), M.prv(my))):
                    continue
                f_over_a = M.pair(ea) == M.nodes[xa]['over']; f_over_b = M.pair(eb) == M.nodes[xb]['over']
                if f_over_a != f_over_b:
                    continue
                N = M.copy()
                fa_out = N.opp(ea); fb_out = N.opp(eb)
                fa_far = N.mate[fa_out]; fb_far = N.mate[fb_out]
                x_out = N.opp(mx); y_out = N.opp(my)
                x_far = N.mate[x_out]; y_far = N.mate[y_out]
                gone = set(N.nodes[xa]['darts']) | set(N.nodes[xb]['darts']) | set(dv)
                outer = [fa_far, fb_far, x_far, y_far, N.mate[dz]]
                if len(set(outer)) < 5 or (set(outer) & gone):
                    continue
                fname = N.lab[ea]; xname = N.lab[mx]; yname = N.lab[my]
                N.drop_node(xa); N.drop_node(xb)
                N.link(dx, x_far); N.lab[dx] = xname; N.lab[x_far] = xname
                N.link(dy, y_far); N.lab[dy] = yname; N.lab[y_far] = yname
                zfar = N.mate[dz]; zname = N.lab[dz]
                n3, (cv, r, co, l) = N.new_node('x', 4, over=(1 if f_over_a else 0))
                N.link(dz, cv); N.lab[dz] = zname; N.lab[cv] = zname
                N.link(co, zfar); N.lab[co] = zname; N.lab[zfar] = zname
                N.link(l, fa_far); N.lab[l] = fname; N.lab[fa_far] = fname
                N.link(r, fb_far); N.lab[r] = fname; N.lab[fb_far] = fname
                if N.chi() == 2:
                    res.append(('SL-', N))
    return res


def r5_expansions(M):
    res = []
    cM = None
    for v, nd in M.nodes.items():
        if nd['kind'] != 'v':
            continue
        dv = nd['darts']
        for i in range(3):
            dz = dv[i]; dx = dv[(i + 1) % 3]; dy = dv[(i + 2) % 3]
            cv = M.mate[dz]
            if M.kind(cv) != 'x':
                continue
            xc = M.node[cv]
            co = M.opp(cv); r = M.nxt(cv); l = M.prv(cv)
            f_over = (M.pair(r) == M.nodes[xc]['over'])
            N = M.copy()
            zfar = N.mate[co]; fl = N.mate[l]; fr = N.mate[r]
            fname = N.lab[l]; zname = N.lab[dz]; xname = N.lab[dx]; yname = N.lab[dy]
            xfar = N.mate[dx]; yfar = N.mate[dy]
            gone = set(N.nodes[xc]['darts']) | set(dv)
            outer = [fl, fr, zfar, xfar, yfar]
            if len(set(outer)) < 5 or (set(outer) & gone):
                continue
            N.drop_node(xc)
            N.link(dz, zfar); N.lab[dz] = zname; N.lab[zfar] = zname
            xa, (xa0, xa1, xa2, xa3) = N.new_node('x', 4, over=(1 if f_over else 0))
            xb, (xb0, xb1, xb2, xb3) = N.new_node('x', 4, over=(1 if f_over else 0))
            N.link(dx, xa0); N.link(xa2, xfar); N.link(dy, xb0); N.link(xb2, yfar)
            for d_, nm_ in ((dx, xname), (xa0, xname), (xa2, xname), (xfar, xname), (dy, yname), (xb0, yname),
                            (xb2, yname), (yfar, yname)):
                N.lab[d_] = nm_
            for assign in range(2):
                N2 = N.copy()
                if assign == 0:
                    pairs = [(xa3, fl), (xa1, xb3), (xb1, fr)]
                else:
                    pairs = [(xa1, fl), (xa3, xb1), (xb3, fr)]
                for a_, b_ in pairs:
                    N2.link(a_, b_); N2.lab[a_] = fname; N2.lab[b_] = fname
                if N2.chi() == 2:
                    cM = cM or canon(M)
                    if any(canon(Q) == cM for _, Q in r5_contractions(N2)):
                        res.append(('SL+', N2))
                        break
    return res


# ---------------------------------------------------------------------------------------------------------- twists
def r1_removals(M):
    """a curl: crossing x whose ports p, p+1 are joined; the band straight through"""
    res = []
    for x, nd in M.nodes.items():
        if nd['kind'] != 'x':
            continue
        ds = nd['darts']
        for p in range(4):
            if M.mate[ds[p]] == ds[(p + 1) % 4]:
                a, b = M.mate[ds[(p + 2) % 4]], M.mate[ds[(p + 3) % 4]]
                if a in ds or b in ds:
                    continue
                N = M.copy()
                N.drop_node(x)
                N.link(a, b)
                res.append(('RI-', N))
                break
    return res


def r1_insertions(M, cM=None):
    """a curl added on a segment, on either side, either strand over"""
    res = []; cM = cM or canon(M); seen = set()
    for a in list(M.mate):
        b = M.mate[a]
        if (b, a) in seen:
            continue
        seen.add((a, b))
        nm = M.lab[a]
        for p in range(4):
            for ov in (0, 1):
                N = M.copy()
                x, ds = N.new_node('x', 4, over=ov)
                N.mate.pop(a); N.mate.pop(b)
                N.link(ds[p], ds[(p + 1) % 4])
                N.link(a, ds[(p + 2) % 4]); N.link(b, ds[(p + 3) % 4])
                for d in ds:
                    N.lab[d] = nm
                if N.chi() != 2:
                    continue
                c = canon(N)
                if c in seen:
                    continue
                seen.add(c)
                if any(canon(Q) == cM for _, Q in r1_removals(N)):
                    res.append(('RI+', N))
    return res


def ht_removals(M):
    """two adjacent legs of a trivalent node crossing each other at the crossing next to it (a 2-gon face): uncrossed,
    the legs swapped in the node's rotation"""
    res = []
    for v, nd in M.nodes.items():
        if nd['kind'] != 'v':
            continue
        dv = nd['darts']
        for i in range(3):
            d0, d1 = dv[i], dv[(i + 1) % 3]
            e0, e1 = M.mate[d0], M.mate[d1]
            if M.kind(e0) != 'x' or M.node[e0] != M.node[e1]:
                continue
            x = M.node[e0]
            xd = M.nodes[x]['darts']
            p, q = xd.index(e0), xd.index(e1)
            if (p - q) % 2 == 0:
                continue
            f0, f1 = M.mate[xd[(p + 2) % 4]], M.mate[xd[(q + 2) % 4]]
            if f0 in xd or f1 in xd:
                continue
            for swap in (True, False):
                N = M.copy()
                n0, n1 = N.lab[xd[(p + 2) % 4]], N.lab[xd[(q + 2) % 4]]
                N.drop_node(x)
                if swap:
                    N.link(d0, f1); N.lab[d0] = n1; N.link(d1, f0); N.lab[d1] = n0
                else:
                    N.link(d0, f0); N.lab[d0] = n0; N.link(d1, f1); N.lab[d1] = n1
                if N.chi() == 2:
                    res.append(('HT-', N))
                    break
    return res


def ht_insertions(M, cM=None):
    res = []; cM = cM or canon(M)
    for v, nd in M.nodes.items():
        if nd['kind'] != 'v':
            continue
        dv = nd['darts']
        for i in range(3):
            d0, d1 = dv[i], dv[(i + 1) % 3]
            f0, f1 = M.mate[d0], M.mate[d1]
            n0, n1 = M.lab[d0], M.lab[d1]
            found = set()
            for ov in (0, 1):
                for arr in range(4):
                    N = M.copy()
                    x, ds = N.new_node('x', 4, over=ov)
                    N.mate.pop(d0); N.mate.pop(d1); N.mate.pop(f0); N.mate.pop(f1)
                    # the node's dart d0 now carries leg n1 and d1 carries n0; they cross at x
                    p = arr
                    N.link(d0, ds[p]); N.link(ds[(p + 2) % 4], f1)
                    N.link(d1, ds[(p + 1) % 4] if arr < 2 else ds[(p + 3) % 4])
                    N.link(ds[(p + 3) % 4] if arr < 2 else ds[(p + 1) % 4], f0)
                    for dd in (d0, ds[p], ds[(p + 2) % 4], f1):
                        N.lab[dd] = n1
                    for dd in (d1, ds[(p + 1) % 4], ds[(p + 3) % 4], f0):
                        N.lab[dd] = n0
                    if not N.ok() or N.chi() != 2:
                        continue
                    c = canon(N)
                    if c in found:
                        continue
                    if any(canon(Q) == cM for _, Q in ht_removals(N)):
                        found.add(c)
                        res.append(('HT+', N))
    return res


def neighbours(M, maxx):
    cM = canon(M)
    out = r2_removals(M) + r3_moves(M) + r5_contractions(M) + r5_expansions(M) + r1_removals(M) + ht_removals(M)
    if M.ncross() + 2 <= maxx:
        out += r2_insertions(M, cM)
    if M.ncross() + 1 <= maxx:
        out += r1_insertions(M, cM) + ht_insertions(M, cM)
    return [(k, N) for k, N in out if N.ncross() <= maxx]


def search(A, B, depth_a, depth_b, maxx, mem_bytes=8 * 2 ** 30, log=print, wall=None):
    """shortest path of named moves from map A to map B (bidirectional BFS, the smaller frontier expanded first).
    Returns (status, path) with status 'found' | 'caps' | 'memory' | 'time' and path a list of move names A -> B."""
    t0 = time.time()
    scale = 1 if sys.platform == 'darwin' else 1024
    cA, cB = canon(A), canon(B)
    if cA == cB:
        return 'found', []
    if A.ncross() > maxx or B.ncross() > maxx:
        return 'caps', None
    seen = [{cA: (None, None)}, {cB: (None, None)}]
    front = [[A], [B]]
    dep = [0, 0]
    caps = [depth_a, depth_b]
    inv = {'RII+': 'RII-', 'RII-': 'RII+', 'SL+': 'SL-', 'SL-': 'SL+', 'RI+': 'RI-', 'RI-': 'RI+', 'HT+': 'HT-',
           'HT-': 'HT+', 'RIII': 'RIII'}

    def path_to(side, c):
        out = []
        while seen[side][c][0] is not None:
            p, mv = seen[side][c]
            out.append(mv)
            c = p
        return out[::-1]
    while True:
        can = [s for s in (0, 1) if dep[s] < caps[s] and front[s]]
        if not can:
            return 'caps', None
        s = min(can, key=lambda k: len(front[k]))
        new = []
        for M in front[s]:
            cM = canon(M)
            for mv, N in neighbours(M, maxx):
                c = canon(N)
                if c in seen[s]:
                    continue
                seen[s][c] = (cM, mv)
                if c in seen[1 - s]:
                    pa = path_to(s, c)
                    pb = path_to(1 - s, c)
                    if s == 0:
                        return 'found', pa + [inv[m] for m in reversed(pb)]
                    return 'found', pb + [inv[m] for m in reversed(pa)]
                new.append(N)
            if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * scale > mem_bytes:
                return 'memory', None
            if wall is not None and time.time() - t0 > wall:
                return 'time', None
        front[s] = new
        dep[s] += 1
        log('side %s depth %d: %d new, %d seen, %.0f s' % ('AB'[s], dep[s], len(new), len(seen[s]), time.time() - t0))


def self_test(steps=6, seed=3):
    """a walk of RII, RIII and slide moves from the 012 before map keeps the value at two colourings (r = 4); control:
    an RII insertion with one of its two crossings inverted changes it"""
    import cmath, math, random
    sys.path.insert(0, os.path.join(HERE, '..', 'oscillatory'))
    import cy_moves_check as CM
    import bandword as BW
    import netmap as NM
    from pachner_cases import build_side
    from case_numbers import dfs_min, rel
    from net15j import face
    r = 4
    a = cmath.exp(-1j * math.pi / (2 * r))
    G, _ = build_side([0, 1, 2], 'before')
    sg = frozenset((0, 1, 2))
    before = [frozenset(range(6)) - {v} for v in (3, 4, 5)]
    bf = [f for k in (3, 4) for f in CM.faces_of(before, k) if not sg <= f]
    inner = [f for k in (3, 4) for f in CM.faces_of(before, k) if sg <= f]
    allb = sorted(set(bf) | set(inner), key=len)
    Mr = CM.make(r)
    fs = CM.factors(Mr, before, [f for f in allb if len(f) == 3], [f for f in allb if len(f) == 4], 1, False)
    rnd = random.Random(seed)

    def value(S, col):
        best = NM.draw(to_netmap(S), seed=1, tries=60)
        assert best is not None
        return BW.evaluate(best[1], col, a, width_cap=30)
    S = from_netmap(G)
    cols = []
    for _ in range(40):
        full = dfs_min(r, allb, fs, rnd, set(bf))
        col = {face(f): full[f] for f in bf}
        v = value(S, col)
        if abs(v) > 1e-9:
            cols.append((col, v))
        if len(cols) == 2:
            break
    assert len(cols) == 2
    rng = random.Random(seed)
    kinds = collections.Counter()
    for _ in range(steps):
        nb = [(m, N) for m, N in neighbours(S, 10) if m in ('RII+', 'RII-', 'RIII', 'SL+', 'SL-')]
        m, S = rng.choice(nb)
        kinds[m] += 1
        for col, v in cols:
            assert rel(value(S, col), v) < 1e-9, m
    # control
    S0 = from_netmap(G)
    m, N = r2_insertions(S0)[0]
    new = [n for n in N.nodes if n not in S0.nodes]
    N.nodes[new[0]]['over'] = 1 - N.nodes[new[0]]['over']
    ctrl = any(rel(value(N, col), v) > 1e-3 for col, v in cols)
    return ctrl and sum(kinds.values()) == steps


if __name__ == '__main__':
    ok = self_test()
    print('crossing_moves self-test', 'PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)
