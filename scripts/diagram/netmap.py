"""Sphere maps of Temperley-Lieb networks with named edges: build from a band word, glue at tetrahedra, fuse edges,
compare, and draw back as a band word. Standard library only.

A map has nodes of kind 'V' (ports: bottom c, top-right y, top-left x), 'W' (bottom-left x, bottom-right y, top e) and
'X' (bottom-left a_in, bottom-right b_in, top-right a_out, top-left b_out), darts listed counterclockwise, an edge
involution `mate`, the face name carried by each dart, and for a crossing the over pair (0: darts 0, 2; 1: darts 1, 3).
These are the port conventions of Lightlike/TemperleyLieb/BandMap.lean; projectors (jw) are contracted.

Operations, each an identity of network values or an isotopy of the drawing:
- `glue`: two dumbbells of the same tetrahedron in two networks, removed and their four legs joined through (the
  4-band cut / fusion of Star33GlueRoot.lean); a planar connected sum of the two maps.
- `behind`: the same network seen from behind (rotations reversed and every crossing inverted), an isotopy.
- `fuse`: an edge e between two vertices, summed with Delta_e / theta, replaced by two parallel strands (fusion);
  crossings on e are first slid off one end (slide of a strand past a node).
Uses beyond QU2: building and comparing closed networks of any glued triangulation; the move lists between two
drawings of one network.
"""
import random
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bandword as BW


class NetMap:
    def __init__(self):
        self.nodes = {}   # id -> dict(kind, darts)
        self.node = {}    # dart -> node id
        self.mate = {}
        self.name = {}    # dart -> face name
        self.over = {}    # crossing node -> 0 | 1
        self.nid = 0
        self.did = 0
        self.log = []     # moves done, as text

    def copy(self):
        m = NetMap()
        m.nodes = {k: dict(kind=v['kind'], darts=list(v['darts'])) for k, v in self.nodes.items()}
        m.node, m.mate, m.name, m.over = dict(self.node), dict(self.mate), dict(self.name), dict(self.over)
        m.nid, m.did, m.log = self.nid, self.did, list(self.log)
        return m

    def new_node(self, kind, names):
        n = self.nid
        self.nid += 1
        ds = list(range(self.did, self.did + len(names)))
        self.did += len(names)
        self.nodes[n] = dict(kind=kind, darts=ds)
        for d, nm in zip(ds, names):
            self.node[d] = n
            self.name[d] = nm
        return n, ds

    def link(self, d, e):
        self.mate[d] = e
        self.mate[e] = d

    def remove_node(self, n):
        for d in self.nodes[n]['darts']:
            del self.node[d]
            del self.name[d]
            self.mate.pop(d, None)
        del self.nodes[n]
        self.over.pop(n, None)

    def nxt(self, d):
        ds = self.nodes[self.node[d]]['darts']
        return ds[(ds.index(d) + 1) % len(ds)]

    def prv(self, d):
        ds = self.nodes[self.node[d]]['darts']
        return ds[(ds.index(d) - 1) % len(ds)]

    def port(self, d):
        return self.nodes[self.node[d]]['darts'].index(d)

    def faces(self):
        seen, out = set(), []
        for d0 in self.mate:
            if d0 in seen:
                continue
            f, d = [], d0
            while d not in seen:
                seen.add(d)
                f.append(d)
                d = self.prv(self.mate[d])
            out.append(f)
        return out

    def euler(self):
        return len(self.nodes) - len(self.mate) // 2 + len(self.faces())

    def counts(self):
        k = {}
        for v in self.nodes.values():
            k[v['kind']] = k.get(v['kind'], 0) + 1
        return k

    # ------------------------------------------------------------------ from a band word
    @staticmethod
    def from_word(w):
        """the map of an apply-order band word, bends and projectors contracted"""
        M = NetMap()
        trace, final = BW.bands_trace(w)
        open_ = []      # (dart or ('bend', j, p)) at the lower ends of open bands
        bend_pair = {}  # bend port -> other bend port of the same bend
        links = []
        for j, (g, bs) in enumerate(zip(w, trace)):
            k, i = g[0], g[1]
            if k in ('cup', 'cap', 'jw'):
                a, b = ('b', j, 0), ('b', j, 1)
                bend_pair[a], bend_pair[b] = b, a
                ins, outs = ([], [a, b]) if k == 'cup' else (([a, b], []) if k == 'cap' else ([a], [b]))
            else:
                if k == 'V':
                    n, ds = M.new_node('V', [bs[i], g[3], g[2]])
                    ins, outs = [ds[0]], [ds[2], ds[1]]
                elif k == 'W':
                    n, ds = M.new_node('W', [bs[i], bs[i + 1], g[2]])
                    ins, outs = [ds[0], ds[1]], [ds[2]]
                else:
                    n, ds = M.new_node('X', [bs[i], bs[i + 1], bs[i], bs[i + 1]])
                    M.over[n] = 0 if g[2] else 1
                    ins, outs = [ds[0], ds[1]], [ds[3], ds[2]]
            taken = open_[i:i + len(ins)]
            links += list(zip(taken, ins))
            open_ = open_[:i] + outs + open_[i + len(ins):]
        adj = {}
        for x, y in links:
            adj[x], adj[y] = y, x
        loops = 0
        done = set()
        for x in list(adj):
            if isinstance(x, tuple) or x in done:
                continue
            y = adj[x]
            while isinstance(y, tuple):
                y = adj[bend_pair[y]]
            M.link(x, y)
            done.add(x)
            done.add(y)
        # free loops: bend cycles
        seen = set()
        for x in adj:
            if isinstance(x, tuple) and x not in seen:
                cyc, y, ok = [], x, True
                while True:
                    seen.add(y)
                    z = adj[y]
                    if not isinstance(z, tuple):
                        ok = False
                        break
                    seen.add(z)
                    y = bend_pair[z]
                    seen.add(y)
                    if y == x:
                        break
                if ok:
                    loops += 1
        M.free_loops = loops
        return M

    # ------------------------------------------------------------------ isotopies and identities
    def behind(self):
        """the drawing seen from behind: every rotation reversed, every crossing inverted (an isotopy)"""
        for n, v in self.nodes.items():
            ds = v['darts']
            if v['kind'] == 'X':
                # reversed ccw order keeping the bottom-left dart first: (0, 3, 2, 1); strands (0,2), (3,1)
                v['darts'] = [ds[0], ds[3], ds[2], ds[1]]
                self.over[n] = 1 - self.over[n]   # pair 0 stays {0, 2}; the over strand changes
            elif v['kind'] == 'V':
                v['darts'] = [ds[0], ds[2], ds[1]]
            else:
                v['darts'] = [ds[1], ds[0], ds[2]]
        self.log.append('behind')
        return self

    def dumbbell(self, t):
        """(W node, V node, ccw list of the four leg darts) of the dumbbell of tetrahedron t"""
        for n, v in self.nodes.items():
            if v['kind'] == 'W' and self.name[v['darts'][2]] == t:
                e = self.mate[v['darts'][2]]
                m = self.node[e]
                assert self.nodes[m]['kind'] == 'V' and self.port(e) == 0
                wd, vd = v['darts'], self.nodes[m]['darts']
                return n, m, [wd[0], wd[1], vd[1], vd[2]]
        raise KeyError(t)

    def legs_cyc(self, t):
        _, _, legs = self.dumbbell(t)
        return [self.name[d] for d in legs]

    @staticmethod
    def disjoint_union(A, B):
        M = A.copy()
        off_n, off_d = M.nid, M.did
        for n, v in B.nodes.items():
            M.nodes[n + off_n] = dict(kind=v['kind'], darts=[d + off_d for d in v['darts']])
        for d, n in B.node.items():
            M.node[d + off_d] = n + off_n
        for d, e in B.mate.items():
            M.mate[d + off_d] = e + off_d
        for d, nm in B.name.items():
            M.name[d + off_d] = nm
        for n, o in B.over.items():
            M.over[n + off_n] = o
        M.nid, M.did = off_n + B.nid, off_d + B.did
        M.log = A.log + B.log
        return M, off_n, off_d

    def join_ports(self, legsA, legsB, label):
        """remove the nodes of two dumbbells and join leg darts by name; legsA ccw must be legsB ccw reversed"""
        extA = {self.name[d]: self.mate[d] for d in legsA}
        extB = {self.name[d]: self.mate[d] for d in legsB}
        nodes = {self.node[d] for d in legsA + legsB}
        for n in nodes:
            self.remove_node(n)
        for f in extA:
            self.link(extA[f], extB[f])
        self.log.append(label)


def cyc_eq(a, b):
    n = len(a)
    return any(all(a[(i + k) % n] == b[k] for k in range(n)) for i in range(n))


def glue(A, B, t):
    """A and B glued at the tetrahedron t; B redrawn from behind when needed. Returns (map, how) or raises
    ValueError('mismatch ...') when the two leg orders are neither reversed nor equal."""
    la, lb = A.legs_cyc(t), B.legs_cyc(t)
    how = 'planar'
    if not cyc_eq(la, list(reversed(lb))):
        if cyc_eq(la, lb):
            B = B.copy().behind()
            how = 'behind'
        else:
            raise ValueError('mismatch at %s: %s vs %s' % (t, la, lb))
    M, _, off_d = NetMap.disjoint_union(A, B)
    _, _, legsA = A.dumbbell(t)
    legsB = [d for d in M.dumbbell_in(t, exclude={A.node[x] for x in legsA})]
    M.join_ports(legsA, legsB, 'glue %s (%s)' % (t, how))
    return M, how


def _dumbbell_in(self, t, exclude=()):
    for n, v in self.nodes.items():
        if n in exclude:
            continue
        if v['kind'] == 'W' and self.name[v['darts'][2]] == t:
            e = self.mate[v['darts'][2]]
            m = self.node[e]
            if m in exclude:
                continue
            wd, vd = v['darts'], self.nodes[m]['darts']
            return [wd[0], wd[1], vd[1], vd[2]]
    raise KeyError(t)


NetMap.dumbbell_in = _dumbbell_in


def dumbbells(M, t):
    """all dumbbells (W node, V node) of tetrahedron t in M"""
    out = []
    for n, v in M.nodes.items():
        if v['kind'] == 'W' and M.name[v['darts'][2]] == t:
            e = M.mate[v['darts'][2]]
            out.append((n, M.node[e]))
    return out


# ---------------------------------------------------------------------------------------------- fusion along an edge
def strand_path(M, d):
    """from the dart d of a vertex, follow its edge through crossings: (end dart at a vertex, [(crossing node,
    entry port)])"""
    path = []
    e = M.mate[d]
    while M.nodes[M.node[e]]['kind'] == 'X':
        n = M.node[e]
        p = M.port(e)
        path.append((n, p))
        e = M.mate[M.nodes[n]['darts'][(p + 2) % 4]]
    return e, path


def _relink(M, edges, role):
    """re-establish old edges (x, y) with each end replaced by its role (when it has one)"""
    seen = set()
    for x, y in edges:
        key = frozenset((x, y))
        if key in seen:
            continue
        seen.add(key)
        M.link(role.get(x, x), role.get(y, y))


def slide_step(M, dB):
    """the trivalent vertex of dart dB slides along its edge past the first crossing on it (a strand slides past a
    node): the crossing strand now crosses the two other legs of the vertex, with the same over/under"""
    uB = M.node[dB]
    e = M.mate[dB]
    c = M.node[e]
    assert M.nodes[c]['kind'] == 'X' and M.nodes[uB]['kind'] != 'X'
    q = M.port(e)
    cd = M.nodes[c]['darts']
    c1, c2, c3 = cd[(q + 1) % 4], cd[(q + 2) % 4], cd[(q + 3) % 4]
    m1, m2 = M.nxt(dB), M.nxt(M.nxt(dB))
    s_over = M.over[c] != q % 2
    sname = M.name[c1]
    edges = [(z, M.mate[z]) for z in (c1, c2, c3, m1, m2)]
    cr, dr = M.new_node('X', [M.name[m2], sname, M.name[m2], sname])   # S, E, N, W
    cl, dl = M.new_node('X', [M.name[m1], sname, M.name[m1], sname])
    M.over[cr] = 1 if s_over else 0
    M.over[cl] = 1 if s_over else 0
    role = {c1: dr[1], c3: dl[3], c2: dB, m1: dl[0], m2: dr[0]}
    for z in (c1, c2, c3, m1, m2):
        M.mate.pop(z, None)
    for z in cd:
        M.mate.pop(z, None)
    M.remove_node(c)
    M.mate.pop(dB, None)
    M.link(m1, dl[2]); M.link(m2, dr[2]); M.link(dr[3], dl[1])
    _relink(M, [(x, y) for x, y in edges if not (x in cd and y in cd and {x, y} == {e})], role)


def fuse(M, dA, label):
    """fusion along the edge from the vertex dart dA: the vertex at the far end slides along the edge past every
    crossing on it (slide past a node), then the two adjacent vertices, summed over the edge colour with
    Delta / theta, become two parallel strands. Raises ValueError on a leg-name mismatch."""
    k = 0
    while True:
        dB = M.mate[dA]
        if M.nodes[M.node[dB]]['kind'] != 'X':
            break
        # dB is a crossing dart: find the far vertex dart and slide it once
        end, path = strand_path(M, dA)
        slide_step(M, end)
        k += 1
    uA, uB = M.node[dA], M.node[dB]
    assert uA != uB and M.nodes[uB]['kind'] != 'X'
    n1, n2 = M.nxt(dA), M.nxt(M.nxt(dA))
    m1, m2 = M.nxt(dB), M.nxt(M.nxt(dB))
    if M.name[n1] != M.name[m2] or M.name[n2] != M.name[m1]:
        raise ValueError('fusion leg mismatch: %s/%s vs %s/%s' % (M.name[n1], M.name[n2], M.name[m2], M.name[m1]))
    ends = {z: M.mate[z] for z in (n1, n2, m1, m2)}
    for z in ends.values():
        if z in (n1, n2, m1, m2):
            raise ValueError('fusion closes a loop: %s at %s joins the two fused vertices (legs %s / %s)' % (
                M.name[z], M.name[dA], [M.name[x] for x in (n1, n2)], [M.name[x] for x in (m1, m2)]))
    M.remove_node(uA)
    M.remove_node(uB)
    M.link(ends[n1], ends[m2])
    M.link(ends[n2], ends[m1])
    M.log.append('%s: %d slide(s) past a node, fusion' % (label, k))
    return k


# ---------------------------------------------------------------------------------------------- comparisons
def vertex_view(M):
    """vertices keyed by the set of their leg names: ccw leg names; edges by name: the two vertex keys"""
    vs, ends = {}, {}
    for n, v in M.nodes.items():
        if v['kind'] == 'X':
            continue
        names = [M.name[d] for d in v['darts']]
        key = frozenset(names)
        assert key not in vs
        vs[key] = names
    for n, v in M.nodes.items():
        if v['kind'] == 'X':
            continue
        key = frozenset(M.name[d] for d in v['darts'])
        for d in v['darts']:
            e, _ = strand_path(M, d)
            ends.setdefault(M.name[d], set()).add(key)
            ends[M.name[d]].add(frozenset(M.name[x] for x in M.nodes[M.node[e]]['darts']))
    return vs, ends


def same_graph_rotation(A, B):
    """(same graph, rotation relation: 'same' | 'reflected' | None)"""
    va, ea = vertex_view(A)
    vb, eb = vertex_view(B)
    if set(va) != set(vb) or ea != eb:
        return False, None
    if all(cyc_eq(va[k], vb[k]) for k in va):
        return True, 'same'
    if all(cyc_eq(va[k], list(reversed(vb[k]))) for k in va):
        return True, 'reflected'
    return True, None


def isomorphic(A, B, strict=True):
    """a dart bijection carrying rotation, mate, names, crossings and over strands (search from one dart); strict (the
    default, as BWord.map): also the node kind (V, W, X) and the port index of every dart in its node. The loose
    check (isomorphic_loose) ignores V vs W and the port order: two sweeps of one network are loosely isomorphic
    whichever way their vertices face. Projectors are contracted here (BWord.map keeps them as boxes)."""
    kx = lambda M: sum(1 for v in M.nodes.values() if v['kind'] == 'X')
    if len(A.mate) != len(B.mate) or len(A.nodes) != len(B.nodes) or kx(A) != kx(B):
        return None
    isx = lambda M, d: M.nodes[M.node[d]]['kind'] == 'X'
    da = sorted(A.mate)
    d0 = da[0]
    for c in sorted(B.mate):
        if B.name[c] != A.name[d0] or isx(B, c) != isx(A, d0):
            continue
        if strict and not same_box(A, d0, B, c):
            continue
        phi, stack, ok = {d0: c}, [d0], True
        while stack and ok:
            x = stack.pop()
            y = phi[x]
            for xa, ya in ((A.nxt(x), B.nxt(y)), (A.mate[x], B.mate[y])):
                if xa in phi:
                    if phi[xa] != ya:
                        ok = False
                        break
                    continue
                if A.name[xa] != B.name[ya] or isx(A, xa) != isx(B, ya):
                    ok = False
                    break
                if strict and not same_box(A, xa, B, ya):
                    ok = False
                    break
                if isx(A, xa):
                    if (A.over[A.node[xa]] == A.port(xa) % 2) != (B.over[B.node[ya]] == B.port(ya) % 2):
                        ok = False
                        break
                phi[xa] = ya
                stack.append(xa)
        if ok and len(phi) == len(da) and len(set(phi.values())) == len(da):
            return phi
    return None


def same_box(A, x, B, y):
    """the darts x of A and y of B sit at the same port of nodes of the same kind"""
    return A.nodes[A.node[x]]['kind'] == B.nodes[B.node[y]]['kind'] and A.port(x) == B.port(y)


def isomorphic_loose(A, B):
    """isomorphic without node kinds V/W and port order (an isomorphism of the drawn networks, not of the band words)"""
    return isomorphic(A, B, strict=False)


def remove_rii(M, n1, n2):
    """remove an RII pair: crossings n1, n2 joined by two edges forming a 2-gon, the same strand over at both"""
    d1 = M.nodes[n1]['darts']
    to2 = [i for i in range(4) if M.node[M.mate[d1[i]]] == n2]
    assert len(to2) == 2 and (to2[1] - to2[0]) % 2 == 1
    ext = {}
    for i in range(4):
        d = d1[i]
        if i in to2:
            e = M.mate[d]
            q = M.port(e)
            ext[i] = M.mate[M.nodes[n2]['darts'][(q + 2) % 4]]
        else:
            ext[i] = M.mate[d]
    strands = [(i, (i + 2) % 4) for i in range(2)]
    pairs = []
    for i, j in strands:
        a, b = (i, j)
        # the strand enters n1 at the port not leading to n2 and leaves towards n2
        if a in to2:
            a, b = b, a
        pairs.append((ext[a], ext[b]))
    for n in (n1, n2):
        M.remove_node(n)
    for x, y in pairs:
        M.link(x, y)
    M.log.append('RII removed')


# ---------------------------------------------------------------------------------------------- map -> band word
class SweepError(Exception):
    pass


def potential(M, s, t, rng, iters=20000, tol=1e-13):
    w = {}
    nb = {n: [] for n in M.nodes}
    for d, e in M.mate.items():
        if d < e:
            x = rng.uniform(0.5, 1.5)
            nb[M.node[d]].append((M.node[e], x))
            nb[M.node[e]].append((M.node[d], x))
    phi = {n: 0.5 for n in M.nodes}
    phi[s], phi[t] = 0.0, 1.0
    for _ in range(iters):
        delta = 0.0
        for n in M.nodes:
            if n in (s, t):
                continue
            tot = sum(x for _, x in nb[n])
            v = sum(phi[m] * x for m, x in nb[n]) / tot
            delta = max(delta, abs(v - phi[n]))
            phi[n] = v
        if delta < tol:
            break
    return phi


def sweep(M, s, t, rot, rng):
    """an apply-order band word drawing M: bipolar orientation from a harmonic potential (s = 0, t = 1), a vertex
    source s (cup + V) and a vertex sink t (W + cap); crossings with 1 or 3 ins get a cup or a cap"""
    phi = potential(M, s, t, rng)
    is_in = {d: phi[M.node[M.mate[d]]] < phi[M.node[d]] for d in M.mate}
    info = {}
    for n, nd in M.nodes.items():
        ds = nd['darts']
        k = len(ds)
        ins = [i for i in range(k) if is_in[ds[i]]]
        info[n] = ins
        if n in (s, t):
            continue
        if len(ins) in (0, k):
            raise SweepError('node %d has %d ins' % (n, len(ins)))
        if len([i for i in ins if (i - 1) % k not in ins]) != 1:
            raise SweepError('ins not contiguous at %d' % n)
    ds = M.nodes[s]['darts']
    if len(ds) != 3 or info[s] or len(info[t]) != 3 or M.nodes[t]['kind'] == 'X':
        raise SweepError('source/sink')
    seg = {d: min(d, M.mate[d]) for d in M.mate}
    nm = M.name
    a_r, a_m, a_l = ds[rot % 3], ds[(rot + 1) % 3], ds[(rot + 2) % 3]
    w = [('cup', 0, nm[a_l]), ('V', 1, nm[a_m], nm[a_r])]
    cut = [seg[a_l], seg[a_m], seg[a_r]]
    done = {s}
    remaining = set(M.nodes) - {s}

    def ready(n):
        k = M.nodes[n]['darts']
        return all(M.node[M.mate[k[i]]] in done for i in info[n])

    def apply(n):
        nd = M.nodes[n]
        ds = nd['darts']
        k = len(ds)
        ins = info[n]
        if nd['kind'] == 'T':
            if len(ins) != 1:
                raise SweepError('curl ins')
            d_in, d_out = ds[ins[0]], ds[1 - ins[0]]
            j = cut.index(seg[d_in])
            d = M.curl[n]
            if ins[0] == 1:
                o = [('cup', j + 1, nm[d_in]), ('X', j, d), ('cap', j + 1)]
            else:
                o = [('cup', j, nm[d_in]), ('X', j + 1, d), ('cap', j)]
            return o, cut[:j] + [seg[d_out]] + cut[j + 1:]
        if nd['kind'] != 'X':
            if len(ins) == 1:
                i = ins[0]
                d_in, d_r, d_l = ds[i], ds[(i + 1) % 3], ds[(i + 2) % 3]
                j = cut.index(seg[d_in])
                return [('V', j, nm[d_l], nm[d_r])], cut[:j] + [seg[d_l], seg[d_r]] + cut[j + 1:]
            if len(ins) == 2:
                i = [i for i in ins if (i - 1) % 3 not in ins][0]
                dL, dR, dO = ds[i], ds[(i + 1) % 3], ds[(i + 2) % 3]
                j = cut.index(seg[dL])
                if j + 1 >= len(cut) or cut[j + 1] != seg[dR]:
                    raise SweepError('W ins not adjacent')
                return [('W', j, nm[dO])], cut[:j] + [seg[dO]] + cut[j + 2:]
            if len(ins) == 3:
                if len(cut) != 3:
                    raise SweepError('early sink')
                sl = [seg[d] for d in ds]
                if not any(sl[q:] + sl[:q] == cut for q in range(3)):
                    raise SweepError('sink order')
                bl = [d for d in ds if seg[d] == cut[0]][0]
                return [('W', 1, nm[bl]), ('cap', 0)], []
            raise SweepError('vertex ins')
        over = M.over[n]
        if len(ins) == 2:
            i = [i for i in ins if (i - 1) % 4 not in ins][0]
            dL, dR, dLo, dRo = ds[i], ds[(i + 1) % 4], ds[(i + 2) % 4], ds[(i + 3) % 4]
            j = cut.index(seg[dL])
            if j + 1 >= len(cut) or cut[j + 1] != seg[dR]:
                raise SweepError('X ins not adjacent')
            return [('X', j, over == i % 2)], cut[:j] + [seg[dRo], seg[dLo]] + cut[j + 2:]
        if len(ins) == 1:
            i = ins[0]
            d_in, d_r, d_o, d_l = ds[i], ds[(i + 1) % 4], ds[(i + 2) % 4], ds[(i + 3) % 4]
            j = cut.index(seg[d_in])
            return ([('cup', j, nm[d_l]), ('X', j + 1, over == (i + 1) % 2)],
                    cut[:j] + [seg[d_l], seg[d_o], seg[d_r]] + cut[j + 1:])
        if len(ins) == 3:
            i = [i for i in ins if (i - 1) % 4 not in ins][0]
            dL, dM, dR, dO = ds[i], ds[(i + 1) % 4], ds[(i + 2) % 4], ds[(i + 3) % 4]
            j = cut.index(seg[dL])
            if cut[j:j + 3] != [seg[dL], seg[dM], seg[dR]]:
                raise SweepError('X 3 ins not adjacent')
            return [('X', j, over == i % 2), ('cap', j + 1)], cut[:j] + [seg[dO]] + cut[j + 3:]
        raise SweepError('crossing ins')

    while remaining:
        cand = sorted(n for n in remaining if ready(n))
        scored = []
        for n in cand:
            try:
                o, new = apply(n)
            except SweepError:
                continue
            if n == t and remaining != {t}:
                continue
            scored.append((len(new), rng.random(), n, o, new))
        if not scored:
            raise SweepError('stuck')
        scored.sort(key=lambda z: (z[0], z[1]))
        _, _, n, o, new = scored[0]
        w += o
        cut = new
        done.add(n)
        remaining.discard(n)
    if cut:
        raise SweepError('cut not empty')
    return w


def contract_curls(M):
    """a copy of M with every curl (a crossing whose loop joins two adjacent ports p, p+1) replaced by a two-dart
    node 'T' [dart towards port p+2, dart towards port p-1], recording `direct` for the band-word curl"""
    C = M.copy()
    C.curl = {}
    for n in [n for n, v in M.nodes.items() if v['kind'] == 'X']:
        ds = C.nodes[n]['darts']
        loop = [i for i in range(4) if C.node[C.mate[ds[i]]] == n]
        if not loop:
            continue
        assert len(loop) == 2 and (loop[1] - loop[0]) % 4 in (1, 3), 'crossing loop not at adjacent ports'
        p = loop[0] if (loop[1] - loop[0]) % 4 == 1 else loop[1]
        x_ext, y_ext = C.mate[ds[(p + 2) % 4]], C.mate[ds[(p - 1) % 4]]
        nm, over = C.name[ds[(p + 2) % 4]], C.over[n]
        C.remove_node(n)
        t, td = C.new_node('T', [nm, nm])
        C.link(td[0], x_ext)
        C.link(td[1], y_ext)
        C.curl[t] = (over - p - 1) % 2 == 0
    return C


def draw(M, seed, tries=200):
    """the narrowest (in bands) sweep word over random restarts whose map is isomorphic to M"""
    rng = random.Random(seed)
    C = contract_curls(M)
    faces = []
    for f in C.faces():
        vs = sorted({C.node[d] for d in f if C.nodes[C.node[d]]['kind'] in 'VW'})
        if len(vs) >= 2:
            faces.append(vs)
    best = None
    for _ in range(tries):
        vs = rng.choice(faces)
        s, t = rng.sample(vs, 2)
        for rot in range(3):
            try:
                w = sweep(C, s, t, rot, random.Random(rng.randrange(2 ** 30)))
            except SweepError:
                continue
            trace, _ = BW.bands_trace(w)
            width = max(len(b) for b in trace)
            if best is None or width < best[0]:
                if isomorphic_loose(NetMap.from_word(w), M) is not None:
                    best = (width, w)
            break
    return best


# ---------------------------------------------------------------------------------------------- free loops
def dissolve_crossing(M, c):
    """remove the crossing node c, joining each strand through it (also when the strand loops back into c)"""
    ds = M.nodes[c]['darts']
    mates = [M.mate[d] for d in ds]
    inside = {d: i for i, d in enumerate(ds)}
    pairs, seen = [], set()
    for i in range(4):
        if i in seen or mates[i] in inside:
            continue
        j = (i + 2) % 4
        seen.add(i)
        while mates[j] in inside:
            k = inside[mates[j]]
            seen.add(j)
            seen.add(k)
            j = (k + 2) % 4
        seen.add(j)
        pairs.append((mates[i], mates[j]))
    M.remove_node(c)
    for x, y in pairs:
        M.link(x, y)


def remove_free_loop(M, nm):
    """remove the closed strand named nm (no vertices on it) when it can be lifted off as a trivially framed unknot:
    it lies entirely over or entirely under every other strand it crosses, crosses itself at most twice (so it is an
    unknot) with writhe 0. Returns the number of crossings removed; raises ValueError otherwise."""
    xs = [n for n, v in M.nodes.items() if v['kind'] == 'X' and any(M.name[d] == nm for d in v['darts'])]
    assert not [n for n, v in M.nodes.items() if v['kind'] != 'X' and any(M.name[d] == nm for d in v['darts'])]
    states, selfx = set(), []
    for c in xs:
        ds = M.nodes[c]['darts']
        lp = [i for i in range(4) if M.name[ds[i]] == nm]
        if len(lp) == 4:
            selfx.append(c)
        else:
            states.add(M.over[c] == lp[0] % 2)
    if len(states) > 1:
        raise ValueError('free loop %s is linked (over and under)' % nm)
    if len(selfx) > 2:
        raise ValueError('free loop %s crosses itself %d times' % (nm, len(selfx)))
    if selfx:
        # orient the loop and add the crossing signs: +1 when the under strand enters at the port after the over's
        start = M.nodes[xs[0]]['darts'][[i for i in range(4) if M.name[M.nodes[xs[0]]['darts'][i]] == nm][0]]
        entries = {}
        d = start
        for _ in range(8 * len(xs) + 8):
            c = M.node[d]
            p = M.port(d)
            if c in selfx:
                entries.setdefault(c, []).append(p)
            out = M.nodes[c]['darts'][(p + 2) % 4]
            d = M.mate[out]
            if d == start:
                break
        writhe = 0
        for c in selfx:
            e = entries[c]
            assert len(e) == 2
            over_entry = [p for p in e if M.over[c] == p % 2][0]
            under_entry = [p for p in e if p != over_entry][0]
            writhe += 1 if under_entry == (over_entry + 1) % 4 else -1
        if writhe != 0:
            raise ValueError('free loop %s has writhe %d' % (nm, writhe))
    for c in xs:
        dissolve_crossing(M, c)
    M.log.append('free loop %s lifted off (%d crossings, %d self)' % (nm, len(xs), len(selfx)))
    return len(xs)


def remove_bubble(M, dA):
    """two trivalent vertices joined directly by two edges (the edge of dart dA and one more), both colours summed with
    their weights: replaced by the third strand straight through (the sum of Delta_b Delta_c over admissible (a, b, c)
    is N Delta_a at the root of unity). Returns the name of the second edge."""
    dB = M.mate[dA]
    uA, uB = M.node[dA], M.node[dB]
    assert M.nodes[uA]['kind'] != 'X' and M.nodes[uB]['kind'] != 'X' and uA != uB
    other = [d for d in M.nodes[uA]['darts'] if d != dA and M.node[M.mate[d]] == uB]
    assert len(other) == 1
    h = M.name[other[0]]
    kA = [d for d in M.nodes[uA]['darts'] if d not in (dA, other[0])][0]
    kB = [d for d in M.nodes[uB]['darts'] if d not in (dB, M.mate[other[0]])][0]
    assert M.name[kA] == M.name[kB]
    xa, xb = M.mate[kA], M.mate[kB]
    M.remove_node(uA)
    M.remove_node(uB)
    M.link(xa, xb)
    M.log.append('bubble of %s and %s on %s removed (factor N)' % (M.name.get(xa), h, M.name.get(xa)))
    return h


def self_test():
    """the 15j map drawn back as a band word with an isomorphic map; seen from behind twice is the same map; control:
    one crossing inverted is not isomorphic"""
    from net15j import net15j_word
    M = NetMap.from_word(net15j_word((0, 1, 2, 3, 4), True))
    assert M.euler() == 2
    best = draw(M, seed=1)
    assert best is not None and isomorphic_loose(NetMap.from_word(best[1]), M) is not None
    # strict vs loose: one dual vertex W turned into a vertex V with a cap (the box turn of a vertex) is the same
    # network (loosely isomorphic) but not the same band word map (not strictly isomorphic)
    w = best[1]
    trace, _ = BW.bands_trace(w)
    j = next(j for j, g in enumerate(w) if g[0] == 'W')
    i, out, bs = w[j][1], w[j][2], trace[j]
    wt = w[:j] + [('V', i + 1, bs[i], out), ('cap', i)] + w[j + 1:]
    A, T = NetMap.from_word(w), NetMap.from_word(wt)
    assert isomorphic(A, NetMap.from_word(w)) is not None
    assert isomorphic_loose(A, T) is not None and isomorphic(A, T) is None
    assert isomorphic(M.copy().behind().behind(), M) is not None
    x = [n for n, v in M.nodes.items() if v['kind'] == 'X'][0]
    M2 = M.copy()
    M2.over[x] = 1 - M2.over[x]
    assert isomorphic(M2, M) is None
    return True


if __name__ == '__main__':
    ok = self_test()
    print('netmap self-test', 'PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)
