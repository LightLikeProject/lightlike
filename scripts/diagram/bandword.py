"""Band words of Temperley-Lieb networks: generators, the band run, a numerical evaluator and the map.

Standard library only. The formats follow the Lean modules Lightlike/TemperleyLieb/BandWord.lean (generators
`BGenB`, `BWord.bands`, `BWord.eval`) and BandMap.lean (`BWord.map`, `BWord.freeLoops`).

A word is a list of generators in APPLY order (the first generator acts first, at the bottom of the picture).
Lean lists a word head-last-applied, so `to_lean_order` reverses it. Generators, with band positions `i`:
    ('cup', i, l)   a cup of two bands labelled l, inserted before band i
    ('cap', i)      a cap of the bands i, i + 1
    ('jw', i)       the projector on band i
    ('V', i, x, y)  a vertex splitting band i into bands x, y
    ('W', i, e)     a dual vertex joining the bands i, i + 1 into a band e
    ('X', i, d)     a crossing of the bands i, i + 1 (d True: the direct crossing, coefficient a; False: inverse)
Labels are any hashable names; a colouring maps each label to a natural number (its strand count).

Uses beyond QU2: any closed network of the Temperley-Lieb model written as a band word can be evaluated here at a
root of unity and turned into the dart map that the Lean kernel check `isoCheck` compares.
"""
import sys
import cmath
from collections import defaultdict


# ----------------------------------------------------------------------------------------------- the band run
def gen_bands(g, bs):
    """the bands after generator g from the bands bs (None when it does not fit), as BGenB.bands"""
    k, i = g[0], g[1]
    if k == 'cup':
        return bs[:i] + [g[2], g[2]] + bs[i:] if i <= len(bs) else None
    if k == 'cap':
        return bs[:i] + bs[i + 2:] if i + 1 < len(bs) else None
    if k == 'jw':
        return list(bs) if i < len(bs) else None
    if k == 'V':
        return bs[:i] + [g[2], g[3]] + bs[i + 1:] if i < len(bs) else None
    if k == 'W':
        return bs[:i] + [g[2]] + bs[i + 2:] if i + 1 < len(bs) else None
    if k == 'X':
        return bs[:i] + [bs[i + 1], bs[i]] + bs[i + 2:] if i + 1 < len(bs) else None
    raise ValueError(g)


def bands_trace(w):
    """the list of band lists before each generator, and the final bands; raises if a generator does not fit"""
    bs, out = [], []
    for g in w:
        out.append(bs)
        nb = gen_bands(g, bs)
        if nb is None:
            raise ValueError('generator does not fit: %r on %r' % (g, bs))
        bs = nb
    return out, bs


def to_lean_order(w):
    return list(reversed(w))


def shift(w, s):
    """the word moved s bands to the right"""
    return [(g[0], g[1] + s) + tuple(g[2:]) for g in w]


def mirror(w):
    """every crossing inverted (the complex conjugate value at a root of unity)"""
    return [('X', g[1], not g[2]) if g[0] == 'X' else g for g in w]


# ----------------------------------------------------------------------------------------------- evaluation
class TL:
    """the Temperley-Lieb model on strands at q = a^2: vectors are dicts from 0/1 tuples (trailing zeros dropped)
    to complex numbers; the generators as in Lightlike/TemperleyLieb (capOp, cupOp, jwAt, Vop, Wop, bundleX)"""

    def __init__(self, a):
        self.a = a
        self.q = a * a
        self.delta = -self.q - 1 / self.q
        self.D = [1, self.delta]
        for _ in range(200):
            self.D.append(self.delta * self.D[-1] - self.D[-2])

    @staticmethod
    def _norm(t):
        t = list(t)
        while t and t[-1] == 0:
            t.pop()
        return tuple(t)

    @staticmethod
    def _clean(out):
        return {k: c for k, c in out.items() if abs(c) > 1e-14}

    def cap(self, v, i):
        out = defaultdict(complex)
        for s, c in v.items():
            s2 = list(s) + [0] * (i + 2 - len(s))
            x, y = s2[i], s2[i + 1]
            w = -1 / self.q if (x, y) == (0, 1) else (1 if (x, y) == (1, 0) else 0)
            if w:
                out[self._norm(s2[:i] + s2[i + 2:])] += c * w
        return self._clean(out)

    def cup(self, v, i):
        out = defaultdict(complex)
        for s, c in v.items():
            s2 = list(s) + [0] * (i - len(s))
            out[self._norm(s2[:i] + [0, 1] + s2[i:])] += c
            out[self._norm(s2[:i] + [1, 0] + s2[i:])] += -self.q * c
        return self._clean(out)

    def e(self, v, i):
        return self.cup(self.cap(v, i), i)

    def add(self, v, w, cw=1):
        out = defaultdict(complex, v)
        for k, c in w.items():
            out[k] += cw * c
        return self._clean(out)

    def jw(self, v, s, n):
        if n <= 1:
            return v
        w = self.jw(v, s, n - 1)
        t = self.jw(self.e(w, s + n - 2), s, n - 1)
        return self.add(w, t, -self.D[n - 2] / self.D[n - 1])

    def nestCup(self, v, l, i):
        for k in range(i):
            v = self.cup(v, l + k)
        return v

    def nestCap(self, v, l, i):
        for k in reversed(range(i)):
            v = self.cap(v, l + k)
        return v

    def Vop(self, v, s, a, b, i):
        c = a + b - 2 * i
        v = self.jw(v, s, c)
        v = self.nestCup(v, s + a - i, i)
        return self.jw(self.jw(v, s, a), s + a, b)

    def Wop(self, v, s, a, b, i):
        c = a + b - 2 * i
        v = self.jw(self.jw(v, s, a), s + a, b)
        v = self.nestCap(v, s + a - i, i)
        return self.jw(v, s, c)

    def cross(self, v, i, inv=False):
        a = self.a
        lo, hi = (1 / a, a) if inv else (a, 1 / a)
        return self.add({k: lo * c for k, c in v.items()}, self.e(v, i), hi)

    def bundleX(self, v, s, m, n, inv=False):
        for k in range(n):
            t = s + k
            for j in reversed(range(m)):
                v = self.cross(v, t + j, inv)
        return v


class Inadmissible(Exception):
    pass


def evaluate(w, col, a, width_cap=None):
    """closedVal of the band word w at the colouring col (label -> strand count), q = a^2; Inadmissible when a vertex
    does not fit its colours, ValueError when the word is not closed; width_cap bounds the strand count"""
    tl = TL(a)
    trace, final = bands_trace(w)
    if final:
        raise ValueError('word not closed: %r' % final)
    v = {(): 1 + 0j}
    for g, bs in zip(w, trace):
        pos = sum(col[b] for b in bs[:g[1]])
        k = g[0]
        if k == 'cup':
            v = tl.nestCup(v, pos, col[g[2]])
        elif k == 'cap':
            v = tl.nestCap(v, pos, col[bs[g[1]]])
        elif k == 'jw':
            v = tl.jw(v, pos, col[bs[g[1]]])
        elif k == 'V':
            x, y, c = col[g[2]], col[g[3]], col[bs[g[1]]]
            if (x + y - c) % 2 or not abs(x - y) <= c <= x + y:
                raise Inadmissible(g)
            v = tl.Vop(v, pos, x, y, (x + y - c) // 2)
        elif k == 'W':
            x, y, c = col[bs[g[1]]], col[bs[g[1] + 1]], col[g[2]]
            if (x + y - c) % 2 or not abs(x - y) <= c <= x + y:
                raise Inadmissible(g)
            v = tl.Wop(v, pos, x, y, (x + y - c) // 2)
        elif k == 'X':
            v = tl.bundleX(v, pos, col[bs[g[1]]], col[bs[g[1] + 1]], inv=not g[2])
        if width_cap is not None:
            nb = gen_bands(g, bs)
            if sum(col[b] for b in nb) > width_cap:
                raise OverflowError('width')
    return v.get((), 0)


def max_width(w, col):
    trace, final = bands_trace(w)
    return max([sum(col[b] for b in bs) for bs in trace + [final]])


# ----------------------------------------------------------------------------------------------- the map (BandMap.lean)
PORTS = {'cup': 2, 'cap': 2, 'jw': 2, 'V': 3, 'W': 3, 'X': 4}
INS = {'cup': [], 'cap': [0, 1], 'jw': [0], 'V': [0], 'W': [0, 1], 'X': [0, 1]}
OUTS = {'cup': [0, 1], 'cap': [], 'jw': [1], 'V': [2, 1], 'W': [2], 'X': [3, 2]}


INS = {'cup': [], 'cap': [0, 1], 'jw': [0], 'V': [0], 'W': [0, 1], 'X': [0, 1]}
OUTS = {'cup': [0, 1], 'cap': [], 'jw': [1], 'V': [2, 1], 'W': [2], 'X': [3, 2]}


def gen_kind(g):
    """BGenB.kind: 1 projector, 2 vertex V, 3 vertex W, 4/5 crossing (direct/inverse), 0 bend"""
    return {'jw': 1, 'V': 2, 'W': 3}.get(g[0], (4 if g[2] else 5) if g[0] == 'X' else 0)


def lean_trace(w):
    """BWord.trace: the bands before each generator (apply order) and after the last; [] after one that does not fit"""
    tr = [[]]
    for g in w:
        nb = gen_bands(g, tr[-1])
        tr.append(nb if nb is not None else [])
    return tr


def dart_band(w, tr, d):
    """dartBand: the band at dart d, from the bands before its generator (a port it takes in) or after it (a port
    it gives out); None when there is none"""
    j, p = d // 4, d % 4
    if j >= len(w):
        return None
    g = w[j]
    if p in INS[g[0]]:
        bs, k = tr[j] if j < len(tr) else [], g[1] + INS[g[0]].index(p)
    elif p in OUTS[g[0]]:
        bs, k = tr[j + 1] if j + 1 < len(tr) else [], g[1] + OUTS[g[0]].index(p)
    else:
        return None
    return bs[k] if k < len(bs) else None


def raw(w):
    """BWord.raw on the apply-order word: (darts at the lower ends of the open bands, pairs)"""
    open_, pairs = [], []
    for j, g in enumerate(w):
        i = g[1]
        ins = INS[g[0]]
        taken = open_[i:i + len(ins)]
        pairs = [(d, 4 * j + p) for d, p in zip(taken, ins)] + pairs
        open_ = open_[:i] + [4 * j + p for p in OUTS[g[0]]] + open_[i + len(ins):]
    return open_, pairs


def _partner(pmap, d):
    return pmap.get(d, d)


def band_map(w, code):
    """BWord.map code (Lean order = reversed w): (rot, alpha, lab) on the box darts; darts numbered as in Lean,
    4 j + p with j the index in apply order"""
    _, pairs = raw(w)
    # partnerIn takes the first pair in the list (the latest generator) that contains d
    pmap = {}
    for x, y in pairs:
        if x not in pmap:
            pmap[x] = y
        if y not in pmap:
            pmap[y] = x
    isbend = lambda d: d // 4 < len(w) and w[d // 4][0] in ('cup', 'cap')
    through = lambda d: d + 1 if d % 4 == 0 else d - 1
    ds = [d for d in range(4 * len(w)) if w[d // 4][0] not in ('cup', 'cap') and d % 4 < PORTS[w[d // 4][0]]]
    idx = {d: n for n, d in enumerate(ds)}
    fuel = 4 * len(w) + 1

    def follow(d):
        for _ in range(fuel):
            e = _partner(pmap, d)
            if isbend(e):
                d = through(e)
            else:
                return e
        return d

    tr = lean_trace(w)

    def label(d):
        g = w[d // 4]
        b = dart_band(w, tr, d)
        return 8 * (d % 4) + gen_kind(g) + 64 * (code[b] + 1 if b is not None else 0)

    rot = [idx[4 * (d // 4) + (d % 4 + 1) % PORTS[w[d // 4][0]]] for d in ds]
    alpha = [idx.get(follow(d), follow(d)) for d in ds]
    lab = [label(d) for d in ds]
    return dict(rot=rot, alpha=alpha, lab=lab, darts=ds)


def free_loop_darts(w):
    """BWord.freeLoopDarts: the least left bend dart of each cycle of bends"""
    _, pairs = raw(w)
    pmap = {}
    for x, y in pairs:
        if x not in pmap:
            pmap[x] = y
        if y not in pmap:
            pmap[y] = x
    isbend = lambda d: d // 4 < len(w) and w[d // 4][0] in ('cup', 'cap')
    through = lambda d: d + 1 if d % 4 == 0 else d - 1
    out = []
    for d in range(4 * len(w)):
        if not (isbend(d) and d % 4 == 0):
            continue
        cur, m, ok = d, d, None
        for _ in range(4 * len(w) + 1):
            e = _partner(pmap, cur)
            if not isbend(e):
                break
            f = through(e)
            m = min(m, e, f)
            if f == d:
                ok = m
                break
            cur = f
        if ok == d:
            out.append(d)
    return out


def free_loops(w):
    return len(free_loop_darts(w))


def free_loop_labels(w, code):
    """BWord.freeLoopLabels code: the codes of the bands of the free loops (no + 1; 0 when none), sorted"""
    tr = lean_trace(w)
    return sorted(code[b] if b is not None else 0 for b in (dart_band(w, tr, d) for d in free_loop_darts(w)))


# ---- Lean-faithful values at inadmissible vertices ------------------------------------------------------------------
# `evaluate` raises `Inadmissible` at a V/W whose triad fails. Lean's operators (BandWord.lean, `BGenB.op`) are defined
# everywhere: the channel is i = (x + y ∸ c) / 2 with truncated subtraction and floor division, and the offsets are x ∸ i
# (Kappa.lean, ChannelFusion.lean). `evaluate_junk` follows those definitions exactly and never raises; on admissible
# words it agrees with `evaluate`. A V/W is identically 0 exactly when i > x.

def tsub(a, b):
    """truncated subtraction a ∸ b on ℕ"""
    return a - b if a >= b else 0


class TLJ(TL):
    """the Temperley–Lieb operators with Lean's truncated-subtraction offsets at V and W"""
    def Vop(self, v, s, a, b, i):
        c = tsub(a + b, 2 * i)
        v = self.jw(v, s, c)
        v = self.nestCup(v, s + tsub(a, i), i)
        return self.jw(self.jw(v, s, a), s + a, b)

    def Wop(self, v, s, a, b, i):
        c = tsub(a + b, 2 * i)
        v = self.jw(self.jw(v, s, a), s + a, b)
        v = self.nestCap(v, s + tsub(a, i), i)
        return self.jw(v, s, c)


def evaluate_junk(w, col, a, width_cap=None):
    """closedVal of the closed band word w (apply order) at the colouring col with Lean's operators at every vertex,
    admissible or not (no exception at a vertex; see the comment above); width_cap as in `evaluate`"""
    tl = TLJ(a)
    trace, final = bands_trace(w)
    assert not final
    v = {(): 1 + 0j}
    for g, bs in zip(w, trace):
        pos = sum(col[b] for b in bs[:g[1]])
        k = g[0]
        if k == 'cup': v = tl.nestCup(v, pos, col[g[2]])
        elif k == 'cap': v = tl.nestCap(v, pos, col[bs[g[1]]])
        elif k == 'jw': v = tl.jw(v, pos, col[bs[g[1]]])
        elif k == 'V':
            x, y, c = col[g[2]], col[g[3]], col[bs[g[1]]]
            v = tl.Vop(v, pos, x, y, tsub(x + y, c) // 2)
        elif k == 'W':
            x, y, e = col[bs[g[1]]], col[bs[g[1] + 1]], col[g[2]]
            v = tl.Wop(v, pos, x, y, tsub(x + y, e) // 2)
        elif k == 'X':
            v = tl.bundleX(v, pos, col[bs[g[1]]], col[bs[g[1] + 1]], inv=not g[2])
        if width_cap is not None:
            nb = gen_bands(g, bs)
            if sum(col[b] for b in nb) > width_cap:
                raise OverflowError('width')
    return v.get((), 0)


def self_test():
    """the non-vacuity examples of BandMap.lean (Lean order there; apply order here)"""
    w1 = to_lean_order([('cap', 0), ('jw', 0), ('cup', 0, 0)])
    w2 = to_lean_order([('cap', 0), ('jw', 0), ('cap', 1), ('cup', 2, 0), ('cup', 0, 0)])
    m1, m2 = band_map(w1, {0: 0}), band_map(w2, {0: 0})
    assert (m1['rot'], m1['alpha'], m1['lab']) == (m2['rot'], m2['alpha'], m2['lab'])
    assert free_loops(to_lean_order([('cap', 0), ('cup', 0, 0)])) == 1
    assert free_loops(w1) == 0
    # the label examples of BandMap.lean (Lean order there)
    ids = {n: n for n in range(8)}
    assert band_map(to_lean_order([('W', 0, 0), ('V', 0, 1, 2), ('cup', 0, 0)]), ids)['lab'] == \
        [66, 202, 146, 131, 203, 83]
    assert band_map(to_lean_order([('X', 0, True), ('cup', 1, 6), ('cup', 0, 5)]), ids)['lab'] == [388, 460, 404, 476]
    assert free_loop_labels(to_lean_order([('cap', 0), ('cup', 0, 1)]), ids) == [1]
    assert free_loop_labels(to_lean_order([('cap', 0), ('cup', 0, 2)]), ids) == [2]
    # wrong input: two loops of different bands are not the same labelled map
    assert band_map(to_lean_order([('cap', 0), ('jw', 0), ('cup', 0, 1)]), ids)['lab'] != \
        band_map(to_lean_order([('cap', 0), ('jw', 0), ('cup', 0, 2)]), ids)['lab']
    # the closed band with a projector is the loop value Delta_c = (-1)^c [c + 1] (r = 5); without it, c loops
    import cmath, math
    a = cmath.exp(-1j * math.pi / 10)
    q = a * a
    for c in range(4):
        dc = (-1) ** c * (q ** (c + 1) - q ** (-(c + 1))) / (q - 1 / q)
        v = evaluate([('cup', 0, 'x'), ('jw', 0), ('cap', 0)], {'x': c}, a, width_cap=30)
        assert abs(v - dc) < 1e-12, (c, v, dc)
        # wrong input: the same band without the projector differs from Delta_c for c >= 2
        u = evaluate([('cup', 0, 'x'), ('cap', 0)], {'x': c}, a, width_cap=30)
        assert (abs(u - dc) > 1e-3) == (c >= 2), (c, u, dc)
    # the Lean-faithful mode: the theta at an inadmissible triad need not vanish (x, y, c) = (1, 1, 3), r = 6
    theta = [('cup', 0, 'c'), ('V', 0, 'x', 'y'), ('W', 0, 'c'), ('cap', 0)]
    a6 = cmath.exp(-1j * math.pi / 12)
    t = evaluate_junk(theta, {'x': 1, 'y': 1, 'c': 3}, a6)
    assert abs(abs(t) - 3.4641) < 1e-3, t
    # the counts of the inadmissible thetas with a nonzero value over (x, y, c) in 0..4 at a generic a: 34 with or without
    # projectors on the outer band; those with every colour >= 1 all have c > x + y; every admissible theta is nonzero
    import itertools
    ag = cmath.exp(1j * math.pi / 7.3)
    theta_jw = [('cup', 0, 'c'), ('jw', 0), ('V', 0, 'x', 'y'), ('W', 0, 'c'), ('jw', 0), ('cap', 0)]
    def adm(x, y, c):
        return (x + y + c) % 2 == 0 and abs(x - y) <= c <= x + y
    for w in (theta, theta_jw):
        nz = [(x, y, c) for x, y, c in itertools.product(range(5), repeat=3)
              if not adm(x, y, c) and abs(evaluate_junk(w, {'x': x, 'y': y, 'c': c}, ag)) > 1e-9]
        assert len(nz) == 34, len(nz)
        pos = [t for t in nz if min(t) >= 1]
        assert pos and all(c > x + y for x, y, c in pos), pos
    adm_all = [t for t in itertools.product(range(5), repeat=3) if adm(*t)]
    assert len(adm_all) == 42 and all(abs(evaluate_junk(theta, dict(zip('xyc', t)), ag)) > 1e-9 for t in adm_all)
    # and on admissible thetas it agrees with `evaluate` (wrong-input control: `evaluate` raises at (1, 1, 3))
    for x in range(4):
        for y in range(4):
            for c in range(abs(x - y), x + y + 1, 2):
                col = {'x': x, 'y': y, 'c': c}
                e, j = evaluate(theta, col, a6), evaluate_junk(theta, col, a6)
                assert abs(e - j) <= 1e-9 * max(1.0, abs(e)), (x, y, c, e, j)
    try:
        evaluate(theta, {'x': 1, 'y': 1, 'c': 3}, a6)
        raise AssertionError('evaluate did not raise at an inadmissible triad')
    except Inadmissible:
        pass
    return True


if __name__ == '__main__':
    ok = self_test()
    print('bandword self-test', 'PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)
