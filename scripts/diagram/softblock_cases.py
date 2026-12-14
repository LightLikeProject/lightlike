"""Before/after comparison of generated Pachner-case words with linked free face loops kept as closed bands.

The generator (pachner_cases.build_side) stops a side when a free face loop (an inner face left after the fusions)
crosses other bands both over and under: netmap.remove_free_loop refuses it. Here such a loop is kept in the map as a
closed band component (label = its face name, colour a free variable f), every other step unchanged; the generator is
imported, not copied, and only remove_free_loop is wrapped. Two tests on boundary colourings:

  (a) every colour fixed, at generic q (two points): the rest, E_b(col) = E_a(col, f = 0), and the split test,
      E_a(col, f) = E_a(col, 0) * E_a(0bar, f) (0bar: every other colour 0), the multiplicativity of a split link;
  (b) at a = exp(-i pi / 2r): sum_f prod D[f] E_a(col, f) = N^m E_b(col), the loops summed with their loop values
      D[f] (the Omega / Kirby colour), N = sum D[f]^2, m the number of kept loops.

Controls (as scripts/diagram/case_numbers.py): C1 inverts the first crossing of two non-loop bands of colours >= 1,
C2 shifts a boundary tetrahedron colour by 2. One JSON line per colouring; python3 -u; standard library only.

    python3 -u softblock_cases.py [selftest]       (the default: the hook against the stored words, with a control)
    python3 -u softblock_cases.py a CASE R SEED      (R: the level whose dfs_min draws the colourings)
    python3 -u softblock_cases.py b CASE R SEED

Uses beyond QU2: deciding for any generated closed network with a closed component whether the component is split
(an isotopy fact, generic q) or is only removable as a Kirby-coloured loop (a root-of-unity fact).
"""
import argparse, cmath, itertools, json, math, os, random, resource, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.environ.get('SOFTBLOCK_GEN', HERE)
sys.path.insert(0, os.path.join(GEN, 'scripts', 'diagram') if os.path.isdir(os.path.join(GEN, 'scripts')) else GEN)
sys.path.insert(0, os.path.join(GEN, 'scripts', 'oscillatory') if os.path.isdir(os.path.join(GEN, 'scripts'))
                else os.path.join(GEN, '..', 'oscillatory'))
import signal
import cy_moves_check as CM
import bandword as BW
import netmap as NM
import pachner_cases as PC
import case_numbers as CN
from net15j import face

A1 = cmath.exp(-1j * math.pi * (math.sqrt(5) - 2))
A2 = 0.9 * cmath.exp(-0.7j)
TOL1, TOL2, CTRL = 1e-9, 1e-7, 1e-3
SIGMA = {'0145': '0145', '0235': '0235', '01235': '01235'}
KIDX = {'0145': 0, '0235': 1, '01235': 2}
WORDS = os.environ.get('SOFTBLOCK_WORDS')  # optional words file (JSON); unset: the words are drawn by the generator

# ------------------------------------------------------------------------------------------------- the hook
_orig_remove = NM.remove_free_loop
KEPT = []
FORCE_KEEP = [False]


def _keep_remove(M, nm):
    """remove_free_loop, except that a loop it refuses (or every loop, when FORCE_KEEP) stays as a closed band"""
    if FORCE_KEEP[0]:
        KEPT.append((nm, 'forced'))
        return 0
    try:
        return _orig_remove(M, nm)
    except ValueError as e:
        KEPT.append((nm, str(e)))
        return 0


def after_word_kept(sigma, force=False, drawseed=1):
    """(word, kept loop names, steps) of the after side with refused loops kept"""
    NM.remove_free_loop = _keep_remove
    del KEPT[:]
    FORCE_KEEP[0] = force
    try:
        G, steps = PC.build_side(sorted(int(c) for c in sigma), 'after')
    finally:
        NM.remove_free_loop = _orig_remove
        FORCE_KEEP[0] = False
    kept = [k for k, _ in KEPT]
    best = NM.draw(G, seed=drawseed)
    if best is None:
        raise RuntimeError('netmap.draw: no sweep word for the map with kept loops %s' % kept)
    w = [tuple(g) for g in best[1]]
    for nm in kept:
        # the kept face band carries its projector (one suffices: it slides along the band through crossings)
        k = [i for i, g in enumerate(w) if g[0] == 'cup' and g[2] == nm][0]
        w.insert(k + 1, ('jw', w[k][1]))
    tr, final = BW.bands_trace(w)
    if final:
        raise RuntimeError('drawn word not closed')
    return w, kept, steps, list(KEPT)


# ------------------------------------------------------------------------------------------------- colourings
def setup(sigma, r):
    sig = frozenset(int(ch) for ch in sigma)
    tau = frozenset(range(6)) - sig
    M = CM.make(r)
    before = [frozenset(range(6)) - {v} for v in tau]
    bf = [f for k in (3, 4) for f in CM.faces_of(before, k) if not sig <= f]
    inner_b = [f for k in (3, 4) for f in CM.faces_of(before, k) if sig <= f]
    allb = sorted(set(bf) | set(inner_b), key=len)
    fs_all = CM.factors(M, before, [f for f in allb if len(f) == 3], [f for f in allb if len(f) == 4], 1, False)
    btets = sorted(face(f) for f in bf if len(f) == 4)
    return M, before, bf, inner_b, allb, fs_all, btets


def colourings(sigma, r, seed, n_draws):
    M, before, bf, inner_b, allb, fs_all, btets = setup(sigma, r)
    rnd = random.Random(seed)
    for draw in range(n_draws):
        full = CN.dfs_min(r, allb, fs_all, rnd, set(bf))
        if full is None:
            return
        col = {f: full[f] for f in bf}
        VB = CM.side(M, r, col, before, inner_b, 1)
        yield draw, {face(f): v for f, v in col.items()}, VB, btets


def rel(x, y):
    return abs(x - y) / max(abs(x), abs(y), 1e-300)


def ev(w, col, a):
    return CN.timed_eval(w, col, a)


def c1_word(w, col, loops):
    trace, _ = BW.bands_trace(w)
    for k, (g, bs) in enumerate(zip(w, trace)):
        if g[0] == 'X':
            x, y = bs[g[1]], bs[g[1] + 1]
            if x not in loops and y not in loops and col[x] >= 1 and col[y] >= 1:
                return w[:k] + [('X', g[1], not g[2])] + w[k + 1:]
    return None


def loop_cols(m, top):
    return [fs for fs in itertools.product(range(top + 1), repeat=m)]


def with_loops(col, loops, fs):
    c = dict(col)
    for nm, f in zip(loops, fs):
        c[nm] = f
    return c


# ------------------------------------------------------------------------------------------------- tests
def load_words(sigma):
    """(before word, after word or None); from the words file if it exists, else drawn by the generator"""
    if WORDS and os.path.exists(WORDS):
        d = json.load(open(WORDS))
        wb = [tuple(g) for g in d['%s_before' % sigma]['word']]
        ent = d.get('%s_after' % sigma, {})
        return wb, ([tuple(g) for g in ent['word']] if 'word' in ent else None)
    out = []
    for which in ('before', 'after'):
        try:
            G, _ = PC.build_side(sorted(int(c) for c in sigma), which)
        except ValueError:
            if which == 'before':
                raise
            out.append(None)  # a free loop the generator refuses: get_after keeps it
            continue
        best = NM.draw(G, seed=1)
        if best is None:
            raise RuntimeError('netmap.draw: no sweep word for the %s side of %s' % (which, sigma))
        out.append([tuple(g) for g in best[1]])
    return out[0], out[1]


def get_after(sigma):
    wb, wa = load_words(sigma)
    if wa is not None:
        return wb, wa, [], 'stored'
    wa, kept, steps, why = after_word_kept(sigma)
    print(json.dumps(dict(side='after', kept=why, generators=len(wa), steps=steps)), flush=True)
    return wb, wa, kept, 'kept-loop hook'


def classify(pairs):
    """pairs: list of (x, y, tol); MATCH / DIFFER / AMBIGUOUS"""
    worst = 'MATCH'
    for x, y, tol in pairs:
        d = rel(x, y)
        if d > CTRL:
            return 'DIFFER'
        if d > tol:
            worst = 'AMBIGUOUS'
    return worst


def test_a(sigma, r, seed, draws=400, evals=10):
    CN.R_LEVEL = r
    wb, wa, loops, src = get_after(sigma)
    m = len(loops)
    print(json.dumps(dict(test='a', sigma=sigma, r=r, seed=seed, m=m, loops=loops, after=src,
                          a1=[A1.real, A1.imag], a2=[A2.real, A2.imag])), flush=True)
    labels = set(l for g in wa for l in g[2:] if isinstance(l, str))
    lone = {}
    n_ev = n_cnt = 0
    verdict = None
    t0 = time.time()
    for draw, col, VB, btets in colourings(sigma, r, seed, draws):
        if n_ev >= evals:
            break
        rec = dict(draw=draw, t=round(time.time() - t0, 1))
        if abs(VB) < 1e-9:
            rec['skip'] = 'VB zero'
            print(json.dumps(rec), flush=True)
            continue
        try:
            pairs, out = [], {}
            for a, tol, key in ((A1, TOL1, 'a1'), (A2, TOL2, 'a2')):
                EB = ev(wb, col, a)
                if abs(EB) < 1e-9:
                    raise ValueError('EB zero at %s' % key)
                c0 = with_loops(col, loops, [0] * m)
                EA0 = ev(wa, c0, a)
                pairs.append((EB, EA0, tol))
                out[key] = dict(EB=[EB.real, EB.imag], EA0=[EA0.real, EA0.imag], rest=rel(EB, EA0))
                if m:
                    zero = {l: 0 for l in col}
                    split = []
                    for fs in loop_cols(m, 3)[1:]:
                        kk = (key, fs)
                        if kk not in lone:
                            lone[kk] = ev(wa, with_loops(zero, loops, fs), a)
                        Ef = ev(wa, with_loops(col, loops, fs), a)
                        pairs.append((Ef, EA0 * lone[kk], tol))
                        split.append([list(fs), rel(Ef, EA0 * lone[kk])])
                    out[key]['split'] = split
                if key == 'a1':
                    cw = c1_word(wa, c0, loops)
                    c1 = None if cw is None else ev(cw, c0, a)
                    c2c = CN.c2_col(wa, c0, btets)
                    c2 = None if c2c is None else ev(wa, c2c, a)
                    rec['c1_rel'] = None if c1 is None else rel(c1, EB)
                    rec['c2_rel'] = None if c2 is None else rel(c2, EB)
            rec.update(out)
        except CN.Timeout:
            rec['skip'] = 'eval > %d s' % CN.EVAL_S
            print(json.dumps(rec), flush=True)
            continue
        except OverflowError:
            rec['skip'] = 'width'
            print(json.dumps(rec), flush=True)
            continue
        except ValueError as e:
            rec['skip'] = str(e)
            print(json.dumps(rec), flush=True)
            continue
        n_ev += 1
        rec['class'] = classify(pairs)
        rec['counts'] = bool(rec['class'] == 'MATCH' and rec['c1_rel'] is not None and rec['c1_rel'] > CTRL
                             and rec['c2_rel'] is not None and rec['c2_rel'] > CTRL)
        n_cnt += rec['counts']
        print(json.dumps(rec), flush=True)
        if rec['class'] == 'DIFFER':
            verdict = 'DIFFERS'
    if verdict is None:
        verdict = 'EQUAL' if n_cnt >= 5 else 'INCOMPLETE'
    print(json.dumps(dict(result=verdict, evaluated=n_ev, counting=n_cnt, t=round(time.time() - t0, 1))), flush=True)


def loop_sum(w, col, loops, a, D, r, weights=None):
    m = len(loops)
    s = 0j
    n = 0
    for fs in loop_cols(m, r - 2):
        wt = 1.0
        for f in fs:
            wt *= (D[f] if weights is None else weights[f])
        s += wt * ev(w, with_loops(col, loops, fs), a)
        n += 1
    return s, n


def test_b(sigma, r, seed, draws=400, evals=10, cap=2000):
    CN.R_LEVEL = r
    wb, wa, loops, src = get_after(sigma)
    m = len(loops)
    a = cmath.exp(-1j * math.pi / (2 * r))
    D = BW.TL(a).D
    N = sum(D[f] ** 2 for f in range(r - 1))
    print(json.dumps(dict(test='b', sigma=sigma, r=r, seed=seed, m=m, loops=loops, after=src, N=[N.real, N.imag])),
          flush=True)
    n_ev = n_cnt = used = 0
    verdict = None
    t0 = time.time()
    for draw, col, VB, btets in colourings(sigma, r, seed, draws):
        if n_ev >= evals:
            break
        rec = dict(draw=draw, t=round(time.time() - t0, 1))
        if abs(VB) < 1e-9:
            rec['skip'] = 'VB zero'
            print(json.dumps(rec), flush=True)
            continue
        if used + 4 * (r - 1) ** m > cap:
            print(json.dumps(dict(stop='evaluation cap %d' % cap)), flush=True)
            break
        try:
            EB = ev(wb, col, a)
            ref = N ** m * EB
            S, k = loop_sum(wa, col, loops, a, D, r)
            U, k2 = loop_sum(wa, col, loops, a, D, r, weights=[1.0] * (r - 1)) if m else (None, 0)
            c0 = with_loops(col, loops, [0] * m)
            cw = c1_word(wa, c0, loops)
            c1, k3 = (None, 0) if cw is None else loop_sum(cw, col, loops, a, D, r)
            c2c = CN.c2_col(wa, c0, btets)
            c2, k4 = (None, 0) if c2c is None else loop_sum(wa, c2c, loops, a, D, r)
            used += 1 + k + k2 + k3 + k4
        except CN.Timeout:
            rec['skip'] = 'eval > %d s' % CN.EVAL_S
            print(json.dumps(rec), flush=True)
            continue
        except OverflowError:
            rec['skip'] = 'width'
            print(json.dumps(rec), flush=True)
            continue
        n_ev += 1
        d = rel(S, ref)
        rec.update(EB=[EB.real, EB.imag], VB=[VB.real, VB.imag], eb_vb=rel(EB, VB), S=[S.real, S.imag], rel=d,
                   uniform_rel=None if U is None else rel(U, ref),
                   c1_rel=None if c1 is None else rel(c1, ref), c2_rel=None if c2 is None else rel(c2, ref))
        rec['class'] = 'MATCH' if d <= TOL1 else ('DIFFER' if d > CTRL else 'AMBIGUOUS')
        rec['counts'] = bool(rec['class'] == 'MATCH' and c1 is not None and rec['c1_rel'] > CTRL
                             and c2 is not None and rec['c2_rel'] > CTRL)
        n_cnt += rec['counts']
        print(json.dumps(rec), flush=True)
        if rec['class'] == 'DIFFER':
            verdict = 'DIFFERS'
    if verdict is None:
        verdict = 'EQUAL' if n_cnt >= 5 else 'INCOMPLETE'
    print(json.dumps(dict(result=verdict, evaluated=n_ev, counting=n_cnt, evaluations=used,
                          t=round(time.time() - t0, 1))), flush=True)


def selftest():
    """H1-H3 of the rule: the hook forced on sides whose loops lift must reproduce the stored words"""
    a = cmath.exp(-1j * math.pi / 10)
    D = BW.TL(a).D
    CN.R_LEVEL = 5
    ok, ctrl_fails = True, 0
    for sigma in ('0125', '0145'):
        wb, ws = load_words(sigma)
        wk, kept, steps, _ = after_word_kept(sigma, force=True)
        print(json.dumps(dict(selftest=sigma, kept=kept, generators=len(wk), stored=len(ws))), flush=True)
        if not kept:
            print(json.dumps(dict(selftest=sigma, note='no unpaired loop on this side')), flush=True)
            continue
        n = 0
        for draw, col, VB, btets in colourings(sigma, 5, 23000 + int(sigma), 50):
            if abs(VB) < 1e-9:
                continue
            try:
                ES = ev(ws, col, a)
                rows = []
                for f in (1, 2):
                    fs = [f] * len(kept)
                    EK = ev(wk, with_loops(col, kept, fs), a)
                    pred = ES
                    for _ in kept:
                        pred *= D[f]
                    rows.append(rel(EK, pred))
                # H3: invert the first crossing of a kept loop with a band of colour >= 1
                tr, _ = BW.bands_trace(wk)
                c = with_loops(col, kept, [2] * len(kept))
                ctrl = None
                for k, (g, bs) in enumerate(zip(wk, tr)):
                    if g[0] == 'X':
                        x, y = bs[g[1]], bs[g[1] + 1]
                        if (x in kept) != (y in kept) and c[x] >= 1 and c[y] >= 1:
                            w3 = wk[:k] + [('X', g[1], not g[2])] + wk[k + 1:]
                            ctrl = rel(ev(w3, c, a), ev(wk, c, a))
                            break
            except (CN.Timeout, OverflowError):
                continue
            h2 = all(x <= 1e-9 for x in rows)
            ok = ok and h2
            ctrl_fails += ctrl is not None and ctrl > CTRL
            print(json.dumps(dict(selftest=sigma, draw=draw, H2_rel=rows, H2=h2, H3_ctrl_rel=ctrl)), flush=True)
            n += 1
            if n >= 2:
                break
    # the wrong-input control (H3) must change the value on at least one colouring of each side
    ok = ok and ctrl_fails >= 2
    print(json.dumps(dict(selftest='done', ok=ok, control_failures=ctrl_fails)), flush=True)
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', nargs='?', default='selftest')
    ap.add_argument('case', nargs='?')
    ap.add_argument('r', nargs='?', type=int)
    ap.add_argument('seed', nargs='?', type=int)
    args = ap.parse_args()
    try:
        resource.setrlimit(resource.RLIMIT_AS, (8 * 2 ** 30, 8 * 2 ** 30))
    except (ValueError, OSError):
        CN.start_rss_guard(8 * 2 ** 30)
    signal.signal(signal.SIGALRM, CN._alarm)
    if args.mode == 'selftest':
        ok = selftest()
        print('softblock_cases self-test', 'PASS' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    elif args.mode == 'a':
        test_a(args.case, args.r, args.seed)
    elif args.mode == 'b':
        test_b(args.case, args.r, args.seed)


if __name__ == '__main__':
    main()
