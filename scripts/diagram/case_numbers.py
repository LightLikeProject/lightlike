"""Numbers check of generated Pachner-case words against the Crane-Yetter local sums (rule: before = after).

For a placement sigma, a level r and a seed: random full colourings with a nonzero before product and every boundary
face coloured >= 1; at each, the generated words of the requested sides are evaluated (bandword.evaluate at
a = exp(-i pi / 2r)) and compared with the reference sums of scripts/oscillatory/cy_moves_check.py (before: orientation
+1; after: after_sign -1 and the factor N^dN). Controls: C1 inverts the first crossing (in list order) whose two bands
have colours >= 1 (of the after word, or the before word when only the before side is checked or the after word has
none); C2 adds 2 (else subtracts 2) to the colour of the first boundary tetrahedron for which every vertex stays
admissible. One JSON line per draw on stdout; python3 -u. Standard library only.

    python3 -u scripts/diagram/case_numbers.py SIGMA R SEED [--sides before|both] [--draws 400] [--evals 8]

Uses beyond QU2: checking any generated closed network against an independent state-sum transcription.
"""
import argparse, cmath, json, math, os, random, resource, signal, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'oscillatory'))
import cy_moves_check as CM
import bandword as BW
import netmap as NM
from pachner_cases import build_side
from net15j import face

TOL, CTRL, WIDTH, EVAL_S = 1e-9, 1e-3, 30, 120


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def dfs_min(r, order, fs, rnd, minc_faces, minc=1):
    """one random colouring of `order` with a nonzero product of the factors fs, faces in minc_faces >= minc"""
    pos = {f: k for k, f in enumerate(order)}
    ready = [[] for _ in order]
    for need, fn in fs:
        idx = [pos[f] for f in need if f in pos]
        ready[max(idx)].append(fn)
    c = {}

    def go(k, acc):
        if k == len(order):
            return dict(c)
        lo = minc if order[k] in minc_faces else 0
        vals = list(range(lo, r - 1))
        rnd.shuffle(vals)
        for v in vals:
            c[order[k]] = v
            a = acc
            for fn in ready[k]:
                a = a * fn(c)
                if a == 0:
                    break
            if a == 0:
                continue
            res = go(k + 1, a)
            if res is not None:
                return res
        del c[order[k]]
        return None
    return go(0, 1)


def start_rss_guard(limit):
    """exit the process when its peak resident size passes limit bytes (where setrlimit is refused, e.g. macOS)"""
    import threading
    scale = 1 if sys.platform == 'darwin' else 1024

    def watch():
        while True:
            if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * scale > limit:
                print(json.dumps(dict(result='STOPPED', reason='memory guard')), flush=True)
                os._exit(3)
            time.sleep(1)
    threading.Thread(target=watch, daemon=True).start()


def rel(x, y):
    m = max(abs(x), abs(y))
    return 0.0 if m == 0 else abs(x - y) / m


def timed_eval(w, col, a):
    signal.alarm(EVAL_S)
    try:
        return BW.evaluate(w, col, a, width_cap=WIDTH)
    finally:
        signal.alarm(0)


def c1_word(w, col):
    trace, _ = BW.bands_trace(w)
    for k, (g, bs) in enumerate(zip(w, trace)):
        if g[0] == 'X' and col[bs[g[1]]] >= 1 and col[bs[g[1] + 1]] >= 1:
            return w[:k] + [('X', g[1], not g[2])] + w[k + 1:]
    return None


def c2_col(w, col, tets):
    trace, _ = BW.bands_trace(w)
    for t in tets:
        for dlt in (2, -2):
            c2 = dict(col)
            c2[t] = col[t] + dlt
            if c2[t] < 0:
                continue
            ok = True
            for g, bs in zip(w, trace):
                if g[0] == 'V':
                    x, y, c = c2[g[2]], c2[g[3]], c2[bs[g[1]]]
                elif g[0] == 'W':
                    x, y, c = c2[bs[g[1]]], c2[bs[g[1] + 1]], c2[g[2]]
                else:
                    continue
                if (x + y + c) % 2 or not abs(x - y) <= c <= x + y or x + y + c > 2 * (R_LEVEL - 2):
                    ok = False
                    break
            if ok:
                return c2
    return None


def main():
    global R_LEVEL
    ap = argparse.ArgumentParser()
    ap.add_argument('sigma'); ap.add_argument('r', type=int); ap.add_argument('seed', type=int)
    ap.add_argument('--sides', default='both'); ap.add_argument('--draws', type=int, default=400)
    ap.add_argument('--evals', type=int, default=8); ap.add_argument('--drawseed', type=int, default=1)
    ap.add_argument('--words', default=None, help='JSON of emit_lean.py: use its words instead of drawing again')
    args = ap.parse_args()
    try:
        resource.setrlimit(resource.RLIMIT_AS, (8 * 2 ** 30, 8 * 2 ** 30))
        memnote = 'RLIMIT_AS 8 GB'
    except (ValueError, OSError) as e:
        memnote = 'RLIMIT_AS refused (%s); RSS watchdog 8 GB' % e
        start_rss_guard(8 * 2 ** 30)
    signal.signal(signal.SIGALRM, _alarm)
    r = R_LEVEL = args.r
    sig = frozenset(int(ch) for ch in args.sigma)
    tau = frozenset(range(6)) - sig
    words = {}
    stored = json.load(open(args.words)) if args.words else None
    for which in (['before'] if args.sides == 'before' else ['before', 'after']):
        if stored is not None:
            ent = stored.get('%s_%s' % (args.sigma, which), {})
            if 'error' in ent or 'word' not in ent:
                print(json.dumps(dict(result='STOPPED', reason='no generated word for %s: %s' % (which, ent.get('error')))), flush=True)
                return
            words[which] = [tuple(g) for g in ent['word']]
            print(json.dumps(dict(side=which, steps=ent['steps'], generators=len(ent['word']), bands=ent['bands'],
                                  source=args.words)), flush=True)
            continue
        G, steps = build_side(sorted(sig), which)
        best = NM.draw(G, seed=args.drawseed)
        if best is None:
            print(json.dumps(dict(error='no sweep word', side=which)), flush=True)
            return
        words[which] = best[1]
        print(json.dumps(dict(side=which, steps=steps, generators=len(best[1]), bands=best[0])), flush=True)
    M = CM.make(r)
    before = [frozenset(range(6)) - {v} for v in tau]
    after = [frozenset(range(6)) - {u} for u in sig]
    bf = [f for k in (3, 4) for f in CM.faces_of(before, k) if not sig <= f]
    inner_b = [f for k in (3, 4) for f in CM.faces_of(before, k) if sig <= f]
    inner_a = [f for k in (3, 4) for f in CM.faces_of(after, k) if tau <= f]
    allb = sorted(set(bf) | set(inner_b), key=len)
    fs_all = CM.factors(M, before, [f for f in allb if len(f) == 3], [f for f in allb if len(f) == 4], 1, False)
    dN = {3: 0, 4: -1, 5: -4}[len(sig)]
    a = cmath.exp(-1j * math.pi / (2 * r))
    rnd = random.Random(args.seed)
    btets = sorted((face(f) for f in bf if len(f) == 4))
    n_eval = n_count = 0
    t0 = time.time()
    print(json.dumps(dict(sigma=args.sigma, r=r, seed=args.seed, mem=memnote)), flush=True)
    for draw in range(args.draws):
        if n_eval >= args.evals:
            break
        full = dfs_min(r, allb, fs_all, rnd, set(bf))
        if full is None:
            print(json.dumps(dict(draw=draw, skip='no colouring')), flush=True)
            break
        col = {f: full[f] for f in bf}
        nm = {face(f): v for f, v in col.items()}
        VB = CM.side(M, r, col, before, inner_b, 1)
        rec = dict(draw=draw, t=round(time.time() - t0, 1), VB=[VB.real, VB.imag])
        if abs(VB) < 1e-9:
            rec['skip'] = 'VB zero'
            print(json.dumps(rec), flush=True)
            continue
        try:
            EB = timed_eval(words['before'], nm, a)
            rec['EB'] = [EB.real, EB.imag]
            ok = rel(EB, VB) <= TOL
            if 'after' in words:
                VA = M['N'] ** dN * CM.side(M, r, col, after, inner_a, -1)
                EA = timed_eval(words['after'], nm, a)   # exponent a_s = 0: build_side handles no free loops
                rec.update(VA=[VA.real, VA.imag], EA=[EA.real, EA.imag])
                ok = ok and rel(EA, VA) <= TOL and rel(EB, EA) <= TOL
                cw = c1_word(words['after'], nm)
                ref = EB
                c1 = None if cw is None else timed_eval(cw, nm, a)
                if cw is None:
                    cw = c1_word(words['before'], nm)
                    c1 = None if cw is None else timed_eval(cw, nm, a)
                    ref = EA
                c2c = c2_col(words['after'], nm, btets)
                c2 = None if c2c is None else timed_eval(words['after'], c2c, a)
            else:
                cw = c1_word(words['before'], nm)
                c1 = None if cw is None else timed_eval(cw, nm, a)
                ref = VB
                c2 = None
        except OverflowError:
            rec['skip'] = 'width > %d' % WIDTH
            print(json.dumps(rec), flush=True)
            continue
        except Timeout:
            rec['skip'] = 'eval > %d s' % EVAL_S
            print(json.dumps(rec), flush=True)
            continue
        n_eval += 1
        rec['match'] = ok
        rec['c1_rel'] = None if c1 is None else rel(c1, ref)
        rec['c2_rel'] = None if c2 is None else rel(c2, EB)
        c1f = c1 is not None and rel(c1, ref) > CTRL
        c2f = ('after' not in words) or (c2 is not None and rel(c2, EB) > CTRL)
        rec['counts'] = bool(ok and c1f and c2f)
        n_count += rec['counts']
        print(json.dumps(rec), flush=True)
        if not ok:
            print(json.dumps(dict(result='FAIL', draw=draw)), flush=True)
            return
    verdict = 'PASS' if n_count >= 5 else 'INCOMPLETE'
    print(json.dumps(dict(result=verdict, evaluated=n_eval, counting=n_count, t=round(time.time() - t0, 1))), flush=True)


def self_test():
    """the 012 case at r = 4 (seed 7, 3 evaluated colourings): every evaluated colouring matches, and both controls
    fail (change the value) at some colouring"""
    import subprocess
    out = subprocess.run([sys.executable, '-I', os.path.abspath(__file__), '012', '4', '7', '--evals', '3'],
                         capture_output=True, text=True, timeout=900).stdout
    recs = [json.loads(l) for l in out.splitlines() if l.startswith('{')]
    draws = [x for x in recs if 'match' in x]
    ok = (len(draws) >= 3 and all(x['match'] for x in draws) and not any(x.get('result') == 'FAIL' for x in recs)
          and any((x['c1_rel'] or 0) > CTRL for x in draws) and any((x['c2_rel'] or 0) > CTRL for x in draws))
    return ok


if __name__ == '__main__':
    if len(sys.argv) == 1:
        ok = self_test()
        print('case_numbers self-test', 'PASS' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    main()
