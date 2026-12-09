"""Block-pass diagnostic: is the difference between two drawings of one labelled network a few bands rerouted in layers?

    python3 -u scripts/diagram/block_pass.py WORDS SIGMA [--maxk 6] [--wall 1800]

WORDS is the JSON file written by emit_lean.py; SIGMA a placement such as 0124.

Two drawings B, A of one labelled network (the same graph and rotation system; B seen from behind when the rotation
systems are mirror images) differ by k block passes when deleting a set P of k bands leaves the same drawing (up to
curls, RII pairs and at most two RIII moves) and the bands of P can be layered: each band over everything else or under
everything else, consistently in both drawings, with a consistent order among the bands of one layer. Then each band of
P is rerouted inside its own layer: one macro-move (a band passing over or under a whole sub-diagram) per band.
Caps: at most --maxk bands in P, at most --wall seconds per placement. One JSON line at the end. Standard library only.

Uses beyond QU2: finding which bands must pass which sub-diagrams between any two drawings of a labelled network.
"""
import argparse, collections, itertools, json, os, resource, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import netmap as NM
import crossing_moves as CMV


def crossings(S):
    """per crossing node: (name of pair 0, name of pair 1, over pair)"""
    out = []
    for n, v in S.nodes.items():
        if v['kind'] == 'x':
            ds = v['darts']
            out.append((S.lab[ds[0]], S.lab[ds[1]], v['over']))
    return out


def pair_counts(S):
    c = collections.Counter()
    for a, b, o in crossings(S):
        top = (a, b)[o]
        c[(frozenset((a, b)), top)] += 1
    return c


def delete_edges(S, P):
    M = S.copy()
    for n in list(M.nodes):
        v = M.nodes[n]
        if v['kind'] == 'v' and 'key' not in v:
            v['key'] = tuple(sorted(M.lab[d] for d in v['darts']))
    for n in list(M.nodes):
        v = M.nodes.get(n)
        if v is None or v['kind'] != 'x':
            continue
        ds = v['darts']
        inP = [M.lab[ds[i]] in P for i in range(2)]
        if inP[0] and inP[1]:
            continue
        if inP[0] or inP[1]:
            keep = 1 if inP[0] else 0
            m1, m2 = M.mate[ds[keep]], M.mate[ds[keep + 2]]
            # the P strand's ends are joined too (it is removed later as a whole)
            p1, p2 = M.mate[ds[1 - keep]], M.mate[ds[3 - keep]]
            M.drop_node(n)
            if m1 == ds[keep + 2] or m2 == ds[keep]:
                continue
            M.link(m1, m2)
            if p1 not in ds and p2 not in ds:
                M.link(p1, p2)
    # now every remaining dart named in P: on crossings among P only, or at vertices
    for n in list(M.nodes):
        v = M.nodes[n]
        if v['kind'] == 'x' and all(M.lab[d] in P for d in v['darts']):
            for d in v['darts']:
                M.mate.pop(d, None)
            M.drop_node(n)
    for n, v in M.nodes.items():
        if v['kind'] == 'v':
            for d in [d for d in v['darts'] if M.lab[d] in P]:
                v['darts'].remove(d)
                M.mate.pop(d, None)
                M.lab.pop(d, None)
                M.node.pop(d, None)
    for d in [d for d in M.mate if d not in M.node]:
        M.mate.pop(d, None)
    for d in [d for d, e in list(M.mate.items()) if e not in M.mate]:
        M.mate.pop(d, None)
    return M


def reduce(S):
    n1 = n2 = 0
    while True:
        r = CMV.r1_removals(S)
        if r:
            S = r[0][1]; n1 += 1
            continue
        r = CMV.r2_removals(S)
        if r:
            S = r[0][1]; n2 += 1
            continue
        return S, n1, n2


def base_match(B, A, P):
    rB, b1, b2 = reduce(delete_edges(B, P))
    rA, a1, a2 = reduce(delete_edges(A, P))
    cB, cA = CMV.canon(rB), CMV.canon(rA)
    cnt = dict(RI=b1 + a1, RII=b2 + a2)
    if cB == cA:
        return dict(cnt, RIII=0)
    nB = {CMV.canon(N) for _, N in CMV.r3_moves(rB)}
    if cA in nB:
        return dict(cnt, RIII=1)
    nA = {CMV.canon(N) for _, N in CMV.r3_moves(rA)}
    if cB in nA:
        return dict(cnt, RIII=1)
    if nA & nB:
        return dict(cnt, RIII=2)
    return None


def layering(B, A, P):
    """(senses, leftover pairs): senses e -> 'over'/'under' or 'mixed'; leftover = offending crossing pairs"""
    sense, left = {}, []
    rel = {}
    for tag, S in (('B', B), ('A', A)):
        for a, b, o in crossings(S):
            top, bot = (a, b)[o], (a, b)[1 - o]
            if top == bot:
                continue
            for e, other, s in ((top, bot, 'over'), (bot, top, 'under')):
                if e in P and other not in P:
                    sense.setdefault(e, set()).add(s)
            if top in P and bot in P:
                rel.setdefault(frozenset((top, bot)), set()).add((top, tag))
    out = {}
    for e in P:
        ss = sense.get(e, set())
        out[e] = 'mixed' if len(ss) > 1 else (next(iter(ss)) if ss else 'free')
        if len(ss) > 1:
            left.append('%s over and under the rest' % e)
    for pr, tops in rel.items():
        e, f = sorted(pr)
        se, sf = out[e], out[f]
        topset = {t for t, _ in tops}
        if len(topset) > 1:
            left.append('%s/%s: both on top somewhere' % (e, f))
            continue
        t = next(iter(topset))
        u = f if t == e else e
        if out[t] == 'under' and out[u] == 'over':
            left.append('%s (under) above %s (over)' % (t, u))
    # cycles within a layer: the relation is per pair and consistent; check acyclicity
    for layer in ('over', 'under', 'free'):
        es = [e for e in P if out[e] == layer]
        g = {e: set() for e in es}
        for pr, tops in rel.items():
            if len({t for t, _ in tops}) == 1 and pr <= set(es):
                t = next(iter(tops))[0]
                g[t].add(next(iter(pr - {t})))
        seen, stack = {}, []

        def dfs(x):
            seen[x] = 1
            for y in g[x]:
                if seen.get(y) == 1 or (y not in seen and dfs(y)):
                    return True
            seen[x] = 2
            return False
        if any(e not in seen and dfs(e) for e in es):
            left.append('cycle in the %s layer' % layer)
    return out, left


def diagnose(Bn, An, sigma='', maxk=6, wall=1800, log=print):
    scale = 1 if sys.platform == 'darwin' else 1024
    rot = NM.same_graph_rotation(Bn, An)[1]
    mirror = rot == 'reflected'
    if mirror:
        Bn = Bn.copy().behind()
    B, A = CMV.from_netmap(Bn), CMV.from_netmap(An)
    return diagnose_maps(B, A, sigma, mirror, maxk, wall, log)


def diagnose_maps(B, A, sigma, mirror, maxk=6, wall=1800, log=print):
    scale = 1 if sys.platform == 'darwin' else 1024
    pb, pa = pair_counts(B), pair_counts(A)
    diff = (pb - pa) + (pa - pb)
    inv = sorted({e for (pr, top) in diff for e in pr})
    rec = dict(sigma=sigma, mirror=mirror, x_before=B.ncross(), x_after=A.ncross(), involved=inv,
               differing_pairs=sum(diff.values()))
    log(json.dumps(rec))
    t0 = time.time()
    found = None
    for k in range(0, maxk + 1):
        tried = 0
        for P in itertools.combinations(inv, k):
            tried += 1
            if time.time() - t0 > wall:
                rec.update(result='NO-GO', cap='wall', k_reached=k)
                return rec
            if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * scale > 6 * 2 ** 30:
                rec.update(result='NO-GO', cap='memory', k_reached=k)
                return rec
            m = base_match(B, A, set(P))
            if m is not None:
                found = (list(P), m)
                break
        log('size %d: %d subsets, %.0f s%s' % (k, tried, time.time() - t0, ', match' if found else ''))
        if found:
            break
    if not found:
        rec.update(result='NO-GO', cap='k > %d' % maxk)
        return rec
    P, m = found
    senses, left = layering(B, A, set(P))
    ok = not left and m['RIII'] <= 2 and m['RII'] <= 4
    rec.update(P=P, k=len(P), senses=senses, leftover=left, counts=m, t=round(time.time() - t0, 1),
               result='block passes' if ok else 'NO-GO')
    return rec


def self_test():
    """012: the three bands c014, c015, c234 (the bands of the move-33 crossing chain); control: one crossing of c234
    with the rest inverted in the after map breaks the layering"""
    from pachner_cases import build_side
    Bn, _ = build_side([0, 1, 2], 'before')
    An, _ = build_side([0, 1, 2], 'after')
    quiet = lambda s: None
    rec = diagnose(Bn, An, '012', log=quiet)
    ok = rec.get('P') == ['c014', 'c015', 'c234'] and rec['result'] == 'block passes'
    A = CMV.from_netmap(An)
    B = CMV.from_netmap(Bn if NM.same_graph_rotation(Bn, An)[1] != 'reflected' else Bn.copy().behind())
    x = [n for n, v in A.nodes.items() if v['kind'] == 'x'
         and sorted(A.lab[d] in ('c234',) for d in v['darts'][:2]) == [False, True]][0]
    A.nodes[x]['over'] = 1 - A.nodes[x]['over']
    rec2 = diagnose_maps(B, A, '012 control', False, log=quiet)
    return ok and rec2['result'] != 'block passes'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('words'); ap.add_argument('sigma'); ap.add_argument('--maxk', type=int, default=6)
    ap.add_argument('--wall', type=float, default=1800)
    args = ap.parse_args()
    d = json.load(open(args.words))
    Bn = NM.NetMap.from_word([tuple(g) for g in d[args.sigma + '_before']['word']])
    An = NM.NetMap.from_word([tuple(g) for g in d[args.sigma + '_after']['word']])
    rec = diagnose(Bn, An, args.sigma, args.maxk, args.wall, log=lambda s: print(s, flush=True))
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 1:
        ok = self_test()
        print('block_pass self-test', 'PASS' if ok else 'FAIL')
        sys.exit(0 if ok else 1)
    main()
