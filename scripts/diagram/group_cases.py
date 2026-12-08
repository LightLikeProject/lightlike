"""Group generated Pachner cases by the crossing moves relating the before and after maps (rule section 5).

    python3 -u scripts/diagram/group_cases.py WORDS SIGMA [--behind] [--wall 7200]

WORDS is the JSON file written by emit_lean.py. From its words: the before and after maps (bends and projectors contracted). Equal labelled maps:
group "none". Otherwise crossing_moves.search, depth <= 6 from each side, <= 12 crossings per map, memory 6 GB, wall 2 h; the group
is the multiset of move types on the shortest path found, else UNRESOLVED with the cap that was hit. --behind starts
from the before map seen from behind (rotations reversed, crossings inverted: an isotopy of the whole drawing, not a
move of the named set; used when the two rotation systems are mirror images). One JSON line at the end; progress lines
before it. Standard library only.

Uses beyond QU2: classifying any pair of drawings of one labelled network by the crossing moves between them.
"""
import argparse, collections, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import netmap as NM
import crossing_moves as CMV


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('words'); ap.add_argument('sigma'); ap.add_argument('--behind', action='store_true')
    ap.add_argument('--wall', type=float, default=7200)
    args = ap.parse_args()
    d = json.load(open(args.words))
    b, a = d[args.sigma + '_before'], d[args.sigma + '_after']
    if 'word' not in b or 'word' not in a:
        print(json.dumps(dict(sigma=args.sigma, result='STOPPED', reason='no generated word')), flush=True)
        return
    B = NM.NetMap.from_word([tuple(g) for g in b['word']])
    A = NM.NetMap.from_word([tuple(g) for g in a['word']])
    same, rot = NM.same_graph_rotation(B, A)
    if args.behind:
        B.behind()
    sB, sA = CMV.from_netmap(B), CMV.from_netmap(A)
    rec = dict(sigma=args.sigma, behind=args.behind, same_graph=same, rotation=rot, x_before=sB.ncross(),
               x_after=sA.ncross())
    print(json.dumps(rec), flush=True)
    t0 = time.time()
    st, path = CMV.search(sB, sA, 6, 6, 12, mem_bytes=6 * 2 ** 30, log=lambda s: print(s, flush=True), wall=args.wall)
    rec.update(status=st, t=round(time.time() - t0, 1))
    if st == 'found':
        rec.update(result='none' if not path else 'path', path=path, group=dict(collections.Counter(path)))
    else:
        rec.update(result='UNRESOLVED', cap=st)
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
