"""The 15j network of an ordered 4-simplex as a band word, with each tetrahedron as a dumbbell.

Transcribes `net15jD a J (net15jDumb a J I)` of Lightlike/TuraevViro/GlobalJoinSlots.lean (equal to `net15j`,
`net15j_eq_net15jD`), whose closed value is the Crane-Yetter vertex amplitude (CraneYetterNet15jClosedForm.lean). The
local vertices 0..4 of the Lean word are the entries of `frame`; band labels are global face names. Standard library.

Uses beyond QU2: the vertex network of any ordered 4-simplex in any complex, ready for gluing at its tetrahedra.
"""


def face(vs):
    return 'c' + ''.join(str(v) for v in sorted(vs))


def net15j_word(frame, direct=True):
    """apply-order band word of the 15j network at the ordered frame (5 vertices); crossings direct or inverted"""
    J = lambda *xs: face(frame[x] for x in xs)
    I = lambda m: face(frame[k] for k in range(5) if k != m)

    def dumb(i, m, up):
        # net15jDumb m = V(slotUp) * W(slotLow): W first, then V
        return [('W', i, I(m)), ('V', i, J(*up[0]), J(*up[1]))]
    w = [('cup', 0, J(0, 2, 4)), ('cup', 1, J(1, 2, 4)), ('cup', 3, J(2, 3, 4)), ('cup', 2, J(0, 1, 4))]
    w += dumb(1, 3, ((0, 2, 4), (0, 1, 2)))
    w += dumb(4, 0, ((1, 2, 3), (1, 3, 4)))
    w += dumb(6, 1, ((0, 3, 4), (0, 2, 3)))
    w += [('cap', 0), ('X', 2, direct), ('X', 3, direct), ('cup', 4, J(0, 1, 3))]
    w += dumb(1, 2, ((0, 1, 3), (0, 3, 4)))
    w += dumb(5, 4, ((0, 1, 2), (0, 2, 3)))
    w += [('cap', 2), ('cap', 1), ('cap', 2), ('cap', 0)]
    return w


# slot legs of net15jD (GlobalJoinSlots.lean slotLow / slotUp), local faces
SLOT_LOW = [((1, 2, 4), (2, 3, 4)), ((2, 3, 4), (0, 2, 4)), ((0, 1, 4), (1, 3, 4)), ((1, 2, 4), (0, 1, 4)),
            ((0, 1, 3), (1, 2, 3))]
SLOT_UP = [((1, 2, 3), (1, 3, 4)), ((0, 3, 4), (0, 2, 3)), ((0, 1, 3), (0, 3, 4)), ((0, 2, 4), (0, 1, 2)),
           ((0, 1, 2), (0, 2, 3))]


def self_test(r=4, seed=5, want=3):
    """the calibration: the direct word at the sorted frame is cyVertexAt (o = +1) and the inverted word its conjugate,
    at `want` random admissible colourings (all faces >= 1) of the simplex 01234; control: at least one colouring where
    the inverted word differs from the vertex (so the crossing sense matters)"""
    import cmath, math, os, random, sys
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, here)
    sys.path.insert(0, os.path.join(here, '..', 'oscillatory'))
    import cy_moves_check as CM
    import bandword as BW
    from case_numbers import dfs_min, rel
    s = frozenset(range(5))
    M = CM.make(r)
    allf = sorted(CM.faces_of([s], 3) | CM.faces_of([s], 4), key=len)
    fs = CM.factors(M, [s], [], [], 1, False)
    a = cmath.exp(-1j * math.pi / (2 * r))
    rnd = random.Random(seed)
    wd, wi = net15j_word((0, 1, 2, 3, 4), True), net15j_word((0, 1, 2, 3, 4), False)
    n = ctrl = 0
    for _ in range(40):
        col = dfs_min(r, allf, fs, rnd, set(allf))
        if col is None:
            break
        nm = {face(f): v for f, v in col.items()}
        v = M['vat'](col, s, 1)
        if abs(v) < 1e-9:
            continue
        ed, ei = BW.evaluate(wd, nm, a, width_cap=30), BW.evaluate(wi, nm, a, width_cap=30)
        assert rel(ed, v) < 1e-9 and rel(ei, v.conjugate()) < 1e-9, (nm, v, ed, ei)
        n += 1
        ctrl += rel(ei, v) > 1e-3
        if n >= want and ctrl:
            return True
    return False


if __name__ == '__main__':
    import sys
    ok = self_test()
    print('net15j self-test', 'PASS' if ok else 'FAIL')
    sys.exit(0 if ok else 1)
