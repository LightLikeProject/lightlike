"""Closed Crane-Yetter sum of S4 (control) and CP2_9 (both orientations) with the compiled kernel oi_sum.c, and the
comparison with CY(W) = kappa^sigma N^(chi/2), CY = N^(n0 - n1) * (raw sum), Crane-Kauffman-Yetter, Evaluating the
Crane-Yetter invariant (hep-th/9309063), section IV, Theorem; kappa = exp(i pi (-3 - r^2)/(2r)) exp(-i pi/4),
N = r / (2 sin^2(pi/r)). Usage: python3 -I cp2_drive.py <dir of cy_moves_check.py> <dir of ordering_independence.py> r CX
(CX in S4, CP2, CP2bar)."""
import sys, itertools, subprocess, time, os, cmath, math
cydir, oidir, r, cx = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
sys.path.insert(0, cydir); sys.path.insert(0, oidir); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv = ['x', cydir, str(r)]
import cy_moves_check as cm
import ordering_independence as oi
import cp2_9
M = cm.make(r)
HERE = os.path.dirname(os.path.abspath(__file__))
LX = 2 * (r - 2) + 1
def tables():
    out = [f'{r} {LX}']
    out.append(' '.join(repr(float(M['delta'](i))) for i in range(LX)))
    out.append(' '.join(repr(float(M['theta'](a, b, c))) for a in range(LX) for b in range(LX) for c in range(LX)))
    out.append(' '.join(repr(float(M['tet'](A, B, E, C, D, F))) for A in range(LX) for B in range(LX) for E in range(LX)
                        for C in range(LX) for D in range(LX) for F in range(LX)))
    out.append(' '.join(f'{M["rbr"](a, b, c).real!r} {M["rbr"](a, b, c).imag!r}' for a in range(LX) for b in range(LX)
                        for c in range(LX)))
    return '\n'.join(out)
def structure(rs):
    tris = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 3)}, key=sorted)
    tets = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 4)}, key=sorted)
    order = []; seen = set()
    for t in tets:
        for f in sorted((t - {v} for v in t), key=sorted):
            if f not in seen: seen.add(f); order.append(f)
        seen.add(t); order.append(t)
    idx = {f: k for k, f in enumerate(order)}
    facs = []
    for f in tris: facs.append((0, idx[f], [idx[f]] + [0] * 15))
    for t in tets:
        v = sorted(t)
        d = [idx[t], idx[t - {v[0]}], idx[t - {v[1]}], idx[t - {v[2]}], idx[t - {v[3]}]]
        facs.append((1, max(d), d + [0] * 11))
    for sm, o in rs:
        v = sorted(sm)
        Jl = [idx[frozenset(v[k] for k in F)] for F in itertools.combinations(range(5), 3)]
        Il = [idx[sm - {v[m]}] for m in range(5)]
        d = Jl + Il + [o]
        facs.append((2, max(d[:15]), d))
    lines = [f'{len(order)} {len(facs)}'] + [f'{k} {r - 1}' for k in range(len(order))]
    lines += [f'{t} {lvl} ' + ' '.join(map(str, d)) for t, lvl, d in facs]
    return '\n'.join(lines), len(tris), len(tets)
if cx == 'S4':
    rs = [(frozenset(t), s * oi.perm_sign(t)) for t, s in oi.s4()]
    n0, n1, chi, sigma = 6, 15, 2, 0
else:
    flip = -1 if cx == 'CP2bar' else 1
    rs = [(frozenset(v - 1 for v in f), flip * cp2_9.sign[f]) for f in cp2_9.F]
    n0, n1, chi, sigma = 9, 36, 3, (1 if cx == 'CP2' else -1)
data, nt, nT = structure(rs)
t0 = time.time()
res = subprocess.run([os.path.join(HERE, 'oi_sum')], input=tables() + '\n' + data + '\n', capture_output=True, text=True)
re_, im_, nodes = res.stdout.split()
Z = complex(float(re_), float(im_))
N = r / (2 * math.sin(math.pi / r) ** 2)
kappa = cmath.exp(1j * math.pi * (-3 - r * r) / (2 * r)) * cmath.exp(-1j * math.pi / 4)
CY = N ** (n0 - n1) * Z
pred = kappa ** sigma * N ** (chi / 2)
print(f'{cx} r={r}: raw Z = {Z:.10g}, CY = N^(n0-n1) Z = {CY:.10g}; CKY kappa^sigma N^(chi/2) = {pred:.10g};'
      f' |CY/pred - 1| = {abs(CY / pred - 1):.2e}; controls: vs kappa^-sigma {abs(CY / (kappa ** -sigma * N ** (chi / 2)) - 1):.2e},'
      f' vs N^chi {abs(CY / N ** chi - 1):.2e}; nodes {int(nodes):.3e}, {time.time() - t0:.1f}s', flush=True)
