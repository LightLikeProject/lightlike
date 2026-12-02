"""r = 3 closed Crane-Yetter sum as an exact Z2 Gauss sum. The colourings by {0, 1} with nonzero theta factors are a
Z2-linear space L (each tetrahedron: col t + col f1 + col f3 = col t + col f2 + col f4 = 0 mod 2). On L the weight is
w(x) = w(0) i^{q(x)} with q a Z4-valued quadratic form (checked: |w| constant, phases of the basis vectors and pairs in
{+-1, +-i}, the model reproduces w at random points of L); the sum is then evaluated exactly by eliminating variables.
Weights as in cp2_tn.py / oi_sum.c. Usage: .venv/bin/python -I cp2_gauss.py <cy dir> <oi dir> CX [nsamples]"""
import sys, itertools, subprocess, os, cmath, math, random
import numpy as np
cydir, oidir, cx = sys.argv[1], sys.argv[2], sys.argv[3]
nsamp = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
r = 3
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, cydir); sys.path.insert(0, oidir); sys.path.insert(0, HERE)
sys.argv = ['x', cydir, str(r)]
import cy_moves_check as cm
import ordering_independence as oi
import cp2_9
M = cm.make(r)
LX = 2 * (r - 2) + 1
def tables():
    out = [f'{r} {LX}']
    out.append(' '.join(repr(float(M['delta'](i))) for i in range(LX)))
    out.append(' '.join(repr(float(M['theta'](a, b, cc))) for a in range(LX) for b in range(LX) for cc in range(LX)))
    out.append(' '.join(repr(float(M['tet'](A, B, E, C, D, F))) for A in range(LX) for B in range(LX) for E in range(LX)
                        for C in range(LX) for D in range(LX) for F in range(LX)))
    out.append(' '.join(f'{M["rbr"](a, b, cc).real!r} {M["rbr"](a, b, cc).imag!r}' for a in range(LX) for b in range(LX)
                        for cc in range(LX)))
    return '\n'.join(out) + '\n'
if cx == 'S4':
    rs = [(frozenset(t), s * oi.perm_sign(t)) for t, s in oi.s4()]
    n0, n1, chi, sigma = 6, 15, 2, 0
else:
    # sigma0 = signature under cp2_9.sign, computed by cp2_signature.py (cup square of the H^2 generator)
    sigma0 = int(subprocess.run([sys.executable, '-I', '-W', 'ignore', os.path.join(HERE, 'cp2_signature.py')], cwd=HERE,
                                capture_output=True, text=True).stdout.split('signature under cp2_9.sign:')[1].split()[0])
    flip = sigma0 * (-1 if cx == 'CP2bar' else 1)   # CP2: the orientation with sigma = +1
    rs = [(frozenset(v - 1 for v in f), flip * cp2_9.sign[f]) for f in cp2_9.F]
    n0, n1, chi, sigma = 9, 36, 3, (1 if cx == 'CP2' else -1)
tris = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(f), 3)} if False else
              {frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 3)}, key=sorted)
tets = sorted({frozenset(f) for sm, _ in rs for f in itertools.combinations(sorted(sm), 4)}, key=sorted)
var = tris + tets; idx = {f: k for k, f in enumerate(var)}; nv = len(var)
delta = [M['delta'](i) for i in range(2)]
theta = lambda a, b, d: M['theta'](a, b, d)
raw = subprocess.run([os.path.join(HERE, 'vtab')], input=tables().encode(), capture_output=True).stdout
V = np.frombuffer(raw, dtype=np.complex128).reshape((2,) * 15)
tetd = []
for t in tets:
    v = sorted(t); tetd.append([idx[t]] + [idx[t - {v[m]}] for m in range(4)])
simd = []
for sm, o in rs:
    v = sorted(sm)
    simd.append(([idx[frozenset(v[k] for k in F)] for F in itertools.combinations(range(5), 3)]
                 + [idx[sm - {v[m]}] for m in range(5)], o))
def weight(col):
    w = 1 + 0j
    for f in tris: w *= delta[col[idx[f]]]
    for d in tetd:
        i = col[d[0]]; den = theta(i, col[d[1]], col[d[3]]) * theta(i, col[d[2]], col[d[4]])
        if den == 0: return 0j
        w *= delta[i] / den
    for d, o in simd:
        x = V[tuple(col[k] for k in d)]; w *= x if o == 1 else x.conjugate()
    return w
# the space L: nullspace over GF(2) of the tetrahedron constraints
rows = []
for d in tetd:
    for a, b in ((1, 3), (2, 4)):
        rw = 0
        for k in (d[0], d[a], d[b]): rw ^= 1 << k
        rows.append(rw)
piv = {}
for rw in rows:
    for p, pr_ in piv.items():
        if rw >> p & 1: rw ^= pr_
    if rw:
        p = rw.bit_length() - 1
        for q_, qr in list(piv.items()):
            if qr >> p & 1: piv[q_] = qr ^ rw
        piv[p] = rw
free = [k for k in range(nv) if k not in piv]
basis = []
for fk in free:
    vec = 1 << fk
    for p, pr_ in piv.items():
        if pr_ >> fk & 1: vec |= 1 << p
    basis.append(vec)
n = len(basis)
def col_of(bits): return [(bits >> k) & 1 for k in range(nv)]
def comb(xs):
    b = 0
    for i in xs: b ^= basis[i]
    return b
w0 = weight(col_of(0))
def ph(bits):
    w = weight(col_of(bits)); g = w / w0
    return g
def z4(g):
    k = round(cmath.phase(g) / (math.pi / 2)) % 4
    if abs(g - 1j ** k) > 1e-9: raise SystemExit(f'phase not a 4th root of unity: {g}')
    return k
a = [z4(ph(basis[i])) for i in range(n)]
B = [[0] * n for _ in range(n)]
for i in range(n):
    for j in range(i + 1, n):
        k = (z4(ph(basis[i] ^ basis[j])) - a[i] - a[j]) % 4
        if k % 2: raise SystemExit('pair phase not of the form i^(a_i + a_j + 2 b_ij)')
        B[i][j] = B[j][i] = k // 2
def qval(x):
    s = sum(a[i] for i in range(n) if x[i]) + 2 * sum(B[i][j] for i in range(n) for j in range(i + 1, n) if x[i] and x[j])
    return s % 4
rnd = random.Random(7); bad = 0
for _ in range(nsamp):
    x = [rnd.randint(0, 1) for _ in range(n)]
    g = ph(comb([i for i in range(n) if x[i]]))
    if abs(g - 1j ** qval(x)) > 1e-9: bad += 1
# exact Gauss sum  sum_{x in Z2^n} i^{q(x)}, q = sum a_i x_i + 2 sum_{i<j} B_ij x_i x_j (mod 4); result = 2^e (u + v i)
def gauss(a, B):
    a = {i: a[i] % 4 for i in range(len(a))}; Bs = {(i, j) for i in range(len(B)) for j in range(i + 1, len(B)) if B[i][j]}
    const = 0; scale_re, scale_im, two = 1, 0, 0  # running factor (re + im i) 2^two, times i^const
    def nb(v): return {j for (i, j) in Bs if i == v} | {i for (i, j) in Bs if j == v}
    def mul(re, im, cre, cim): return re * cre - im * cim, re * cim + im * cre
    while a:
        v = next(iter(a)); av = a.pop(v); L = nb(v)
        Bs_ = {e for e in Bs if v not in e}
        if av % 2:  # factor (1 + i^av), then add -av * parity(L) to q
            scale_re, scale_im = mul(scale_re, scale_im, 1, 1 if av == 1 else -1)
            for j in L: a[j] = (a[j] - av) % 4
            Ls = sorted(L)
            for x in range(len(Ls)):
                for y in range(x + 1, len(Ls)):
                    e = (Ls[x], Ls[y])
                    if (2 * av) % 4: Bs_ ^= {e}
            Bs = Bs_
        else:  # factor 2 * [parity(L) = av/2]
            c = av // 2
            if not L:
                if c: return 0, 0, 0, 0
                two += 1; Bs = Bs_; continue
            two += 1
            k = max(L); rest = L - {k}
            # x_k = c + sum_{j in rest} x_j (mod 2): substitute into q (x_k as integer mod 4 = parity formula)
            Bs = Bs_; ak = a.pop(k); Nk = nb(k); Bs = {e for e in Bs if k not in e}
            terms = sorted(rest)
            # parity(c, terms) mod 4 = c + sum x_j - 2 c sum x_j - 2 sum_{j<l} x_j x_l ... use: p = c xor s, s = parity(terms)
            # integer s mod 4 = sum x_j - 2 e2; integer (c xor s) = c + s - 2 c s
            lin = {}; quad = set()
            for j in terms: lin[j] = lin.get(j, 0) + 1
            for x in range(len(terms)):
                for y in range(x + 1, len(terms)): quad ^= {(terms[x], terms[y])}  # coefficient -2 = 2 mod 4
            s_lin, s_quad = dict(lin), set(quad)
            if c:  # c + s - 2s: = 1 - s (mod 4 using -2s = 2s - 4s): 1 + s - 2 s = 1 - s
                const += ak
                lin = {j: (-v_) % 4 for j, v_ in s_lin.items()}  # -s : linear part negated, quad part 2 -> -2 = 2
            # a_k * x_k
            for j, v_ in lin.items(): a[j] = (a[j] + ak * v_) % 4
            if ak % 2:
                for e in quad: Bs ^= {e}
            # 2 x_k x_m for m in Nk (only x_k mod 2 matters): 2 x_m (c + sum x_j) = 2c x_m + 2 sum x_m x_j
            for m in Nk:
                if m == k: continue
                if c: a[m] = (a[m] + 2) % 4
                for j in terms:
                    if j == m: a[m] = (a[m] + 2) % 4  # x_m^2 = x_m
                    else: Bs ^= {tuple(sorted((m, j)))}
            const %= 4
    re, im = 1, 0
    for _ in range(const): re, im = -im, re
    re, im = mul(re, im, scale_re, scale_im)
    return re, im, two, 0
st = random.Random(3); worst = 0
for _ in range(400):  # self-test of the elimination against brute force on random forms with n <= 9
    m = st.randint(1, 9); ta = [st.randint(0, 3) for _ in range(m)]; tB = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m): tB[i][j] = tB[j][i] = st.randint(0, 1)
    br = sum(1j ** ((sum(ta[i] for i in range(m) if x[i]) + 2 * sum(tB[i][j] for i in range(m) for j in range(i + 1, m)
                     if x[i] and x[j])) % 4) for x in itertools.product((0, 1), repeat=m))
    u, w_, t2, _ = gauss(ta, tB); worst = max(worst, abs(complex(u, w_) * 2 ** t2 - br))
if worst > 1e-9: raise SystemExit(f'Gauss-sum elimination self-test failed: {worst}')
re_, im_, two, _ = gauss(a, B)
Zx = complex(re_, im_) * 2 ** two * w0
N = r / (2 * math.sin(math.pi / r) ** 2)
kappa = cmath.exp(1j * math.pi * (-3 - r * r) / (2 * r)) * cmath.exp(-1j * math.pi / 4)
CY = N ** (n0 - n1) * Zx; pred = kappa ** sigma * N ** (chi / 2)
print(f'{cx} r=3: dim L = {n} (of {nv} variables), |w0| = {abs(w0):.6g}; quadratic model mismatches {bad}/{nsamp}; orientation o = {"S4" if cx == "S4" else flip} x cp2_9.sign, sigma = {sigma};'
      f' Z = ({re_} + {im_} i) 2^{two} w0 = {Zx:.10g}; CY = {CY:.10g}; CKY kappa^sigma N^(chi/2) = {pred:.10g};'
      f' |CY/pred - 1| = {abs(CY / pred - 1):.2e}; control kappa^-sigma: {abs(CY / (kappa ** -sigma * N ** (chi / 2)) - 1):.2e},'
      f' control N^chi: {abs(CY / N ** chi - 1):.2e}', flush=True)
