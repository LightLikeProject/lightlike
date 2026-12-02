"""Signature of CP2_9 under the orientation cp2_9.sign (sorted-vertex orientation times sign[f]): H^2(W; Q) is
spanned by a cocycle z not a coboundary; sigma = sign <z cup z, [W]>, with the Alexander-Whitney cup product
(a cup b)(v0..v4) = a(v0 v1 v2) b(v2 v3 v4) on sorted vertices and [W] = sum_f sign[f] f."""
import itertools, sys
import numpy as np
sys.path.insert(0, '.')
import cp2_9
F = cp2_9.F
def sk(k): return sorted({tuple(sorted(x)) for f in F for x in itertools.combinations(sorted(f), k + 1)})
C1, C2, C3 = sk(1), sk(2), sk(3)
i1 = {s: k for k, s in enumerate(C1)}; i2 = {s: k for k, s in enumerate(C2)}
def cob(lo, hi, ilo):  # coboundary matrix C^k -> C^{k+1}: (d a)(s) = sum_m (-1)^m a(s minus vertex m)
    D = np.zeros((len(hi), len(lo)))
    for r_, s in enumerate(hi):
        for m in range(len(s)): D[r_, ilo[s[:m] + s[m + 1:]]] += (-1) ** m
    return D
d1, d2 = cob(C1, C2, i1), cob(C2, C3, i2)
assert np.abs(d2 @ d1).max() == 0
_, sv, vt = np.linalg.svd(d2); Zb = vt[(sv > 1e-9).sum():]          # cocycles
Q, _ = np.linalg.qr(d1); proj = Zb - (Zb @ Q) @ Q.T                    # remove coboundaries
u, s, w = np.linalg.svd(proj); z = w[0] * s[0]                         # a cocycle off the coboundaries
print('dim Z2 cocycles', Zb.shape[0], 'rank B2', np.linalg.matrix_rank(d1), 'b2 =', Zb.shape[0] - np.linalg.matrix_rank(d1))
val = 0.0
for f in F:
    v = sorted(f); val += cp2_9.sign[f] * z[i2[tuple(v[:3])]] * z[i2[tuple(v[2:])]]
print('<z cup z, [W]> =', val, '-> signature under cp2_9.sign:', int(np.sign(val)))
# robustness: random cocycles (pure-Python cup evaluation and an exact integer coboundary check)
rng = np.random.default_rng(5); signs = set()
for _ in range(20):
    zz = rng.standard_normal(Zb.shape[0]) @ Zb
    assert max(abs(sum(d2[r_, k] * zz[k] for k in range(len(C2)))) for r_ in range(len(C3))) < 1e-9
    v_ = sum(cp2_9.sign[f] * float(zz[i2[tuple(sorted(f)[:3])]]) * float(zz[i2[tuple(sorted(f)[2:])]]) for f in F)
    signs.add(int(np.sign(v_)))
print('signs over 20 random cocycles:', signs)
