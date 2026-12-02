# Statement card: the Palatini and Holst equations are Einstein's for non-degenerate tetrads (GC5 m1)

| | |
|---|---|
| Result | not written yet: the milestone GC5 (v2.0), item m1 of `docs/tasks/checklists.yaml`; the piece p3 is on `main` as `Lightlike.Canonical.holstDensity_tetradConn` |
| Files | `Lightlike/Canonical/Holst.lean` (the densities, `IsTetrad`, `tetradConn`); the main theorem to be placed by the stream |
| Source | S. Holst, *Barbero's Hamiltonian derived from a generalized Hilbert–Palatini action*, arXiv:gr-qc/9511026, eqs. (1)–(4), pp. 1–2; J. F. Barbero, *Real Ashtekar variables for Lorentzian signature space-times*, arXiv:gr-qc/9410014 |
| Card written | 2 Dec 2026, from the arXiv PDF of Holst (text extracted; eqs. (1)–(4) and the text between them read). Barbero not read beyond the title page. No Lean statement of m1 exists yet; §2 is the intended form |

## 1. The source, word for word

Holst, eq. (1): `S = ½ ∫ e e^α_I e^β_J (F_αβ^{IJ} − α ∗F_αβ^{IJ})`, "Here e^α_I is the tetrad, e its
determinant, F_αβ^{IJ} the curvature considered as a function of the connection A_α^{IJ}, and α a
(complex) parameter".

After eq. (2): "If α ≠ ±i one easily finds δA = δA(δB) from this … So in either case (2) implies
D_α(e e^{α[I} e^{βJ]}) = 0, which gives A_α^{IJ} = e^{βI} ∇_α e_β^J (3). Hence, if (1) is considered as a
first order action it implies, exactly as the ordinary HP action does, that A_α^{IJ} is the
Levi-Civita spin-connection."

Then: "we convince ourselves that it gives the right theory—that is, general relativity—for all
complex values of α … e e^α_I e^β_J ε^{IJ}_{KL} F_αβ^{KL} = … = ε^{αβγδ} R_αβγδ (4) … this only is true
when the evolution equations is used. But this is clearly equal to zero, since R_[αβγ]δ = 0."

## 2. The intended Lean statement

For a smooth tetrad `e` on an open `U ⊆ ℝ⁴` with `det e ≠ 0` on `U` and `g = eᵀ η e`, and a smooth
connection `ω`, and for every real γ (the Barbero–Immirzi parameter, `α = 1/γ` in Holst's notation):
the Euler–Lagrange equations of `holstDensity γ` in `(e, ω)` hold on `U` iff `ω = tetradConn e g` and
`Ric(g) = 0` on `U`; the same for `palatiniDensity`.

## 3. Dictionary and differences

| Source | Lightlike | Remark |
|---|---|---|
| α, complex; α = i gives Ashtekar's self-dual action | γ real, α = 1/γ | The milestone and the library take γ real; Holst allows complex α. A restriction, not a difference in the result. |
| e, its determinant, the inverse tetrad e^α_I | `e` with `det e ≠ 0` | Holst uses the inverse tetrad throughout, so non-degeneracy is assumed implicitly; the milestone states it. |
| "gives the right theory": the connection equation, then eq. (4) on shell | the equivalence of the field equations | Holst argues at the level of the action and the solution of the connection equation; the Lean statement states the equivalence of the Euler–Lagrange equations, which is what his argument establishes. |

No difference in content was found. The degenerate case (the trust check `e = 0`) is outside the
source's hypotheses, as the milestone intends.
