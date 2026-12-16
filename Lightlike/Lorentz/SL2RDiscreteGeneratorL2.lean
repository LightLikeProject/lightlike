import Lightlike.Lorentz.SL2RCasimir
import Lightlike.Lorentz.SL2RBergman
import Lightlike.Lorentz.SL2RPlancherel.DiscreteBasisComplete
import Lightlike.OperatorAlgebras.Spectral.Stone.Basic

/-!
# The Stone generators of the holomorphic discrete series on the Bergman space

For `n ≥ 2` the holomorphic discrete series `D_n⁺` (`discreteSeries n`) of `SL(2,ℝ)` acts
unitarily on the weighted Bergman space `A²_n = holoSubmodule n ⊆ L²(ℍ, yⁿ dμ_ℍ)`. Along the
one-parameter subgroups `lower t = exp(tF)`, `upper t = exp(tE)`, `expH t = exp(tH)`
(`DGen.curve`) it gives three strongly continuous one-parameter unitary groups `curveUD n g` on
`A²_n`. With the Stone generators `A_X` of these groups (Stone's convention `U(t) = e^{itA}`) and
`dπ(X) = i A_X` (`dpiD`), the Casimir element of `sl(2,ℝ)` is the operator on `A²_n`

  `Ω = dπ(H)²/4 + (dπ(E) dπ(F) + dπ(F) dπ(E))/2`  (`casimirD`).

This is the `L²` version of the pointwise identity `casimir_discrete` of `SL2RCasimir.lean`, which
only concerns holomorphic functions on the upper half-plane.

## Main results

* `isOneParameterUnitaryGroup_curveU`, `isStronglyContinuous_curveU`: `t ↦ D_n⁺(exp(tX))` is a
  strongly continuous one-parameter unitary group on `A²_n`, for `X = F, E, H`.
* `hasDerivAt_actC_comb`, `derivAlong_kFun`: the pointwise derived actions `F = d/dw`,
  `E = -n w - w² d/dw`, `H = n + 2w d/dw` of `SL2RCasimir.lean` map the `K`-weight function
  `e_k(w) = (w - i)^k (w + i)^{-(n+k)}` (`kFun`, the extension to `ℂ` of `kVec n k`) to a
  three-term combination of `e_{k-1}, e_k, e_{k+1}` (the ladder relations, `DGen.coeff`):
  `F e_k = (1/(2i)) (k e_{k-1} - (n+2k) e_k + (n+k) e_{k+1})`,
  `E e_k = (1/(2i)) (k e_{k-1} + (n+2k) e_k + (n+k) e_{k+1})`,
  `H e_k = k e_{k-1} - (n+k) e_{k+1}`.
* `tendsto_generatorQuotient_ladder`, `generator_kEl`, `coeFn_ladder`: for every `k`, the Stone
  quotient `(1/i)(D_n⁺(exp(tX)) e_k - e_k)/t` converges in `A²_n` to `-i` times the class of
  `X e_k`, the vector `DGen.ladder`, which is almost everywhere the pointwise derived action
  `derivAlong (actC n) X e_k`. Hence `e_k` (`kEl`) lies in the domain of each Stone generator
  and `dπ(X) e_k = X e_k` (`dpiD_kEl`).
* `casimirD_kEl`: `Ω e_k = (n/2)(n/2 - 1) e_k`, every intermediate vector lying in the domain of
  the next generator.
* `casimir_discrete_L2`: the span of the `e_k` is dense in `A²_n`
  (`span_topologicalClosure_eq_top`), lies in `casimirDomainD n`, and `Ω = (n/2)(n/2 - 1)` on it.

## Implementation notes

The operators `dpiD`, `casimirD` are total functions on `A²_n`: `dpiD n X ψ` is `i` times the
limit `limUnder` of the Stone difference quotient, which equals `i A_X ψ` on the domain of
`A_X` and is a junk value elsewhere. They are only asserted on `casimirDomainD n`, the subspace
where every generator in the composition is applied inside its domain.

Proof. The group law gives `D_n(γ(s + u)) e_k (z) = jac(γ s, z)^{-n} (D_n(γ u) e_k)(γ s · z)`
(`actC_mul_apply`), so `∂_s D_n(γ s) e_k (z) = jac(γ s, z)^{-n} (X e_k)(γ s · z)`, and
`|e_j(w)| ≤ |w + i|^{-n}` (`norm_kVec_le`) bounds it by `C |z + i|^{-n}` for `|s| ≤ δ`, once
`|jac(γ s, z) (γ s · z + i)| ≥ c₀ |z + i|` (`envelope_lower`, `envelope_upper`,
`envelope_expH`). The envelope `|z + i|^{-n}` is square integrable for `μ_n = yⁿ dμ_ℍ`
(`memLp_lowestVec`), so the mean value inequality and dominated convergence give the `L²`
limit (`tendsto_eLpNorm_slope_meas`, `tendsto_quotient_Lp`, `tendsto_generatorQuotient_comb`).
The Casimir value on `e_k` follows from the ladder relations by linearity of `dπ` on the
domains (`dpiD_ladder`, `casimirD_kEl`); the density is the Hilbert basis `e_k / ‖e_k‖`
(`SL2RPlancherel.kUnit_span_top`).

## Limits

The generators are computed on the span of the `K`-weight vectors, which is not shown to be a
core for them; nothing is said about the full domains of the generators or about the closure of
the Casimir. The parameter `n` is a natural number `≥ 2` (the holomorphic discrete series
`D_n⁺`); the antiholomorphic series `D_n⁻` is not treated.
-/


open MeasureTheory Filter Topology Set Lightlike.OperatorAlgebras.Spectral.Stone
open scoped ENNReal InnerProductSpace UpperHalfPlane

noncomputable section

namespace Lightlike.Lorentz.SL2R

/-! ## The one-parameter unitary groups -/

/-- The operator `D_n⁺(g)` as a unitary operator of the Bergman space `A²_n`. -/
def discreteEquiv (n : ℕ) (g : SL2R) : holoSubmodule n ≃ₗᵢ[ℂ] holoSubmodule n :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f => discreteSeries n g f
      map_add' := fun f f' => map_add _ f f'
      map_smul' := fun c f => map_smul _ c f
      norm_map' := fun f => discreteSeries_norm n g f }
    fun f => ⟨discreteSeries n g⁻¹ f, by
      change discreteSeries n g (discreteSeries n g⁻¹ f) = f
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl⟩

/-- `discreteEquiv` is `discreteSeries` on vectors. -/
lemma discreteEquiv_apply (n : ℕ) (g : SL2R) (f : holoSubmodule n) :
    discreteEquiv n g f = discreteSeries n g f := rfl

/-- `lower 0` is the identity. -/
lemma lower_zero_eq : lower 0 = 1 := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;> simp [lower]

/-- `upper 0` is the identity. -/
lemma upper_zero_eq : upper 0 = 1 := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;> simp [upper]

/-- `expH 0` is the identity. -/
lemma expH_zero_eq : expH 0 = 1 := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;> simp [expH, diagSL]

/-- `lower` is a homomorphism from `(ℝ, +)`. -/
lemma lower_add_eq (s t : ℝ) : lower (s + t) = lower s * lower t := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;>
    simp [lower, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- `upper` is a homomorphism from `(ℝ, +)`. -/
lemma upper_add_eq (s t : ℝ) : upper (s + t) = upper s * upper t := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;>
    simp [upper, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `expH` is a homomorphism from `(ℝ, +)`. -/
lemma expH_add_eq (s t : ℝ) : expH (s + t) = expH s * expH t := by
  refine ext_of_entries ?_ ?_ ?_ ?_ <;>
    simp [expH, diagSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_add]
  ring

/-- `lower` is continuous. -/
lemma continuous_lower : Continuous lower := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- `upper` is continuous. -/
lemma continuous_upper : Continuous upper := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- `expH` is continuous. -/
lemma continuous_expH : Continuous expH := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;>
    first | fun_prop | exact Real.continuous_exp.inv₀ fun t => (Real.exp_pos t).ne'

/-- **A one-parameter subgroup acts on the Bergman space by a one-parameter unitary group.** -/
theorem isOneParameterUnitaryGroup_discreteEquiv {γ : ℝ → SL2R} (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (n : ℕ) :
    IsOneParameterUnitaryGroup (fun t => discreteEquiv n (γ t)) where
  map_zero ψ := by
    simp only [h0, discreteEquiv_apply, map_one]
    rfl
  map_add s t ψ := by
    simp only [hadd, discreteEquiv_apply, map_mul, mul_apply_eq_comp]

/-- **The unitary group of a continuous one-parameter subgroup is strongly continuous.** -/
theorem isStronglyContinuous_discreteEquiv {γ : ℝ → SL2R} (hγ : Continuous γ) (n : ℕ) :
    IsStronglyContinuous (fun t => discreteEquiv n (γ t)) :=
  fun ψ => (continuous_discreteSeries n ψ).comp hγ


/-! ## The `K`-weight functions and the ladder relations -/

/-- The function `w ↦ (w - i)^k (w + i)^{-(n+k)}` on `ℂ`, whose restriction to `ℍ` is `kVec n k`. -/
def kFun (n k : ℕ) (w : ℂ) : ℂ :=
  (w - Complex.I) ^ k * (w + Complex.I) ^ (-((n + k : ℕ) : ℤ))

/-- `kVec n k` is the restriction of `kFun n k` to `ℍ`. -/
lemma kVec_eq_kFun (n k : ℕ) (z : ℍ) : kVec n k z = kFun n k (z : ℂ) := rfl

/-- `kFun` with natural powers and an inverse. -/
lemma kFun_eq (n k : ℕ) (w : ℂ) :
    kFun n k w = (w - Complex.I) ^ k * ((w + Complex.I) ^ (n + k))⁻¹ := by
  simp only [kFun, zpow_neg, zpow_natCast]

/-- `1 / (2 i) = -i / 2`. -/
lemma one_div_two_I : (1 : ℂ) / (2 * Complex.I) = -Complex.I / 2 := by
  rw [div_eq_iff (by simp)]
  linear_combination Complex.I_sq

/-- The relation `e_{k+1}(w) (w + i) = e_k(w) (w - i)`. -/
lemma kFun_succ_mul (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    kFun n (k + 1) w * (w + Complex.I) = kFun n k w * (w - Complex.I) := by
  simp only [kFun_eq]
  field_simp
  ring

/-- The relation `k e_{k-1}(w) (w - i) = k e_k(w) (w + i)`. -/
lemma kFun_pred_rel (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    (k : ℂ) * (kFun n (k - 1) w * (w - Complex.I)) = k * (kFun n k w * (w + Complex.I)) := by
  rcases k with _ | j
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [kFun_succ_mul n j hw]

/-- **The derivative of `e_k`**: `e_k' = (1/(2i)) (k e_{k-1} - (n + 2k) e_k + (n + k) e_{k+1})`. -/
lemma hasDerivAt_kFun_aux (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    HasDerivAt (kFun n k)
      ((1 / (2 * Complex.I)) * ((k : ℂ) * kFun n (k - 1) w - ((n : ℂ) + 2 * k) * kFun n k w +
        ((n : ℂ) + k) * kFun n (k + 1) w)) w := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h1 := ((hasDerivAt_id' w).sub_const Complex.I).pow k
  have h2 : HasDerivAt (fun y : ℂ => (y + Complex.I) ^ (-((n + k : ℕ) : ℤ)))
      (-(((n + k : ℕ) : ℂ)) * ((w + Complex.I) ^ (n + k))⁻¹ / (w + Complex.I)) w := by
    have := (hasDerivAt_zpow (-((n + k : ℕ) : ℤ)) (w + Complex.I) (Or.inl hw)).comp w
      ((hasDerivAt_id' w).add_const Complex.I)
    refine this.congr_deriv ?_
    rw [zpow_sub_one₀ hw, zpow_neg, zpow_natCast]
    push_cast
    ring
  have e1 : (w + Complex.I) ^ (-((n + k : ℕ) : ℤ)) = ((w + Complex.I) ^ (n + k))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  refine (h1.mul h2).congr_deriv ?_
  rw [e1]
  simp only [Pi.pow_apply]
  rcases k with _ | j
  · simp only [kFun_eq, Nat.cast_zero, Nat.zero_sub, Nat.add_zero, Nat.zero_add]
    field_simp
    ring
  · simp only [kFun_eq, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- The derivative of `e_k`, with the constant `-i/2`. -/
lemma hasDerivAt_kFun (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    HasDerivAt (kFun n k)
      ((-Complex.I / 2) * ((k : ℂ) * kFun n (k - 1) w - ((n : ℂ) + 2 * k) * kFun n k w +
        ((n : ℂ) + k) * kFun n (k + 1) w)) w := by
  have h := hasDerivAt_kFun_aux n k hw
  rwa [one_div_two_I] at h

/-- A combination `a e_{k-1} + b e_k + c e_{k+1}` of the `K`-weight functions. -/
def kComb (n k : ℕ) (a b c w : ℂ) : ℂ :=
  a * kFun n (k - 1) w + b * kFun n k w + c * kFun n (k + 1) w

/-- **`E` on `e_k`**: `-n w e_k - w² e_k'` is the combination
`(-i/2) (k e_{k-1} + (n + 2k) e_k + (n + k) e_{k+1})`. -/
lemma ladder_upper (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    -(n : ℂ) * w * kFun n k w + -w ^ 2 * ((-Complex.I / 2) * ((k : ℂ) * kFun n (k - 1) w -
        ((n : ℂ) + 2 * k) * kFun n k w + ((n : ℂ) + k) * kFun n (k + 1) w)) =
      kComb n k (-Complex.I / 2 * k) (-Complex.I / 2 * ((n : ℂ) + 2 * k))
        (-Complex.I / 2 * ((n : ℂ) + k)) w := by
  have h1 := kFun_pred_rel n k hw
  have h2 := kFun_succ_mul n k hw
  have hI := Complex.I_sq
  unfold kComb
  linear_combination (Complex.I * (w + Complex.I) / 2) * h1 +
    (Complex.I * (w - Complex.I) * ((k : ℂ) + n) / 2) * h2 +
    (-(-Complex.I * kFun n (k - 1) w * k - 2 * Complex.I * kFun n k w * k -
      3 * Complex.I * kFun n k w * n - Complex.I * kFun n (k + 1) w * k -
      Complex.I * kFun n (k + 1) w * n + 2 * kFun n k w * n * (w + Complex.I)) / 2) * hI

/-- **`H` on `e_k`**: `n e_k + 2 w e_k'` is the combination `k e_{k-1} - (n + k) e_{k+1}`. -/
lemma ladder_expH (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    -(n : ℂ) * (-1) * kFun n k w + 2 * w * ((-Complex.I / 2) * ((k : ℂ) * kFun n (k - 1) w -
        ((n : ℂ) + 2 * k) * kFun n k w + ((n : ℂ) + k) * kFun n (k + 1) w)) =
      kComb n k (k : ℂ) 0 (-((n : ℂ) + k)) w := by
  have h1 := kFun_pred_rel n k hw
  have h2 := kFun_succ_mul n k hw
  have hI := Complex.I_sq
  unfold kComb
  linear_combination (-Complex.I) * h1 + (-Complex.I * ((k : ℂ) + n)) * h2 +
    (-(k : ℂ) * kFun n (k - 1) w + kFun n k w * n + kFun n (k + 1) w * k +
      kFun n (k + 1) w * n) * hI

/-! ## The generators `F`, `E`, `H` -/

/-- The three generators `F`, `E`, `H` of `sl(2,ℝ)`, indexing the one-parameter subgroups
`lower`, `upper`, `expH`. -/
inductive DGen
  /-- The lower unipotent subgroup. -/
  | F
  /-- The upper unipotent subgroup. -/
  | E
  /-- The diagonal subgroup. -/
  | H

namespace DGen

/-- The one-parameter subgroup of `SL(2,ℝ)` generated by `F`, `E`, `H`. -/
def curve : DGen → ℝ → SL2R
  | .F => lower
  | .E => upper
  | .H => expH

/-- The coefficients `(a, b, c)` of the derived action of `F`, `E`, `H` on `e_k`:
`X e_k = a e_{k-1} + b e_k + c e_{k+1}`. -/
def coeff (n k : ℕ) : DGen → ℂ × ℂ × ℂ
  | .F => (-Complex.I / 2 * (k : ℂ), Complex.I / 2 * ((n : ℂ) + 2 * k),
      -Complex.I / 2 * ((n : ℂ) + k))
  | .E => (-Complex.I / 2 * (k : ℂ), -Complex.I / 2 * ((n : ℂ) + 2 * k),
      -Complex.I / 2 * ((n : ℂ) + k))
  | .H => ((k : ℂ), 0, -((n : ℂ) + k))

/-- The derived action of `F`, `E`, `H` on `e_k`, as a function on `ℂ`. -/
def comb (g : DGen) (n k : ℕ) (w : ℂ) : ℂ :=
  kComb n k (g.coeff n k).1 (g.coeff n k).2.1 (g.coeff n k).2.2 w

end DGen

/-- `F` acts on `e_k` by `d/dw`. -/
lemma hasDerivAt_actC_lower (n : ℕ) {F : ℂ → ℂ} {w : ℂ} (hF : DifferentiableAt ℂ F w) :
    HasDerivAt (fun t => actC n (lower t) F w) (deriv F w) 0 := by
  have h := hasDerivAt_actC_curve n lower hF (jac_lower 0 w) (by rw [mobC_lower]; simp)
    (hasDerivAt_jac_lower w) (hasDerivAt_mobC_lower w)
  refine h.congr_deriv ?_
  ring

/-- `E` acts by `-n w - w² d/dw`. -/
lemma hasDerivAt_actC_upper (n : ℕ) {F : ℂ → ℂ} {w : ℂ} (hF : DifferentiableAt ℂ F w) :
    HasDerivAt (fun t => actC n (upper t) F w) (-(n : ℂ) * w * F w + -w ^ 2 * deriv F w) 0 := by
  have h := hasDerivAt_actC_curve n upper hF (by rw [jac_upper]; simp)
    (by rw [mobC_upper]; simp) (hasDerivAt_jac_upper w) (hasDerivAt_mobC_upper w)
  exact h

/-- `H` acts by `n + 2 w d/dw`. -/
lemma hasDerivAt_actC_expH (n : ℕ) {F : ℂ → ℂ} {w : ℂ} (hF : DifferentiableAt ℂ F w) :
    HasDerivAt (fun t => actC n (expH t) F w)
      (-(n : ℂ) * (-1) * F w + 2 * w * deriv F w) 0 := by
  have h := hasDerivAt_actC_curve n expH hF (by rw [jac_expH]; simp)
    (by rw [mobC_expH]; simp) (hasDerivAt_jac_expH w) (hasDerivAt_mobC_expH w)
  exact h

/-- **The derived action of `F`, `E`, `H` on `e_k` is a three-term combination of `e_{k-1}`,
`e_k`, `e_{k+1}`**: `t ↦ D_n(γ t) e_k (w)` is differentiable at `0` with derivative `g.comb n k w`. -/
theorem hasDerivAt_actC_comb (g : DGen) (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    HasDerivAt (fun t => actC n (g.curve t) (kFun n k) w) (g.comb n k w) 0 := by
  have hd := hasDerivAt_kFun n k hw
  have hdiff : DifferentiableAt ℂ (kFun n k) w := hd.differentiableAt
  have hder := hd.deriv
  cases g
  · have h := hasDerivAt_actC_lower n hdiff
    rw [hder] at h
    refine h.congr_deriv ?_
    simp only [DGen.comb, DGen.coeff, kComb]
    ring
  · have h := hasDerivAt_actC_upper n hdiff
    rw [hder] at h
    refine h.congr_deriv ?_
    exact ladder_upper n k hw
  · have h := hasDerivAt_actC_expH n hdiff
    rw [hder] at h
    refine h.congr_deriv ?_
    exact ladder_expH n k hw

/-- **The pointwise derived action of `F`, `E`, `H` on `e_k`** (`derivAlong`) is the ladder
combination. -/
theorem derivAlong_kFun (g : DGen) (n k : ℕ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    derivAlong (actC n) g.curve (kFun n k) w = g.comb n k w :=
  (hasDerivAt_actC_comb g n k hw).deriv


/-! ## `L²` convergence of difference quotients with a square integrable envelope -/

/-- **`L²` convergence of difference quotients with a square integrable envelope.** Let `Φ t z`
be differentiable in `t` with derivative `Φ' s z` for `|s| ≤ δ`, and `|Φ' s z| ≤ B z` with `B`
square integrable. Then `t⁻¹ (Φ t - Φ 0) → Φ' 0` in `L²(μ)` as `t → 0`: by the mean value
inequality the difference quotients are dominated by `2 B`, and they converge pointwise. -/
theorem tendsto_eLpNorm_slope_meas {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Φ Φ' : ℝ → X → ℂ} {δ : ℝ} {B : X → ℝ} (hδ : 0 < δ)
    (hmeas : ∀ t, AEStronglyMeasurable (Φ t) μ)
    (hmeas' : AEStronglyMeasurable (Φ' 0) μ)
    (hderiv : ∀ z, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' s z) s)
    (hbound : ∀ z, ∀ s ∈ Icc (-δ) δ, ‖Φ' s z‖ ≤ B z) (hB : MemLp B 2 μ) :
    Tendsto (fun t : ℝ => eLpNorm (fun z => (t : ℂ)⁻¹ * (Φ t z - Φ 0 z) - Φ' 0 z) 2 μ)
      (𝓝[≠] 0) (𝓝 0) := by
  have hδ0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  set Ft : ℝ → X → ℂ := fun t z => (t : ℂ)⁻¹ * (Φ t z - Φ 0 z) - Φ' 0 z with hFt
  have hFt_meas : ∀ t, AEStronglyMeasurable (Ft t) μ := fun t =>
    (((hmeas t).sub (hmeas 0)).const_mul _).sub hmeas'
  have hbd : ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ z, ‖Ft t z‖ ≤ 2 * B z := by
    intro t ht0 htδ z
    have ht' : t ∈ Icc (-δ) δ := ⟨by linarith [(abs_lt.1 htδ).1], (abs_lt.1 htδ).2.le⟩
    have hsub : uIcc 0 t ⊆ Icc (-δ) δ := uIcc_subset_Icc hδ0 ht'
    have hmv := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => Φ s z) (f' := fun s => Φ' s z) (C := B z)
      (fun s hs => (hderiv z s (hsub hs)).hasDerivWithinAt)
      (fun s hs => hbound z s (hsub hs)) left_mem_uIcc right_mem_uIcc
    have h1 : ‖(t : ℂ)⁻¹ * (Φ t z - Φ 0 z)‖ ≤ B z := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hmv' : ‖Φ t z - Φ 0 z‖ ≤ B z * |t| := by
        simpa [Real.norm_eq_abs] using hmv
      calc |t|⁻¹ * ‖Φ t z - Φ 0 z‖ ≤ |t|⁻¹ * (B z * |t|) := by gcongr
        _ = B z := by field_simp
    calc ‖Ft t z‖ ≤ ‖(t : ℂ)⁻¹ * (Φ t z - Φ 0 z)‖ + ‖Φ' 0 z‖ := norm_sub_le _ _
      _ ≤ B z + B z := add_le_add h1 (hbound z 0 hδ0)
      _ = 2 * B z := by ring
  have hg_int : Integrable (fun z => (2 * B z) ^ 2) μ := by
    refine (hB.integrable_sq.const_mul 4).congr (Eventually.of_forall fun z => ?_)
    simp only
    ring
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ |t| < δ := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < δ := nhdsWithin_le_nhds (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      simpa [Real.dist_eq] using ht)
    filter_upwards [h1, h2] with t a b using ⟨a, b⟩
  have hlim : Tendsto (fun t => ∫⁻ z, ‖Ft t z‖ₑ ^ (2 : ℝ) ∂μ) (𝓝[≠] 0) (𝓝 (∫⁻ _ : X, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun z => ENNReal.ofReal ((2 * B z) ^ 2)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun t => (hFt_meas t).enorm.pow_const _
    · filter_upwards [hev] with t ht
      refine Filter.Eventually.of_forall fun z => ?_
      have hb := hbd t ht.1 ht.2 z
      calc ‖Ft t z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖Ft t z‖ ^ 2) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two]
        _ ≤ ENNReal.ofReal ((2 * B z) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    · exact hg_int.lintegral_lt_top.ne
    · refine Filter.Eventually.of_forall fun z => ?_
      have hlimz : Tendsto (fun t => Ft t z) (𝓝[≠] 0) (𝓝 0) := by
        have h := ((hderiv z 0 hδ0).tendsto_slope_zero).sub_const (Φ' 0 z)
        rw [sub_self] at h
        refine h.congr fun t => ?_
        simp only [zero_add, hFt, Complex.real_smul, Complex.ofReal_inv]
      have h' := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((continuous_enorm.tendsto _).comp hlimz)
      rw [enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h'
      exact h'
  rw [lintegral_zero] at hlim
  have hlim2 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hlim2
  refine hlim2.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hFt_meas t)]
  norm_num

/-- **The Stone difference quotient of a family of vectors of `L²(μ)` converges to `-i` times the
`t`-derivative at `0`.** Let `Φ t` represent `a t`, differentiable in `t` with derivative `Φ' s z`
bounded by a square integrable `B` for `|s| ≤ δ`, and let `χ` be represented by `-i Φ' 0`. Then
`(1/i)(a t - ψ)/t → χ` as `t → 0` (Stone's convention `U(t) = e^{itA}`, `A = -i d/dt`). -/
theorem tendsto_quotient_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : ℝ → Lp ℂ 2 μ) (ψ χ : Lp ℂ 2 μ) (Φ Φ' : ℝ → X → ℂ) {δ : ℝ} (B : X → ℝ) (hδ : 0 < δ)
    (hψ : (ψ : X → ℂ) =ᵐ[μ] Φ 0)
    (hU : ∀ t, (a t : X → ℂ) =ᵐ[μ] Φ t)
    (hχ : (χ : X → ℂ) =ᵐ[μ] fun z => -Complex.I * Φ' 0 z)
    (hmeas' : AEStronglyMeasurable (Φ' 0) μ)
    (hderiv : ∀ z, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun t => Φ t z) (Φ' s z) s)
    (hbound : ∀ z, ∀ s ∈ Icc (-δ) δ, ‖Φ' s z‖ ≤ B z) (hB : MemLp B 2 μ) :
    Tendsto (fun t : ℝ => (Complex.I * (t : ℂ))⁻¹ • (a t - ψ)) (𝓝[≠] 0) (𝓝 χ) := by
  have hmeas : ∀ t, AEStronglyMeasurable (Φ t) μ := fun t =>
    (Lp.aestronglyMeasurable (a t)).congr (hU t)
  have key := tendsto_eLpNorm_slope_meas hδ hmeas hmeas' hderiv hbound hB
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine key.congr fun t => ?_
  have hrep : (((Complex.I * (t : ℂ))⁻¹ • (a t - ψ) : Lp ℂ 2 μ) : X → ℂ) - (χ : X → ℂ)
      =ᵐ[μ] (-Complex.I) • fun z => (t : ℂ)⁻¹ * (Φ t z - Φ 0 z) - Φ' 0 z := by
    filter_upwards [Lp.coeFn_smul (Complex.I * (t : ℂ))⁻¹ (a t - ψ),
      Lp.coeFn_sub (a t) ψ, hU t, hψ, hχ] with z e2 e3 e4 e5 e6
    rw [Pi.sub_apply]
    rw [e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, e6, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      mul_inv, Complex.inv_I]
    ring
  rw [eLpNorm_congr_ae hrep, eLpNorm_const_smul, enorm_neg, ← ofReal_norm, Complex.norm_I]
  simp

/-- The class of a three-term combination of vectors of `L²(μ)` is the combination of the
classes. -/
lemma coeFn_comb {X : Type*} [MeasurableSpace X] {μ : Measure X} (a b c : ℂ)
    (f g h : Lp ℂ 2 μ) :
    ((a • f + b • g + c • h : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun z => a * f z + b * g z + c * h z := by
  filter_upwards [Lp.coeFn_add (a • f + b • g) (c • h), Lp.coeFn_add (a • f) (b • g),
    Lp.coeFn_smul a f, Lp.coeFn_smul b g, Lp.coeFn_smul c h] with z e1 e2 e3 e4 e5
  simp only [e1, e2, e3, e4, e5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-! ## The generator quotient of `D_n⁺` on the vectors `e_k` -/

/-- The pointwise formula of `D_n(g) f` on `ℍ`. -/
def orbitFun (n : ℕ) (f : ℍ → ℂ) (g : SL2R) (z : ℍ) : ℂ :=
  jac g z ^ (-(n : ℤ)) * f (tsmul g z)

/-- On `ℍ` the Möbius map `mobC g` is `tsmul g`. -/
lemma mobC_coe (g : SL2R) (z : ℍ) : mobC g (z : ℂ) = ((tsmul g z : ℍ) : ℂ) :=
  (coe_tsmul g z).symm

/-- The group law of `actC` on `ℍ`:
`D_n(g h) F (z) = jac(g, z)^{-n} · D_n(h) F (g z)`. -/
lemma actC_mul_apply (n : ℕ) (g h : SL2R) (F : ℂ → ℂ) (z : ℍ) :
    actC n (g * h) F (z : ℂ) =
      jac g z ^ (-(n : ℤ)) * actC n h F ((tsmul g z : ℍ) : ℂ) := by
  simp only [actC, mobC_coe, jac_mul, tsmul_mul, mul_zpow]
  ring

/-- **The `K`-weight vector `e_k`** as an element of the Bergman space `A²_n`. -/
def kEl {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : holoSubmodule n := ⟨kClass hn k, kClass_mem hn k⟩

/-- `‖(z + i)⁻ⁿ‖ = ‖z + i‖⁻ⁿ`. -/
lemma norm_lowestVec_eq (n : ℕ) (z : ℍ) :
    ‖lowestVec n z‖ = (‖(z : ℂ) + Complex.I‖ ^ n)⁻¹ := by
  simp only [lowestVec, zpow_neg, zpow_natCast, norm_inv, norm_pow]

/-- **The pointwise envelope**: if `‖z + i‖ c₀ ≤ ‖jac(g,z) (g z + i)‖`, then
`‖D_n(g) e_j (z)‖ ≤ c₀⁻ⁿ ‖(z + i)⁻ⁿ‖`. -/
lemma norm_orbit_le (n j : ℕ) (g : SL2R) (z : ℍ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : c₀ * ‖(z : ℂ) + Complex.I‖ ≤ ‖jac g z * (mobC g z + Complex.I)‖) :
    ‖jac g z ^ (-(n : ℤ)) * kVec n j (tsmul g z)‖ ≤ (c₀ ^ n)⁻¹ * ‖lowestVec n z‖ := by
  have hp : 0 < ‖(z : ℂ) + Complex.I‖ := norm_pos_iff.2 (coe_add_I_ne_zero z)
  have h1 : ‖kVec n j (tsmul g z)‖ ≤ ‖lowestVec n (tsmul g z)‖ := norm_kVec_le n j _
  have e1 : ‖jac g z ^ (-(n : ℤ)) * kVec n j (tsmul g z)‖ ≤
      ‖jac g z ^ (-(n : ℤ)) * lowestVec n (tsmul g z)‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  refine e1.trans ?_
  have e2 : ‖jac g z ^ (-(n : ℤ)) * lowestVec n (tsmul g z)‖ =
      (‖jac g z * (mobC g z + Complex.I)‖ ^ n)⁻¹ := by
    rw [mobC_coe, norm_mul, norm_mul, norm_zpow, norm_lowestVec_eq, zpow_neg, zpow_natCast,
      mul_pow, mul_inv]
  rw [e2, norm_lowestVec_eq, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos (mul_pos hc₀ hp) n) (pow_le_pow_left₀ (by positivity) h n)

/-- **The Stone difference quotient of `D_n⁺` along a one-parameter subgroup converges on `e_k`**
to `-i` times the class of the three-term combination `a e_{k-1} + b e_k + c e_{k+1}`, provided
the pointwise derivative of `t ↦ D_n(γ t) e_k` at `0` is that combination
(`hD`) and `‖z + i‖ c₀ ≤ ‖jac(γ s, z) (γ s z + i)‖` for `|s| ≤ δ` (`henv`).
Proof: dominated convergence on `L²(ℍ, μ_n)` with the envelope `C ‖(z + i)⁻ⁿ‖`
(`memLp_lowestVec`). -/
theorem tendsto_generatorQuotient_comb {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (γ : ℝ → SL2R)
    (a b c : ℂ) (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hD : ∀ z : ℍ, HasDerivAt (fun t => actC n (γ t) (kFun n k) (z : ℂ)) (kComb n k a b c z) 0)
    {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (henv : ∀ s ∈ Icc (-δ) δ, ∀ z : ℍ,
      c₀ * ‖(z : ℂ) + Complex.I‖ ≤ ‖jac (γ s) z * (mobC (γ s) z + Complex.I)‖) :
    Tendsto (generatorQuotient (fun t => discreteEquiv n (γ t)) (kEl hn k)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • (a • kEl hn (k - 1) + b • kEl hn k + c • kEl hn (k + 1)))) := by
  set Φ : ℝ → ℍ → ℂ := fun t => orbitFun n (kVec n k) (γ t) with hΦ
  set Φ' : ℝ → ℍ → ℂ := fun s => orbitFun n (fun z : ℍ => kComb n k a b c z) (γ s) with hΦ'
  have hΦ_eq : ∀ t (z : ℍ), Φ t z = actC n (γ t) (kFun n k) z := fun t z => by
    simp only [hΦ, orbitFun, actC, mobC_coe, kVec_eq_kFun]
  have hderiv : ∀ z : ℍ, ∀ s : ℝ, HasDerivAt (fun t => Φ t z) (Φ' s z) s := by
    intro z s
    have e : (fun u => Φ (s + u) z) = fun u => jac (γ s) z ^ (-(n : ℤ)) *
        actC n (γ u) (kFun n k) ((tsmul (γ s) z : ℍ) : ℂ) := by
      funext u
      rw [hΦ_eq, hadd, actC_mul_apply]
    have h1 : HasDerivAt (fun u => Φ (s + u) z) (Φ' s z) 0 := by
      rw [e]
      exact (hD (tsmul (γ s) z)).const_mul (jac (γ s) z ^ (-(n : ℤ)))
    have h2 : HasDerivAt (fun x => Φ (s + (x - s)) z) (Φ' s z) s :=
      HasDerivAt.comp_sub_const (f := fun u => Φ (s + u) z) s s (by rw [sub_self]; exact h1)
    simpa only [add_sub_cancel] using h2
  have hU : ∀ t, (((discreteEquiv n (γ t) (kEl hn k) : holoSubmodule n) : Hn n) : ℍ → ℂ)
      =ᵐ[μn n] Φ t := by
    intro t
    have h1 := coeFn_discreteAction n (γ t) (kClass hn k)
    have h2 := (quasiMeasurePreserving_tsmul n (γ t)).ae_eq_comp (coeFn_kClass hn k)
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [Function.comp_apply] at hz2
    show discreteAction n (γ t) (kClass hn k) z = _
    rw [hz1, hz2]
    rfl
  have hψ : ((kClass hn k : Hn n) : ℍ → ℂ) =ᵐ[μn n] Φ 0 := by
    filter_upwards [coeFn_kClass hn k] with z hz
    rw [hz]
    simp [hΦ, orbitFun, h0, jac_one, tsmul_one]
  have hχ : ((((-Complex.I) • (a • kEl hn (k - 1) + b • kEl hn k + c • kEl hn (k + 1)) :
      holoSubmodule n) : Hn n) : ℍ → ℂ) =ᵐ[μn n] fun z => -Complex.I * Φ' 0 z := by
    show (((-Complex.I) • (a • kClass hn (k - 1) + b • kClass hn k + c • kClass hn (k + 1)) :
      Hn n) : ℍ → ℂ) =ᵐ[μn n] _
    filter_upwards [Lp.coeFn_smul (-Complex.I)
      (a • kClass hn (k - 1) + b • kClass hn k + c • kClass hn (k + 1)),
      coeFn_comb a b c (kClass hn (k - 1)) (kClass hn k) (kClass hn (k + 1)),
      coeFn_kClass hn (k - 1), coeFn_kClass hn k, coeFn_kClass hn (k + 1)] with z e1 e2 e3 e4 e5
    simp only [e1, Pi.smul_apply, smul_eq_mul, e2, e3, e4, e5, hΦ', orbitFun, h0, jac_one,
      tsmul_one, one_zpow, one_mul, kComb, kVec_eq_kFun]
  have hmeas' : AEStronglyMeasurable (Φ' 0) (μn n) := by
    have : Φ' 0 = fun z : ℍ => a * kVec n (k - 1) z + b * kVec n k z + c * kVec n (k + 1) z := by
      funext z
      simp [hΦ', orbitFun, h0, jac_one, tsmul_one, kComb, kVec_eq_kFun]
    rw [this]
    exact (((continuous_const.mul (continuous_kVec n (k - 1))).add
      (continuous_const.mul (continuous_kVec n k))).add
      (continuous_const.mul (continuous_kVec n (k + 1)))).aestronglyMeasurable
  set C : ℝ := (‖a‖ + ‖b‖ + ‖c‖) * (c₀ ^ n)⁻¹ with hC
  have hbound : ∀ z : ℍ, ∀ s ∈ Icc (-δ) δ, ‖Φ' s z‖ ≤ C * ‖lowestVec n z‖ := by
    intro z s hs
    have key := fun j => norm_orbit_le n j (γ s) z hc₀ (henv s hs z)
    have e : Φ' s z = a * (jac (γ s) z ^ (-(n : ℤ)) * kVec n (k - 1) (tsmul (γ s) z)) +
        b * (jac (γ s) z ^ (-(n : ℤ)) * kVec n k (tsmul (γ s) z)) +
        c * (jac (γ s) z ^ (-(n : ℤ)) * kVec n (k + 1) (tsmul (γ s) z)) := by
      simp only [hΦ', orbitFun, kComb, kVec_eq_kFun]
      ring
    rw [e]
    calc _ ≤ ‖a * (jac (γ s) z ^ (-(n : ℤ)) * kVec n (k - 1) (tsmul (γ s) z))‖ +
          ‖b * (jac (γ s) z ^ (-(n : ℤ)) * kVec n k (tsmul (γ s) z))‖ +
          ‖c * (jac (γ s) z ^ (-(n : ℤ)) * kVec n (k + 1) (tsmul (γ s) z))‖ := norm_add₃_le
      _ = ‖a‖ * ‖jac (γ s) z ^ (-(n : ℤ)) * kVec n (k - 1) (tsmul (γ s) z)‖ +
          ‖b‖ * ‖jac (γ s) z ^ (-(n : ℤ)) * kVec n k (tsmul (γ s) z)‖ +
          ‖c‖ * ‖jac (γ s) z ^ (-(n : ℤ)) * kVec n (k + 1) (tsmul (γ s) z)‖ := by
        simp only [norm_mul]
      _ ≤ ‖a‖ * ((c₀ ^ n)⁻¹ * ‖lowestVec n z‖) + ‖b‖ * ((c₀ ^ n)⁻¹ * ‖lowestVec n z‖) +
          ‖c‖ * ((c₀ ^ n)⁻¹ * ‖lowestVec n z‖) := by
        gcongr
        · exact key _
        · exact key _
        · exact key _
      _ = C * ‖lowestVec n z‖ := by rw [hC]; ring
  have hB : MemLp (fun z : ℍ => C * ‖lowestVec n z‖) 2 (μn n) :=
    ((memLp_lowestVec hn).norm).const_mul C
  have hlim := tendsto_quotient_Lp (μ := μn n)
    (fun t => ((discreteEquiv n (γ t) (kEl hn k) : holoSubmodule n) : Hn n)) (kClass hn k)
    ((((-Complex.I) • (a • kEl hn (k - 1) + b • kEl hn k + c • kEl hn (k + 1)) :
      holoSubmodule n)) : Hn n) Φ Φ' (fun z => C * ‖lowestVec n z‖) hδ hψ hU hχ hmeas'
    (fun z s _ => hderiv z s) hbound hB
  rw [tendsto_subtype_rng]
  exact hlim


/-! ## The envelopes of the three curves -/

/-- Envelope for `lower`: `‖z + s + i‖ ≥ ‖z + i‖ / 2` for `|s| ≤ 1`. -/
lemma envelope_lower (s : ℝ) (hs : |s| ≤ 1) (z : ℍ) :
    (1 / 2 : ℝ) * ‖(z : ℂ) + Complex.I‖ ≤ ‖jac (lower s) z * (mobC (lower s) z + Complex.I)‖ := by
  rw [jac_lower, mobC_lower, one_mul]
  have h1 : ‖(z : ℂ) + Complex.I‖ ≤ ‖(z : ℂ) + (s : ℂ) + Complex.I‖ + 1 := by
    calc ‖(z : ℂ) + Complex.I‖ = ‖((z : ℂ) + (s : ℂ) + Complex.I) - (s : ℂ)‖ := by
          congr 1; ring
      _ ≤ ‖(z : ℂ) + (s : ℂ) + Complex.I‖ + ‖(s : ℂ)‖ := norm_sub_le _ _
      _ ≤ ‖(z : ℂ) + (s : ℂ) + Complex.I‖ + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have h2 : 1 ≤ ‖(z : ℂ) + (s : ℂ) + Complex.I‖ := by
    have h := Complex.abs_im_le_norm ((z : ℂ) + (s : ℂ) + Complex.I)
    have him : ((z : ℂ) + (s : ℂ) + Complex.I).im = z.im + 1 := by simp
    rw [him, abs_of_pos (by linarith [z.im_pos])] at h
    linarith [z.im_pos]
  linarith

/-- Envelope for `upper`: `‖(1 + i s) z + i‖ ≥ ‖z + i‖ / 2` for `|s| ≤ 1/2`. -/
lemma envelope_upper (s : ℝ) (hs : |s| ≤ 1 / 2) (z : ℍ) :
    (1 / 2 : ℝ) * ‖(z : ℂ) + Complex.I‖ ≤ ‖jac (upper s) z * (mobC (upper s) z + Complex.I)‖ := by
  have hj : (s : ℂ) * (z : ℂ) + 1 ≠ 0 := by
    have := jac_ne_zero (upper s) z
    rwa [jac_upper] at this
  have e : jac (upper s) z * (mobC (upper s) z + Complex.I) =
      (1 + Complex.I * s) * ((z : ℂ) + Complex.I) + s := by
    rw [jac_upper, mobC_upper]
    have h : ((s : ℂ) * z + 1) * ((z : ℂ) / ((s : ℂ) * z + 1)) = z := by field_simp
    rw [mul_add, h]
    linear_combination (-(s : ℂ)) * Complex.I_sq
  rw [e]
  have h1 : ‖(z : ℂ) + Complex.I‖ ≤ ‖(1 + Complex.I * s) * ((z : ℂ) + Complex.I)‖ := by
    rw [norm_mul]
    have h3 : 1 ≤ ‖1 + Complex.I * (s : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (1 + Complex.I * (s : ℂ))
      have hre : (1 + Complex.I * (s : ℂ)).re = 1 := by simp
      rw [hre, abs_one] at h
      exact h
    nlinarith [norm_nonneg ((z : ℂ) + Complex.I)]
  have h2 : ‖(1 + Complex.I * s) * ((z : ℂ) + Complex.I)‖ ≤
      ‖(1 + Complex.I * s) * ((z : ℂ) + Complex.I) + s‖ + ‖(s : ℂ)‖ := by
    calc _ = ‖((1 + Complex.I * s) * ((z : ℂ) + Complex.I) + s) - s‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have h3 : 1 ≤ ‖(z : ℂ) + Complex.I‖ := by
    have h := Complex.abs_im_le_norm ((z : ℂ) + Complex.I)
    have him : ((z : ℂ) + Complex.I).im = z.im + 1 := by simp
    rw [him, abs_of_pos (by linarith [z.im_pos])] at h
    linarith [z.im_pos]
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

/-- A dilation of `ℍ`: `‖l z + i‖ ≥ m ‖z + i‖` for `0 < m ≤ min(l, 1)`. -/
lemma norm_lam_mul_add_I {m l : ℝ} (hm : 0 < m) (hml : m ≤ l) (hm1 : m ≤ 1) (z : ℍ) :
    m * ‖(z : ℂ) + Complex.I‖ ≤ ‖(l : ℂ) * z + Complex.I‖ := by
  have hy := z.im_pos
  have hA : m * (z.im + 1) ≤ l * z.im + 1 := by nlinarith
  have hB : (m * (z.im + 1)) ^ 2 ≤ (l * z.im + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  have hC : (m * z.re) ^ 2 ≤ (l * z.re) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hml 2) (sq_nonneg _)
  have hsq : (m * ‖(z : ℂ) + Complex.I‖) ^ 2 ≤ ‖(l : ℂ) * z + Complex.I‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.I_re,
      Complex.I_im]
    nlinarith [hB, hC]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq

/-- Envelope for `expH`. -/
lemma envelope_expH (s : ℝ) (hs : |s| ≤ 1) (z : ℍ) :
    Real.exp (-1) * Real.exp (-2) * ‖(z : ℂ) + Complex.I‖ ≤
      ‖jac (expH s) z * (mobC (expH s) z + Complex.I)‖ := by
  rw [jac_expH, mobC_expH, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (Real.exp_pos s))]
  have hs' := abs_le.1 hs
  have hl : Real.exp (-2) * ‖(z : ℂ) + Complex.I‖ ≤
      ‖((Real.exp s * Real.exp s : ℝ) : ℂ) * z + Complex.I‖ := by
    refine norm_lam_mul_add_I (Real.exp_pos _) ?_ ?_ z
    · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
  have hr : Real.exp (-1) ≤ (Real.exp s)⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  calc Real.exp (-1) * Real.exp (-2) * ‖(z : ℂ) + Complex.I‖
      = Real.exp (-1) * (Real.exp (-2) * ‖(z : ℂ) + Complex.I‖) := by ring
    _ ≤ (Real.exp s)⁻¹ * ‖((Real.exp s * Real.exp s : ℝ) : ℂ) * z + Complex.I‖ :=
        mul_le_mul hr hl (by positivity) (by positivity)

/-- The envelope constants for each of the three curves. -/
theorem exists_envelope (g : DGen) : ∃ δ c₀ : ℝ, 0 < δ ∧ 0 < c₀ ∧
    ∀ s ∈ Icc (-δ) δ, ∀ z : ℍ,
      c₀ * ‖(z : ℂ) + Complex.I‖ ≤ ‖jac (g.curve s) z * (mobC (g.curve s) z + Complex.I)‖ := by
  cases g
  · exact ⟨1, 1 / 2, one_pos, by norm_num, fun s hs z => envelope_lower s (abs_le.2 hs) z⟩
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun s hs z =>
      envelope_upper s (abs_le.2 hs) z⟩
  · exact ⟨1, Real.exp (-1) * Real.exp (-2), one_pos, by positivity, fun s hs z =>
      envelope_expH s (abs_le.2 hs) z⟩

/-! ## The Stone generators on the vectors `e_k` -/

/-- `γ_X(0) = 1`. -/
lemma DGen.curve_zero (g : DGen) : g.curve 0 = 1 := by
  cases g
  exacts [lower_zero_eq, upper_zero_eq, expH_zero_eq]

/-- `γ_X(s + t) = γ_X(s) γ_X(t)`. -/
lemma DGen.curve_add (g : DGen) (s t : ℝ) : g.curve (s + t) = g.curve s * g.curve t := by
  cases g
  exacts [lower_add_eq s t, upper_add_eq s t, expH_add_eq s t]

/-- `γ_X` is continuous. -/
lemma DGen.continuous_curve (g : DGen) : Continuous g.curve := by
  cases g
  exacts [continuous_lower, continuous_upper, continuous_expH]

/-- **The one-parameter unitary group** `t ↦ D_n⁺(γ_X(t))` of `A²_n`, for `X ∈ {F, E, H}`. -/
def curveUD (n : ℕ) (g : DGen) : ℝ → (holoSubmodule n ≃ₗᵢ[ℂ] holoSubmodule n) :=
  fun t => discreteEquiv n (g.curve t)

/-- `t ↦ D_n⁺(γ_X(t))` is a one-parameter unitary group. -/
theorem isOneParameterUnitaryGroup_curveU (n : ℕ) (g : DGen) :
    IsOneParameterUnitaryGroup (curveUD n g) :=
  isOneParameterUnitaryGroup_discreteEquiv g.curve_zero g.curve_add n

/-- `t ↦ D_n⁺(γ_X(t))` is strongly continuous. -/
theorem isStronglyContinuous_curveU (n : ℕ) (g : DGen) :
    IsStronglyContinuous (curveUD n g) :=
  isStronglyContinuous_discreteEquiv g.continuous_curve n

/-- The combination `a e_{k-1} + b e_k + c e_{k+1}` in `A²_n`. -/
def ladderOf {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (a b c : ℂ) : holoSubmodule n :=
  a • kEl hn (k - 1) + b • kEl hn k + c • kEl hn (k + 1)

/-- **The derived action of `F`, `E`, `H` on `e_k`** as an element of `A²_n`. -/
def DGen.ladder (g : DGen) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : holoSubmodule n :=
  ladderOf hn k (g.coeff n k).1 (g.coeff n k).2.1 (g.coeff n k).2.2

/-- **The Stone quotients of `D_n⁺` converge on the `K`-weight vectors.** For `n ≥ 2`,
`X ∈ {F, E, H}` and every `k`, `(1/i)(D_n⁺(γ_X(t)) e_k - e_k)/t → -i (X e_k)` in `A²_n` as
`t → 0`, where `X e_k` is the three-term combination of `e_{k-1}, e_k, e_{k+1}` given by the
pointwise derived action (`derivAlong_kFun`). -/
theorem tendsto_generatorQuotient_ladder {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) :
    Tendsto (generatorQuotient (curveUD n g) (kEl hn k)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • g.ladder hn k)) := by
  obtain ⟨δ, c₀, hδ, hc₀, henv⟩ := exists_envelope g
  exact tendsto_generatorQuotient_comb hn k g.curve (g.coeff n k).1 (g.coeff n k).2.1
    (g.coeff n k).2.2 g.curve_zero g.curve_add
    (fun z => hasDerivAt_actC_comb g n k (coe_add_I_ne_zero z)) hδ hc₀ henv

/-- **The vector `e_k` lies in the domain of each Stone generator**, and
`A_X e_k = -i (X e_k)`. -/
theorem generator_kEl {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) :
    ∃ h : kEl hn k ∈ (generator (curveUD n g)).domain,
      generator (curveUD n g) ⟨kEl hn k, h⟩ = (-Complex.I) • g.ladder hn k :=
  (exists_generator_eq_iff _ _ _).2 (tendsto_generatorQuotient_ladder hn g k)

/-- **The class of `X e_k`** is almost everywhere the pointwise derived action `derivAlong` of
`X` on `e_k`. -/
theorem coeFn_ladder {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) :
    ((g.ladder hn k : holoSubmodule n) : Hn n) =ᵐ[μn n]
      fun z : ℍ => derivAlong (actC n) g.curve (kFun n k) z := by
  have e : ((g.ladder hn k : holoSubmodule n) : Hn n) =
      (g.coeff n k).1 • kClass hn (k - 1) + (g.coeff n k).2.1 • kClass hn k +
        (g.coeff n k).2.2 • kClass hn (k + 1) := rfl
  rw [e]
  filter_upwards [coeFn_comb (μ := μn n) (g.coeff n k).1 (g.coeff n k).2.1 (g.coeff n k).2.2
    (kClass hn (k - 1)) (kClass hn k) (kClass hn (k + 1)), coeFn_kClass hn (k - 1),
    coeFn_kClass hn k, coeFn_kClass hn (k + 1)] with z e1 e2 e3 e4
  rw [derivAlong_kFun g n k (coe_add_I_ne_zero z), e1, e2, e3, e4]
  rfl


/-! ## The Lie algebra action `dπ` and the Casimir from the Stone generators -/

section Dpi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The `i`-multiple of the Stone generator on its domain**: `dπ(U) ψ = i · A ψ`, where `A` is
the limit of the Stone difference quotient `(1/i)(U(t) ψ - ψ)/t`, `t → 0`. It is the derivative
`d/dt U(t) ψ` at `0` and the value of the Lie algebra action; it is only meaningful on the
domain `(generator U).domain`. -/
def dpiOf (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (ψ : H) : H :=
  Complex.I • limUnder (𝓝[≠] (0 : ℝ)) (generatorQuotient U ψ)

/-- On the domain of the generator, `dπ(U) ψ = i A ψ`. -/
lemma dpiOf_eq_of_tendsto {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {ψ χ : H}
    (h : Tendsto (generatorQuotient U ψ) (𝓝[≠] 0) (𝓝 χ)) : dpiOf U ψ = Complex.I • χ := by
  rw [dpiOf, h.limUnder_eq]

/-- On the domain of the generator, `dπ(U) ψ = i A ψ`. -/
lemma dpiOf_eq_generator {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {ψ : H} (h : ψ ∈ (generator U).domain) :
    dpiOf U ψ = Complex.I • generator U ⟨ψ, h⟩ := rfl

/-- `dπ(U)` is additive on the domain of the generator. -/
lemma dpiOf_add {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {ψ φ : H} (hψ : ψ ∈ (generator U).domain)
    (hφ : φ ∈ (generator U).domain) : dpiOf U (ψ + φ) = dpiOf U ψ + dpiOf U φ := by
  have h := (generator U).map_add ⟨ψ, hψ⟩ ⟨φ, hφ⟩
  rw [dpiOf_eq_generator (add_mem hψ hφ), dpiOf_eq_generator hψ, dpiOf_eq_generator hφ,
    ← smul_add, ← h]
  rfl

/-- `dπ(U)` is homogeneous on the domain of the generator. -/
lemma dpiOf_smul {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {ψ : H} (c : ℂ) (hψ : ψ ∈ (generator U).domain) :
    dpiOf U (c • ψ) = c • dpiOf U ψ := by
  have h := (generator U).map_smul c ⟨ψ, hψ⟩
  rw [dpiOf_eq_generator ((generator U).domain.smul_mem c hψ), dpiOf_eq_generator hψ, smul_comm,
    ← h]
  rfl

/-- `dπ(U) 0 = 0`. -/
lemma dpiOf_zero (U : ℝ → (H ≃ₗᵢ[ℂ] H)) : dpiOf U 0 = 0 := by
  have : generatorQuotient U 0 = fun _ => 0 := funext fun t => by simp [generatorQuotient]
  rw [dpiOf, this, tendsto_const_nhds.limUnder_eq, smul_zero]

end Dpi

/-- **The derived action `dπ(X) = i A_X` on `A²_n`**, for `X ∈ {F, E, H}`, where `A_X` is the Stone
generator of `t ↦ D_n⁺(γ_X(t))`. A total function; it is meaningful on `domD n X`. -/
def dpiD (n : ℕ) (g : DGen) (ψ : holoSubmodule n) : holoSubmodule n := dpiOf (curveUD n g) ψ

/-- The domain of the Stone generator `A_X` of `D_n⁺`. -/
def domD (n : ℕ) (g : DGen) : Submodule ℂ (holoSubmodule n) := (generator (curveUD n g)).domain

/-- `dπ(X)` is additive on `domD n X`. -/
lemma dpiD_add {n : ℕ} {g : DGen} {ψ φ : holoSubmodule n} (hψ : ψ ∈ domD n g)
    (hφ : φ ∈ domD n g) : dpiD n g (ψ + φ) = dpiD n g ψ + dpiD n g φ :=
  dpiOf_add hψ hφ

/-- `dπ(X)` is homogeneous on `domD n X`. -/
lemma dpiD_smul {n : ℕ} {g : DGen} (c : ℂ) {ψ : holoSubmodule n} (hψ : ψ ∈ domD n g) :
    dpiD n g (c • ψ) = c • dpiD n g ψ :=
  dpiOf_smul c hψ

/-- `dπ(X) 0 = 0`. -/
lemma dpiD_zero (n : ℕ) (g : DGen) : dpiD n g 0 = 0 := dpiOf_zero _

/-- **The Casimir element `Ω = H²/4 + (EF + FE)/2` from the Stone generators**, with
`dπ(X) = i A_X` (`dpiD`). A total function on `A²_n`; it is meaningful on `casimirDomainD n`. -/
def casimirD (n : ℕ) (ψ : holoSubmodule n) : holoSubmodule n :=
  (1 / 4 : ℂ) • dpiD n .H (dpiD n .H ψ) +
    (1 / 2 : ℂ) • (dpiD n .E (dpiD n .F ψ) + dpiD n .F (dpiD n .E ψ))

/-- **The vectors on which `Ω` is defined by the Stone generators**: `ψ` and `dπ(H) ψ` lie in the
domain of `A_H`, `ψ` lies in the domains of `A_F`, `A_E`, `dπ(F) ψ` in that of `A_E` and
`dπ(E) ψ` in that of `A_F`. -/
def casimirDomainD (n : ℕ) : Submodule ℂ (holoSubmodule n) where
  carrier := {ψ | ψ ∈ domD n .H ∧ dpiD n .H ψ ∈ domD n .H ∧ ψ ∈ domD n .F ∧
    dpiD n .F ψ ∈ domD n .E ∧ ψ ∈ domD n .E ∧ dpiD n .E ψ ∈ domD n .F}
  add_mem' := by
    rintro ψ φ ⟨h1, h2, h3, h4, h5, h6⟩ ⟨h1', h2', h3', h4', h5', h6'⟩
    refine ⟨add_mem h1 h1', ?_, add_mem h3 h3', ?_, add_mem h5 h5', ?_⟩
    · rw [dpiD_add h1 h1']; exact add_mem h2 h2'
    · rw [dpiD_add h3 h3']; exact add_mem h4 h4'
    · rw [dpiD_add h5 h5']; exact add_mem h6 h6'
  zero_mem' := by
    refine ⟨zero_mem _, ?_, zero_mem _, ?_, zero_mem _, ?_⟩ <;>
      (rw [dpiD_zero]; exact zero_mem _)
  smul_mem' := by
    rintro c ψ ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨Submodule.smul_mem _ c h1, ?_, Submodule.smul_mem _ c h3, ?_,
      Submodule.smul_mem _ c h5, ?_⟩
    · rw [dpiD_smul c h1]; exact Submodule.smul_mem _ c h2
    · rw [dpiD_smul c h3]; exact Submodule.smul_mem _ c h4
    · rw [dpiD_smul c h5]; exact Submodule.smul_mem _ c h6

/-- `Ω` is additive on its domain. -/
lemma casimirD_add {n : ℕ} {ψ φ : holoSubmodule n} (hψ : ψ ∈ casimirDomainD n)
    (hφ : φ ∈ casimirDomainD n) : casimirD n (ψ + φ) = casimirD n ψ + casimirD n φ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hψ
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hφ
  unfold casimirD
  rw [dpiD_add h1 h1', dpiD_add h2 h2', dpiD_add h3 h3', dpiD_add h4 h4', dpiD_add h5 h5',
    dpiD_add h6 h6']
  module

/-- `Ω` is homogeneous on its domain. -/
lemma casimirD_smul {n : ℕ} (c : ℂ) {ψ : holoSubmodule n} (hψ : ψ ∈ casimirDomainD n) :
    casimirD n (c • ψ) = c • casimirD n ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hψ
  unfold casimirD
  rw [dpiD_smul c h1, dpiD_smul c h2, dpiD_smul c h3, dpiD_smul c h4, dpiD_smul c h5,
    dpiD_smul c h6]
  module

/-- `Ω 0 = 0`. -/
lemma casimirD_zero (n : ℕ) : casimirD n 0 = 0 := by
  simp [casimirD, dpiD_zero]

/-- Every `e_k` lies in the domain of each Stone generator. -/
lemma kEl_mem_domD {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) : kEl hn k ∈ domD n g :=
  ((exists_generator_eq_iff _ _ _).2 (tendsto_generatorQuotient_ladder hn g k)).1

/-- **`dπ(X) e_k = X e_k`**: the Lie algebra action of the Stone generator on `e_k` is the
pointwise derived action. -/
theorem dpiD_kEl {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) :
    dpiD n g (kEl hn k) = g.ladder hn k := by
  rw [dpiD, dpiOf_eq_of_tendsto (tendsto_generatorQuotient_ladder hn g k), smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- `dπ(X)` of a three-term combination of the `e_j`. -/
theorem dpiD_ladderOf {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) (a b c : ℂ) :
    dpiD n g (ladderOf hn k a b c) =
      a • g.ladder hn (k - 1) + b • g.ladder hn k + c • g.ladder hn (k + 1) := by
  have h1 := Submodule.smul_mem (domD n g) a (kEl_mem_domD hn g (k - 1))
  have h2 := Submodule.smul_mem (domD n g) b (kEl_mem_domD hn g k)
  have h3 := Submodule.smul_mem (domD n g) c (kEl_mem_domD hn g (k + 1))
  unfold ladderOf
  rw [dpiD_add (add_mem h1 h2) h3, dpiD_add h1 h2, dpiD_smul a (kEl_mem_domD hn g (k - 1)),
    dpiD_smul b (kEl_mem_domD hn g k), dpiD_smul c (kEl_mem_domD hn g (k + 1))]
  simp only [dpiD_kEl]

/-- `dπ(Y) (X e_k)`. -/
theorem dpiD_ladder {n : ℕ} (hn : 2 ≤ n) (g₂ g₁ : DGen) (k : ℕ) :
    dpiD n g₂ (g₁.ladder hn k) =
      (g₁.coeff n k).1 • g₂.ladder hn (k - 1) + (g₁.coeff n k).2.1 • g₂.ladder hn k +
        (g₁.coeff n k).2.2 • g₂.ladder hn (k + 1) :=
  dpiD_ladderOf hn g₂ k _ _ _

/-- **`Ω e_k = (n/2)(n/2 - 1) e_k`** from the Stone generators: the ladder relations of `F`, `E`,
`H` give `H²/4 + (EF + FE)/2 = (n/2)(n/2 - 1)` on every `K`-weight vector (the pointwise
statement is `casimir_discrete`). -/
theorem casimirD_kEl {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    casimirD n (kEl hn k) = (((n : ℂ) / 2) * ((n : ℂ) / 2 - 1)) • kEl hn k := by
  unfold casimirD
  simp only [dpiD_kEl]
  rw [dpiD_ladder hn .H .H k, dpiD_ladder hn .E .F k, dpiD_ladder hn .F .E k]
  rcases k with _ | j
  · simp only [DGen.ladder, ladderOf, DGen.coeff, Nat.zero_sub, zero_add, Nat.cast_zero]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  · simp only [DGen.ladder, ladderOf, DGen.coeff, Nat.add_sub_cancel]
    push_cast
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

/-! ## The domain and the Casimir on the span of the `K`-weight vectors -/

/-- The span of the `K`-weight vectors lies in the domain of each Stone generator. -/
theorem span_le_domD {n : ℕ} (hn : 2 ≤ n) (g : DGen) :
    Submodule.span ℂ (Set.range (kEl hn)) ≤ domD n g :=
  Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact kEl_mem_domD hn g k)

/-- `X e_k` lies in the span of the `K`-weight vectors. -/
theorem ladder_mem_span {n : ℕ} (hn : 2 ≤ n) (g : DGen) (k : ℕ) :
    g.ladder hn k ∈ Submodule.span ℂ (Set.range (kEl hn)) := by
  have hmem : ∀ j, kEl hn j ∈ Submodule.span ℂ (Set.range (kEl hn)) := fun j =>
    Submodule.subset_span ⟨j, rfl⟩
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _)))
    (Submodule.smul_mem _ _ (hmem _))

/-- **The span of the `K`-weight vectors is invariant under `dπ(F)`, `dπ(E)`, `dπ(H)`.** -/
theorem dpiD_mem_span {n : ℕ} (hn : 2 ≤ n) (g : DGen) {ψ : holoSubmodule n}
    (hψ : ψ ∈ Submodule.span ℂ (Set.range (kEl hn))) :
    dpiD n g ψ ∈ Submodule.span ℂ (Set.range (kEl hn)) := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [dpiD_kEl]
    exact ladder_mem_span hn g k
  | zero => rw [dpiD_zero]; exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [dpiD_add (span_le_domD hn g hx) (span_le_domD hn g hy)]
    exact add_mem ihx ihy
  | smul c x hx ihx =>
    rw [dpiD_smul c (span_le_domD hn g hx)]
    exact Submodule.smul_mem _ c ihx

/-- **The span of the `K`-weight vectors lies in the domain of the Casimir.** -/
theorem span_le_casimirDomainD {n : ℕ} (hn : 2 ≤ n) :
    Submodule.span ℂ (Set.range (kEl hn)) ≤ casimirDomainD n := fun _ hψ =>
  ⟨span_le_domD hn .H hψ, span_le_domD hn .H (dpiD_mem_span hn .H hψ), span_le_domD hn .F hψ,
    span_le_domD hn .E (dpiD_mem_span hn .F hψ), span_le_domD hn .E hψ,
    span_le_domD hn .F (dpiD_mem_span hn .E hψ)⟩

/-- **The span of the `K`-weight vectors is dense in `A²_n`** (`kUnit_span_top`, the Hilbert basis
`e_k / ‖e_k‖`). -/
theorem span_topologicalClosure_eq_top {n : ℕ} (hn : 2 ≤ n) :
    (Submodule.span ℂ (Set.range (kEl hn))).topologicalClosure = ⊤ := by
  have hle : Submodule.span ℂ (Set.range (SL2RPlancherel.kUnit hn)) ≤
      Submodule.span ℂ (Set.range (kEl hn)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have e : SL2RPlancherel.kUnit hn k = ((‖kClass hn k‖⁻¹ : ℝ) : ℂ) • kEl hn k := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact eq_top_iff.2 ((SL2RPlancherel.kUnit_span_top hn).trans
    (Submodule.topologicalClosure_mono hle))

/-- **The Casimir values of the holomorphic discrete series, on `A²_n`.** Let `A_F`, `A_E`, `A_H`
be the Stone generators (`A = -i d/dt`, `U(t) = e^{itA}`) of the strongly continuous
one-parameter unitary groups `D_n⁺(lower t)`, `D_n⁺(upper t)`, `D_n⁺(exp tH)` of the discrete
series on the Bergman space `A²_n`, `n ≥ 2`, and `dπ(X) = i A_X`. The span `D` of the classes
`e_k = (z - i)^k (z + i)^{-(n+k)}` is dense in `A²_n`, lies in the domain on which
`Ω = dπ(H)²/4 + (dπ(E) dπ(F) + dπ(F) dπ(E))/2` is defined by the Stone generators (every
intermediate vector lies in the domain of the next generator), and there
`Ω ψ = (n/2)(n/2 - 1) ψ`, the value of `casimir_discrete`. -/
theorem casimir_discrete_L2 {n : ℕ} (hn : 2 ≤ n) :
    ∃ D : Submodule ℂ (holoSubmodule n), D.topologicalClosure = ⊤ ∧ D ≤ casimirDomainD n ∧
      ∀ ψ ∈ D, casimirD n ψ = (((n : ℂ) / 2) * ((n : ℂ) / 2 - 1)) • ψ := by
  refine ⟨Submodule.span ℂ (Set.range (kEl hn)), span_topologicalClosure_eq_top hn,
    span_le_casimirDomainD hn, ?_⟩
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact casimirD_kEl hn k
  | zero => rw [casimirD_zero, smul_zero]
  | add x y hx hy ihx ihy =>
    rw [casimirD_add (span_le_casimirDomainD hn hx) (span_le_casimirDomainD hn hy), ihx, ihy,
      smul_add]
  | smul c x hx ihx =>
    rw [casimirD_smul c (span_le_casimirDomainD hn hx), ihx, smul_comm]

end Lightlike.Lorentz.SL2R

end

