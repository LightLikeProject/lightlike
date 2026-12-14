import Lightlike.RandomGeometry.RandomMatrix.WignerMoments

/-!
# Wishart matrices and the Marchenko–Pastur moments (statements)

A Wishart matrix `W = X Xᵀ / N` is built from a `p × N` array `X` of independent identically distributed
real entries, centred, of variance `1`, with all moments finite. When `p / N → λ > 0`, the expected
moments `(1/p) E tr W^k` tend to the moments of the Marchenko–Pastur law of ratio `λ`, the Narayana
polynomials `Σ_{j=1}^k N(k, j) λ^{j-1}` with `N(k, j) = C(k, j) C(k, j-1) / k`. They differ from the
semicircle moments: the first is `1`, not `0`, and the second is `1 + λ`, not `C_1 = 1`.

* `WishartMomentsConverge`: the convergence for every `k` (stated);
* `WishartMomentOne`, `WishartMomentTwo`: the exact moments for `k = 1, 2`;
* `mpMoment_ne_semicircleMoment`: the comparison with the semicircle moments at `k = 1, 2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Lightlike.RandomGeometry.Wishart

open Lightlike.RandomGeometry.Wigner

/-- **Wishart entries**: an array `X i a` (`i` a row, `a` a column) of independent identically
distributed real random variables, centred, of variance `1`, with all absolute moments finite. -/
structure WishartEntries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- the entries -/
  X : ℕ → ℕ → Ω → ℝ
  indep : iIndepFun (fun q : ℕ × ℕ => X q.1 q.2) μ
  ident : ∀ i a, IdentDistrib (X i a) (X 0 0) μ μ
  mean : ∫ ω, X 0 0 ω ∂μ = 0
  var : ∫ ω, X 0 0 ω ^ 2 ∂μ = 1
  mom : ∀ k : ℕ, Integrable (fun ω => |X 0 0 ω| ^ k) μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The `p × p` Wishart matrix `X Xᵀ / N` of the `p × N` block of the entries. -/
noncomputable def wishartMatrix (W : WishartEntries μ) (p N : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (N : ℝ)⁻¹ * ∑ a : Fin N, W.X i a ω * W.X j a ω

/-- The expected moment `(1/p) E tr W^k`. -/
noncomputable def wishartMoment (W : WishartEntries μ) (p N k : ℕ) : ℝ :=
  (p : ℝ)⁻¹ * ∫ ω, (wishartMatrix W p N ω ^ k).trace ∂μ

/-- The Narayana number `N(k, j) = C(k, j) C(k, j - 1) / k`. -/
def narayana (k j : ℕ) : ℕ := k.choose j * k.choose (j - 1) / k

/-- The moments of the Marchenko–Pastur law of ratio `λ`: `1` for `k = 0` and the Narayana polynomial
`Σ_{j=1}^k N(k, j) λ^{j-1}` for `k ≥ 1`. -/
noncomputable def mpMoment (lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else ∑ j ∈ Icc 1 k, (narayana k j : ℝ) * lam ^ (j - 1)

/-- **The Marchenko–Pastur law by moments**: if `p / N → λ > 0`, then `(1/p) E tr W^k` tends to the
Narayana polynomial `mpMoment λ k` for every `k`. -/
def WishartMomentsConverge : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WishartEntries μ)
    (p : ℕ → ℕ) (lam : ℝ), 0 < lam → Tendsto (fun N => (p N : ℝ) / N) atTop (𝓝 lam) →
    ∀ k, Tendsto (fun N => wishartMoment W (p N) N k) atTop (𝓝 (mpMoment lam k))

/-- **The first moment**: `(1/p) E tr W = 1` exactly. -/
def WishartMomentOne : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WishartEntries μ)
    (p N : ℕ), 1 ≤ p → 1 ≤ N → wishartMoment W p N 1 = 1

/-- **The second moment**: `(1/p) E tr W² = 1 + (p + E X⁴ − 2)/N`, which tends to `1 + λ` when
`p / N → λ`. -/
def WishartMomentTwo : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WishartEntries μ)
    (p N : ℕ), 1 ≤ p → 1 ≤ N →
    wishartMoment W p N 2 = 1 + ((p : ℝ) + ∫ ω, W.X 0 0 ω ^ 4 ∂μ - 2) / N

namespace WishartEntries

variable (W : WishartEntries μ)

lemma integrable_sq (i a : ℕ) : Integrable (fun ω => W.X i a ω ^ 2) μ := by
  have hint : Integrable (fun ω => W.X 0 0 ω ^ 2) μ := by
    refine (W.mom 2).congr (Eventually.of_forall fun ω => ?_)
    simp [sq_abs]
  exact ((W.ident i a).comp (continuous_pow 2).measurable).integrable_iff.2 hint

lemma integral_sq (i a : ℕ) : ∫ ω, W.X i a ω ^ 2 ∂μ = 1 :=
  ((W.ident i a).comp (continuous_pow 2).measurable).integral_eq.trans W.var

end WishartEntries

/-- **The first moment** is exactly `1`. -/
theorem wishartMomentOne : WishartMomentOne := by
  intro Ω _ μ _ W p N hp hN
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have htr : ∀ ω, (wishartMatrix W p N ω ^ 1).trace =
      ∑ i : Fin p, (N : ℝ)⁻¹ * ∑ a : Fin N, W.X i a ω ^ 2 := by
    intro ω
    simp [pow_one, Matrix.trace, wishartMatrix, sq]
  unfold wishartMoment
  simp_rw [htr]
  have hI : ∀ i : Fin p, Integrable (fun ω => ∑ a : Fin N, W.X i a ω ^ 2) μ := fun i =>
    integrable_finsetSum (Finset.univ : Finset (Fin N)) fun (a : Fin N) _ =>
      W.integrable_sq (i : ℕ) (a : ℕ)
  have hE : ∀ i : Fin p, ∫ ω, (N : ℝ)⁻¹ * ∑ a : Fin N, W.X i a ω ^ 2 ∂μ = 1 := by
    intro i
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin N))
      fun (a : Fin N) _ => W.integrable_sq (i : ℕ) (a : ℕ)]
    simp [WishartEntries.integral_sq, hN0]
  rw [integral_finsetSum (Finset.univ : Finset (Fin p)) fun (i : Fin p) _ => (hI i).const_mul _,
    Finset.sum_congr rfl fun i _ => hE i]
  simp [hp0]

lemma mpMoment_one (lam : ℝ) : mpMoment lam 1 = 1 := by
  simp [mpMoment, narayana]

lemma mpMoment_two (lam : ℝ) : mpMoment lam 2 = 1 + lam := by
  simp [mpMoment, narayana, Finset.sum_Icc_succ_top, Nat.choose]

/-- **The Marchenko–Pastur moments are not the semicircle moments**: at `k = 1` they are `1` and `0`,
and at `k = 2` they are `1 + λ` and `1`. -/
theorem mpMoment_ne_semicircleMoment {lam : ℝ} (hlam : 0 < lam) :
    mpMoment lam 1 ≠ semicircleMoment 1 ∧ mpMoment lam 2 ≠ semicircleMoment 2 := by
  rw [mpMoment_one, mpMoment_two]
  refine ⟨by simp [semicircleMoment], ?_⟩
  simp [semicircleMoment, catalan_one]
  exact hlam.ne'

end Lightlike.RandomGeometry.Wishart
