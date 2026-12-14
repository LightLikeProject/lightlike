import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The one-loop renormalization-group flow of φ⁴ theory in `4 − ε` dimensions

The flow of the dimensionless mass `a` and coupling `b` of the `O(N)` model near four dimensions, truncated at one loop
(`oneLoopFlow`):

`da/dl = 2a + (N+2) b (1 − a)`, `db/dl = ε b − (N+8) b²`.

This is the form `da/dl = 2a + c_a b(1 − a) + O(b²)`, `db/dl = εb − c_b b² + O(b³)` of Hohenberg–Krekhov
(arXiv:1410.7285, §V.E, (5.50)), truncated at one loop: the `O(b²)` and `O(b³)` terms are dropped, and the factor
`(1 − a)` is kept as there. Hohenberg–Krekhov do not write `c_a`, `c_b` out; the one-loop values used here are
`c_a = N + 2`, `c_b = N + 8`. The absolute normalization of `b` is a convention: rescaling `b` multiplies `c_a` and `c_b`
by the same factor and changes no eigenvalue, so only the ratio `c_a/c_b = (N+2)/(N+8)` enters the exponents. For
`N = 1` this is Levy's `dg/dℓ = εg − 3g²` (arXiv:2605.01585, (12.94)–(12.95), stated there without proof) after
`b = g/3`, with the fixed point `g* = ε/3`, `y_t = 2 − ε/3 + O(ε²)` (12.96) and `ν = 1/y_t ≈ 1/2 + ε/12` (12.97);
Levy's (12.98) gives the general-`N` coupling coefficient `(N+8)/3`, i.e. `c_b ∝ N + 8`. The thermal coefficient
`c_a ∝ N + 2` for general `N` is the textbook value; its comparison with a read source is pending. The passages cited
here were read by the plan session from cached renders of the pages of both papers.

## Main results

* `oneLoopFlow_eq_zero_iff`: the only fixed points are the Gaussian point `0` and the Wilson–Fisher point
  `wilsonFisher`, `b* = ε/(N+8)`, `a* = −(N+2)b*/(2 − (N+2)b*)` (Hohenberg–Krekhov (5.52)–(5.53)).
* `hasFDerivAt_oneLoopFlow`: the linearization is the upper triangular `jac` (Hohenberg–Krekhov (5.55)).
* `wilsonFisher_hyperbolic`: for `0 < ε < 2(N+8)/(N+2)` the linearization at the Wilson–Fisher point has a basis of
  eigenvectors with the eigenvalues `λ₊ = 2 − (N+2)ε/(N+8) > 0` and `−ε < 0`, and no other eigenvalue: it is
  hyperbolic, with one relevant (positive) and one irrelevant direction.
* `nu_wilsonFisher_one`: for `N = 1`, `ν = 1/λ₊ = 1/2 + ε/12 + ε²/(36(2 − ε/3))`, so `ν = 1/2 + ε/12 + O(ε²)`
  (`nu_wilsonFisher_one_isBigO`).
* `gaussian_eigenvalues`, `nu_gaussian`: at the Gaussian point the eigenvalues are `2` and `ε`, and for `0 < ε < 2` the
  largest positive one is `2`, so `ν = 1/2` (Hohenberg–Krekhov (5.56), "λ₂ = 2 = ν⁻¹").

At the Wilson–Fisher point `λ₊ = 2 − ε c_a/c_b` is Hohenberg–Krekhov's `λ₂ = 2 − εc_a/c_b = ν⁻¹` (5.58), and `−ε` is
their `λ₃` (5.57).

## References

* P. C. Hohenberg, A. P. Krekhov, *An introduction to the Ginzburg–Landau theory of phase transitions and
  nonequilibrium patterns*, Phys. Rep. 572 (2015), arXiv:1410.7285, §V.E, eqs. (5.50)–(5.58), pp. 21–22.
* J. Levy, arXiv:2605.01585, ch. 12, eqs. (12.94)–(12.98), pp. 332–334.
-/

namespace Lightlike.FieldTheory.RG

open Filter Asymptotics Topology

/-! ## Upper triangular maps of the plane -/

/-- The linear map `(v₁, v₂) ↦ (p v₁ + q v₂, r v₂)`. -/
noncomputable def triMap (p q r : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem triMap_apply (p q r : ℝ) (v : ℝ × ℝ) : triMap p q r v = (p * v.1 + q * v.2, r * v.2) := by
  simp [triMap]

/-- The eigenvalues of an upper triangular map are its diagonal entries. -/
theorem triMap_hasEigenvalue_iff (p q r μ : ℝ) :
    Module.End.HasEigenvalue (triMap p q r : Module.End ℝ (ℝ × ℝ)) μ ↔ μ = p ∨ μ = r := by
  constructor
  · intro h
    obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
    have e := Module.End.mem_eigenspace_iff.mp hv
    simp only [ContinuousLinearMap.coe_coe, triMap_apply] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    by_cases h2 : v.2 = 0
    · have h1 : v.1 ≠ 0 := fun h1 => hv0 (Prod.ext h1 h2)
      left
      rw [h2, mul_zero, add_zero] at e1
      exact (mul_right_cancel₀ h1 e1).symm
    · right
      exact (mul_right_cancel₀ h2 e2).symm
  · rintro (rfl | rfl)
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ((1 : ℝ), (0 : ℝ))) ⟨?_, by simp⟩
      rw [Module.End.mem_eigenspace_iff]
      simp
    · by_cases hpr : μ = p
      · subst hpr
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := ((1 : ℝ), (0 : ℝ))) ⟨?_, by simp⟩
        rw [Module.End.mem_eigenspace_iff]
        simp
      · refine Module.End.hasEigenvalue_of_hasEigenvector (x := (q / (μ - p), (1 : ℝ))) ⟨?_, by simp⟩
        rw [Module.End.mem_eigenspace_iff]
        have hne : μ - p ≠ 0 := sub_ne_zero.mpr hpr
        simp only [ContinuousLinearMap.coe_coe, triMap_apply, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq,
          and_true]
        field_simp
        ring

/-! ## The flow and its fixed points -/

/-- **The one-loop φ⁴ flow** of `(a, b)` in `4 − ε` dimensions for the `O(N)` model. -/
def oneLoopFlow (N : ℕ) (ε : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (2 * x.1 + ((N : ℝ) + 2) * x.2 * (1 - x.1), ε * x.2 - ((N : ℝ) + 8) * x.2 ^ 2)

/-- The coupling of the Wilson–Fisher point, `b* = ε/(N+8)`. -/
noncomputable def wfCoupling (N : ℕ) (ε : ℝ) : ℝ := ε / ((N : ℝ) + 8)

/-- **The Wilson–Fisher fixed point** `(a*, b*)`, `a* = −(N+2)b*/(2 − (N+2)b*)`. -/
noncomputable def wilsonFisher (N : ℕ) (ε : ℝ) : ℝ × ℝ :=
  (-(((N : ℝ) + 2) * wfCoupling N ε) / (2 - ((N : ℝ) + 2) * wfCoupling N ε), wfCoupling N ε)

theorem N8_pos (N : ℕ) : (0 : ℝ) < (N : ℝ) + 8 := by positivity

/-- **The fixed points of the one-loop flow**: the Gaussian point and the Wilson–Fisher point. -/
theorem oneLoopFlow_eq_zero_iff {N : ℕ} {ε : ℝ} (hε : ε ≠ 0) (hne : ((N : ℝ) + 2) * ε ≠ 2 * ((N : ℝ) + 8))
    (x : ℝ × ℝ) : oneLoopFlow N ε x = 0 ↔ x = 0 ∨ x = wilsonFisher N ε := by
  have h8 := (N8_pos N).ne'
  have hden : 2 - ((N : ℝ) + 2) * wfCoupling N ε ≠ 0 := by
    unfold wfCoupling
    intro h
    apply hne
    field_simp at h
    linarith
  obtain ⟨a, b⟩ := x
  simp only [oneLoopFlow, Prod.mk_eq_zero, wilsonFisher, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = 0 ∨ b = wfCoupling N ε := by
      have : b * (ε - ((N : ℝ) + 8) * b) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · right; unfold wfCoupling; field_simp; linarith
    rcases hb with rfl | rfl
    · left; refine ⟨?_, rfl⟩; linarith
    · right
      refine ⟨?_, rfl⟩
      field_simp
      linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · refine ⟨?_, ?_⟩
      · field_simp
        ring
      · unfold wfCoupling; field_simp; ring

/-! ## The linearization -/

/-- **The linearization** of the one-loop flow at `x`. -/
noncomputable def jac (N : ℕ) (ε : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  triMap (2 - ((N : ℝ) + 2) * x.2) (((N : ℝ) + 2) * (1 - x.1)) (ε - 2 * ((N : ℝ) + 8) * x.2)

/-- The one-loop flow has derivative `jac N ε x` at every point `x`. -/
theorem hasFDerivAt_oneLoopFlow (N : ℕ) (ε : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (oneLoopFlow N ε) (jac N ε x) x := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := x) (E := ℝ) (F := ℝ)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := x) (E := ℝ) (F := ℝ)
  have h1 := ((hf.const_mul 2).add ((hs.const_mul ((N : ℝ) + 2)).mul ((hasFDerivAt_const 1 x).sub hf)))
  have h2 := (hs.const_mul ε).sub ((hs.pow 2).const_mul ((N : ℝ) + 8))
  have h := h1.prodMk h2
  convert h using 1
  · funext y; simp [oneLoopFlow]
  · ext v <;> simp [jac] <;> ring

/-! ## The Wilson–Fisher point is hyperbolic -/

/-- The relevant eigenvalue at the Wilson–Fisher point, `λ₊ = 2 − (N+2)ε/(N+8)`. -/
noncomputable def lamWF (N : ℕ) (ε : ℝ) : ℝ := 2 - ((N : ℝ) + 2) * ε / ((N : ℝ) + 8)

theorem jac_wilsonFisher (N : ℕ) (ε : ℝ) :
    jac N ε (wilsonFisher N ε) =
      triMap (lamWF N ε) (((N : ℝ) + 2) * (1 - (wilsonFisher N ε).1)) (-ε) := by
  have h8 := (N8_pos N).ne'
  unfold jac lamWF
  congr 1
  · simp only [wilsonFisher, wfCoupling]; ring
  · simp only [wilsonFisher, wfCoupling]; field_simp; ring

/-- **The Wilson–Fisher point is hyperbolic** for `0 < ε < 2(N+8)/(N+2)`: the linearization has a basis of eigenvectors,
with eigenvalues `λ₊ > 0` and `−ε < 0`, and these are its only eigenvalues. -/
theorem wilsonFisher_hyperbolic {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hsmall : ((N : ℝ) + 2) * ε < 2 * ((N : ℝ) + 8)) :
    0 < lamWF N ε ∧
      (∀ μ, Module.End.HasEigenvalue (jac N ε (wilsonFisher N ε) : Module.End ℝ (ℝ × ℝ)) μ ↔
        μ = lamWF N ε ∨ μ = -ε) ∧
      ∃ v w : ℝ × ℝ, LinearIndependent ℝ ![v, w] ∧ jac N ε (wilsonFisher N ε) v = lamWF N ε • v ∧
        jac N ε (wilsonFisher N ε) w = (-ε) • w := by
  have h8 := N8_pos N
  have hlam : 0 < lamWF N ε := by
    unfold lamWF
    rw [sub_pos, div_lt_iff₀ h8]
    linarith
  set q := ((N : ℝ) + 2) * (1 - (wilsonFisher N ε).1) with hq
  have hne : -ε - lamWF N ε ≠ 0 := by linarith
  refine ⟨hlam, fun μ => by rw [jac_wilsonFisher]; exact triMap_hasEigenvalue_iff _ _ _ μ,
    ((1 : ℝ), (0 : ℝ)), (q / (-ε - lamWF N ε), (1 : ℝ)), ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, Prod.mk_eq_zero] at h
    have ht : t = 0 := by simpa using h.2
    subst ht
    simpa using h.1
  · rw [jac_wilsonFisher]; simp
  · rw [jac_wilsonFisher]
    simp only [triMap_apply, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq, and_true]
    field_simp
    ring

/-! ## The exponent ν at the Wilson–Fisher point -/

/-- `λ₊` is the only positive eigenvalue of the linearization at the Wilson–Fisher point (the one relevant
direction), so `ν = 1/λ₊`. -/
theorem wilsonFisher_relevant {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hsmall : ((N : ℝ) + 2) * ε < 2 * ((N : ℝ) + 8)) (μ : ℝ) :
    (Module.End.HasEigenvalue (jac N ε (wilsonFisher N ε) : Module.End ℝ (ℝ × ℝ)) μ ∧ 0 < μ) ↔ μ = lamWF N ε := by
  obtain ⟨hlam, heig, -⟩ := wilsonFisher_hyperbolic hε hsmall
  rw [heig]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · linarith
  · rintro rfl; exact ⟨Or.inl rfl, hlam⟩

/-- **The correlation-length exponent at the Wilson–Fisher point**, `ν = 1/λ₊`. -/
noncomputable def nuWF (N : ℕ) (ε : ℝ) : ℝ := 1 / lamWF N ε

/-- **ν at one loop for the `O(N)` model**: `ν = 1/2 + (N+2)ε/(4(N+8)) + x²/(4(2 − x))`, `x = (N+2)ε/(N+8)`. -/
theorem nuWF_eq {N : ℕ} {ε : ℝ} (hsmall : ((N : ℝ) + 2) * ε < 2 * ((N : ℝ) + 8)) :
    nuWF N ε = 1 / 2 + ((N : ℝ) + 2) * ε / (4 * ((N : ℝ) + 8)) +
      (((N : ℝ) + 2) * ε / ((N : ℝ) + 8)) ^ 2 / (4 * (2 - ((N : ℝ) + 2) * ε / ((N : ℝ) + 8))) := by
  have h8 := N8_pos N
  have hx : 2 - ((N : ℝ) + 2) * ε / ((N : ℝ) + 8) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, div_eq_iff h8.ne']
    linarith
  unfold nuWF lamWF
  field_simp
  ring

/-- **ν = 1/2 + ε/12 + ε²/(36(2 − ε/3))** at the Wilson–Fisher point for `N = 1` (`0 < ε < 6`). -/
theorem nu_wilsonFisher_one {ε : ℝ} (hε : ε < 6) :
    nuWF 1 ε = 1 / 2 + ε / 12 + ε ^ 2 / (36 * (2 - ε / 3)) := by
  have hx : (2 : ℝ) - ε / 3 ≠ 0 := by linarith
  have hx6 : (6 : ℝ) - ε ≠ 0 := by linarith
  unfold nuWF lamWF
  have h2 : (2 : ℝ) - ((1 : ℕ) + 2) * ε / ((1 : ℕ) + 8) = 2 - ε / 3 := by push_cast; ring
  rw [h2]
  field_simp
  linear_combination (72 * (6 + ε)) * (mul_inv_cancel₀ hx6)

/-- **ν = 1/2 + ε/12 + O(ε²)** at the Wilson–Fisher point for `N = 1`. -/
theorem nu_wilsonFisher_one_isBigO :
    (fun ε : ℝ => nuWF 1 ε - (1 / 2 + ε / 12)) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [hev, self_mem_nhdsWithin] with ε h1 h0
  have h0' : (0 : ℝ) < ε := h0
  rw [nu_wilsonFisher_one (by linarith), add_sub_cancel_left, one_mul]
  have hd : (1 : ℝ) ≤ 36 * (2 - ε / 3) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 36 * (2 - ε / 3))]
  exact div_le_self (abs_nonneg _) hd

/-! ## The Gaussian point -/

theorem jac_zero (N : ℕ) (ε : ℝ) : jac N ε 0 = triMap 2 ((N : ℝ) + 2) ε := by
  simp [jac]

/-- The eigenvalues of the linearization at the Gaussian point are `2` and `ε`. -/
theorem gaussian_eigenvalues (N : ℕ) (ε μ : ℝ) :
    Module.End.HasEigenvalue (jac N ε 0 : Module.End ℝ (ℝ × ℝ)) μ ↔ μ = 2 ∨ μ = ε := by
  rw [jac_zero]; exact triMap_hasEigenvalue_iff _ _ _ μ

/-- **The Gaussian point gives ν = 1/2**: for `0 < ε < 2` the largest positive eigenvalue of the linearization is `2`,
so the correlation-length exponent `ν = 1/2` is its inverse (Hohenberg–Krekhov (5.56), "λ₂ = 2 = ν⁻¹"). -/
theorem nu_gaussian (N : ℕ) {ε : ℝ} (hε : ε < 2) :
    IsGreatest {μ | Module.End.HasEigenvalue (jac N ε 0 : Module.End ℝ (ℝ × ℝ)) μ ∧ 0 < μ} 2 := by
  refine ⟨⟨(gaussian_eigenvalues N ε 2).mpr (Or.inl rfl), two_pos⟩, fun μ ⟨hμ, _⟩ => ?_⟩
  rcases (gaussian_eigenvalues N ε μ).mp hμ with rfl | rfl
  · exact le_rfl
  · exact hε.le

/-- At the Wilson–Fisher point `λ₊` is the largest positive eigenvalue, so `ν = 1/λ₊ = nuWF`. -/
theorem lamWF_isGreatest {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hsmall : ((N : ℝ) + 2) * ε < 2 * ((N : ℝ) + 8)) :
    IsGreatest {μ | Module.End.HasEigenvalue (jac N ε (wilsonFisher N ε) : Module.End ℝ (ℝ × ℝ)) μ ∧ 0 < μ}
      (lamWF N ε) := by
  refine ⟨(wilsonFisher_relevant hε hsmall _).mpr rfl, fun μ hμ => ?_⟩
  rw [(wilsonFisher_relevant hε hsmall μ).mp hμ]

end Lightlike.FieldTheory.RG
