import Lightlike.PlanarDynamics.LinearClassification
import Lightlike.PlanarDynamics.OmegaLimit
import Mathlib.Algebra.Field.Periodic

/-!
# A linear centre has no limit cycle

A real `2 × 2` matrix `A` is a **centre** if `tr A = 0` and `det A > 0`: the eigenvalues are `± i ω`, `ω = √(det A)`.
Then `A² = −ω²` (Cayley–Hamilton), every solution of `ẋ = A x` is
`x t = cos (ω t) x₀ + (sin (ω t) / ω) A x₀` (`IsCentre.eq_sol`, by uniqueness), and every solution is periodic with
period `2π / ω` (`IsCentre.periodic`).

A **limit cycle** (`IsLimitCycle`, as in Perko, *Differential Equations and Dynamical Systems*, §3.7) is the orbit
`Γ` of a non-constant periodic solution that lies in the ω-limit set or the α-limit set of a solution not starting on
`Γ`. A centre has none (`IsCentre.not_isLimitCycle`): the limit sets of a periodic solution lie in its own orbit, so a
periodic orbit inside them passes through the starting point. Together with `IsSaddle.not_isAsymptoticallyStable`
(`Lightlike/PlanarDynamics/LinearClassification.lean`) this is the trust check "a linear centre has no limit cycle,
and a saddle is excluded from the stable cases".
-/

open Matrix Set Filter Topology Real

namespace Lightlike.PlanarDynamics

/-- A **centre**: `tr A = 0` and `det A > 0`. -/
def IsCentre (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := A.trace = 0 ∧ 0 < A.det

/-- A **limit cycle** of `ẋ = A x`: the orbit `Γ` of a non-constant periodic solution, contained in the ω-limit set or
the α-limit set of a solution `γ` with `γ 0 ∉ Γ`. -/
def IsLimitCycle (A : Matrix (Fin 2) (Fin 2) ℝ) (Γ : Set (Fin 2 → ℝ)) : Prop :=
  ∃ η : ℝ → Fin 2 → ℝ, IsSolution A η ∧ (∃ T > 0, Function.Periodic η T) ∧ (∃ s t, η s ≠ η t) ∧
    range η = Γ ∧ ∃ γ : ℝ → Fin 2 → ℝ, IsSolution A γ ∧ γ 0 ∉ Γ ∧
      (Γ ⊆ omegaSet γ ∨ Γ ⊆ omegaSet (fun t => γ (-t)))

variable {A : Matrix (Fin 2) (Fin 2) ℝ}

/-- **Uniqueness** of solutions of `ẋ = A x`. -/
lemma solution_unique {x y : ℝ → Fin 2 → ℝ} (hx : IsSolution A x) (hy : IsSolution A y) {t₀ : ℝ}
    (h : x t₀ = y t₀) : x = y := by
  set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : (fun v => A *ᵥ v) = (L : (Fin 2 → ℝ) → Fin 2 → ℝ) := funext fun v => by simp [L]
  refine ODE_solution_unique_univ (v := fun _ v => A *ᵥ v) (s := fun _ => univ) (K := ‖L‖₊)
    (fun _ => ?_) (fun t => ⟨hx t, mem_univ _⟩) (fun t => ⟨hy t, mem_univ _⟩) h
  show LipschitzOnWith ‖L‖₊ (fun v => A *ᵥ v) univ
  rw [hL]
  exact L.lipschitzWith.lipschitzOnWith

/-- `A (A v) = −det A · v` when `tr A = 0` (Cayley–Hamilton). -/
lemma mulVec_mulVec_of_trace_zero (h : A.trace = 0) (v : Fin 2 → ℝ) :
    A *ᵥ (A *ᵥ v) = -A.det • v := by
  rw [Matrix.trace_fin_two] at h
  ext i; fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (A 0 1 * v 1 + A 0 0 * v 0) * h
  · simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (A 1 0 * v 0 + A 1 1 * v 1) * h

/-- The explicit solution through `v` at time `0`. -/
noncomputable def centreSol (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  Real.cos (√A.det * t) • v + (Real.sin (√A.det * t) / √A.det) • (A *ᵥ v)

lemma IsCentre.isSolution_centreSol (hc : IsCentre A) (v : Fin 2 → ℝ) : IsSolution A (centreSol A v) := by
  intro t
  have hω : 0 < √A.det := Real.sqrt_pos.2 hc.2
  have hω2 : √A.det * √A.det = A.det := Real.mul_self_sqrt hc.2.le
  have hC := ((hasDerivAt_id' t).const_mul (√A.det)).cos
  have hS := ((hasDerivAt_id' t).const_mul (√A.det)).sin
  have := (hC.smul_const v).add ((hS.div_const (√A.det)).smul_const (A *ᵥ v))
  convert this using 1
  · funext s; simp [centreSol]
  rw [centreSol, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec_of_trace_zero hc.1]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (Real.sin (√A.det * t) * v i) * hω2

/-- **Every solution of a centre is the explicit one.** -/
lemma IsCentre.eq_sol (hc : IsCentre A) {x : ℝ → Fin 2 → ℝ} (hx : IsSolution A x) : x = centreSol A (x 0) :=
  solution_unique hx (hc.isSolution_centreSol (x 0)) (t₀ := 0) (by simp [centreSol])

/-- **Every solution of a centre is periodic**, with period `2π / √(det A)`. -/
lemma IsCentre.periodic (hc : IsCentre A) {x : ℝ → Fin 2 → ℝ} (hx : IsSolution A x) :
    Function.Periodic x (2 * π / √A.det) := by
  have hω : 0 < √A.det := Real.sqrt_pos.2 hc.2
  intro t
  rw [hc.eq_sol hx]
  have e : √A.det * (t + 2 * π / √A.det) = √A.det * t + 2 * π := by field_simp
  simp only [centreSol, e, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The ω-limit set of a continuous periodic curve lies in its range. -/
lemma omegaSet_subset_range_of_periodic {γ : ℝ → Fin 2 → ℝ} (hc : Continuous γ) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) : omegaSet γ ⊆ range γ := by
  have hcl : IsClosed (range γ) := by
    rw [← hp.image_Icc hT 0]
    exact (isCompact_Icc.image hc).isClosed
  exact omegaSet_subset_closure.trans (hcl.closure_subset_iff.2 (image_subset_range _ _))

/-- **A linear centre has no limit cycle.** -/
theorem IsCentre.not_isLimitCycle (hc : IsCentre A) (Γ : Set (Fin 2 → ℝ)) : ¬ IsLimitCycle A Γ := by
  rintro ⟨η, hη, -, -, rfl, γ, hγ, hγ0, hsub⟩
  have hω : 0 < √A.det := Real.sqrt_pos.2 hc.2
  have hT : 0 < 2 * π / √A.det := by positivity
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hper := hc.periodic hγ
  -- the limit sets of `γ` lie in the orbit of `γ`
  have hrange : range η ⊆ range γ := by
    rcases hsub with h | h
    · exact h.trans (omegaSet_subset_range_of_periodic hγc hT hper)
    · refine h.trans ((omegaSet_subset_range_of_periodic (hγc.comp continuous_neg) hT ?_).trans ?_)
      · intro t; show γ (-(t + 2 * π / √A.det)) = γ (-t); rw [neg_add, ← sub_eq_add_neg, hper.sub_eq]
      · rintro _ ⟨t, rfl⟩; exact ⟨-t, rfl⟩
  -- `η 0 = γ s`, so `η` is `γ` shifted by `s`, and `γ 0 = η (−s)`
  obtain ⟨s, hs⟩ := hrange ⟨0, rfl⟩
  have hshift : IsSolution A (fun t => γ (t + s)) := fun t => by
    simpa using (hγ (t + s)).comp_add_const t s
  have heq := solution_unique hη hshift (t₀ := 0) (by simp [hs])
  exact hγ0 ⟨-s, by rw [heq]; simp⟩

/-- **Non-vacuity**: the rotation `!![0, −1; 1, 0]` is a centre. -/
example : IsCentre !![(0 : ℝ), -1; 1, 0] := by
  constructor <;> simp [Matrix.trace_fin_two, Matrix.det_fin_two]

end Lightlike.PlanarDynamics
