import Mathlib
import Lightlike.TemperleyLieb.WordMembership
import Lightlike.TemperleyLieb.Closed
import Lightlike.TuraevViro.FusionRootLimit
import Lightlike.TuraevViro.FusionRoot
import Lightlike.TuraevViro.CraneYetterDims

/-!
# A free loop factors out of a network

* **A closed word is a scalar**: a word of the model from no strands to no strands lies in the subalgebra on no strands,
  the scalars, so it is its closed value times the identity (`IsTLWord.eq_smul_of_closed`, `sh_eq_smul_of_closed`). Wherever it sits in a
  network, translated or not, it factors out of the closed value (`closedVal_mul_sh_closed_mul`).
* **A loop through a projector**: the rainbow loop of `f` strands through the Jones–Wenzl projector `p_f` is `Δ_f`
  times the identity (`loop_eq_smul`), also around operators beside it on the right (`loop_around`).
* **The free inner-face loop**: at the root of unity, the sum over the colour `f` of a free loop, weighted by `Δ_f`,
  is the number `N = Σ_f Δ_f²` times the network without the loop (`sum_tlDelta_mul_closedVal_of_loop`,
  `sum_tlDelta_loop_around`), by `sum_tlDelta_sq`.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The subalgebra on no strands is the scalars**: its elements are their closed value times the identity. -/
theorem eq_smul_of_mem_CSub_zero (q : kˣ) {X : Module.End k (ModelSpace k)} (hX : X ∈ CSub q 0) :
    X = closedVal X • 1 := by
  have he : {x : Module.End k (ModelSpace k) | ∃ j < 0, x = modelE q j} = ∅ := by
    ext x; simp
  simp only [CSub, tlSub, he, Algebra.adjoin_empty] at hX
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hX
  rw [Algebra.algebraMap_eq_smul_one, closedVal_smul, closedVal_one, mul_one]

/-- **A closed word is a scalar.** -/
theorem IsTLWord.eq_smul_of_closed {q : kˣ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q 0 0 X) :
    X = closedVal X • 1 :=
  eq_smul_of_mem_CSub_zero q hX.mem_CSub

/-- A translated closed word is its closed value times the identity. -/
theorem sh_eq_smul_of_closed {q : kˣ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q 0 0 X) (p : ℕ) :
    sh p X = closedVal X • 1 := by
  conv_lhs => rw [hX.eq_smul_of_closed]
  rw [sh_smul, sh_one]

/-- **A closed sub-word factors out of the closed value**, wherever it sits. -/
theorem closedVal_mul_sh_closed_mul {q : kˣ} {L : Module.End k (ModelSpace k)} (hL : IsTLWord q 0 0 L)
    (A B : Module.End k (ModelSpace k)) (p : ℕ) :
    closedVal (A * sh p L * B) = closedVal L * closedVal (A * B) := by
  rw [sh_eq_smul_of_closed hL p, mul_smul_comm, mul_one, smul_mul_assoc, closedVal_smul]

/-- **The loop through a projector**: `nestCap l f · p_f · nestCup l f = Δ_f · 1`. -/
theorem loop_eq_smul (q : kˣ) {f : ℕ} (hd : ∀ j, j < f → chebD (loopVal q) j ≠ 0) (l : ℕ) :
    nestCap q l f * jwAt q l f * nestCup q l f = chebD (loopVal q) f • (1 : Module.End k (ModelSpace k)) := by
  have hw : IsTLWord q 0 0 (nestCap q 0 f * jwAt q 0 f * nestCup q 0 f : Module.End k (ModelSpace k)) := by
    have h1 : IsTLWord q 0 (0 + 2 * f) (nestCup q 0 f : Module.End k (ModelSpace k)) :=
      isTLWord_nestCup q (le_refl 0) f
    have h2 : IsTLWord q (0 + 2 * f) (0 + 2 * f) (jwAt q 0 f : Module.End k (ModelSpace k)) :=
      isTLWord_jwAt q (by omega)
    have h3 : IsTLWord q (0 + 2 * f) 0 (nestCap q 0 f : Module.End k (ModelSpace k)) :=
      isTLWord_nestCap q (le_refl 0) f
    exact (h3.mul h2).mul h1
  have e : (nestCap q l f * jwAt q l f * nestCup q l f : Module.End k (ModelSpace k)) =
      sh l (nestCap q 0 f * jwAt q 0 f * nestCup q 0 f) := by
    simp only [sh_mul, sh_nestCap, sh_nestCup, sh_jwAt, zero_add]
  rw [e, sh_eq_smul_of_closed hw, closedVal_trace_jw q f hd f le_rfl]

/-- **A free loop through a projector factors out of the closed value.** -/
theorem closedVal_mul_loop_mul (q : kˣ) {f : ℕ} (hd : ∀ j, j < f → chebD (loopVal q) j ≠ 0) (l : ℕ)
    (A B : Module.End k (ModelSpace k)) :
    closedVal (A * (nestCap q l f * jwAt q l f * nestCup q l f) * B) = chebD (loopVal q) f * closedVal (A * B) := by
  rw [loop_eq_smul q hd l, mul_smul_comm, mul_one, smul_mul_assoc, closedVal_smul]

/-- **A loop with operators beside it on the right**: the loop at `l` through `p_f`, with `Y` acting to the right of
its legs, is `Δ_f` times `Y` moved to `l`. -/
theorem loop_around (q : kˣ) {f : ℕ} (hd : ∀ j, j < f → chebD (loopVal q) j ≠ 0) (l : ℕ)
    (Y : Module.End k (ModelSpace k)) :
    nestCap q l f * (jwAt q l f * (sh (l + 2 * f) Y * nestCup q l f)) = chebD (loopVal q) f • sh l Y := by
  rw [← nestCup_comm_sh q (le_refl l) Y f]
  simp only [← mul_assoc]
  rw [loop_eq_smul q hd l, smul_mul_assoc, one_mul]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb Finset

/-- **The weighted sum of a free loop at the root of unity**: if the closed value of `G f` is `Δ_f` times that of
`G₀` (the loop of colour `f` factors out), then `Σ_f Δ_f ⟨G f⟩ = N ⟨G₀⟩`. -/
theorem sum_tlDelta_mul_closedVal_of_loop {r : ℕ} (hr : 2 ≤ r) (G : ℕ → Module.End ℂ (ModelSpace ℂ))
    (G₀ : Module.End ℂ (ModelSpace ℂ))
    (hG : ∀ f ∈ range (r - 1), closedVal (G f) = chebD (loopVal (qE (Real.pi / r))) f * closedVal G₀) :
    ∑ f ∈ range (r - 1), (tlDelta r f : ℂ) * closedVal (G f) = (cyN r : ℂ) * closedVal G₀ := by
  rw [Finset.sum_congr rfl fun f hf => by rw [hG f hf, chebD_root hr f]]
  have hsq := sum_tlDelta_sq hr
  have : ∑ f ∈ range (r - 1), (tlDelta r f : ℂ) * ((((-1) ^ f * qnum r (f + 1) : ℝ) : ℂ) * closedVal G₀) =
      ((∑ f ∈ range (r - 1), tlDelta r f ^ 2 : ℝ) : ℂ) * closedVal G₀ := by
    push_cast [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [tlDelta]; push_cast; ring
  rw [this, hsq]

/-- **The free inner-face loop, summed**: at `q = e^{iπ/r}`, the loop of colour `f` at `l` through `p_f`, with `Y` to
the right of its legs, inside any network `A · _ · B`: `Σ_f Δ_f ⟨A · loop_f(Y) · B⟩ = N ⟨A · sh_l Y · B⟩`. -/
theorem sum_tlDelta_loop_around {r : ℕ} (hr : 2 ≤ r) (l : ℕ) (A B Y : Module.End ℂ (ModelSpace ℂ)) :
    ∑ f ∈ range (r - 1), (tlDelta r f : ℂ) *
        closedVal (A * (nestCap (qE (Real.pi / r)) l f * (jwAt (qE (Real.pi / r)) l f *
          (sh (l + 2 * f) Y * nestCup (qE (Real.pi / r)) l f))) * B) =
      (cyN r : ℂ) * closedVal (A * sh l Y * B) := by
  refine sum_tlDelta_mul_closedVal_of_loop hr _ _ fun f hf => ?_
  have hd : ∀ j, j < f → chebD (loopVal (qE (Real.pi / r))) j ≠ 0 := fun j hj =>
    chebD_root_ne hr (by simp only [mem_range] at hf; omega)
  rw [loop_around _ hd l Y, mul_smul_comm, smul_mul_assoc, closedVal_smul]

end Lightlike.TV
