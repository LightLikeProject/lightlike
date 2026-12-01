import Mathlib
import Lightlike.Geometry.HeatKernel.WorldFunctionJet
import Lightlike.Geodesic.Gauss

/-!
# The first two jets of the world function at the diagonal

Let `s = g_p(V, V)` on an open set `S ∋ p`, with `V` smooth on `S`, `V(p) = 0` and `DV(p) = id`. This is the pairing
form of the world function `σ(p, ·)` (`Lightlike.exists_heatCoeffs`). Then `∂ᵢ s(p) = 0` and
`∂ᵢ ∂ⱼ s(p) = 2 g_{ij}(p)` (`Lightlike.IsCoordMetric.worldFunction_jet_two`). These are the hypotheses `hs1`, `hs2` of
`Lightlike.thirdJet` and of the higher jets of the world function at the diagonal (GE8 `u₁(x, x) = R(x)/6`, piece
L-pair).

## References

* I. G. Avramidi, *Lectures in Quantum Gravity* (arXiv:2412.08690v3), §4.2.5, (4.74)–(4.76): the world function
  `σ` is half the squared geodesic distance and `½ ∇σ·∇σ = σ`; here `s = 2σ`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U S : Set (Fin n → ℝ)}

/-- The partial derivatives at `p` of the components of a map with `DV(p) = id`. -/
lemma pd_component_of_hasFDerivAt_id {V : (Fin n → ℝ) → (Fin n → ℝ)} {p : Fin n → ℝ}
    (hVd : HasFDerivAt V (ContinuousLinearMap.id ℝ (Fin n → ℝ)) p) (a k : Fin n) :
    pd k (fun y => V y a) p = if k = a then 1 else 0 := by
  have h := (hasFDerivAt_apply a (V p)).comp p hVd
  unfold pd
  rw [show (fun y => V y a) = (fun f : Fin n → ℝ => f a) ∘ V from rfl, h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- **The first two jets of a pairing-form world function at the diagonal**: if `s = g_p(V, V)` on an open set
`S ∋ p` with `V` smooth on `S`, `V(p) = 0` and `DV(p) = id`, then `∂ᵢ s(p) = 0` and `∂ᵢ ∂ⱼ s(p) = 2 g_{ij}(p)`. -/
theorem IsCoordMetric.worldFunction_jet_two (hg : IsCoordMetric g U) (hS : IsOpen S) {p : Fin n → ℝ}
    (hpS : p ∈ S) (hpU : p ∈ U) {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : ContDiffOn ℝ ∞ V S) (hV0 : V p = 0)
    (hVd : HasFDerivAt V (ContinuousLinearMap.id ℝ (Fin n → ℝ)) p) {s : (Fin n → ℝ) → ℝ}
    (hs : EqOn s (fun y => Geodesic.pairing g p (V y) (V y)) S) :
    (∀ i, pd i s p = 0) ∧ ∀ i j, pd i (pd j s) p = 2 * g p i j := by
  set P : (Fin n → ℝ) → ℝ := fun y => ∑ a, ∑ b, g p a b * (V y a * V y b) with hP
  have hsP : EqOn s P S := fun y hy => by
    rw [hs hy, hP]
    simp only [Geodesic.pairing]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hVa : ∀ a, ContDiffOn ℝ ∞ (fun y => V y a) S := fun a => contDiffOn_pi.1 hV a
  have hVV : ∀ a b, ContDiffOn ℝ ∞ (fun y => V y a * V y b) S := fun a b => (hVa a).mul (hVa b)
  have hT : ∀ a b, ContDiffOn ℝ ∞ (fun y => g p a b * (V y a * V y b)) S := fun a b =>
    contDiffOn_const.mul (hVV a b)
  have hR : ∀ a, ContDiffOn ℝ ∞ (fun y => ∑ b, g p a b * (V y a * V y b)) S := fun a =>
    ContDiffOn.sum fun b _ => hT a b
  have hL : ∀ L : List (Fin n), pdL L s p = ∑ a, ∑ b, g p a b *
      ((splits L).map fun AB => pdL AB.1 (fun y => V y a) p * pdL AB.2 (fun y => V y b) p).sum := by
    intro L
    rw [pdL_congr_on hS hsP L p hpS, hP, pdL_sum _ (fun a _ => hR a) hS L p hpS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pdL_sum _ (fun b _ => hT a b) hS L p hpS]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pdL_const_mul (hVV a b) hS _ L p hpS, pdL_mul (hVa a) (hVa b) hS L p hpS]
  have h0 : ∀ a, V p a = 0 := fun a => by rw [hV0]; rfl
  have h1 := pd_component_of_hasFDerivAt_id hVd
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have := hL [i]
    simp only [splits, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons,
      List.sum_nil, pdL_nil, pdL_cons, h0, mul_zero, zero_mul, add_zero] at this
    simpa using this
  · have := hL [i, j]
    simp only [splits, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, List.sum_nil, pdL_nil, pdL_cons, h0, h1, mul_zero, zero_mul, add_zero, zero_add] at this
    have hsym : g p j i = g p i j := by
      have := congrFun (congrFun (hg.symm p hpU) i) j
      rw [Matrix.transpose_apply] at this
      exact this
    change pd i (pd j s) p = _
    rw [this]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib,
      mul_add]
    rw [hsym]; ring

end Lightlike
