import Mathlib

/-!
# Smooth series on an open preconnected set

A series of `C^m` functions on an open preconnected set `s`, whose iterated derivatives of order `≤ m` are bounded on
`s` by summable sequences, is `C^m` on `s` (`Lightlike.contDiffOn_tsum_of_isPreconnected`); with bounds at every order
it is smooth (`Lightlike.contDiffOn_infty_tsum_of_isPreconnected`). Mathlib has the global
version `contDiff_tsum`. This local version is proved by induction on the order with
`hasFDerivAt_tsum_of_isPreconnected`: the derivative of the sum is the sum of the derivatives, and the family of
derivatives satisfies the same bounds shifted by one order (`norm_iteratedFDeriv_fderiv`).
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {ι : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A series of `C^m` functions with summable bounds on the derivatives of order `≤ m` is `C^m`** on an open
preconnected set. -/
theorem contDiffOn_tsum_of_isPreconnected {s : Set E} (hs : IsOpen s) (hsc : IsPreconnected s) :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ι → E → F},
      (∀ i, ContDiffOn ℝ m (f i) s) → ∀ {v : ℕ → ι → ℝ}, (∀ k ≤ m, Summable (v k)) →
      (∀ k ≤ m, ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) →
      ContDiffOn ℝ m (fun x => ∑' i, f i x) s := by
  intro m
  induction m with
  | zero =>
    intro F _ _ _ f hf v hv hfv
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum (fun i => (hf i).continuousOn) (hv 0 le_rfl) fun i x hx => by
      simpa using hfv 0 le_rfl i x hx
  | succ m ih =>
    intro F _ _ _ f hf v hv hfv
    rcases s.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · rw [h0]; exact contDiffOn_empty
    have hd : ∀ i, ∀ x ∈ s, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun i x hx =>
      (((hf i).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hd' : ∀ i, ∀ x ∈ s, ‖fderiv ℝ (f i) x‖ ≤ v 1 i := fun i x hx => by
      have := hfv 1 (by omega) i x hx
      rwa [norm_iteratedFDeriv_one] at this
    have hsum0 : Summable fun i => f i x₀ :=
      Summable.of_norm_bounded (hv 0 (by omega)) fun i => by simpa using hfv 0 (by omega) i x₀ hx₀
    have hT : ∀ x ∈ s, HasFDerivAt (fun y => ∑' i, f i y) (∑' i, fderiv ℝ (f i) x) x := fun x hx =>
      hasFDerivAt_tsum_of_isPreconnected (hv 1 (by omega)) hs hsc hd hd' hx₀ hsum0 hx
    have hfd : EqOn (fderiv ℝ fun y => ∑' i, f i y) (fun x => ∑' i, fderiv ℝ (f i) x) s := fun x hx =>
      (hT x hx).fderiv
    have hcd : ContDiffOn ℝ m (fun x => ∑' i, fderiv ℝ (f i) x) s :=
      ih (f := fun i => fderiv ℝ (f i)) (fun i => (hf i).fderiv_of_isOpen hs (by push_cast; exact le_rfl))
        (v := fun k => v (k + 1)) (fun k hk => hv (k + 1) (by omega)) fun k hk i x hx => by
          rw [norm_iteratedFDeriv_fderiv]; exact hfv (k + 1) (by omega) i x hx
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hT x hx).differentiableAt.differentiableWithinAt, by simp, hcd.congr hfd⟩

/-- The `C^∞` version of `Lightlike.contDiffOn_tsum_of_isPreconnected`. -/
theorem contDiffOn_infty_tsum_of_isPreconnected {s : Set E} (hs : IsOpen s) (hsc : IsPreconnected s)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ι → E → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) {v : ℕ → ι → ℝ} (hv : ∀ k, Summable (v k))
    (hfv : ∀ k i, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i) :
    ContDiffOn ℝ ∞ (fun x => ∑' i, f i x) s :=
  contDiffOn_infty.2 fun m => contDiffOn_tsum_of_isPreconnected hs hsc m
    (fun i => (hf i).of_le (by exact_mod_cast le_top)) (fun k _ => hv k) fun k _ => hfv k

end Lightlike
