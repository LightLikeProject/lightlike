import Lightlike.GR.TestsMHVFive
import Lightlike.GR.MHVGenericCor

/-!
# The Parke-Taylor formula for five gluons from the Feynman rules

`trueAmp_eq_ptN` holds on any class of kinematics closed under the reductions of the induction. For five gluons the
class `Gen5` (generic five-gluon kinematics with the three-particle propagators, distinct poles and pole spinors of
the channel `[1, 3]`) is closed (`Gen5_closed`), so on it the colour-ordered Berends-Giele amplitude is the
Parke-Taylor amplitude (`trueAmp_five`). The class is nonempty: the explicit rational point `l5, lt5` lies in it for
every position of the second negative gluon (`gen5_point`), where the formula holds (`trueAmp_five_point`).
-/

namespace Lightlike.SpinorHelicity

open Lightlike.SpinorHelicity.Tests Filter Topology

/-- **The Parke-Taylor formula for five gluons from the Feynman rules**: on the five-gluon kinematics of the closed
class `Gen5`, with references whose brackets with the relevant spinors are nonzero, the colour-ordered
Berends-Giele amplitude is `⟨0j⟩⁴/(⟨01⟩ ⋯ ⟨40⟩)`. -/
theorem trueAmp_five (j : ℕ) (l lt : ℕ → Fin 2 → ℂ) (qs qa : Fin 2 → ℂ) (hG : Gen5 2 j l lt)
    (hqs : ∀ t ≤ 4, (t = 0 ∨ t = j) → squareBr qs (l t) ≠ 0)
    (hqa : ∀ t ≤ 4, ¬ (t = 0 ∨ t = j) → angleBr qa (lt t) ≠ 0) :
    trueAmp 2 j l lt qs qa = ptN 2 j lt :=
  trueAmp_eq_ptN Gen5 Gen5_closed 2 j l lt qs qa hG hqs hqa

/-- **Non-vacuity at five gluons**: at the explicit rational point `l5, lt5` of `Gen5` the Berends-Giele amplitude
is the Parke-Taylor amplitude, for every position `1 ≤ j ≤ 4` of the second negative gluon. -/
theorem trueAmp_five_point (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) :
    trueAmp 2 j l5 lt5 ![-6, -5] ![-6, -6] = ptN 2 j lt5 := by
  refine trueAmp_five j l5 lt5 _ _ (gen5_point j hj hj4) ?_ ?_
  · intro t ht hneg
    interval_cases t <;> simp [squareBr_eq, l5] <;> norm_num
  · intro t ht hneg
    interval_cases t <;> simp_all [angleBr_eq, lt5] <;> norm_num

/-- **The Parke-Taylor formula for five gluons wherever the amplitude and (2.80) are defined**: at every
momentum-conserving five-gluon kinematics with the cyclically adjacent two-gluon invariants `s_{t,t+1}` (the
propagators of the Feynman diagrams), the adjacent angle brackets `⟨t,t+1⟩` (the denominator of (2.80)) and the
reference brackets nonzero, the colour-ordered Berends-Giele amplitude is `⟨0j⟩⁴/(⟨01⟩ ⋯ ⟨40⟩)`. -/
theorem trueAmp_five_generic (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) (l lt : ℕ → Fin 2 → ℂ) (qs qa : Fin 2 → ℂ)
    (hcons : momRange (fun t => nullMom (l t) (lt t)) 0 4 = 0)
    (hs : ∀ t ≤ 4, mdot (nullMom (l t) (lt t) + nullMom (l (cycSucc 2 t)) (lt (cycSucc 2 t)))
      (nullMom (l t) (lt t) + nullMom (l (cycSucc 2 t)) (lt (cycSucc 2 t))) ≠ 0)
    (hPT : ∀ t ≤ 4, angleBr (lt t) (lt (cycSucc 2 t)) ≠ 0)
    (hqs : ∀ t ≤ 4, (t = 0 ∨ t = j) → squareBr qs (l t) ≠ 0)
    (hqa : ∀ t ≤ 4, ¬ (t = 0 ∨ t = j) → angleBr qa (lt t) ≠ 0) :
    trueAmp 2 j l lt qs qa = ptN 2 j lt := by
  refine trueAmp_eq_ptN_generic 2 j hj hj4 l lt qs qa hcons (fun c d hcd hd hn => ?_) hPT hqs hqa
  set p : ℕ → Fin 4 → ℂ := fun t => nullMom (l t) (lt t) with hp
  have h5 : p 0 + p 1 + p 2 + p 3 + p 4 = 0 := by
    rw [momRange, ← Finset.range_eq_Ico] at hcons
    simpa [Finset.sum_range_succ] using hcons
  have hneg : ∀ x : Fin 4 → ℂ, mdot (-x) (-x) = mdot x x := fun x => by simp [mdot]
  have mr : ∀ a n, momRange p a (a + n) = ∑ k ∈ Finset.range (n + 1), p (a + k) := fun a n => by
    rw [momRange, Finset.sum_Ico_eq_sum_range, show a + n + 1 - a = n + 1 by omega]
  interval_cases d <;> interval_cases c
  · rw [show (1 : ℕ) = 0 + 0 + 1 from rfl, mr]; simpa [Finset.sum_range_succ, cycSucc, hp] using hs 0 (by norm_num)
  · have e : momRange p 0 2 = -(p 3 + p 4) := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, mr, eq_neg_iff_add_eq_zero, ← h5]; simp [Finset.sum_range_succ]; abel
    rw [e, hneg]; simpa [cycSucc, hp] using hs 3 (by norm_num)
  · rw [show (2 : ℕ) = 1 + 1 from rfl, mr]; simpa [Finset.sum_range_succ, cycSucc, hp] using hs 1 (by norm_num)
  · exact absurd ⟨rfl, rfl⟩ hn
  · have e : momRange p 1 3 = -(p 4 + p 0) := by
      rw [show (3 : ℕ) = 1 + 2 from rfl, mr, eq_neg_iff_add_eq_zero, ← h5]; simp [Finset.sum_range_succ]; abel
    rw [e, hneg]; simpa [cycSucc, hp] using hs 4 (by norm_num)
  · rw [show (3 : ℕ) = 2 + 1 from rfl, mr]; simpa [Finset.sum_range_succ, cycSucc, hp] using hs 2 (by norm_num)

/-- **The five-gluon Parke-Taylor formula on the whole domain of (2.80)**: for nonzero references and every
momentum-conserving five-gluon kinematics `K₀` with `⟨01⟩, ⟨12⟩, ⟨23⟩, ⟨34⟩, ⟨40⟩` nonzero, `K₀` is a limit of
kinematics on which the Feynman rules of the amplitude are defined, and along them the colour-ordered Berends-Giele
amplitude tends to `⟨0j⟩⁴/(⟨01⟩ ⋯ ⟨40⟩)` at `K₀`; no propagator or reference bracket is assumed nonzero at `K₀`. -/
theorem trueAmp_five_tendsto (j : ℕ) (hj : 1 ≤ j) (hj4 : j ≤ 4) {qs qa : Fin 2 → ℂ} (hqs : qs ≠ 0) (hqa : qa ≠ 0)
    (K₀ : Kin) (hcons : momRange (fun t => nullMom (K₀.1 t) (K₀.2 t)) 0 4 = 0)
    (hPT : ∀ t ≤ 4, angleBr (K₀.2 t) (K₀.2 (cycSucc 2 t)) ≠ 0) :
    K₀ ∈ closure (AmpDom 2 j qs qa) ∧
      Tendsto (fun K : Kin => trueAmp 2 j K.1 K.2 qs qa) (𝓝[AmpDom 2 j qs qa] K₀) (𝓝 (ptN 2 j K₀.2)) :=
  trueAmp_tendsto_ptN 2 j hj hj4 hqs hqa K₀ hcons hPT

end Lightlike.SpinorHelicity
