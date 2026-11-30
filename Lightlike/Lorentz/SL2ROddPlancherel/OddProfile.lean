import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddClosed
import Lightlike.Lorentz.SL2RPlancherel.LadderCasimir
import Lightlike.Lorentz.SL2RPlancherel.LadderRecursion
import Lightlike.Lorentz.SL2RPlancherel.KTypeLR

/-!
# Block profile maps: closed form, linearity and the Casimir relation

A *profile map* `P : (ℝ → ℂ) → ℝ → ℂ` of a block of type `(a, r)` and order `p` sends every generator to a closed form
of order `p` (`Closed`), is linear on `ξ > 0`, and intertwines the radial Casimir with `-Qodd`:
`radialCasimir a r (P G) = - P (Qodd G)` (`GoodProf`).  The raising step `ladUp a r ∘ P` is again good, of type
`(a + 1, r)` (`GoodProf.up`); the lowering step is `ladDown a b = - ladUp (-a) (-b)`.
-/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The continuous extension of a closed form to all of `ℝ`. -/
def cf (p : ℕ) (u : ℝ → ℂ) (ξ : ℝ) : ℂ := ((Real.sinh ξ ^ p : ℝ) : ℂ) * u (Real.cosh ξ)

lemma contDiff_cf {u : ℝ → ℂ} (hu : ContDiffOn ℝ ∞ u (Ioi (-1))) (p : ℕ) : ContDiff ℝ ∞ (cf p u) := by
  have h1 : ContDiff ℝ ∞ fun ξ : ℝ => ((Real.sinh ξ ^ p : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.pow p)
  have h2 : ContDiff ℝ ∞ fun ξ : ℝ => u (Real.cosh ξ) :=
    hu.comp_contDiff Real.contDiff_cosh (fun ξ => by
      show (-1 : ℝ) < Real.cosh ξ
      linarith [Real.one_le_cosh ξ])
  exact h1.mul h2

lemma closed_contDiffOn {p : ℕ} {f : ℝ → ℂ} (h : Closed p f) : ContDiffOn ℝ ∞ f (Ioi 0) := by
  obtain ⟨u, hu, -, hfu⟩ := h
  exact (contDiff_cf hu p).contDiffOn.congr fun ξ hξ => hfu ξ hξ

/-- A closed form has a smooth extension to `ℝ` that vanishes beyond some `B`. -/
lemma closed_ext {p : ℕ} {f : ℝ → ℂ} (h : Closed p f) :
    ∃ F : ℝ → ℂ, ContDiff ℝ ∞ F ∧ (∀ ξ : ℝ, 0 < ξ → f ξ = F ξ) ∧ ∃ B : ℝ, 0 < B ∧ ∀ ξ : ℝ, B ≤ ξ → F ξ = 0 := by
  obtain ⟨u, hu, ⟨R, hR⟩, hfu⟩ := h
  refine ⟨cf p u, contDiff_cf hu p, fun ξ hξ => hfu ξ hξ, 2 * |R| + 2, by positivity, fun ξ hξ => ?_⟩
  have h1 := cosh_ge_half ξ
  have h2 : R < Real.cosh ξ := by
    have := le_abs_self R
    linarith
  simp [cf, hR _ h2]

lemma isGen_add {G H : ℝ → ℂ} (hG : IsGen G) (hH : IsGen H) : IsGen (G + H) :=
  ⟨hG.1.add hH.1, hG.2.add hH.2⟩

lemma isGen_smul (c : ℂ) {G : ℝ → ℂ} (hG : IsGen G) : IsGen (c • G) :=
  ⟨hG.1.const_smul c, hG.2.smul_left⟩

/-- `ladUp` is linear on functions smooth on `(0, ∞)`. -/
lemma ladUp_lin (a r : ℝ) {F F1 F2 : ℝ → ℂ} (c : ℂ) (h1 : ContDiffOn ℝ ∞ F1 (Ioi 0))
    (h2 : ContDiffOn ℝ ∞ F2 (Ioi 0)) (h : ∀ ξ : ℝ, 0 < ξ → F ξ = F1 ξ + c * F2 ξ) {ξ : ℝ} (hξ : 0 < ξ) :
    ladUp a r F ξ = ladUp a r F1 ξ + c * ladUp a r F2 ξ := by
  have hev : F =ᶠ[nhds ξ] fun y => F1 y + c * F2 y :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hξ) (fun y hy => h y hy)
  have d1 : DifferentiableAt ℝ F1 ξ := (h1.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hξ)
  have d2 : DifferentiableAt ℝ F2 ξ := (h2.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hξ)
  unfold ladUp
  have hd : deriv (fun y => F1 y + c * F2 y) ξ = deriv F1 ξ + c * deriv F2 ξ :=
    (d1.hasDerivAt.add (d2.hasDerivAt.const_mul c)).deriv
  rw [hev.deriv_eq, hev.self_of_nhds, hd]
  ring

lemma ladUp_neg_fun (a r : ℝ) (F : ℝ → ℂ) (ξ : ℝ) :
    ladUp a r (fun y => -F y) ξ = -ladUp a r F ξ := by
  unfold ladUp
  have hd : deriv (fun y => -F y) ξ = -deriv F ξ := deriv.neg
  rw [hd]
  ring

lemma radialCasimir_neg_fun (a r : ℝ) (F : ℝ → ℂ) (ξ : ℝ) :
    radialCasimir a r (fun y => -F y) ξ = -radialCasimir a r F ξ := by
  unfold radialCasimir
  have h1 : deriv (fun y => -F y) = fun y => -deriv F y := funext fun y => deriv.neg
  have h2 : deriv (fun y => -deriv F y) ξ = -deriv (deriv F) ξ := deriv.neg
  rw [h1, h2]
  ring

lemma radialCasimir_symm (a r : ℝ) (F : ℝ → ℂ) : radialCasimir a r F = radialCasimir r a F := by
  funext ξ
  unfold radialCasimir
  congr 3
  ring

lemma radialCasimir_neg_neg (a r : ℝ) (F : ℝ → ℂ) : radialCasimir (-a) (-r) F = radialCasimir a r F := by
  funext ξ
  unfold radialCasimir
  congr 3
  ring

lemma ladDown_eq_neg_ladUp (a b : ℝ) (F : ℝ → ℂ) (ξ : ℝ) :
    ladDown a b F ξ = -ladUp (-a) (-b) F ξ := by
  unfold ladDown ladUp ladCoeff
  push_cast
  ring

/-- A good profile map: closed form of order `p`, linear, and Casimir-compatible. -/
structure GoodProf (P : (ℝ → ℂ) → ℝ → ℂ) (a r : ℝ) (p : ℕ) : Prop where
  closed : ∀ G, IsGen G → Closed p (P G)
  lin : ∀ (G H : ℝ → ℂ) (c : ℂ), IsGen G → IsGen H → ∀ ξ : ℝ, 0 < ξ →
    P (G + c • H) ξ = P G ξ + c * P H ξ
  cas : ∀ G, IsGen G → ∀ ξ : ℝ, 0 < ξ → radialCasimir a r (P G) ξ = -P (Qodd G) ξ

lemma GoodProf.symm {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p) :
    GoodProf P r a p :=
  ⟨h.closed, h.lin, fun G hG ξ hξ => by rw [radialCasimir_symm]; exact h.cas G hG ξ hξ⟩

lemma GoodProf.neg {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p) :
    GoodProf P (-a) (-r) p :=
  ⟨h.closed, h.lin, fun G hG ξ hξ => by rw [radialCasimir_neg_neg]; exact h.cas G hG ξ hξ⟩

lemma GoodProf.negMap {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p) :
    GoodProf (fun G ξ => -P G ξ) a r p := by
  refine ⟨fun G hG => ?_, fun G H c hG hH ξ hξ => ?_, fun G hG ξ hξ => ?_⟩
  · obtain ⟨u, hu, hR, hfu⟩ := h.closed G hG
    exact ⟨fun v => -u v, hu.neg, by obtain ⟨R, hR⟩ := hR; exact ⟨R, fun v hv => by simp [hR v hv]⟩,
      fun ξ hξ => by simp [hfu ξ hξ]⟩
  · simp only [h.lin G H c hG hH ξ hξ]; ring
  · rw [radialCasimir_neg_fun, h.cas G hG ξ hξ]

/-- **A raising step of a good profile map is good**, of type `(a + 1, r)`. -/
lemma GoodProf.up {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p) {p' : ℕ}
    (hp' : ∀ G, IsGen G → Closed p' (ladUp a r (P G))) :
    GoodProf (fun G => ladUp a r (P G)) (a + 1) r p' := by
  refine ⟨hp', fun G H c hG hH ξ hξ => ?_, fun G hG ξ hξ => ?_⟩
  · have e : ∀ ξ : ℝ, 0 < ξ → P (G + c • H) ξ = P G ξ + c * P H ξ := fun ξ hξ => h.lin G H c hG hH ξ hξ
    exact ladUp_lin a r c (closed_contDiffOn (h.closed G hG)) (closed_contDiffOn (h.closed H hH)) e hξ
  · have hsm := closed_contDiffOn (h.closed G hG)
    rw [radialCasimir_ladUp a r hsm hξ]
    have hev : radialCasimir a r (P G) =ᶠ[nhds ξ] fun y => -P (Qodd G) y :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hξ) (fun y hy => h.cas G hG y hy)
    rw [ladUp_congr a r hev, ladUp_neg_fun]

end Lightlike.Lorentz.SL2ROddPlancherel
