import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddProfile
import Lightlike.Lorentz.SL2ROddPlancherel.OddFForm
import Lightlike.Lorentz.SL2ROddPlancherel.AbelMulV
import Lightlike.Lorentz.SL2ROddPlancherel.OddFForm
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockClaims

/-!
# The ladder chains in terms of their `u`-functions

A profile `cf p u = sinh^p ξ · u(cosh ξ)` of order `p = a + r` is carried by `ladUp a r` to
`cf (p + 1) (uStep r u)`, `uStep c u = u' + c u / (v + 1)` (`ladUp_cf_pos`).  The operator `uStep c` is onto
the class `Vcls` of functions smooth on `(-1, ∞)` and vanishing for large `v` (`exists_uStep_eq`): the solution of
`u' + c u / (v + 1) = w` is `u(v) = -(v + 1)^{-c} ∫_{s > v} w(s) (s + 1)^c ds`.
-/

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The step `u ↦ u' + c u / (v + 1)` of the closed forms. -/
def uStep (c : ℝ) (u : ℝ → ℂ) (v : ℝ) : ℂ := deriv u v + ((c / (v + 1) : ℝ) : ℂ) * u v

/-- Smooth on `(-1, ∞)` and vanishing for large arguments. -/
def Vcls (u : ℝ → ℂ) : Prop := ContDiffOn ℝ ∞ u (Ioi (-1)) ∧ ∃ R : ℝ, ∀ v, R < v → u v = 0

lemma vcls_uStep {c : ℝ} {u : ℝ → ℂ} (h : Vcls u) : Vcls (uStep c u) := by
  obtain ⟨hu, R, hR⟩ := h
  refine ⟨(hu.deriv_of_isOpen isOpen_Ioi (by simp)).add ((contDiffOn_oneAdd_inv c).mul hu), R, fun v hv => ?_⟩
  simp [uStep, deriv_eq_zero_of_large hR hv, hR v hv]

lemma uStep_congr {c : ℝ} {u u' : ℝ → ℂ} (h : ∀ v, -1 < v → u v = u' v) {v : ℝ} (hv : -1 < v) :
    uStep c u v = uStep c u' v := by
  have hev : u =ᶠ[nhds v] u' := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) (fun y hy => h y hy)
  simp [uStep, hev.deriv_eq, hev.self_of_nhds]

/-- **A raising step of the profile `cf p u`, `p = a + r`, is `cf (p + 1) (uStep r u)`.** -/
lemma ladUp_cf_pos {a r : ℝ} {p : ℕ} (hp : (p : ℝ) = a + r) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ u (Ioi (-1))) {ξ : ℝ} (hξ : 0 < ξ) :
    ladUp a r (cf p u) ξ = cf (p + 1) (uStep r u) ξ := by
  have hsC : ((Real.sinh ξ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sinh_pos_iff.2 hξ).ne'
  have hc1 : ((Real.cosh ξ : ℝ) : ℂ) + 1 ≠ 0 := by
    have : (0 : ℝ) < Real.cosh ξ + 1 := by linarith [Real.cosh_pos ξ]
    exact_mod_cast this.ne'
  have hrel : ((Real.cosh ξ : ℝ) : ℂ) ^ 2 - ((Real.sinh ξ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq ξ
  unfold ladUp
  rw [show deriv (cf p u) ξ = _ from (hasDerivAt_closedForm hu p ξ).deriv]
  simp only [ladCoeff, cf, uStep]
  have hpC : (p : ℂ) = (a : ℂ) + r := by exact_mod_cast hp
  rcases p with _ | q
  · have := alg_pos_zero ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a r (u (Real.cosh ξ))
      (deriv u (Real.cosh ξ)) hsC hc1 hrel (by simpa using hpC)
    push_cast at this ⊢
    linear_combination this
  · have := alg_pos_succ ((Real.sinh ξ : ℝ) : ℂ) ((Real.cosh ξ : ℝ) : ℂ) a r (u (Real.cosh ξ))
      (deriv u (Real.cosh ξ)) q hsC hc1 hrel (by push_cast at hpC; exact hpC)
    push_cast at this ⊢
    linear_combination this

/-- **The step `uStep c` is onto the class `Vcls`**: `u(v) = -(v + 1)^{-c} ∫_v^{R'} (s + 1)^c w(s) ds`. -/
theorem exists_uStep_eq (c : ℝ) {w : ℝ → ℂ} (hw : Vcls w) :
    ∃ u : ℝ → ℂ, Vcls u ∧ ∀ v : ℝ, -1 < v → uStep c u v = w v := by
  obtain ⟨hws, R, hR⟩ := hw
  set R' : ℝ := max R 0 with hR'
  have hR'0 : (0 : ℝ) ≤ R' := le_max_right _ _
  have hRR' : R ≤ R' := le_max_left _ _
  set g : ℝ → ℂ := fun s => (((s + 1) ^ c : ℝ) : ℂ) * w s with hg
  have hrpow : ContDiffOn ℝ ∞ (fun s : ℝ => (s + 1) ^ c) (Ioi (-1)) :=
    (contDiffOn_id.add contDiffOn_const).rpow_const_of_ne (fun s hs => by
      have : (-1 : ℝ) < s := hs
      simp only [id]; linarith)
  have hgs : ContDiffOn ℝ ∞ g (Ioi (-1)) := (Complex.ofRealCLM.contDiff.comp_contDiffOn hrpow).mul hws
  have hgc : ContinuousOn g (Ioi (-1)) := hgs.continuousOn
  set I : ℝ → ℂ := fun v => ∫ s in v..R', g s with hI
  have hIderiv : ∀ v : ℝ, -1 < v → HasDerivAt I (-g v) v := by
    intro v hv
    have hint : IntervalIntegrable g volume v R' := by
      refine (hgc.mono ?_).intervalIntegrable
      intro s hs
      rcases le_total v R' with h | h
      · rw [uIcc_of_le h] at hs; show (-1 : ℝ) < s; linarith [hs.1]
      · rw [uIcc_of_ge h] at hs; show (-1 : ℝ) < s; linarith [hs.1]
    exact intervalIntegral.integral_hasDerivAt_left hint
      (hgc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hgc.continuousAt (Ioi_mem_nhds hv))
  set u : ℝ → ℂ := fun v => -(((v + 1) ^ (-c) : ℝ) : ℂ) * I v with hu
  have hud : ∀ v : ℝ, -1 < v → HasDerivAt u
      (-((((-c) * (v + 1) ^ (-c - 1) : ℝ) : ℂ) * I v + (((v + 1) ^ (-c) : ℝ) : ℂ) * (-g v))) v := by
    intro v hv
    have hpos : 0 < v + 1 := by linarith
    have h1 : HasDerivAt (fun v : ℝ => (v + 1) ^ (-c)) ((-c) * (v + 1) ^ (-c - 1)) v := by
      have := (Real.hasDerivAt_rpow_const (x := v + 1) (p := -c) (Or.inl hpos.ne')).comp v
        ((hasDerivAt_id v).add_const 1)
      exact this.congr_deriv (by ring)
    have := (h1.ofReal_comp.neg).mul (hIderiv v hv)
    exact this.congr_deriv (by simp only [Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_mul]; ring)
  have hrel : ∀ v : ℝ, -1 < v → uStep c u v = w v := by
    intro v hv
    have hpos : 0 < v + 1 := by linarith
    simp only [uStep, (hud v hv).deriv]
    have h2 : (((v + 1) ^ (-c) : ℝ) : ℂ) * (((v + 1) ^ c : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; simp
    have h3 : (((-c) * (v + 1) ^ (-c - 1) : ℝ) : ℂ) = -((c / (v + 1) : ℝ) : ℂ) * (((v + 1) ^ (-c) : ℝ) : ℂ) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
      push_cast
      field_simp
    rw [h3]
    simp only [hu, hg]
    linear_combination (w v) * h2
  have hdiff : ∀ v : ℝ, -1 < v → DifferentiableAt ℝ u v := fun v hv => (hud v hv).differentiableAt
  have hderiv : ∀ v : ℝ, -1 < v → deriv u v = w v - ((c / (v + 1) : ℝ) : ℂ) * u v := by
    intro v hv
    have := hrel v hv
    simp only [uStep] at this
    linear_combination this
  have hsmooth : ∀ n : ℕ, ContDiffOn ℝ n u (Ioi (-1)) := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr fun v hv => (hdiff v hv).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun v hv => (hdiff v hv).differentiableWithinAt, ?_⟩
      have : ContDiffOn ℝ n (fun v => w v - ((c / (v + 1) : ℝ) : ℂ) * u v) (Ioi (-1)) :=
        (hws.of_le (by exact_mod_cast le_top)).sub (((contDiffOn_oneAdd_inv c).of_le
          (by exact_mod_cast le_top)).mul ih)
      exact ⟨fun h => by simp at h, this.congr fun v hv => hderiv v hv⟩
  refine ⟨u, ⟨contDiffOn_infty.2 hsmooth, R', fun v hv => ?_⟩, hrel⟩
  have hIv : I v = 0 := by
    simp only [hI]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hv.le,
      setIntegral_eq_zero_of_forall_eq_zero (fun s hs => ?_)]
    · simp
    · have : R < s := lt_of_le_of_lt hRR' hs.1
      simp [hg, hR s this]
  simp [hu, hIv]

lemma uStep_congr' {c a : ℝ} {u u' : ℝ → ℂ} (h : ∀ v, a < v → u v = u' v) {v : ℝ} (hv : a < v) :
    uStep c u v = uStep c u' v := by
  have hev : u =ᶠ[nhds v] u' := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) (fun y hy => h y hy)
  simp [uStep, hev.deriv_eq, hev.self_of_nhds]

lemma iterate_uStep_congr (c : ℝ) {a : ℝ} {u u' : ℝ → ℂ} (h : ∀ v, a < v → u v = u' v) (n : ℕ) :
    ∀ v, a < v → (uStep c)^[n] u v = (uStep c)^[n] u' v := by
  induction n generalizing u u' with
  | zero => exact h
  | succ n ih =>
    intro v hv
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (fun v' hv' => uStep_congr' h hv') v hv

lemma vcls_iterate (c : ℝ) {u : ℝ → ℂ} (h : Vcls u) (n : ℕ) : Vcls ((uStep c)^[n] u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact vcls_uStep ih

/-- The `n`-fold step `(uStep c)^n` is onto `Vcls`. -/
theorem exists_iterate_eq (c : ℝ) (n : ℕ) {w : ℝ → ℂ} (hw : Vcls w) :
    ∃ u : ℝ → ℂ, Vcls u ∧ ∀ v : ℝ, -1 < v → (uStep c)^[n] u v = w v := by
  induction n generalizing w with
  | zero => exact ⟨w, hw, fun v _ => rfl⟩
  | succ n ih =>
    obtain ⟨u', hu', hu'e⟩ := ih hw
    obtain ⟨u, hu, hue⟩ := exists_uStep_eq c hu'
    refine ⟨u, hu, fun v hv => ?_⟩
    rw [Function.iterate_succ_apply]
    rw [iterate_uStep_congr c (fun v' hv' => hue v' hv') n v hv]
    exact hu'e v hv

/-- `φ(v) = √(2 (1 + v))`, so that `2 cosh(ξ/2) = φ(cosh ξ)`. -/
def phiG (G : ℝ → ℂ) (v : ℝ) : ℂ := ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) * G v

lemma vcls_phiG {G : ℝ → ℂ} (h : IsGen G) : Vcls (phiG G) := by
  obtain ⟨hG, hc⟩ := h
  obtain ⟨T, hT0, hT⟩ := exists_zero_of_abs_gt hc
  refine ⟨?_, T, fun v hv => ?_⟩
  · have e : ContDiffOn ℝ ∞ (fun v : ℝ => Real.sqrt (2 * (1 + v))) (Ioi (-1)) :=
      (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)).sqrt fun v hv => by
        have : (-1 : ℝ) < v := hv
        simp only [id]
        intro h0
        linarith
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn e).mul hG.contDiffOn
  · simp only [phiG]
    rw [hT v (by rw [abs_of_pos (by linarith)]; exact hv), mul_zero]

lemma prof0_eq_cf0 (G : ℝ → ℂ) : prof0 G = cf 0 (phiG G) := by
  funext ξ
  have hc2 : (2 * Real.cosh (ξ / 2)) ^ 2 = 2 * (1 + Real.cosh ξ) := by
    have hc : Real.cosh ξ = Real.cosh (ξ / 2) ^ 2 + Real.sinh (ξ / 2) ^ 2 := by
      conv_lhs => rw [show ξ = 2 * (ξ / 2) by ring]
      exact Real.cosh_two_mul _
    have hpq : Real.cosh (ξ / 2) ^ 2 - Real.sinh (ξ / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    rw [hc]; linear_combination (2 : ℝ) * hpq
  simp only [prof0, cf, phiG, pow_zero, Complex.ofReal_one, one_mul]
  rw [← hc2, Real.sqrt_sq (by positivity)]

/-- The `u`-function of the same-sign block `(1/2 + j, 1/2 + k)`. -/
def sameU (G : ℝ → ℂ) (j k : ℕ) : ℝ → ℂ := (uStep (1 / 2 + k))^[j] ((uStep (1 / 2))^[k + 1] (phiG G))

lemma vcls_sameU {G : ℝ → ℂ} (h : IsGen G) (j k : ℕ) : Vcls (sameU G j k) :=
  vcls_iterate _ (vcls_iterate _ (vcls_phiG h) _) _

/-- **The same-sign profile in terms of the `u`-chain.** -/
lemma sameProf_eq_cf {G : ℝ → ℂ} (h : IsGen G) (j k : ℕ) :
    ∀ ξ : ℝ, 0 < ξ → sameProf G j k ξ = cf (j + k + 1) (sameU G j k) ξ := by
  have hlow : ∀ k : ℕ, ∀ ξ : ℝ, 0 < ξ → sameLow G k ξ = cf (k + 1) ((uStep (1 / 2))^[k + 1] (phiG G)) ξ := by
    intro k
    induction k with
    | zero =>
      intro ξ hξ
      show ladUp (-(1 / 2)) (1 / 2) (prof0 G) ξ = _
      rw [prof0_eq_cf0, ladUp_cf_pos (p := 0) (by norm_num) (vcls_phiG h).1 hξ]
      simp
    | succ k ih =>
      intro ξ hξ
      show ladUp (1 / 2 + k) (1 / 2) (sameLow G k) ξ = _
      have hev : sameLow G k =ᶠ[nhds ξ] cf (k + 1) ((uStep (1 / 2))^[k + 1] (phiG G)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hξ) (fun y hy => ih y hy)
      rw [ladUp_congr _ _ hev, ladUp_cf_pos (p := k + 1) (by push_cast; ring)
        (vcls_iterate _ (vcls_phiG h) _).1 hξ]
      rw [Function.iterate_succ_apply' (uStep (1 / 2)) (k + 1)]
  induction j with
  | zero =>
    intro ξ hξ
    simp only [sameProf, sameU, Function.iterate_zero, id, zero_add]
    exact hlow k ξ hξ
  | succ j ih =>
    intro ξ hξ
    show ladUp (1 / 2 + j) (1 / 2 + k) (sameProf G j k) ξ = _
    have hev : sameProf G j k =ᶠ[nhds ξ] cf (j + k + 1) (sameU G j k) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hξ) (fun y hy => ih y hy)
    rw [ladUp_congr _ _ hev, ladUp_cf_pos (p := j + k + 1) (by push_cast; ring) (vcls_sameU h j k).1 hξ]
    simp only [sameU]
    rw [Function.iterate_succ_apply' (uStep (1 / 2 + k)) j, show j + 1 + k + 1 = j + k + 1 + 1 by omega]

/-- The target `u`-function of a test profile `H`: `w(v) = H(arcosh v) / (v² - 1)^{p/2}` for `v > 1`, `0` otherwise. -/
def wOf (p : ℕ) (H : ℝ → ℂ) (v : ℝ) : ℂ :=
  if 1 < v then (((Real.sqrt (v ^ 2 - 1)) ^ p)⁻¹ : ℝ) * H (Real.arcosh v) else 0

/-- A test function of `(0, ∞)` vanishes on a neighbourhood `(-∞, δ]` of `0` and beyond some `Δ`. -/
lemma exists_support_bounds {H : ℝ → ℂ} (hc : HasCompactSupport H) (hsub : tsupport H ⊆ Ioi 0) :
    ∃ δ Δ : ℝ, 0 < δ ∧ (∀ ξ, ξ ≤ δ → H ξ = 0) ∧ (∀ ξ, Δ ≤ ξ → H ξ = 0) := by
  obtain ⟨T, hT0, hT⟩ := exists_zero_of_abs_gt hc
  have hup : ∀ ξ : ℝ, T + 1 ≤ ξ → H ξ = 0 := fun ξ hξ => hT ξ (lt_of_lt_of_le (by linarith) (le_abs_self ξ))
  by_cases hne : (tsupport H).Nonempty
  · obtain ⟨m, hm, hmin⟩ := hc.isCompact.exists_isMinOn hne continuous_id.continuousOn
    have hm0 : 0 < m := hsub hm
    refine ⟨m / 2, T + 1, by linarith, fun ξ hξ => ?_, hup⟩
    by_contra hne0
    have hx : ξ ∈ tsupport H := subset_tsupport H (by simpa [Function.mem_support] using hne0)
    have h1 : m ≤ ξ := hmin hx
    linarith
  · refine ⟨1, T + 1, one_pos, fun ξ _ => ?_, hup⟩
    exact image_eq_zero_of_notMem_tsupport (fun h => hne ⟨ξ, h⟩)

lemma vcls_wOf (p : ℕ) {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hsub : tsupport H ⊆ Ioi 0) : Vcls (wOf p H) := by
  obtain ⟨δ, Δ, hδ, hlow, hup⟩ := exists_support_bounds hc hsub
  have hcδ : 1 < Real.cosh δ := Real.one_lt_cosh.2 hδ.ne'
  refine ⟨?_, Real.cosh (max Δ 0), fun v hv => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun v hv => ?_
    by_cases h1 : 1 < v
    · refine ⟨Ioi 1, isOpen_Ioi, h1, ?_⟩
      have hs : ContDiffOn ℝ ∞ (fun v : ℝ => (((Real.sqrt (v ^ 2 - 1)) ^ p)⁻¹ : ℝ) * H (Real.arcosh v))
          (Ioi 1) := by
        have e1 : ContDiffOn ℝ ∞ (fun v : ℝ => H (Real.arcosh v)) (Ioi 1) :=
          hH.comp_contDiffOn Real.contDiffOn_arcosh
        have e2 : ContDiffOn ℝ ∞ (fun v : ℝ => (Real.sqrt (v ^ 2 - 1)) ^ p) (Ioi 1) :=
          (((contDiffOn_id.pow 2).sub contDiffOn_const).sqrt (fun v hv => by
            have : (1 : ℝ) < v := hv
            simp only [id]; nlinarith)).pow p
        have e3 : ContDiffOn ℝ ∞ (fun v : ℝ => ((Real.sqrt (v ^ 2 - 1)) ^ p)⁻¹) (Ioi 1) :=
          e2.inv (fun v hv => by
            have : (1 : ℝ) < v := hv
            have h0 : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
            exact (pow_pos h0 p).ne')
        exact (Complex.ofRealCLM.contDiff.comp_contDiffOn e3).mul e1
      exact (hs.congr (fun v hv => by simp [wOf, show (1 : ℝ) < v from hv])).mono inter_subset_right
    · refine ⟨Iio (Real.cosh δ), isOpen_Iio, by
        show v < Real.cosh δ
        have : v ≤ 1 := not_lt.mp h1
        linarith, ?_⟩
      refine (contDiffOn_const (c := (0 : ℂ))).congr (fun y hy => ?_) |>.mono inter_subset_right
      have hy' : y < Real.cosh δ := hy
      simp only [wOf]
      split_ifs with h
      · have hy0 : (0 : ℝ) < y := by linarith
        have hcd : (0 : ℝ) < Real.cosh δ := by linarith
        have h2 := (Real.arcosh_lt_arcosh hy0 hcd).2 hy'
        rw [Real.arcosh_cosh hδ.le] at h2
        simp [hlow _ h2.le]
      · rfl
  · simp only [wOf]
    have hv1 : 1 < v := lt_of_le_of_lt (Real.one_le_cosh _) hv
    simp only [hv1, ↓reduceIte]
    have : max Δ 0 < Real.arcosh v := by
      have := (Real.arcosh_lt_arcosh (by linarith [Real.cosh_pos (max Δ 0)]) (by linarith)).2 hv
      rwa [Real.arcosh_cosh (le_max_right _ _)] at this
    rw [hup _ (le_trans (le_max_left _ _) this.le)]
    simp

lemma cf_wOf (p : ℕ) (H : ℝ → ℂ) {ξ : ℝ} (hξ : 0 < ξ) : cf p (wOf p H) ξ = H ξ := by
  have hc1 : 1 < Real.cosh ξ := Real.one_lt_cosh.2 hξ.ne'
  have hs : 0 < Real.sinh ξ := Real.sinh_pos_iff.2 hξ
  have hsq : Real.sqrt (Real.cosh ξ ^ 2 - 1) = Real.sinh ξ := by
    rw [← Real.sinh_sq, Real.sqrt_sq hs.le]
  simp only [cf, wOf, hc1, ↓reduceIte, Real.arcosh_cosh hξ.le, hsq]
  have : ((Real.sinh ξ ^ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hs p).ne'
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hs p).ne']
  simp

/-- The generator `G = oddW · u₀` of a `u`-function: smooth with compact support, and `φ G = u₀` for `v > 0`. -/
lemma isGen_oddW_mul {u₀ : ℝ → ℂ} (hu : Vcls u₀) : IsGen (fun v => ((oddW v : ℝ) : ℂ) * u₀ v) := by
  obtain ⟨hs, R, hR⟩ := hu
  have hzero : ∀ y : ℝ, y < -1 / 2 → oddW y = 0 := fun y hy => by
    simp only [oddW]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  refine ⟨contDiff_iff_contDiffAt.2 fun v => ?_, ?_⟩
  · by_cases hv : -1 < v
    · exact ((Complex.ofRealCLM.contDiff.comp contDiff_oddW).contDiffAt).mul
        (hs.contDiffAt (Ioi_mem_nhds hv))
    · have hev : (fun v => ((oddW v : ℝ) : ℂ) * u₀ v) =ᶠ[nhds v] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds (show v < -1 / 2 by linarith)] with y hy
        simp [hzero y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine HasCompactSupport.intro (isCompact_Icc (a := -1 / 2) (b := |R|)) fun v hv => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hv
    rcases hv with h | h
    · simp [hzero v h]
    · simp [hR v (lt_of_le_of_lt (le_abs_self R) h)]

lemma phiG_oddW_mul (u₀ : ℝ → ℂ) {v : ℝ} (hv : 0 < v) :
    phiG (fun v => ((oddW v : ℝ) : ℂ) * u₀ v) v = u₀ v := by
  have hs : Real.sqrt (2 * (1 + v)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hsC : ((Real.sqrt (2 * (1 + v)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  simp only [phiG, oddW_of_nonneg hv.le]
  push_cast
  field_simp

/-- **Surjectivity of the same-sign chain**: every test function of `(0, ∞)` is the profile of a same-sign block
of some generator. -/
theorem exists_sameProf_eq (j k : ℕ) {H : ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hsub : tsupport H ⊆ Ioi 0) : ∃ G : ℝ → ℂ, IsGen G ∧ ∀ ξ : ℝ, 0 < ξ → sameProf G j k ξ = H ξ := by
  have hw := vcls_wOf (j + k + 1) hH hc hsub
  obtain ⟨u₁, hu₁, h₁⟩ := exists_iterate_eq (1 / 2 + k) j hw
  obtain ⟨u₀, hu₀, h₀⟩ := exists_iterate_eq (1 / 2) (k + 1) hu₁
  have hG := isGen_oddW_mul hu₀
  refine ⟨_, hG, fun ξ hξ => ?_⟩
  have e1 : ∀ v : ℝ, 0 < v → (uStep (1 / 2))^[k + 1] (phiG fun v => ((oddW v : ℝ) : ℂ) * u₀ v) v =
      (uStep (1 / 2))^[k + 1] u₀ v :=
    iterate_uStep_congr _ (fun v hv => phiG_oddW_mul u₀ hv) (k + 1)
  have e2 : ∀ v : ℝ, 0 < v → sameU (fun v => ((oddW v : ℝ) : ℂ) * u₀ v) j k v =
      (uStep (1 / 2 + k))^[j] ((uStep (1 / 2))^[k + 1] u₀) v :=
    iterate_uStep_congr _ e1 j
  have e3 : ∀ v : ℝ, -1 < v → (uStep (1 / 2 + k))^[j] ((uStep (1 / 2))^[k + 1] u₀) v =
      (uStep (1 / 2 + k))^[j] u₁ v := iterate_uStep_congr _ (fun v hv => h₀ v hv) j
  have hcosh : 0 < Real.cosh ξ := Real.cosh_pos ξ
  rw [sameProf_eq_cf hG j k ξ hξ]
  simp only [cf]
  rw [e2 _ hcosh, e3 _ (by linarith), h₁ _ (by linarith)]
  exact cf_wOf (j + k + 1) H hξ

end Lightlike.Lorentz.SL2ROddPlancherel
