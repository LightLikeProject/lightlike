import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddProfile
import Lightlike.Lorentz.SL2ROddPlancherel.OddStep
import Lightlike.Lorentz.SL2ROddPlancherel.OddClaims
import Lightlike.Lorentz.SL2RPlancherel.Linearity

/-!
# The induction step of the norm claims

`ClaimGen P W` is the norm identity of the block of the profile map `P` with the weight `W` (`OppClaim`, `SameClaim` are
instances).  For a good profile map of type `(a, r)`, the raising step multiplies the weight by `(a + 1/2)² + ρ²`
(`claimGen_step`): the step identity `∫|ladUp f|² sinh = Re ∫ f conj (C f + a (a + 1) f) sinh`
(`step_interval_identity`), the Casimir relation `C (P G) = - P (Qodd G)`, the polarisation of the claim for the pair
`(G, a(a+1) G - Qodd G)` and `ĥ[Qodd G] = -(1/4 + ρ²) ĥ[G]`.
-/

open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- The norm claim of a block with profile map `P` and spectral weight `W`. -/
def ClaimGen (P : (ℝ → ℂ) → ℝ → ℂ) (W : ℝ → ℝ) : Prop := ∀ G : ℝ → ℂ, IsGen G →
  IntegrableOn (fun ρ : ℝ => rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2) (Ioi 0) ∧
    Real.pi ^ 2 * ∫ ξ in Ioi (0 : ℝ), ‖P G ξ‖ ^ 2 * Real.sinh ξ =
      (1 / 4 : ℝ) * ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2

lemma oppClaim_iff (s l : ℕ) :
    OppClaim s l ↔ ClaimGen (fun G => oppProf G s l) (fun ρ => Wn s ρ * Wn l ρ) := Iff.rfl

lemma sameClaim_iff (j k : ℕ) :
    SameClaim j k ↔ ClaimGen (fun G => sameProf G j k) (fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ) := Iff.rfl

lemma ClaimGen.negMap {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ} (h : ClaimGen P W) :
    ClaimGen (fun G ξ => -P G ξ) W := by
  intro G hG
  obtain ⟨i, e⟩ := h G hG
  refine ⟨i, ?_⟩
  simpa only [norm_neg] using e

/-- `ĥ` of an additive combination of generators. -/
lemma ftC_lin {g₁ g₂ : ℝ → ℂ} (h₁ : Continuous g₁) (c₁ : HasCompactSupport g₁) (h₂ : Continuous g₂)
    (c₂ : HasCompactSupport g₂) (c : ℂ) (z : ℂ) :
    ftC (g₁ + c • g₂) z = ftC g₁ z + c * ftC g₂ z := by
  have e : (g₁ + c • g₂) = fun t => g₁ t + c * g₂ t := by funext t; simp
  rw [e]
  unfold ftC
  have e2 : (fun t : ℝ => Complex.exp (z * (t : ℂ) * Complex.I) * (g₁ t + c * g₂ t)) =
      fun t : ℝ => Complex.exp (z * (t : ℂ) * Complex.I) * g₁ t +
        c * (Complex.exp (z * (t : ℂ) * Complex.I) * g₂ t) := by
    funext t; ring
  rw [e2, integral_add (integrable_exp_mul h₁ c₁ z) ((integrable_exp_mul h₂ c₂ z).const_mul c),
    integral_const_mul]

lemma oddHat_abel_lin {G₁ G₂ : ℝ → ℂ} (h₁ : IsGen G₁) (h₂ : IsGen G₂) (c : ℂ) (ρ : ℝ) :
    oddHat (abelTransform (G₁ + c • G₂)) ρ =
      oddHat (abelTransform G₁) ρ + c * oddHat (abelTransform G₂) ρ := by
  have a1 := contDiff_abelTransform G₁ h₁.1 h₁.2
  have a2 := contDiff_abelTransform G₂ h₂.1 h₂.2
  have k1 := hasCompactSupport_abelTransform G₁ h₁.2
  have k2 := hasCompactSupport_abelTransform G₂ h₂.2
  have e : abelTransform (G₁ + c • G₂) = abelTransform G₁ + c • abelTransform G₂ := by
    funext t
    have hc2 : Continuous (c • G₂) := (h₂.1.const_smul c).continuous
    have hk2 : HasCompactSupport (c • G₂) := h₂.2.comp_left (g := fun z : ℂ => c * z) (by simp)
    rw [abelTransform_add h₁.1.continuous h₁.2 hc2 hk2 t, abelTransform_smul]
    simp
  unfold oddHat
  rw [e, ftC_lin a1.continuous k1 a2.continuous k2, ftC_lin a1.continuous k1 a2.continuous k2]
  ring

lemma re_mul_conj_eq' (a b : ℂ) : (a * (starRingEnd ℂ) b).re = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma oddHat_abel_add {G H : ℝ → ℂ} (hG : IsGen G) (hH : IsGen H) (ρ : ℝ) :
    oddHat (abelTransform (G + H)) ρ = oddHat (abelTransform G) ρ + oddHat (abelTransform H) ρ := by
  have := oddHat_abel_lin hG hH 1 ρ
  simpa using this

/-- **Polarisation of a block claim**: the real parts of the pairings of two generators agree. -/
theorem pair_of_claimGen {P : (ℝ → ℂ) → ℝ → ℂ} {W : ℝ → ℝ}
    (hP : ∀ G H, IsGen G → IsGen H → ∀ ξ : ℝ, 0 < ξ → P (G + H) ξ = P G ξ + P H ξ)
    (hPint : ∀ G, IsGen G → IntegrableOn (fun ξ => ‖P G ξ‖ ^ 2 * Real.sinh ξ) (Ioi 0))
    (h : ClaimGen P W) {G H : ℝ → ℂ} (hG : IsGen G) (hH : IsGen H) :
    IntegrableOn (fun ρ : ℝ => rhoCothR ρ * W ρ *
        (oddHat (abelTransform G) ρ * (starRingEnd ℂ) (oddHat (abelTransform H) ρ)).re) (Ioi 0) ∧
      Real.pi ^ 2 * ∫ ξ in Ioi (0 : ℝ), (P G ξ * (starRingEnd ℂ) (P H ξ)).re * Real.sinh ξ =
        (1 / 4 : ℝ) * ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * W ρ *
          (oddHat (abelTransform G) ρ * (starRingEnd ℂ) (oddHat (abelTransform H) ρ)).re := by
  have hGH : IsGen (G + H) := isGen_add hG hH
  obtain ⟨iG, eG⟩ := h G hG
  obtain ⟨iH, eH⟩ := h H hH
  obtain ⟨iGH, eGH⟩ := h (G + H) hGH
  have pG := hPint G hG
  have pH := hPint H hH
  have pGH := hPint (G + H) hGH
  have hPe : ∀ ξ : ℝ, ξ ∈ Ioi (0 : ℝ) → ‖P (G + H) ξ‖ ^ 2 * Real.sinh ξ =
      ‖P G ξ + P H ξ‖ ^ 2 * Real.sinh ξ := fun ξ hξ => by rw [hP G H hG hH ξ hξ]
  have pGH' : IntegrableOn (fun ξ => ‖P G ξ + P H ξ‖ ^ 2 * Real.sinh ξ) (Ioi 0) :=
    pGH.congr_fun hPe measurableSet_Ioi
  have eGH' : ∫ ξ in Ioi (0 : ℝ), ‖P (G + H) ξ‖ ^ 2 * Real.sinh ξ =
      ∫ ξ in Ioi (0 : ℝ), ‖P G ξ + P H ξ‖ ^ 2 * Real.sinh ξ :=
    setIntegral_congr_fun measurableSet_Ioi hPe
  rw [eGH'] at eGH
  have hF : ∀ ρ : ℝ, oddHat (abelTransform (G + H)) ρ =
      oddHat (abelTransform G) ρ + oddHat (abelTransform H) ρ := fun ρ => oddHat_abel_add hG hH ρ
  simp only [hF] at iGH eGH
  have lhs : (fun ξ : ℝ => (P G ξ * (starRingEnd ℂ) (P H ξ)).re * Real.sinh ξ) =
      fun ξ => (‖P G ξ + P H ξ‖ ^ 2 * Real.sinh ξ - ‖P G ξ‖ ^ 2 * Real.sinh ξ -
        ‖P H ξ‖ ^ 2 * Real.sinh ξ) / 2 := by
    funext ξ; rw [re_mul_conj_eq']; ring
  have rhs : (fun ρ : ℝ => rhoCothR ρ * W ρ *
      (oddHat (abelTransform G) ρ * (starRingEnd ℂ) (oddHat (abelTransform H) ρ)).re) =
      fun ρ => (rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ + oddHat (abelTransform H) ρ‖ ^ 2 -
        rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2 -
        rhoCothR ρ * W ρ * ‖oddHat (abelTransform H) ρ‖ ^ 2) / 2 := by
    funext ρ; rw [re_mul_conj_eq']; ring
  have q1 : IntegrableOn (fun a => ‖P G a + P H a‖ ^ 2 * Real.sinh a - ‖P G a‖ ^ 2 * Real.sinh a) (Ioi 0) :=
    pGH'.sub pG
  have q2 : IntegrableOn (fun ρ : ℝ => rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ +
        oddHat (abelTransform H) ρ‖ ^ 2 - rhoCothR ρ * W ρ * ‖oddHat (abelTransform G) ρ‖ ^ 2) (Ioi 0) :=
    iGH.sub iG
  refine ⟨?_, ?_⟩
  · rw [rhs]
    exact (q2.sub iH).div_const 2
  · rw [lhs, rhs, integral_div, integral_div, integral_sub q1 pH, integral_sub pGH' pG, integral_sub q2 iH,
      integral_sub iGH iG]
    linear_combination (1 / 2 : ℝ) * eGH - (1 / 2 : ℝ) * eG - (1 / 2 : ℝ) * eH

/-- A closed form has an integrable `‖f‖² sinh` on `(0, ∞)`. -/
lemma integrableOn_closed {p : ℕ} {f : ℝ → ℂ} (h : Closed p f) :
    IntegrableOn (fun ξ : ℝ => ‖f ξ‖ ^ 2 * Real.sinh ξ) (Ioi 0) := by
  obtain ⟨F, hF, hFf, B, hB, hBl⟩ := closed_ext h
  have hc : Continuous fun ξ : ℝ => ‖F ξ‖ ^ 2 * Real.sinh ξ :=
    (hF.continuous.norm.pow 2).mul Real.continuous_sinh
  have h1 : IntegrableOn (fun ξ : ℝ => ‖F ξ‖ ^ 2 * Real.sinh ξ) (Ioc 0 B) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun ξ : ℝ => ‖F ξ‖ ^ 2 * Real.sinh ξ) (Ioi B) := by
    refine (integrableOn_zero (μ := volume) (s := Ioi B)).congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    simp [hBl ξ (le_of_lt hξ)]
  have h3 : IntegrableOn (fun ξ : ℝ => ‖F ξ‖ ^ 2 * Real.sinh ξ) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hB.le]
    exact h1.union h2
  exact h3.congr_fun (fun ξ hξ => by simp only [hFf ξ hξ]) measurableSet_Ioi

lemma GoodProf.zero {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p) {ξ : ℝ} (hξ : 0 < ξ) :
    P 0 ξ = 0 := by
  have h0 : IsGen (0 : ℝ → ℂ) := ⟨contDiff_const, HasCompactSupport.zero⟩
  have := h.lin 0 0 1 h0 h0 ξ hξ
  simp only [one_smul, add_zero, one_mul] at this
  linear_combination (-1 : ℂ) * this

lemma GoodProf.smul {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p) (c : ℂ) {G : ℝ → ℂ}
    (hG : IsGen G) {ξ : ℝ} (hξ : 0 < ξ) : P (c • G) ξ = c * P G ξ := by
  have h0 : IsGen (0 : ℝ → ℂ) := ⟨contDiff_const, HasCompactSupport.zero⟩
  have := h.lin 0 G c h0 hG ξ hξ
  rw [zero_add, h.zero hξ, zero_add] at this
  exact this

lemma ftC_smul' (c : ℂ) (g : ℝ → ℂ) (z : ℂ) : ftC (c • g) z = c * ftC g z := by
  unfold ftC
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma oddHat_abel_smul (c : ℂ) (G : ℝ → ℂ) (ρ : ℝ) :
    oddHat (abelTransform (c • G)) ρ = c * oddHat (abelTransform G) ρ := by
  have e : abelTransform (c • G) = c • abelTransform G := by
    funext t; rw [abelTransform_smul]; simp
  unfold oddHat
  rw [e, ftC_smul', ftC_smul']
  ring

/-- The interval integral of a function equal to `f` on `(0, B]` is the integral of `f` over `(0, ∞)`
when `f` vanishes beyond `B`. -/
lemma interval_eq_Ioi {f F : ℝ → ℝ} {B : ℝ} (hB : 0 < B) (hF : ∀ ξ : ℝ, 0 < ξ → F ξ = f ξ)
    (hBl : ∀ ξ : ℝ, B ≤ ξ → f ξ = 0) :
    ∫ ξ in (0 : ℝ)..B, F ξ = ∫ ξ in Ioi (0 : ℝ), f ξ := by
  rw [integral_Ioi_eq_interval hB hBl, intervalIntegral.integral_of_le hB.le,
    intervalIntegral.integral_of_le hB.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun ξ hξ => hF ξ hξ.1

lemma re_mul_conj_ofReal (z : ℂ) (x : ℝ) : (z * (starRingEnd ℂ) z * (x : ℂ)).re = ‖z‖ ^ 2 * x := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The norm of a raising step as a pairing**: for a good profile map `P` of type `(a, r)`,
`∫_{ξ>0} ‖ladUp a r (P G)‖² sinh = ∫_{ξ>0} Re (P G · conj (P H)) sinh` with `H = a(a+1) G - Qodd G`. -/
theorem step_norm_eq_pairing {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p p' : ℕ} (hP : GoodProf P a r p)
    (hP' : ∀ G, IsGen G → Closed p' (ladUp a r (P G))) {G : ℝ → ℂ} (hG : IsGen G) :
    ∫ ξ in Ioi (0 : ℝ), ‖ladUp a r (P G) ξ‖ ^ 2 * Real.sinh ξ =
      ∫ ξ in Ioi (0 : ℝ), (P G ξ * (starRingEnd ℂ) (P (((a * (a + 1) : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G) ξ)).re *
        Real.sinh ξ := by
  set c : ℝ := a * (a + 1) with hc
  have hQ := isGen_Qodd hG
  obtain ⟨F0, hF0, hF0e, B0, hB0, hB0l⟩ := closed_ext (hP.closed G hG)
  obtain ⟨F1, hF1, hF1e, B1, hB1, hB1l⟩ := closed_ext (hP' G hG)
  obtain ⟨FK, hFK, hFKe, BK, hBK, hBKl⟩ := closed_ext (hP.closed (Qodd G) hQ)
  set B : ℝ := max (max B0 B1) BK with hBdef
  have hBpos : 0 < B := lt_of_lt_of_le hB0 ((le_max_left B0 B1).trans (le_max_left _ _))
  have hB0B : B0 ≤ B := (le_max_left B0 B1).trans (le_max_left _ _)
  have hB1B : B1 ≤ B := (le_max_right B0 B1).trans (le_max_left _ _)
  have hBKB : BK ≤ B := le_max_right _ _
  -- the combination `H`
  have hH : ∀ ξ : ℝ, 0 < ξ → P (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G) ξ =
      ((c : ℝ) : ℂ) * P G ξ - P (Qodd G) ξ := by
    intro ξ hξ
    rw [hP.lin ((c : ℂ) • G) (Qodd G) (-1) (isGen_smul _ hG) hQ ξ hξ, hP.smul _ hG hξ]
    ring
  have s0 : ContDiffOn ℝ 2 F0 (Ioi 0) := (hF0.of_le (by norm_cast)).contDiffOn
  have s1 : ContDiffOn ℝ 1 F1 (Ioi 0) := (hF1.of_le (by norm_cast)).contDiffOn
  have hev : ∀ ξ : ℝ, 0 < ξ → F0 =ᶠ[nhds ξ] P G := fun ξ hξ =>
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hξ) (fun y hy => (hF0e y hy).symm)
  have hH1 : ∀ ξ : ℝ, 0 < ξ → ladUp a r F0 ξ = F1 ξ := fun ξ hξ => by
    rw [ladUp_congr a r (hev ξ hξ), hF1e ξ hξ]
  have hK : ∀ ξ : ℝ, 0 < ξ → radialCasimir a r F0 ξ = (fun ξ => -FK ξ) ξ := fun ξ hξ => by
    rw [radialCasimir_congr a r (hev ξ hξ), hP.cas G hG ξ hξ, hFKe ξ hξ]
  have key := step_interval_identity a r hBpos hF0.continuous hF1.continuous hFK.continuous.neg s0 s1 hH1 hK
    (fun ξ hξ => hB0l ξ (le_trans hB0B hξ))
  have key2 : ∫ ξ in (0 : ℝ)..B, F1 ξ * (starRingEnd ℂ) (F1 ξ) * (Real.sinh ξ : ℂ) =
      ∫ ξ in (0 : ℝ)..B, F0 ξ * (starRingEnd ℂ) ((fun ξ => -FK ξ) ξ + ((c : ℝ) : ℂ) * F0 ξ) *
        (Real.sinh ξ : ℂ) := key
  have key' := congrArg Complex.re key2
  have cont1 : Continuous fun ξ : ℝ => F1 ξ * (starRingEnd ℂ) (F1 ξ) * (Real.sinh ξ : ℂ) :=
    (hF1.continuous.mul (Complex.continuous_conj.comp hF1.continuous)).mul
      (Complex.continuous_ofReal.comp Real.continuous_sinh)
  have cont2 : Continuous fun ξ : ℝ => F0 ξ * (starRingEnd ℂ) ((fun ξ => -FK ξ) ξ +
      ((c : ℝ) : ℂ) * F0 ξ) * (Real.sinh ξ : ℂ) :=
    (hF0.continuous.mul (Complex.continuous_conj.comp (hFK.continuous.neg.add
      (continuous_const.mul hF0.continuous)))).mul (Complex.continuous_ofReal.comp Real.continuous_sinh)
  rw [re_intervalIntegral cont1 hBpos.le, re_intervalIntegral cont2 hBpos.le] at key'
  have L : ∫ ξ in (0 : ℝ)..B, (F1 ξ * (starRingEnd ℂ) (F1 ξ) * (Real.sinh ξ : ℂ)).re =
      ∫ ξ in Ioi (0 : ℝ), ‖ladUp a r (P G) ξ‖ ^ 2 * Real.sinh ξ := by
    simp_rw [re_mul_conj_ofReal]
    refine interval_eq_Ioi (f := fun ξ => ‖ladUp a r (P G) ξ‖ ^ 2 * Real.sinh ξ) hBpos
      (fun ξ hξ => by simp only [hF1e ξ hξ]) (fun ξ hξ => ?_)
    have hξ0 : 0 < ξ := lt_of_lt_of_le hBpos hξ
    simp [hF1e ξ hξ0, hB1l ξ (le_trans hB1B hξ)]
  have R : ∫ ξ in (0 : ℝ)..B, (F0 ξ * (starRingEnd ℂ) ((fun ξ => -FK ξ) ξ + ((c : ℝ) : ℂ) * F0 ξ) *
        (Real.sinh ξ : ℂ)).re =
      ∫ ξ in Ioi (0 : ℝ), (P G ξ * (starRingEnd ℂ) (P (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G) ξ)).re *
        Real.sinh ξ := by
    simp_rw [Complex.re_mul_ofReal]
    refine interval_eq_Ioi (f := fun ξ => (P G ξ * (starRingEnd ℂ)
      (P (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G) ξ)).re * Real.sinh ξ) hBpos (fun ξ hξ => ?_)
      (fun ξ hξ => ?_)
    · simp only [hH ξ hξ, ← hF0e ξ hξ, ← hFKe ξ hξ]
      congr 3
      rw [show -P (Qodd G) ξ + ((c : ℝ) : ℂ) * P G ξ = ((c : ℝ) : ℂ) * P G ξ - P (Qodd G) ξ by ring]
    · have hξ0 : 0 < ξ := lt_of_lt_of_le hBpos hξ
      have h0 : P G ξ = 0 := by rw [hF0e ξ hξ0]; exact hB0l ξ (le_trans hB0B hξ)
      simp [h0]
  rw [← L, ← R]
  exact key'

/-- **The induction step of the norm claims**: a raising step `ladUp a r` of a good profile map of type `(a, r)`
multiplies the spectral weight by `(a + 1/2)² + ρ²`. -/
theorem claimGen_step {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p p' : ℕ} (hP : GoodProf P a r p)
    (hP' : ∀ G, IsGen G → Closed p' (ladUp a r (P G))) {W : ℝ → ℝ} (hW : ClaimGen P W) :
    ClaimGen (fun G => ladUp a r (P G)) (fun ρ => W ρ * ((a + 1 / 2) ^ 2 + ρ ^ 2)) := by
  intro G hG
  set c : ℝ := a * (a + 1) with hc
  have hQ := isGen_Qodd hG
  have hH : IsGen (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G) :=
    isGen_add (isGen_smul _ hG) (isGen_smul _ hQ)
  have hadd : ∀ G H, IsGen G → IsGen H → ∀ ξ : ℝ, 0 < ξ → P (G + H) ξ = P G ξ + P H ξ := fun G H hG hH ξ hξ => by
    have := hP.lin G H 1 hG hH ξ hξ
    simpa using this
  obtain ⟨iP, eP⟩ := pair_of_claimGen hadd (fun G hG => integrableOn_closed (hP.closed G hG)) hW hG hH
  have hhat : ∀ ρ : ℝ, oddHat (abelTransform (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G)) ρ =
      (((c + 1 / 4 + ρ ^ 2 : ℝ)) : ℂ) * oddHat (abelTransform G) ρ := fun ρ => by
    rw [oddHat_abel_lin (isGen_smul _ hG) hQ (-1) ρ, oddHat_abel_smul, oddHat_abel_Qodd hG ρ]
    push_cast
    ring
  have hre : ∀ ρ : ℝ, (oddHat (abelTransform G) ρ *
      (starRingEnd ℂ) (oddHat (abelTransform (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G)) ρ)).re =
      (c + 1 / 4 + ρ ^ 2) * ‖oddHat (abelTransform G) ρ‖ ^ 2 := fun ρ => by
    rw [hhat ρ, map_mul, Complex.conj_ofReal]
    have : oddHat (abelTransform G) ρ * (((c + 1 / 4 + ρ ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ) (oddHat (abelTransform G) ρ)) =
        (((c + 1 / 4 + ρ ^ 2) * ‖oddHat (abelTransform G) ρ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [this, Complex.ofReal_re]
  have hfun : (fun ρ : ℝ => rhoCothR ρ * W ρ * (oddHat (abelTransform G) ρ *
      (starRingEnd ℂ) (oddHat (abelTransform (((c : ℝ) : ℂ) • G + (-1 : ℂ) • Qodd G)) ρ)).re) =
      fun ρ => rhoCothR ρ * (W ρ * ((a + 1 / 2) ^ 2 + ρ ^ 2)) * ‖oddHat (abelTransform G) ρ‖ ^ 2 := by
    funext ρ
    rw [hre ρ, hc]
    ring
  rw [hfun] at iP eP
  refine ⟨iP, ?_⟩
  show Real.pi ^ 2 * ∫ ξ in Ioi (0 : ℝ), ‖ladUp a r (P G) ξ‖ ^ 2 * Real.sinh ξ = _
  rw [step_norm_eq_pairing hP hP' hG]
  exact eP

end Lightlike.Lorentz.SL2ROddPlancherel
