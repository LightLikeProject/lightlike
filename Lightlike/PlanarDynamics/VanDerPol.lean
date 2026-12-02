import Lightlike.PlanarDynamics.PoincareBendixson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The van der Pol oscillator has a limit cycle

The van der Pol oscillator `ẍ − μ (1 − x²) ẋ + x = 0` is the planar system `ẋ = y`, `ẏ = μ (1 − x²) y − x`
(`vanDerPol μ`). For every `μ > 0` it has a **limit cycle** (`vanDerPol_limit_cycle`) in the sense of Perko,
*Differential Equations and Dynamical Systems*, §3.7: a non-constant periodic solution whose orbit is the ω-limit set of
a solution through a point outside that orbit.

The proof applies the Poincaré–Bendixson theorem (`poincare_bendixson`) to a solution `γ` from a point far out, with two
barriers.

* **Outer barrier.** In the Liénard coordinates `u = x`, `v = y + F(x)`, `F(x) = μ (x³/3 − x)`, the function
  `W = (u² + v²)/2 − μ⁻¹ v arctan u` (`vdpW`) decreases along solutions wherever it is large
  (`exists_vdpW_deriv_neg`): its derivative is at most `−(5μ/18) u⁴ + (2μ/3 + 1/μ) u² + 1/μ + μ/2 − v²/(2μ (1 + u²))`.
  So a solution stays in `{W ≤ W(γ 0)}`, which is bounded (`exists_norm_le_of_vdpW_le`), and exists for all time.
* **Inner barrier.** `V = x² + y²` has derivative `2μ (1 − x²) y² ≥ 0` while `V < 1`, so the solution keeps away from
  the origin, the only equilibrium.

The starting point is not on the cycle: `W` decreases strictly along the cycle through it, while the cycle lies in
`{W ≤ W(γ 0)}`.
-/

open Set Filter Topology Metric

namespace Lightlike.PlanarDynamics

/-- The **van der Pol field** `(x, y) ↦ (y, μ (1 − x²) y − x)`. -/
def vanDerPol (μ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, μ * (1 - p.1 ^ 2) * p.2 - p.1)

lemma contDiff_vanDerPol (μ : ℝ) : ContDiff ℝ 1 (vanDerPol μ) := by
  unfold vanDerPol; fun_prop

lemma vanDerPol_eq_zero {μ : ℝ} {p : ℝ × ℝ} (h : vanDerPol μ p = 0) : p = 0 := by
  simp only [vanDerPol, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, mul_zero, zero_sub, neg_eq_zero] at h2
  exact Prod.ext h2 h1

/-! ### A barrier lemma -/

/-- **A barrier**: if `w` starts at most `M` and cannot increase while it lies in `(M, c)`, then `w` stays at most `M`
on `[0, ∞)`. -/
lemma le_of_deriv_nonpos_of_mem {w w' : ℝ → ℝ} {M c : ℝ} (hw : ∀ t, 0 ≤ t → HasDerivAt w (w' t) t)
    (h0 : w 0 ≤ M) (hMc : M < c) (hneg : ∀ t, 0 < t → M < w t → w t < c → w' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    w t ≤ M := by
  by_contra hlt
  push Not at hlt
  set c' := min (w t) c
  have hc' : M < c' := lt_min hlt hMc
  have hcont : ContinuousOn w (Icc 0 t) := fun u hu => (hw u hu.1).continuousAt.continuousWithinAt
  -- the first time `w` reaches `c'`
  set T := Icc 0 t ∩ w ⁻¹' Ici c'
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hTne : T.Nonempty := ⟨t, ⟨ht, le_rfl⟩, show c' ≤ w t from min_le_left _ _⟩
  set t₂ := sInf T
  have ht₂ : t₂ ∈ T := hTc.sInf_mem hTne
  have hwt₂ : c' ≤ w t₂ := ht₂.2
  have hbelow : ∀ u ∈ Icc 0 t, u < t₂ → w u < c' := fun u hu hut => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hTc.bddBelow ⟨hu, h⟩) (not_le.2 hut)
  -- the last time before `t₂` with `w ≤ M`
  have hcont₂ : ContinuousOn w (Icc 0 t₂) := hcont.mono (Icc_subset_Icc le_rfl ht₂.1.2)
  set S := Icc 0 t₂ ∩ w ⁻¹' Iic M
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hcont₂.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht₂.1.1⟩, h0⟩
  set s := sSup S
  have hs : s ∈ S := hSc.sSup_mem hSne
  have hws : w s ≤ M := hs.2
  have habove : ∀ u ∈ Icc 0 t₂, s < u → M < w u := fun u hu hsu => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hSc.bddAbove ⟨hu, h⟩) (not_le.2 hsu)
  have hst : s < t₂ := lt_of_le_of_ne hs.1.2 fun h => by rw [h] at hws; linarith
  have hanti : AntitoneOn w (Icc s t₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Icc s t₂)
      (hcont₂.mono (Icc_subset_Icc hs.1.1 le_rfl)) (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Icc] at hu
      exact (hw u (by linarith [hs.1.1, hu.1])).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu' : u ∈ Icc 0 t₂ := ⟨by linarith [hs.1.1, hu.1], hu.2.le⟩
      exact hneg u (by linarith [hs.1.1, hu.1]) (habove u hu' hu.1)
        (lt_of_lt_of_le (hbelow u ⟨hu'.1, hu'.2.trans ht₂.1.2⟩ hu.2) (min_le_right _ _))
  have := hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  linarith

/-! ### The Liénard function -/

/-- The Liénard term `F(x) = μ (x³/3 − x)`. -/
noncomputable def vdpF (μ x : ℝ) : ℝ := μ * (x ^ 3 / 3 - x)

/-- The **Liénard function** `W = (u² + v²)/2 − μ⁻¹ v arctan u`, `u = x`, `v = y + F(x)`. -/
noncomputable def vdpW (μ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + (p.2 + vdpF μ p.1) ^ 2) / 2 - μ⁻¹ * ((p.2 + vdpF μ p.1) * Real.arctan p.1)

/-- The derivative of `vdpW` at `p` in the direction `q`. -/
noncomputable def vdpWD (μ : ℝ) (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.1 + (p.2 + vdpF μ p.1) * (q.2 + μ * (p.1 ^ 2 - 1) * q.1) -
    μ⁻¹ * ((q.2 + μ * (p.1 ^ 2 - 1) * q.1) * Real.arctan p.1 + (p.2 + vdpF μ p.1) * (q.1 / (1 + p.1 ^ 2)))

lemma hasDerivAt_fst_comp {η : ℝ → ℝ × ℝ} {q : ℝ × ℝ} {t : ℝ} (hη : HasDerivAt η q t) :
    HasDerivAt (fun s => (η s).1) q.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hη

lemma hasDerivAt_snd_comp {η : ℝ → ℝ × ℝ} {q : ℝ × ℝ} {t : ℝ} (hη : HasDerivAt η q t) :
    HasDerivAt (fun s => (η s).2) q.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hη

lemma hasDerivAt_vdpW (μ : ℝ) {η : ℝ → ℝ × ℝ} {q : ℝ × ℝ} {t : ℝ} (hη : HasDerivAt η q t) :
    HasDerivAt (fun s => vdpW μ (η s)) (vdpWD μ (η t) q) t := by
  have h1 := hasDerivAt_fst_comp hη
  have h2 := hasDerivAt_snd_comp hη
  have hF : HasDerivAt (fun s => vdpF μ (η s).1) (μ * ((η t).1 ^ 2 - 1) * q.1) t := by
    have := (((h1.pow 3).div_const 3).sub h1).const_mul μ
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [vdpF, Pi.pow_apply, Pi.sub_apply]
    · push_cast; ring
  have hv := h2.add hF
  have hA : HasDerivAt (fun s => Real.arctan (η s).1) (1 / (1 + (η t).1 ^ 2) * q.1) t := h1.arctan
  have := (((h1.pow 2).add (hv.pow 2)).div_const 2).sub ((hv.mul hA).const_mul μ⁻¹)
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [vdpW, Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  · simp only [vdpWD, Pi.add_apply]; push_cast; ring

lemma vdpWD_vanDerPol (μ : ℝ) (p : ℝ × ℝ) :
    vdpWD μ p (vanDerPol μ p) = -(p.1 * vdpF μ p.1) + μ⁻¹ * (p.1 * Real.arctan p.1) -
      μ⁻¹ * ((p.2 + vdpF μ p.1) * (p.2 + vdpF μ p.1 - vdpF μ p.1)) / (1 + p.1 ^ 2) := by
  simp only [vdpWD, vanDerPol, vdpF]; ring

lemma abs_arctan_le_two (x : ℝ) : |Real.arctan x| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x, Real.pi_le_four]

/-- **The derivative bound of the Liénard function along the van der Pol field.** -/
lemma vdpWD_le {μ : ℝ} (hμ : 0 < μ) (x v : ℝ) :
    -(x * vdpF μ x) + μ⁻¹ * (x * Real.arctan x) - μ⁻¹ * (v * (v - vdpF μ x)) / (1 + x ^ 2) ≤
      -(5 * μ / 18) * (x ^ 2) ^ 2 + (2 * μ / 3 + μ⁻¹) * x ^ 2 + (μ⁻¹ + μ / 2) - v ^ 2 / (2 * μ * (1 + x ^ 2)) := by
  set F := vdpF μ x with hFdef
  set d := 1 + x ^ 2 with hd
  have hd0 : 0 < d := by positivity
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have e1 : -(x * F) + μ⁻¹ * (x * Real.arctan x) - μ⁻¹ * (v * (v - F)) / d =
      -μ * ((x ^ 2) ^ 2 / 3 - x ^ 2) + μ⁻¹ * (x * Real.arctan x) - μ⁻¹ * (v ^ 2 / d) + μ⁻¹ * (v * F / d) := by
    simp only [hFdef, vdpF]; ring
  have h2 : x * Real.arctan x ≤ x ^ 2 + 1 := by
    have := abs_arctan_le_two x
    calc x * Real.arctan x ≤ |x * Real.arctan x| := le_abs_self _
      _ = |x| * |Real.arctan x| := abs_mul _ _
      _ ≤ |x| * 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h3 : v * F / d ≤ v ^ 2 / d / 2 + F ^ 2 / d / 2 := by
    rw [div_div, div_div, ← add_div, div_le_div_iff₀ hd0 (by positivity)]
    nlinarith [mul_nonneg hd0.le (sq_nonneg (v - F))]
  have h4 : F ^ 2 / d ≤ μ ^ 2 * (x ^ 2 / 3 - 1) ^ 2 := by
    rw [div_le_iff₀ hd0]
    have : F ^ 2 = μ ^ 2 * (x ^ 2 / 3 - 1) ^ 2 * x ^ 2 := by simp only [hFdef, vdpF]; ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg μ) (sq_nonneg (x ^ 2 / 3 - 1))]
  have b2 := mul_le_mul_of_nonneg_left h2 hμi
  have b3 := mul_le_mul_of_nonneg_left h3 hμi
  have b4 := mul_le_mul_of_nonneg_left h4 hμi
  have e2 : μ⁻¹ * (μ ^ 2 * (x ^ 2 / 3 - 1) ^ 2) = μ * (x ^ 2 / 3 - 1) ^ 2 := by
    field_simp
  have e3 : v ^ 2 / (2 * μ * d) = μ⁻¹ * (v ^ 2 / d) / 2 := by field_simp
  rw [e1, e3]
  have e4 : μ⁻¹ * (v ^ 2 / d / 2 + F ^ 2 / d / 2) = μ⁻¹ * (v ^ 2 / d) / 2 + μ⁻¹ * (F ^ 2 / d) / 2 := by ring
  rw [e4] at b3
  rw [e2] at b4
  nlinarith [b2, b3, b4]

/-- **The Liénard function decreases where it is large**: there is `R ≥ 0` such that `vdpW μ p > R` implies a
negative derivative of `vdpW μ` along the van der Pol field at `p`. -/
theorem exists_vdpW_deriv_neg {μ : ℝ} (hμ : 0 < μ) :
    ∃ R, 0 ≤ R ∧ ∀ p : ℝ × ℝ, R < vdpW μ p → vdpWD μ p (vanDerPol μ p) < 0 := by
  set A := 5 * μ / 18
  set B := 2 * μ / 3 + μ⁻¹
  set C := μ⁻¹ + μ / 2
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  set a₁ := max 1 ((B + C + 1) / A)
  have ha₁ : 1 ≤ a₁ := le_max_left _ _
  have ha₁' : B + C + 1 ≤ A * a₁ := by
    have := le_max_right 1 ((B + C + 1) / A)
    rw [div_le_iff₀ hA] at this; linarith
  set K := C + B * a₁
  have hK : 0 ≤ K := by positivity
  set V₁ := 2 * μ * (1 + a₁) * (K + 1)
  have hV₁ : 0 ≤ V₁ := by positivity
  set R := (a₁ + V₁) / 2 + 2 * μ⁻¹ * (V₁ + 1)
  refine ⟨R, by positivity, fun p hp => ?_⟩
  rw [vdpWD_vanDerPol]
  set x := p.1
  set v := p.2 + vdpF μ p.1
  refine lt_of_le_of_lt (vdpWD_le hμ x v) ?_
  rw [show -(5 * μ / 18) = -A from rfl, show 2 * μ / 3 + μ⁻¹ = B from rfl, show μ⁻¹ + μ / 2 = C from rfl]
  set a := x ^ 2
  have ha : 0 ≤ a := sq_nonneg x
  have hq : 0 ≤ v ^ 2 / (2 * μ * (1 + a)) := by positivity
  rcases le_or_gt a₁ a with h | h
  · -- far out in `x`: the quartic term wins
    have ha1 : 1 ≤ a := ha₁.trans h
    have h1 : (B + C + 1) * a ≤ A * a ^ 2 := by
      have := mul_le_mul_of_nonneg_left (ha₁'.trans (mul_le_mul_of_nonneg_left h hA.le)) ha
      nlinarith
    have h2 : C ≤ C * a := le_mul_of_one_le_right hC ha1
    nlinarith
  · -- bounded `x`: then `v` is large, since `W` is large
    have hv : V₁ < v ^ 2 := by
      by_contra hv
      push Not at hv
      have habs : |v| ≤ V₁ + 1 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1), abs_nonneg v]
      have hvA : -(2 * (V₁ + 1)) ≤ v * Real.arctan x := by
        have : |v * Real.arctan x| ≤ 2 * (V₁ + 1) := by
          rw [abs_mul]; nlinarith [abs_arctan_le_two x, abs_nonneg v, abs_nonneg (Real.arctan x)]
        exact (abs_le.1 this).1
      have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
      have h3 := mul_le_mul_of_nonneg_left hvA hμi
      have hW : vdpW μ p = (a + v ^ 2) / 2 - μ⁻¹ * (v * Real.arctan x) := rfl
      have hRe : R = (a₁ + V₁) / 2 + 2 * μ⁻¹ * (V₁ + 1) := rfl
      nlinarith
    have hden : v ^ 2 / (2 * μ * (1 + a₁)) ≤ v ^ 2 / (2 * μ * (1 + a)) :=
      div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by nlinarith)
    have hbig : K + 1 < v ^ 2 / (2 * μ * (1 + a₁)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hVe : V₁ = 2 * μ * (1 + a₁) * (K + 1) := rfl
      nlinarith
    have hquad : -A * a ^ 2 + B * a + C ≤ K := by
      have : B * a ≤ B * a₁ := mul_le_mul_of_nonneg_left h.le hB
      have hKe : K = C + B * a₁ := rfl
      nlinarith [sq_nonneg a, hA.le]
    linarith

/-- **Sublevel sets of the Liénard function are bounded.** -/
theorem exists_norm_le_of_vdpW_le {μ : ℝ} (hμ : 0 < μ) (m : ℝ) :
    ∃ r, ∀ p : ℝ × ℝ, vdpW μ p ≤ m → ‖p‖ ≤ r := by
  set S := |m| + 4 * μ⁻¹ ^ 2
  set X := 2 * S + 1
  refine ⟨X + (4 * S + 1) + μ * (X ^ 3 + X), fun p hp => ?_⟩
  set x := p.1
  set v := p.2 + vdpF μ p.1
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have harc := abs_arctan_le_two x
  have hva : |v * Real.arctan x| ≤ 2 * |v| := by
    rw [abs_mul]; nlinarith [abs_nonneg v]
  have hW : (x ^ 2 + v ^ 2) / 2 ≤ m + μ⁻¹ * (2 * |v|) := by
    have : -(μ⁻¹ * (v * Real.arctan x)) ≥ -(μ⁻¹ * (2 * |v|)) := by
      rw [ge_iff_le, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hva) hμi
    have : vdpW μ p = (x ^ 2 + v ^ 2) / 2 - μ⁻¹ * (v * Real.arctan x) := rfl
    linarith
  have hyoung : μ⁻¹ * (2 * |v|) ≤ v ^ 2 / 4 + 4 * μ⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (|v| / 2 - 2 * μ⁻¹), sq_abs v]
  have hm : m ≤ |m| := le_abs_self m
  have hx2 : x ^ 2 ≤ 2 * S := by nlinarith [sq_nonneg v]
  have hv2 : v ^ 2 ≤ 4 * S := by nlinarith [sq_nonneg x]
  have hx : |x| ≤ X := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have hv : |v| ≤ 4 * S + 1 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
  have hF : |vdpF μ x| ≤ μ * (X ^ 3 + X) := by
    simp only [vdpF]
    rw [abs_mul, abs_of_pos hμ]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    have hx3 : |x| ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
    calc |x ^ 3 / 3 - x| ≤ |x ^ 3 / 3| + |x| := abs_sub _ _
      _ = |x| ^ 3 / 3 + |x| := by rw [abs_div, abs_pow]; norm_num
      _ ≤ X ^ 3 + X := by nlinarith [pow_nonneg (abs_nonneg x) 3]
  have hy : |p.2| ≤ 4 * S + 1 + μ * (X ^ 3 + X) := by
    have : p.2 = v - vdpF μ x := by simp only [v, x]; ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add hv hF)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le (by nlinarith [abs_nonneg p.2, pow_nonneg (abs_nonneg x) 3]) ?_
  have : 0 ≤ X := by positivity
  linarith

/-! ### The limit cycle -/

/-- **The van der Pol oscillator has a limit cycle.** For every `μ > 0` there are a non-constant periodic solution `η`
of `ẋ = y`, `ẏ = μ (1 − x²) y − x` on the whole line and a forward solution `γ` with `γ 0` off the orbit of `η` whose
ω-limit set is that orbit. -/
theorem vanDerPol_limit_cycle {μ : ℝ} (hμ : 0 < μ) :
    ∃ η γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt η (vanDerPol μ (η t)) t) ∧ (∃ P > 0, Function.Periodic η P) ∧
      (∀ c, ∃ t, η t ≠ c) ∧ IsForwardSolution (vanDerPol μ) γ ∧ γ 0 ∉ range η ∧ omegaSet γ = range η := by
  set f := vanDerPol μ
  have hf : ContDiff ℝ 1 f := contDiff_vanDerPol μ
  obtain ⟨R, hR0, hR⟩ := exists_vdpW_deriv_neg hμ
  -- the starting point `(0, 2R + 2)`, with `W > R`
  set p₀ : ℝ × ℝ := (0, 2 * R + 2)
  have hWp₀ : vdpW μ p₀ = (2 * R + 2) ^ 2 / 2 := by
    simp [vdpW, vdpF, p₀]
  set M := vdpW μ p₀
  have hRM : R < M := by rw [hWp₀]; nlinarith
  -- a cut-off field equal to `f` on a ball containing `{W ≤ M + 1}`
  obtain ⟨r, hr⟩ := exists_norm_le_of_vdpW_le hμ (M + 1)
  obtain ⟨g, Kg, Lg, hK, hL, hgf⟩ := exists_cutoff hf r
  obtain ⟨γ, hγ0, hγg⟩ := exists_global_solution hK hL p₀
  have hgf' : ∀ p, vdpW μ p ≤ M + 1 → g p = f p := fun p hp =>
    hgf p (mem_closedBall_zero_iff.2 (hr p hp))
  -- the outer barrier: `W ∘ γ ≤ M`
  have hWγ : ∀ t, 0 ≤ t → vdpW μ (γ t) ≤ M := by
    intro t ht
    refine le_of_deriv_nonpos_of_mem (w := fun s => vdpW μ (γ s)) (w' := fun s => vdpWD μ (γ s) (g (γ s)))
      (c := M + 1) (fun s _ => hasDerivAt_vdpW μ (hγg s)) (by simp only [hγ0]; exact le_rfl) (by linarith)
      (fun s _ hs1 hs2 => ?_) ht
    rw [hgf' _ hs2.le]
    exact (hR _ (lt_trans hRM hs1)).le
  have hγf : ∀ t, 0 ≤ t → HasDerivAt γ (f (γ t)) t := fun t ht => by
    rw [← hgf' _ ((hWγ t ht).trans (by linarith))]; exact hγg t
  have hγ : IsForwardSolution f γ :=
    ⟨fun t _ => (hγg t).continuousAt.continuousWithinAt, fun t ht => hγf t ht.le⟩
  have hsubW : γ '' Ici 0 ⊆ {p | vdpW μ p ≤ M} := by rintro _ ⟨t, ht, rfl⟩; exact hWγ t ht
  have hWcont : Continuous (vdpW μ) := by unfold vdpW vdpF; fun_prop
  have hωW : omegaSet γ ⊆ {p | vdpW μ p ≤ M} :=
    omegaSet_subset_closure.trans ((isClosed_le hWcont continuous_const).closure_subset_iff.2 hsubW)
  have hb : Bornology.IsBounded (γ '' Ici 0) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := r)).subset ?_
    intro p hp
    exact mem_closedBall_zero_iff.2 (hr p ((hsubW hp).trans (by linarith)))
  -- the inner barrier: `V ∘ γ ≥ c`
  set V : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
  have hVp₀ : 0 < V p₀ := by simp only [V, p₀]; positivity
  set c := min (V p₀) (1 / 2)
  have hc : 0 < c := lt_min hVp₀ (by norm_num)
  have hVγ : ∀ t, 0 ≤ t → c ≤ V (γ t) := by
    intro t ht
    have hder : ∀ s, 0 ≤ s → HasDerivAt (fun s => -V (γ s)) (-(2 * μ * (1 - (γ s).1 ^ 2) * (γ s).2 ^ 2)) s := by
      intro s hs
      have h1 := hasDerivAt_fst_comp (hγf s hs)
      have h2 := hasDerivAt_snd_comp (hγf s hs)
      have := ((h1.pow 2).add (h2.pow 2)).neg
      convert this using 1
      simp only [f, vanDerPol]; push_cast; ring
    have := le_of_deriv_nonpos_of_mem (w := fun s => -V (γ s)) (M := -c) (c := 0) hder
      (by simp only [hγ0]; exact neg_le_neg (min_le_left _ _)) (by linarith) (fun s _ hs1 _ => ?_) ht
    · linarith
    · have hx : (γ s).1 ^ 2 ≤ 1 := by
        have : V (γ s) < c := by linarith
        have : V (γ s) < 1 / 2 := lt_of_lt_of_le this (min_le_right _ _)
        simp only [V] at this; nlinarith [sq_nonneg (γ s).2]
      have : 0 ≤ 2 * μ * (1 - (γ s).1 ^ 2) * (γ s).2 ^ 2 := by
        have := sq_nonneg (γ s).2
        have : 0 ≤ 1 - (γ s).1 ^ 2 := by linarith
        positivity
      linarith
  have hVcont : Continuous V := by fun_prop
  have hωV : omegaSet γ ⊆ {p | c ≤ V p} :=
    omegaSet_subset_closure.trans ((isClosed_le continuous_const hVcont).closure_subset_iff.2
      (by rintro _ ⟨t, ht, rfl⟩; exact hVγ t ht))
  have hreg : ∀ x ∈ omegaSet γ, f x ≠ 0 := by
    intro x hx h0
    have h0' := vanDerPol_eq_zero h0
    have := hωV hx
    simp only [mem_ofPred_eq, V, h0', Prod.fst_zero, Prod.snd_zero] at this
    norm_num at this; linarith
  obtain ⟨η, hη, hper, hnc, hrange, -⟩ := poincare_bendixson hf hγ hb hreg
  refine ⟨η, γ, hη, hper, hnc, hγ, fun ⟨t₀, ht₀⟩ => ?_, hrange.symm⟩
  -- `W` decreases strictly along the cycle at `γ 0`, but the cycle lies in `{W ≤ W (γ 0)}`
  have hd : HasDerivAt (fun s => vdpW μ (η s)) (vdpWD μ (η t₀) (f (η t₀))) t₀ := hasDerivAt_vdpW μ (hη t₀)
  rw [ht₀, hγ0] at hd
  have hneg := hR p₀ hRM
  -- just before `t₀`, `W` is larger than at `t₀`
  have hlt : ∀ᶠ s in 𝓝[<] t₀, vdpW μ p₀ < vdpW μ (η s) := by
    have hlim := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono t₀ fun s (hs : s < t₀) => ne_of_lt hs)
    filter_upwards [hlim.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with s hs hs'
    rw [slope_def_field, ht₀, hγ0] at hs
    have hst : s - t₀ < 0 := sub_neg.2 hs'
    rw [div_neg_iff] at hs
    rcases hs with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
  obtain ⟨s, hs⟩ := hlt.exists
  have := hωW (hrange ▸ ⟨s, rfl⟩ : η s ∈ omegaSet γ)
  simp only [mem_ofPred_eq] at this
  linarith

/-! ### Trust control: an equilibrium in the ω-limit set -/

/-- **The no-equilibrium hypothesis of `poincare_bendixson` is needed**: for `ẋ = −x` the solution `(e^{−t}, 0)` is a
bounded forward solution whose ω-limit set is the equilibrium `{0}`, and no non-constant curve has that ω-limit set as
its range, so the conclusion of the theorem fails. -/
theorem poincare_bendixson_fails_with_equilibrium :
    IsForwardSolution (fun x : ℝ × ℝ => -x) (fun t => (Real.exp (-t), 0)) ∧
      Bornology.IsBounded ((fun t : ℝ => ((Real.exp (-t), 0) : ℝ × ℝ)) '' Ici 0) ∧
      omegaSet (fun t => ((Real.exp (-t), 0) : ℝ × ℝ)) = {0} ∧
      ¬ ∃ η : ℝ → ℝ × ℝ, (∀ c, ∃ t, η t ≠ c) ∧ range η = omegaSet (fun t => ((Real.exp (-t), 0) : ℝ × ℝ)) := by
  set γ : ℝ → ℝ × ℝ := fun t => (Real.exp (-t), 0)
  have hder : ∀ t, HasDerivAt γ (-(γ t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_neg t).exp.congr_deriv (by ring)
    have := h1.prodMk (hasDerivAt_const t (0 : ℝ))
    simpa [γ] using this
  have hlim : Tendsto γ atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl]; exact this
  have hω : omegaSet γ = {0} := by
    ext q
    rw [mem_singleton_iff, mem_omegaSet]
    constructor
    · intro hq
      refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds (0 : ℝ × ℝ) (half_pos hε)))
      obtain ⟨t, ht, hd⟩ := hq (max N 0) (le_max_right _ _) (ε / 2) (half_pos hε)
      have h1 := mem_ball.1 (hN t ((le_max_left _ _).trans ht))
      calc dist q 0 ≤ dist q (γ t) + dist (γ t) 0 := dist_triangle _ _ _
        _ ≤ ε / 2 + ε / 2 := by rw [dist_comm] at hd; linarith
        _ = 0 + ε := by ring
    · rintro rfl T _ ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ball_mem_nhds (0 : ℝ × ℝ) hε))
      exact ⟨max T N, le_max_left _ _, mem_ball.1 (hN _ (le_max_right _ _))⟩
  refine ⟨⟨fun t _ => (hder t).continuousAt.continuousWithinAt, fun t _ => hder t⟩, ?_, hω, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    show max ‖Real.exp (-t)‖ ‖(0 : ℝ)‖ ≤ 1
    rw [norm_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact max_le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) zero_le_one
  · rintro ⟨η, hnc, hr⟩
    obtain ⟨t, ht⟩ := hnc 0
    have : η t ∈ omegaSet γ := hr ▸ mem_range_self t
    rw [hω] at this
    exact ht this

end Lightlike.PlanarDynamics
