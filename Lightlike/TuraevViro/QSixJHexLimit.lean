import Mathlib
import Lightlike.TuraevViro.QSixJGenericHex
import Lightlike.TuraevViro.QSixJLimit
import Lightlike.TuraevViro.QBiedenharnElliott

/-!
# The Kauffman–Lins coefficients near the root of unity

First layer of the limit `θ → π/r` of the generic-angle hexagon `hexagon_klCoef`. At `q = e^{iπ/r}` the quantum
factorials from `[r]!` on vanish (`qfac_qE_root`), so a theta net above the level vanishes (`thetaKL_root_eq_zero`) and,
with Lean's `x / 0 = 0`, so does every Kauffman–Lins coefficient with a triad above the level (`klCoef_root_eq_zero`).
Within the level the quantum factorials below `[r]!` do not vanish (`qfac_qE_root_ne`, `thetaKL_root_ne`) and the theta
net, the tetrahedral net and the Kauffman–Lins coefficient are continuous at `π/r` (`continuousAt_thetaKL_qE`,
`continuousAt_tetKL_qE`, `continuousAt_klCoef_qE`).

`hexagon_root_of_pairs`: if the generic-angle summands (`hexTerm`) whose middle triads are not within the level
(`InLevel`) sum to something tending to `0` as `θ → π/r`, the hexagon holds at `q = e^{iπ/r}` for the external triads
within the level (the generic identity near `π/r`, continuity of the right side and of the summands within the level,
and the vanishing of the summands above the level at the root). In real form (`hexTerm_eq_klK`) a generic summand is a
gauge independent of the middle channel times `klK · klK` times the twist eigenvalue (the gauges of the middle channel
cancel), the input of the pair cancellation; `decomp_klK` decomposes `klK` in powers of `η = [r]_θ` (`Decomp`).
-/

open Complex Finset Filter Topology

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- At the root of unity the quantum factorials from `[r]!` on vanish. -/
theorem qfac_qE_root {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) : qfac (qE (Real.pi / r)) n = 0 := by
  rw [qfac_qE]
  have h0 : qnG (Real.pi / r) r = 0 := by
    unfold qnG
    rw [show (r : ℝ) * (Real.pi / r) = Real.pi by field_simp, Real.sin_pi, zero_div]
  have : qfG (Real.pi / r) n = 0 := by
    unfold qfG
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (show r - 1 < n by omega)) (by rwa [show r - 1 + 1 = r by omega])
  rw [this, ofReal_zero]

/-- A theta net above the level vanishes at the root of unity. -/
theorem thetaKL_root_eq_zero {r a b c : ℕ} (hr : 2 ≤ r) (h : r ≤ (a + b + c) / 2 + 1) :
    thetaKL (qE (Real.pi / r)) a b c = 0 := by
  unfold thetaKL
  rw [qfac_qE_root hr h]
  simp

/-- **A Kauffman–Lins coefficient with a triad above the level vanishes at the root of unity** (Lean's `x / 0 = 0`):
if the first triad `(a, b, i)` or the second `(i, c, D)` has `(·)/2 + 1 ≥ r`. -/
theorem klCoef_root_eq_zero {r a b c e d f d' : ℕ} (hr : 2 ≤ r)
    (h : r ≤ (a + b + (a + b - 2 * e)) / 2 + 1 ∨
      r ≤ ((a + b - 2 * e) + c + (a + b - 2 * e + c - 2 * d)) / 2 + 1) :
    klCoef (qE (Real.pi / r)) a b c e d f d' = 0 := by
  unfold klCoef
  split_ifs
  · rcases h with h | h
    · rw [thetaKL_root_eq_zero hr h, zero_mul, div_zero]
    · rw [thetaKL_root_eq_zero hr h, mul_zero, div_zero]
  · rfl

theorem continuousAt_qfac_qE {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => qfac (qE θ) n) (Real.pi / r) := by
  simp only [qfac_qE]
  exact continuous_ofReal.continuousAt.comp (continuousAt_qfG hr n)

theorem qfac_qE_root_ne {r n : ℕ} (hr : 2 ≤ r) (hn : n < r) : qfac (qE (Real.pi / r)) n ≠ 0 := by
  rw [qfac_qE, qfG_root]
  exact ofReal_ne_zero.mpr (qfact_pos hr hn).ne'

theorem continuousAt_qb_qE {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    ContinuousAt (fun θ : ℝ => qb (qE θ) n) (Real.pi / r) := by
  simp only [qb_qE]
  exact continuous_ofReal.continuousAt.comp (continuousAt_qnG hr n)

/-- A theta net within the level is continuous at the root of unity. -/
theorem continuousAt_thetaKL_qE {r a b c : ℕ} (hr : 2 ≤ r) (ha : a < r) (hb : b < r) (hc : c < r) :
    ContinuousAt (fun θ : ℝ => thetaKL (qE θ) a b c) (Real.pi / r) := by
  unfold thetaKL
  refine ContinuousAt.div (by
    refine ((((continuousAt_const.mul (continuousAt_qfac_qE hr _)).mul (continuousAt_qfac_qE hr _)).mul
      (continuousAt_qfac_qE hr _)).mul (continuousAt_qfac_qE hr _))) (((continuousAt_qfac_qE hr _).mul
      (continuousAt_qfac_qE hr _)).mul (continuousAt_qfac_qE hr _)) ?_
  exact mul_ne_zero (mul_ne_zero (qfac_qE_root_ne hr ha) (qfac_qE_root_ne hr hb)) (qfac_qE_root_ne hr hc)

set_option maxHeartbeats 2000000 in
/-- **The tetrahedral net is continuous at the root of unity** when its four triads are within the level. -/
theorem continuousAt_tetKL_qE {r a b c D i j : ℕ} (hr : 2 ≤ r) (h1 : qAdm r a b i) (h2 : qAdm r i c D)
    (h3 : qAdm r b c j) (h4 : qAdm r a j D) :
    ContinuousAt (fun θ : ℝ => tetKL (qE θ) a b c D i j) (Real.pi / r) := by
  unfold qAdm Lightlike.Pentagon.Tri at h1 h2 h3 h4
  obtain ⟨s₁, hs₁⟩ : ∃ s, a + b + i = 2 * s := ⟨(a + b + i) / 2, by omega⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, i + c + D = 2 * s := ⟨(i + c + D) / 2, by omega⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s, b + c + j = 2 * s := ⟨(b + c + j) / 2, by omega⟩
  obtain ⟨s₄, hs₄⟩ : ∃ s, a + j + D = 2 * s := ⟨(a + j + D) / 2, by omega⟩
  have f1 : (a + b + i) / 2 = s₁ := by omega
  have f2 : (i + c + D) / 2 = s₂ := by omega
  have f3 : (b + c + j) / 2 = s₃ := by omega
  have f4 : (a + j + D) / 2 = s₄ := by omega
  have b1 : (b + D + i + j) / 2 = s₂ + s₃ - c := by omega
  have b2 : (a + c + i + j) / 2 = s₁ + s₃ - b := by omega
  have b3 : (a + b + c + D) / 2 = s₁ + s₂ - i := by omega
  have L : a ≤ s₁ ∧ b ≤ s₁ ∧ i ≤ s₁ ∧ i ≤ s₂ ∧ c ≤ s₂ ∧ D ≤ s₂ ∧ b ≤ s₃ ∧ c ≤ s₃ ∧ j ≤ s₃ ∧ a ≤ s₄ ∧ j ≤ s₄ ∧
      D ≤ s₄ ∧ s₁ + 2 ≤ r ∧ s₂ + 2 ≤ r ∧ s₃ + 2 ≤ r ∧ s₄ + 2 ≤ r := by omega
  clear h1 h2 h3 h4
  simp only [tetKL, f1, f2, f3, f4, b1, b2, b3]
  simp only [tetPre, tetTerm]
  clear f1 f2 f3 f4 b1 b2 b3
  have ne : ∀ n, n < r → qfac (qE (Real.pi / r)) n ≠ 0 := fun n hn => qfac_qE_root_ne hr hn
  refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) (tendsto_finset_sum _ fun z hz => ?_)
  · repeat' (first | exact continuousAt_qfac_qE hr _ | exact continuousAt_const | apply ContinuousAt.mul)
  · repeat' (first | exact continuousAt_qfac_qE hr _ | exact continuousAt_const | apply ContinuousAt.mul)
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ ?_) (ne _ ?_)) (ne _ ?_))
      (ne _ ?_)) (ne _ ?_)) (ne _ ?_) <;> omega
  · simp only [mem_Icc, max_le_iff, le_min_iff] at hz
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.mul (continuousAt_qfac_qE hr _)
    · repeat' (first | exact continuousAt_qfac_qE hr _ | exact continuousAt_const | apply ContinuousAt.mul)
    · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ ?_) (ne _ ?_)) (ne _ ?_)) (ne _ ?_))
        (mul_ne_zero (mul_ne_zero (ne _ ?_) (ne _ ?_)) (ne _ ?_)) <;> omega

/-- A theta net within the level does not vanish at the root of unity. -/
theorem thetaKL_root_ne {r a b c : ℕ} (hr : 2 ≤ r) (h : qAdm r a b c) : thetaKL (qE (Real.pi / r)) a b c ≠ 0 := by
  unfold qAdm Lightlike.Pentagon.Tri at h
  unfold thetaKL
  have ne : ∀ n, n < r → qfac (qE (Real.pi / r)) n ≠ 0 := fun n hn => qfac_qE_root_ne hr hn
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (ne _ (by omega))) (ne _ (by omega))) (ne _ (by omega))) (ne _ (by omega)))
    (mul_ne_zero (mul_ne_zero (ne _ (by omega)) (ne _ (by omega))) (ne _ (by omega)))

/-- **The Kauffman–Lins coefficient is continuous at the root of unity** when its four triads are within the level. -/
theorem continuousAt_klCoef_qE {r a b c e d f d' : ℕ} (hr : 2 ≤ r)
    (h1 : qAdm r a b (a + b - 2 * e)) (h2 : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (h3 : qAdm r b c (b + c - 2 * f)) (h4 : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    ContinuousAt (fun θ : ℝ => klCoef (qE θ) a b c e d f d') (Real.pi / r) := by
  unfold klCoef
  by_cases hA : KLAdm a b c e d f d'
  · simp only [if_pos hA]
    have hq1 := h1; have hq2 := h2
    unfold qAdm Lightlike.Pentagon.Tri at hq1 hq2
    refine ContinuousAt.div ((continuousAt_tetKL_qE hr h1 h2 h3 h4).mul ?_)
      ((continuousAt_thetaKL_qE hr (by omega) (by omega) (by omega)).mul
        (continuousAt_thetaKL_qE hr (by omega) (by omega) (by omega)))
      (mul_ne_zero (thetaKL_root_ne hr h1) (thetaKL_root_ne hr h2))
    unfold deltaKL
    exact continuousAt_const.mul (continuousAt_qb_qE hr _)
  · simp only [if_neg hA]
    exact continuousAt_const

theorem continuous_twistEig_qE (m b i : ℕ) : Continuous fun θ : ℝ => twistEig (qE (θ / 2)) m b i := by
  have hq : ∀ θ : ℝ, ((qE (θ / 2) : ℂˣ) : ℂ) = exp ((θ / 2 : ℝ) * I) := fun θ => coe_qE _
  have hc : Continuous fun θ : ℝ => ((qE (θ / 2) : ℂˣ) : ℂ) := by
    simp only [hq]; fun_prop
  have hci : Continuous fun θ : ℝ => ((qE (θ / 2) : ℂˣ) : ℂ)⁻¹ :=
    hc.inv₀ fun θ => (qE (θ / 2)).ne_zero
  unfold twistEig
  fun_prop

/-- The summand of the generic-angle hexagon. -/
noncomputable def hexTerm (θ : ℝ) (x y c f g h l e d : ℕ) : ℂ :=
  klCoef (qE θ) x y c e d f g * twistEig (qE (θ / 2)) (x + y - 2 * e) c d * klCoef (qE θ) c x y h l e d

/-- The middle channels whose two triads are within the level. -/
def InLevel (r x y c : ℕ) (D : ℕ) (e d : ℕ) : Prop :=
  qAdm r x y (x + y - 2 * e) ∧ qAdm r (x + y - 2 * e) c D ∧ x + y - 2 * e + c - 2 * d = D

instance (r x y c D e d : ℕ) : Decidable (InLevel r x y c D e d) := by unfold InLevel; infer_instance

lemma qAdm_symm12 {r a b c : ℕ} (h : qAdm r a b c) : qAdm r b a c := by
  unfold qAdm Lightlike.Pentagon.Tri at *; omega

/-- **The hexagon at the root of unity, from the cancellation of the terms above the level**: if the sum of the
generic-angle summands whose middle triads are not within the level tends to `0` as `θ → π/r`, the hexagon holds at
`q = e^{iπ/r}` (for the external triads within the level). -/
theorem hexagon_root_of_pairs {r : ℕ} (hr : 2 ≤ r) {x y c f g h l : ℕ} (hxy : 1 ≤ x + y) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f)
    (hhc : h ≤ c) (hhx : h ≤ x) (hlZ : l ≤ c + x - 2 * h) (hly : l ≤ y)
    (hDl : x + c - 2 * h + y - 2 * l = x + (y + c - 2 * f) - 2 * g)
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g))
    (hpair : Tendsto (fun θ => ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then 0 else hexTerm θ x y c f g h l e d)
      (𝓝[≠] (Real.pi / r)) (𝓝 0)) :
    ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1), hexTerm (Real.pi / r) x y c f g h l e d =
      twistEig (qE (Real.pi / r / 2)) y c f * twistEig (qE (Real.pi / r / 2)) x c h *
        klCoef (qE (Real.pi / r)) x c y h l f g := by
  set D := x + (y + c - 2 * f) - 2 * g with hDdef
  set R : ℝ → ℂ := fun θ => twistEig (qE (θ / 2)) y c f * twistEig (qE (θ / 2)) x c h * klCoef (qE θ) x c y h l f g
  -- the generic identity near `π/r`
  have hgen : ∀ᶠ θ in 𝓝[≠] (Real.pi / r),
      ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1), hexTerm θ x y c f g h l e d = R θ := by
    have hs : ∀ᶠ θ in 𝓝[≠] (Real.pi / r), ∀ n ∈ Icc 1 (2 * (x + y + c) + 6), Real.sin (n * θ) ≠ 0 :=
      (Filter.eventually_all_finset _).mpr fun n hn => eventually_sin_ne _ (mem_Icc.mp hn).1
    refine hs.mono fun θ hθ => ?_
    exact hexagon_klCoef θ (fun n h1 h2 => hθ n (mem_Icc.mpr ⟨h1, h2⟩)) hxy hxc hfy hfc hgx hgY hhc hhx hlZ hly
  -- the right side is continuous
  have hRc : ContinuousAt R (Real.pi / r) := by
    refine (((continuous_twistEig_qE _ _ _).continuousAt).mul (continuous_twistEig_qE _ _ _).continuousAt).mul ?_
    refine continuousAt_klCoef_qE hr hZ ?_ ?_ ?_
    · rw [hDl]; exact hD2
    · rw [show c + y - 2 * f = y + c - 2 * f by omega]; exact qAdm_symm12 hY
    · rw [show c + y - 2 * f = y + c - 2 * f by omega, hDl]; exact hD1
  -- the summands within the level are continuous
  have hWc : ∀ e d, ContinuousAt (fun θ => if InLevel r x y c D e d then hexTerm θ x y c f g h l e d else 0)
      (Real.pi / r) := by
    intro e d
    by_cases hP : InLevel r x y c D e d
    · simp only [if_pos hP]
      obtain ⟨p1, p2, p3⟩ := hP
      unfold hexTerm
      refine ((continuousAt_klCoef_qE hr p1 (by rw [p3]; exact p2) hY (by rw [p3]; exact hD1)).mul
        (continuous_twistEig_qE _ _ _).continuousAt).mul ?_
      refine continuousAt_klCoef_qE hr ?_ ?_ p1 ?_
      · rw [show c + x - 2 * h = x + c - 2 * h by omega]; exact qAdm_symm12 hZ
      · rw [show c + x - 2 * h = x + c - 2 * h by omega, hDl]; exact hD2
      · rw [show c + x - 2 * h + y - 2 * l = D by omega]; exact qAdm_symm12 p2
    · simp only [if_neg hP]
      exact continuousAt_const
  have hWt : Tendsto (fun θ => ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c D e d then hexTerm θ x y c f g h l e d else 0) (𝓝[≠] (Real.pi / r))
      (𝓝 (∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c D e d then hexTerm (Real.pi / r) x y c f g h l e d else 0)) :=
    (tendsto_finset_sum _ fun e _ => tendsto_finset_sum _ fun d _ => (hWc e d).tendsto).mono_left
      nhdsWithin_le_nhds
  have hsplit : ∀ θ, ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1), hexTerm θ x y c f g h l e d =
      (∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c D e d then hexTerm θ x y c f g h l e d else 0) +
      ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c D e d then 0 else hexTerm θ x y c f g h l e d := by
    intro θ
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hWt2 : Tendsto (fun θ => ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c D e d then hexTerm θ x y c f g h l e d else 0) (𝓝[≠] (Real.pi / r))
      (𝓝 (R (Real.pi / r) - 0)) := by
    refine ((hRc.tendsto.mono_left nhdsWithin_le_nhds).sub hpair).congr' ?_
    filter_upwards [hgen] with θ hθ
    rw [← hθ, hsplit θ]
    ring
  have huniq := tendsto_nhds_unique hWt hWt2
  -- at the root the summands above the level vanish
  have hroot : ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1), hexTerm (Real.pi / r) x y c f g h l e d =
      ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c D e d then hexTerm (Real.pi / r) x y c f g h l e d else 0 := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
    by_cases hP : InLevel r x y c D e d
    · rw [if_pos hP]
    rw [if_neg hP]
    unfold hexTerm
    by_cases hA : KLAdm x y c e d f g
    · have hA' := hA
      simp only [KLAdm, le_min_iff] at hA'
      have h0 : klCoef (qE (Real.pi / r)) x y c e d f g = 0 := by
        refine klCoef_root_eq_zero hr ?_
        by_contra hlt
        push_neg at hlt
        apply hP
        refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega, by omega, by omega⟩,
          by omega⟩, by omega⟩
      rw [h0, zero_mul, zero_mul]
    · rw [klCoef_eq_zero_of_not hA, zero_mul, zero_mul]
  rw [hroot, huniq, sub_zero]

lemma triPi_swap12 (θ : ℝ) (a b c : ℕ) : triPi θ b a c = triPi θ a b c := by
  unfold triPi
  rw [show b + a + c = a + b + c by ring]
  ring

/-- **The generic hexagon summand in real form**: the gauges of the middle channel cancel. -/
theorem hexTerm_eq_klK (θ : ℝ) {x y c f g h l e d : ℕ}
    (hq : ∀ n, n ≤ x + y + c + 1 → qfG θ n ≠ 0)
    (hA : KLAdm x y c e d f g) (hB : KLAdm c x y h l e d) :
    hexTerm θ x y c f g h l e d =
      ((gaugeJ θ x y c (y + c - 2 * f) (x + y - 2 * e + c - 2 * d) /
          gaugeI θ c x y (c + x - 2 * h) (c + x - 2 * h + y - 2 * l) *
        (klK θ x y c (x + y - 2 * e) (x + y - 2 * e + c - 2 * d) (y + c - 2 * f) *
          klK θ c x y (c + x - 2 * h) (c + x - 2 * h + y - 2 * l) (x + y - 2 * e)) : ℝ) : ℂ) *
        twistEig (qE (θ / 2)) (x + y - 2 * e) c d := by
  have hA' := hA; have hB' := hB
  simp only [KLAdm, le_min_iff] at hA' hB'
  unfold hexTerm
  rw [klCoef_qE θ hA hq, klCoef_qE θ hB (fun n hn => hq n (by omega))]
  have hD : x + y - 2 * e + c - 2 * d = c + x - 2 * h + y - 2 * l := by omega
  have hX : x + (y + c - 2 * f) - 2 * g = x + y - 2 * e + c - 2 * d := by omega
  have hgI : gaugeI θ x y c (x + y - 2 * e) (x + y - 2 * e + c - 2 * d) ≠ 0 := by
    unfold gaugeI
    refine div_ne_zero (mul_ne_zero (triPi_ne_zero θ hq (by omega) (by omega) (by omega))
      (triPi_ne_zero θ hq (by omega) (by omega) (by omega))) (hq _ (by omega))
  have hcancel : gaugeJ θ c x y (x + y - 2 * e) (c + x - 2 * h + y - 2 * l) =
      gaugeI θ x y c (x + y - 2 * e) (x + y - 2 * e + c - 2 * d) := by
    unfold gaugeJ gaugeI
    rw [← hD, triPi_swap12 θ (x + y - 2 * e) c]
  rw [hcancel]
  have hgI' : ((gaugeI θ x y c (x + y - 2 * e) (x + y - 2 * e + c - 2 * d) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hgI
  push_cast
  field_simp

/-- **The decomposition of `klK` near the root of unity** in powers of `η = [r]_θ`: the two theta factors give
`η⁻¹` each above the level, the Racah sum `η` if one of the triads through `i` is above it. -/
theorem decomp_klK {r : ℕ} (hr : 2 ≤ r) {a b c i D j : ℕ} (hb : RacahBound r a b c D j)
    (hs1 : (a + b + i) / 2 + 1 ≤ 2 * r - 1) (hs2 : (i + c + D) / 2 + 1 ≤ 2 * r - 1) :
    Decomp r (fun θ => klK θ a b c i D j)
      (if r - 1 ≤ (a + b + i) / 2 ∨ r - 1 ≤ (c + D + i) / 2 then 1 else 0)
      ((if r ≤ (a + b + i) / 2 + 1 then 1 else 0) + (if r ≤ (i + c + D) / 2 + 1 then 1 else 0))
      ((-1) ^ (i + (a + b + i) / 2 + (i + c + D) / 2) * qnum r (j + 1) * delta2Reg r a b i * delta2Reg r i c D *
        (if r - 1 ≤ (a + b + i) / 2 ∨ r - 1 ≤ (c + D + i) / 2 then
          Refl.SRg r (((a + b + i) / 2 : ℕ) : ℤ) (((a + D + j) / 2 : ℕ) : ℤ) (((c + b + j) / 2 : ℕ) : ℤ)
            (((c + D + i) / 2 : ℕ) : ℤ) (((a + b + c + D) / 2 : ℕ) : ℤ) (((b + i + D + j) / 2 : ℕ) : ℤ)
            (((i + a + j + c) / 2 : ℕ) : ℤ)
        else qRacahSum r a b i c D j)) := by
  have h := ((((decomp_const (r := r) ((-1 : ℝ) ^ (i + (a + b + i) / 2 + (i + c + D) / 2))).mul
    (decomp_qnG hr (j + 1))).mul (decomp_delta2G hr a b i hs1)).mul (decomp_delta2G hr i c D hs2)).mul
    (decomp_racahG hr hb (j₃ := i))
  have h2 := h.congr (G := fun θ => klK θ a b c i D j) (fun θ => by simp only [klK])
  simpa only [zero_add, add_zero] using h2

end Lightlike.TV
