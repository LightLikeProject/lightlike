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
cancel), the input of the pair cancellation; `decomp_klK` decomposes `klK` in powers of `η = [r]_θ` (`Decomp`), and the real part of a summand above the level
(`hexReal`) tends to `hexLimR` when both middle triads are above the level and to `0` when one is (`tendsto_hexReal`). These limits cancel in pairs `X ↔ 2r - 2 - X` (`hexLimR_reflect`, from
`SRgAt_reflect`, `E3_reflect` and `[2r - 1 - X] = -[X + 1]`), and the braiding eigenvalue is invariant under the
reflection (`Rbr_reflect`). A summand not within the level tends to `hexLimTerm` (`tendsto_hexTerm_above`); these limits sum to zero
(`sum_hexLimTerm`, by the involution `hexAbove_reflect`), which gives the **hexagon at the root of unity**
(`hexagon_root`).
-/

open Complex Finset Filter Topology Lightlike.Pentagon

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

theorem continuousAt_triPi {r : ℕ} (hr : 2 ≤ r) (x y z : ℕ) :
    ContinuousAt (fun θ => triPi θ x y z) (Real.pi / r) := by
  unfold triPi
  exact ((continuousAt_qfG hr _).mul (continuousAt_qfG hr _)).mul (continuousAt_qfG hr _)

theorem triPi_root_ne {r x y z : ℕ} (hr : 2 ≤ r) (h : qAdm r x y z) : triPi (Real.pi / r) x y z ≠ 0 := by
  unfold qAdm Lightlike.Pentagon.Tri at h
  unfold triPi
  simp only [qfG_root]
  exact mul_ne_zero (mul_ne_zero (qfact_pos hr (by omega)).ne' (qfact_pos hr (by omega)).ne')
    (qfact_pos hr (by omega)).ne'

/-- The gauge of the hexagon summand (independent of the middle channel) is continuous at the root. -/
theorem continuousAt_hexGauge {r : ℕ} (hr : 2 ≤ r) {x y c Y Z D : ℕ} (hY : Y + 1 < r) (hZ : Z + 1 < r)
    (h1 : qAdm r c x Z) (h2 : qAdm r Z y D) :
    ContinuousAt (fun θ => gaugeJ θ x y c Y D / gaugeI θ c x y Z D) (Real.pi / r) := by
  unfold gaugeJ gaugeI
  refine ContinuousAt.div (((continuousAt_triPi hr _ _ _).mul (continuousAt_triPi hr _ _ _)).div
    (continuousAt_qfG hr _) ?_) (((continuousAt_triPi hr _ _ _).mul (continuousAt_triPi hr _ _ _)).div
    (continuousAt_qfG hr _) ?_) ?_
  · rw [qfG_root]; exact (qfact_pos hr hY).ne'
  · rw [qfG_root]; exact (qfact_pos hr hZ).ne'
  · rw [qfG_root]
    exact div_ne_zero (mul_ne_zero (triPi_root_ne hr h1) (triPi_root_ne hr h2)) (qfact_pos hr hZ).ne'

/-- The real part of the hexagon summand (the gauge, `klK`, and `klK` with the Racah sum in the symmetric form). -/
noncomputable def hexReal (θ : ℝ) (x y c Y Z D X : ℕ) : ℝ :=
  gaugeJ θ x y c Y D / gaugeI θ c x y Z D * klK θ x y c X D Y *
    ((-1) ^ (Z + (c + x + Z) / 2 + (Z + y + D) / 2) * qnG θ (X + 1) * delta2G θ c x Z * delta2G θ Z y D *
      racahG θ c D X y x Z)

/-- The limit at the root of `hexReal` when the two middle triads are above the level. -/
noncomputable def hexLimR (r x y c Y Z D X : ℕ) : ℝ :=
  gaugeJ (Real.pi / r) x y c Y D / gaugeI (Real.pi / r) c x y Z D *
    ((-1) ^ (X + (x + y + X) / 2 + (X + c + D) / 2) * qnum r (Y + 1) * delta2Reg r x y X * delta2Reg r X c D *
      SRgAt r x y X c D Y) *
    ((-1) ^ (Z + (c + x + Z) / 2 + (Z + y + D) / 2) * qnum r (X + 1) * delta2Reg r c x Z * delta2Reg r Z y D *
      SRgAt r c D X y x Z)

/-- **The limit of the real part above the level**: `hexLimR` if both middle triads are above the level, `0` if one is. -/
theorem tendsto_hexReal {r : ℕ} (hr : 2 ≤ r) {x y c Y Z D X : ℕ}
    (hx : x ≤ r - 2) (hy : y ≤ r - 2) (hc : c ≤ r - 2) (hYr : Y ≤ r - 2) (hD : D ≤ r - 2) (hZr : Z ≤ r - 2)
    (hXl : X ≤ x + y) (hXD : X ≤ c + D)
    (q1 : qAdm r c x Z) (q2 : qAdm r Z y D)
    (habove : r - 1 ≤ (x + y + X) / 2 ∨ r - 1 ≤ (X + c + D) / 2) :
    Tendsto (fun θ => hexReal θ x y c Y Z D X) (𝓝[≠] (Real.pi / r))
      (𝓝 (if r - 1 ≤ (x + y + X) / 2 ∧ r - 1 ≤ (X + c + D) / 2 then hexLimR r x y c Y Z D X else 0)) := by
  have q1' := q1; have q2' := q2
  unfold qAdm Lightlike.Pentagon.Tri at q1' q2'
  have hG := Decomp.of_continuousAt (r := r)
    (continuousAt_hexGauge hr (x := x) (y := y) (c := c) (Y := Y) (Z := Z) (D := D) (by omega) (by omega) q1 q2)
  have h1 := decomp_klK hr (a := x) (b := y) (c := c) (i := X) (D := D) (j := Y) ⟨hx, hy, hc, hD, hYr⟩
    (by omega) (by omega)
  have hd1 := decomp_delta2G hr c x Z (by omega)
  have hd2 := decomp_delta2G hr Z y D (by omega)
  have hR := decomp_racahG hr (j₁ := c) (j₂ := D) (j₃ := X) (j₄ := y) (j₅ := x) (j₆ := Z) ⟨hc, hD, hy, hx, hZr⟩
  have hall := ((hG.mul h1).mul (((((decomp_const (r := r)
    ((-1 : ℝ) ^ (Z + (c + x + Z) / 2 + (Z + y + D) / 2))).mul (decomp_qnG hr (X + 1))).mul hd1).mul hd2).mul hR))
  have hall' := hall.congr (G := fun θ => hexReal θ x y c Y Z D X) (fun θ => by simp only [hexReal])
  simp only [if_neg (show ¬ r ≤ (c + x + Z) / 2 + 1 by omega), if_neg (show ¬ r ≤ (Z + y + D) / 2 + 1 by omega)] at hall'
  by_cases hb : r - 1 ≤ (x + y + X) / 2 ∧ r - 1 ≤ (X + c + D) / 2
  · rw [if_pos hb]
    simp only [if_pos (show r - 1 ≤ (x + y + X) / 2 ∨ r - 1 ≤ (c + D + X) / 2 by omega), if_pos (show r ≤ (x + y + X) / 2 + 1 by omega),
      if_pos (show r ≤ (X + c + D) / 2 + 1 by omega), if_pos (show r - 1 ≤ (c + D + X) / 2 ∨ r - 1 ≤ (y + x + X) / 2 by omega)] at hall'
    have := hall'.tendsto_eq hr
    convert this using 2
    unfold hexLimR SRgAt
    ring_nf
  · rw [if_neg hb]
    rcases habove with ha | ha
    · simp only [if_pos (show r - 1 ≤ (x + y + X) / 2 ∨ r - 1 ≤ (c + D + X) / 2 by omega), if_pos (show r ≤ (x + y + X) / 2 + 1 by omega), if_pos (show r - 1 ≤ (c + D + X) / 2 ∨ r - 1 ≤ (y + x + X) / 2 by omega)] at hall'
      simp only [if_neg (show ¬ r ≤ (X + c + D) / 2 + 1 by omega)] at hall'
      exact hall'.tendsto_zero hr (by norm_num)
    · simp only [if_pos (show r - 1 ≤ (x + y + X) / 2 ∨ r - 1 ≤ (c + D + X) / 2 by omega), if_neg (show ¬ r ≤ (x + y + X) / 2 + 1 by omega),
        if_pos (show r ≤ (X + c + D) / 2 + 1 by omega), if_pos (show r - 1 ≤ (c + D + X) / 2 ∨ r - 1 ≤ (y + x + X) / 2 by omega)] at hall'
      exact hall'.tendsto_zero hr (by norm_num)

lemma delta2Reg_rot (r u v w : ℕ) : delta2Reg r u v w = delta2Reg r v w u := by
  unfold delta2Reg
  rw [show v + w + u = u + v + w by ring]
  ring

set_option maxHeartbeats 1000000 in
/-- **The limits above the level cancel in pairs** `X ↔ 2r - 2 - X`. -/
theorem hexLimR_reflect {r : ℕ} (hr : 2 ≤ r) {x y c Y Z D X : ℕ}
    (qY : qAdm r y c Y) (qD : qAdm r x Y D) (q1 : qAdm r c x Z) (q2 : qAdm r Z y D)
    (tX : Tri x y X) (tD : Tri X c D)
    (h1 : r - 1 ≤ (x + y + X) / 2) (h2 : r - 1 ≤ (X + c + D) / 2) :
    hexLimR r x y c Y Z D (2 * r - 2 - X) = -hexLimR r x y c Y Z D X := by
  have hx := qAdm_left qD
  have hy := qAdm_left qY
  have hc := qAdm_mid qY
  have hD := qAdm_right qD
  have tD' : Tri c D X := by unfold Tri at tD ⊢; omega
  have h2' : r - 1 ≤ (c + D + X) / 2 := by omega
  have h1' : r - 1 ≤ (y + x + X) / 2 := by omega
  have tY1 : Tri x D Y := by obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := qD; unfold Tri; omega
  have tY2 : Tri c y Y := by obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := qY; unfold Tri; omega
  have tZ1 : Tri c x Z := q1.1
  have tZ2 : Tri y D Z := by obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := q2; unfold Tri; omega
  have tX' : Tri y x X := tri_swap tX
  have R1 := SRgAt_reflect hr tX tY1 tY2 tD' (by have := qAdm_half qD; omega) (by have := qAdm_half qY; omega) h1 h2'
  have R2 := SRgAt_reflect hr tD' tZ1 tZ2 tX' (by have := qAdm_half q1; omega) (by have := qAdm_half q2; omega) h2' h1'
  have D1 := delta2Reg_above hr h1
  have D2 := delta2Reg_above hr h2'
  have D1' := delta2Reg_above hr (tri_above_reflect tX hx hy)
  have D2' := delta2Reg_above hr (tri_above_reflect tD' hc hD)
  rw [E3_reflect hr hx hy tX h1] at D1'
  rw [E3_reflect hr hc hD tD' h2'] at D2'
  have hXr := tri_le_reflect tX hx hy
  have hq : qnum r (2 * r - 2 - X + 1) = -qnum r (X + 1) := by
    rw [show 2 * r - 2 - X + 1 = 2 * r - (X + 1) by omega]; exact qnum_two_mul_sub hr (by omega)
  have E1 := E3_ne_zero hr hx hy tX (tri_half_le tX hx hy)
  have E2 := E3_ne_zero hr hc hD tD' (tri_half_le tD' hc hD)
  have hsw : E3 r y x X = E3 r x y X := E3_swap r x y X
  unfold hexLimR
  rw [delta2Reg_rot r (2 * r - 2 - X) c D, delta2Reg_rot r X c D, hq, D1', D2', R1, R2, D1, D2, hsw]
  have hpar : (2 * r - 2 - X + (x + y + (2 * r - 2 - X)) / 2 + (2 * r - 2 - X + c + D) / 2 +
      ((x + y + (2 * r - 2 - X)) / 2 + 1 - r + ((c + D + (2 * r - 2 - X)) / 2 + 1 - r))) % 2 =
      (X + (x + y + X) / 2 + (X + c + D) / 2 + ((x + y + X) / 2 + 1 - r + ((c + D + X) / 2 + 1 - r))) % 2 := by
    unfold Tri at tX tD'
    have eX : 2 * r - 2 - X + X + 2 = 2 * r := by omega
    generalize 2 * r - 2 - X = X' at *
    omega
  have hs : (-1 : ℝ) ^ (2 * r - 2 - X + (x + y + (2 * r - 2 - X)) / 2 + (2 * r - 2 - X + c + D) / 2) *
      ((-1) ^ ((x + y + (2 * r - 2 - X)) / 2 + 1 - r) * (-1) ^ ((c + D + (2 * r - 2 - X)) / 2 + 1 - r)) =
      (-1 : ℝ) ^ (X + (x + y + X) / 2 + (X + c + D) / 2) *
      ((-1) ^ ((x + y + X) / 2 + 1 - r) * (-1) ^ ((c + D + X) / 2 + 1 - r)) := by
    simp only [← pow_add]
    exact neg_one_pow_of_mod hpar
  set s1' := (-1 : ℝ) ^ (2 * r - 2 - X + (x + y + (2 * r - 2 - X)) / 2 + (2 * r - 2 - X + c + D) / 2)
  set sa' := (-1 : ℝ) ^ ((x + y + (2 * r - 2 - X)) / 2 + 1 - r)
  set sb' := (-1 : ℝ) ^ ((c + D + (2 * r - 2 - X)) / 2 + 1 - r)
  set s1 := (-1 : ℝ) ^ (X + (x + y + X) / 2 + (X + c + D) / 2)
  set sa := (-1 : ℝ) ^ ((x + y + X) / 2 + 1 - r)
  set sb := (-1 : ℝ) ^ ((c + D + X) / 2 + 1 - r)
  set G := gaugeJ (Real.pi / r) x y c Y D / gaugeI (Real.pi / r) c x y Z D
  set e1 := E3 r x y X
  set e2 := E3 r c D X
  set Q := -(G * qnum r (Y + 1) * e1 * e2 * SRgAt r x y X c D Y *
    ((-1) ^ (Z + (c + x + Z) / 2 + (Z + y + D) / 2) * qnum r (X + 1) * delta2Reg r c x Z * delta2Reg r Z y D *
      SRgAt r c D X y x Z))
  calc _ = s1' * (sa' * sb') * Q := by
        simp only [Q]; field_simp
    _ = s1 * (sa * sb) * Q := by rw [hs]
    _ = _ := by simp only [Q]; ring

lemma neg_one_pow_eq_exp (k : ℕ) : (-1 : ℂ) ^ k = exp (k * (Real.pi * I)) := by
  rw [exp_nat_mul, exp_pi_mul_I]

/-- **The braiding eigenvalue is invariant under the reflection** `X ↦ 2r - 2 - X` of the colour of the first leg. -/
theorem Rbr_reflect {r X c D : ℕ} (hr : 2 ≤ r) (hX : X ≤ 2 * r - 2) (hD1 : D ≤ X + c) (hD2 : D ≤ 2 * r - 2 - X + c)
    (hpar : (X + c + D) % 2 = 0) :
    Rbr r (2 * r - 2 - X) c D = Rbr r X c D := by
  unfold Rbr
  rw [neg_one_pow_eq_exp, neg_one_pow_eq_exp, ← exp_add, ← exp_add]
  congr 1
  have hk : (((2 * r - 2 - X + c - D) / 2 : ℕ) : ℂ) = (((X + c - D) / 2 : ℕ) : ℂ) + (r : ℂ) - 1 - (X : ℂ) := by
    have h : ((((2 * r - 2 - X + c - D) / 2 : ℕ) : ℤ)) = (((X + c - D) / 2 : ℕ) : ℤ) + r - 1 - X := by omega
    have e : (((2 * r - 2 - X + c - D) / 2 : ℕ) : ℂ) = ((((2 * r - 2 - X + c - D) / 2 : ℕ) : ℤ) : ℂ) := by norm_cast
    rw [e, h]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have hX' : (((2 * r - 2 - X) * (2 * r - 2 - X + 2) : ℕ) : ℤ) = ((X * (X + 2) : ℕ) : ℤ) - 4 * r * (X + 1) + 4 * r ^ 2 := by
    have h1 : ((2 * r - 2 - X : ℕ) : ℤ) = 2 * r - 2 - X := by omega
    push_cast [h1]
    ring
  rw [hk, hX']
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- The second factor of the real form, with the Racah sum in the symmetric form. -/
lemma klK_symm (θ : ℝ) (c x y Z D X : ℕ) :
    klK θ c x y Z D X = (-1) ^ (Z + (c + x + Z) / 2 + (Z + y + D) / 2) * qnG θ (X + 1) * delta2G θ c x Z *
      delta2G θ Z y D * racahG θ c D X y x Z := by
  unfold klK
  rw [← racahG_symm₃ θ c x Z y D X]

/-- `hexTerm` is `hexReal` times the twist eigenvalue near `π/r` (for admissible indices). -/
theorem hexTerm_eventually {r : ℕ} (hr : 2 ≤ r) {x y c f g h l e d : ℕ}
    (hA : KLAdm x y c e d f g) (hB : KLAdm c x y h l e d) :
    ∀ᶠ θ in 𝓝[≠] (Real.pi / r), hexTerm θ x y c f g h l e d =
      (hexReal θ x y c (y + c - 2 * f) (c + x - 2 * h) (x + y - 2 * e + c - 2 * d) (x + y - 2 * e) : ℂ) *
        twistEig (qE (θ / 2)) (x + y - 2 * e) c d := by
  have hs : ∀ᶠ θ in 𝓝[≠] (Real.pi / r), ∀ n ∈ Icc 1 (x + y + c + 1), Real.sin (n * θ) ≠ 0 :=
    (Filter.eventually_all_finset _).mpr fun n hn => eventually_sin_ne _ (mem_Icc.mp hn).1
  have hs1 : ∀ᶠ θ in 𝓝[≠] (Real.pi / r), Real.sin θ ≠ 0 := by simpa using eventually_sin_ne (Real.pi / r) le_rfl
  filter_upwards [hs, hs1] with θ hθ h1
  have hq : ∀ n, n ≤ x + y + c + 1 → qfG θ n ≠ 0 :=
    qfG_ne_zero (fun n h1' h2 => hθ n (mem_Icc.mpr ⟨h1', h2⟩)) h1
  have hB' := hB
  simp only [KLAdm, le_min_iff] at hB'
  rw [hexTerm_eq_klK θ hq hA hB, klK_symm θ c x y, show c + x - 2 * h + y - 2 * l = x + y - 2 * e + c - 2 * d by omega]
  unfold hexReal
  push_cast
  ring

/-- The limit of a summand above the level. -/
noncomputable def hexLimTerm (r x y c f g h l e d : ℕ) : ℂ :=
  if KLAdm x y c e d f g ∧ KLAdm c x y h l e d ∧ r - 1 ≤ (x + y + (x + y - 2 * e)) / 2 ∧
      r - 1 ≤ ((x + y - 2 * e) + c + (x + y - 2 * e + c - 2 * d)) / 2 then
    (hexLimR r x y c (y + c - 2 * f) (c + x - 2 * h) (x + y - 2 * e + c - 2 * d) (x + y - 2 * e) : ℂ) *
      Rbr r (x + y - 2 * e) c (x + y - 2 * e + c - 2 * d)
  else 0

/-- **The limit of a summand whose middle triads are not within the level.** -/
theorem tendsto_hexTerm_above {r : ℕ} (hr : 2 ≤ r) {x y c f g h l e d : ℕ}
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g))
    (hout : ¬ InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d) :
    Tendsto (fun θ => hexTerm θ x y c f g h l e d) (𝓝[≠] (Real.pi / r)) (𝓝 (hexLimTerm r x y c f g h l e d)) := by
  by_cases hA : KLAdm x y c e d f g
  swap
  · have h0 : ∀ θ, hexTerm θ x y c f g h l e d = 0 := fun θ => by
      unfold hexTerm; rw [klCoef_eq_zero_of_not hA, zero_mul, zero_mul]
    unfold hexLimTerm
    rw [if_neg (fun h' => hA h'.1)]
    simp only [h0]; exact tendsto_const_nhds
  by_cases hB : KLAdm c x y h l e d
  swap
  · have h0 : ∀ θ, hexTerm θ x y c f g h l e d = 0 := fun θ => by
      unfold hexTerm; rw [klCoef_eq_zero_of_not hB, mul_zero]
    unfold hexLimTerm
    rw [if_neg (fun h' => hB h'.2.1)]
    simp only [h0]; exact tendsto_const_nhds
  have hA' := hA; have hB' := hB
  simp only [KLAdm, le_min_iff] at hA' hB'
  have hD : x + (y + c - 2 * f) - 2 * g = x + y - 2 * e + c - 2 * d := by omega
  have hZD : x + c - 2 * h = c + x - 2 * h := by omega
  have q1 : qAdm r c x (c + x - 2 * h) := by rw [← hZD]; exact qAdm_symm12 hZ
  have q2 : qAdm r (c + x - 2 * h) y (x + y - 2 * e + c - 2 * d) := by rw [← hZD, ← hD]; exact hD2
  have hx := qAdm_left hD1; have hy := qAdm_left hY; have hc := qAdm_mid hY
  have hYr := qAdm_right hY; have hDr := qAdm_right hD1; have hZr := qAdm_right hZ
  rw [hD] at hDr
  have habove : r - 1 ≤ (x + y + (x + y - 2 * e)) / 2 ∨
      r - 1 ≤ ((x + y - 2 * e) + c + (x + y - 2 * e + c - 2 * d)) / 2 := by
    by_contra hlt
    push_neg at hlt
    apply hout
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩, ⟨⟨by omega, by omega, by omega, by omega⟩,
      by rw [hD]; omega⟩, by omega⟩
  have hT := tendsto_hexReal hr (x := x) (y := y) (c := c) (Y := y + c - 2 * f) (Z := c + x - 2 * h)
    (D := x + y - 2 * e + c - 2 * d) (X := x + y - 2 * e) hx hy hc hYr hDr (by omega) (by omega) (by omega) q1 q2 habove
  have hTw : Tendsto (fun θ => twistEig (qE (θ / 2)) (x + y - 2 * e) c d) (𝓝[≠] (Real.pi / r))
      (𝓝 (Rbr r (x + y - 2 * e) c (x + y - 2 * e + c - 2 * d))) := by
    have := ((continuous_twistEig_qE (x + y - 2 * e) c d).tendsto (Real.pi / r)).mono_left
      (nhdsWithin_le_nhds (s := {Real.pi / r}ᶜ))
    rwa [twistEig_root hr (by omega) (by omega)] at this
  have hlim := ((continuous_ofReal.tendsto _).comp hT).mul hTw
  refine (hlim.congr' ((hexTerm_eventually hr hA hB).mono fun θ hθ => hθ.symm)).trans (le_of_eq ?_)
  unfold hexLimTerm
  by_cases hb : r - 1 ≤ (x + y + (x + y - 2 * e)) / 2 ∧
      r - 1 ≤ ((x + y - 2 * e) + c + (x + y - 2 * e + c - 2 * d)) / 2
  · simp only [if_pos hb, if_pos (⟨hA, hB, hb⟩ : KLAdm x y c e d f g ∧ KLAdm c x y h l e d ∧ _)]
  · simp only [if_neg hb, ofReal_zero, zero_mul]
    rw [if_neg (fun h' : KLAdm x y c e d f g ∧ KLAdm c x y h l e d ∧
      (r - 1 ≤ (x + y + (x + y - 2 * e)) / 2 ∧ r - 1 ≤ (x + y - 2 * e + c + (x + y - 2 * e + c - 2 * d)) / 2) =>
      hb h'.2.2)]

/-- The condition of a summand with a nonzero limit above the level. -/
def HexAbove (r x y c f g h l e d : ℕ) : Prop :=
  KLAdm x y c e d f g ∧ KLAdm c x y h l e d ∧ r - 1 ≤ (x + y + (x + y - 2 * e)) / 2 ∧
    r - 1 ≤ ((x + y - 2 * e) + c + (x + y - 2 * e + c - 2 * d)) / 2

instance (r x y c f g h l e d : ℕ) : Decidable (HexAbove r x y c f g h l e d) := by
  unfold HexAbove; infer_instance

lemma half_sub {a e : ℕ} (h : 2 * e ≤ a) : (a + (a - 2 * e)) / 2 = a - e := by omega

set_option maxHeartbeats 1000000 in
lemma reflect_arith {r x y c e d : ℕ} (hr : 2 ≤ r) (he1 : e ≤ x) (he2 : e ≤ y) (hd1 : d ≤ x + y - 2 * e)
    (hd2 : d ≤ c) (hx : x ≤ r - 2) (hy : y ≤ r - 2) (hc : c ≤ r - 2) (hD : x + y - 2 * e + c - 2 * d ≤ r - 2)
    (l1 : r - 1 ≤ x + y - e) (l2 : r - 1 ≤ x + y - 2 * e + c - d) :
    x + y - e + 1 - r ≤ x ∧ x + y - e + 1 - r ≤ y ∧
      r - 1 + d + 2 * e - x - y ≤ x + y - 2 * (x + y - e + 1 - r) ∧ r - 1 + d + 2 * e - x - y ≤ c ∧
      x + y - 2 * (x + y - e + 1 - r) = 2 * r - 2 - (x + y - 2 * e) ∧
      x + y - 2 * (x + y - e + 1 - r) + c - 2 * (r - 1 + d + 2 * e - x - y) = x + y - 2 * e + c - 2 * d ∧
      r - 1 ≤ x + y - (x + y - e + 1 - r) ∧
      r - 1 ≤ x + y - 2 * (x + y - e + 1 - r) + c - (r - 1 + d + 2 * e - x - y) ∧
      x + y - (x + y - e + 1 - r) + 1 - r = e ∧
      r - 1 + (r - 1 + d + 2 * e - x - y) + 2 * (x + y - e + 1 - r) - x - y = d := by
  obtain ⟨x1, rfl⟩ := Nat.exists_eq_add_of_le he1
  obtain ⟨y1, rfl⟩ := Nat.exists_eq_add_of_le he2
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have e1 : e + x1 + (e + y1) - 2 * e = x1 + y1 := by omega
  have e2 : e + x1 + (e + y1) - e = e + x1 + y1 := by omega
  simp only [e1, e2] at *
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **The reflected summand**: for a summand above the level, the summand of the reflected middle channel
`2r - 2 - X` (at `e' = x + y - e + 1 - r`, `d' = r - 1 + d + 2e - x - y`, same total) is above the level, its limit is
the opposite, and reflecting twice gives back the summand. -/
theorem hexAbove_reflect {r : ℕ} (hr : 2 ≤ r) {x y c f g h l e d : ℕ}
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g))
    (hC : HexAbove r x y c f g h l e d) :
    HexAbove r x y c f g h l (x + y - e + 1 - r) (r - 1 + d + 2 * e - x - y) ∧ x + y - e + 1 - r ≤ x ∧
      r - 1 + d + 2 * e - x - y ≤ c ∧ x + y - (x + y - e + 1 - r) + 1 - r = e ∧
      r - 1 + (r - 1 + d + 2 * e - x - y) + 2 * (x + y - e + 1 - r) - x - y = d ∧
      hexLimTerm r x y c f g h l (x + y - e + 1 - r) (r - 1 + d + 2 * e - x - y) =
        -hexLimTerm r x y c f g h l e d := by
  have hC0 := hC
  obtain ⟨hA, hB, h1, h2⟩ := hC
  have h1o := h1; have h2o := h2
  have hA' := hA; have hB' := hB
  simp only [KLAdm, le_min_iff] at hA' hB'
  obtain ⟨⟨he1, he2⟩, ⟨hd1, hd2⟩, hf, hg, hAe⟩ := hA'
  obtain ⟨hh, hl, -, -, hBe⟩ := hB'
  have hx := qAdm_left hD1; have hy := qAdm_left hY; have hc := qAdm_mid hY
  have hDr := qAdm_right hD1
  rw [← hAe] at hDr
  rw [half_sub (by omega)] at h1
  rw [half_sub (by omega)] at h2
  obtain ⟨a1, a2, a3, a4, aX, aD, a7, a8, a9, a10⟩ :=
    reflect_arith hr he1 he2 hd1 hd2 hx hy hc hDr h1 h2
  set e' := x + y - e + 1 - r
  set d' := r - 1 + d + 2 * e - x - y
  have hA2 : KLAdm x y c e' d' f g := by
    simp only [KLAdm, le_min_iff]; rw [aD]; exact ⟨⟨a1, a2⟩, ⟨a3, a4⟩, hf, hg, hAe⟩
  have hB2 : KLAdm c x y h l e' d' := by
    simp only [KLAdm, le_min_iff]
    refine ⟨hh, hl, ⟨a1, a2⟩, ⟨a4, a3⟩, ?_⟩
    rw [hBe, add_comm c (x + y - 2 * e'), aD, add_comm c]
  have hC' : HexAbove r x y c f g h l e' d' := by
    refine ⟨hA2, hB2, ?_, ?_⟩
    · rw [half_sub (by omega)]; exact a7
    · rw [half_sub (by omega)]; exact a8
  refine ⟨hC', a1, a4, a9, a10, ?_⟩
  have tX : Tri x y (x + y - 2 * e) := by clear * - he1 he2; unfold Tri; omega
  have tD : Tri (x + y - 2 * e) c (x + y - 2 * e + c - 2 * d) := by clear * - hd1 hd2; unfold Tri; omega
  have qD : qAdm r x (y + c - 2 * f) (x + y - 2 * e + c - 2 * d) := by rw [hAe]; exact hD1
  have q1 : qAdm r c x (c + x - 2 * h) := by rw [add_comm c x]; exact qAdm_symm12 hZ
  have q2 : qAdm r (c + x - 2 * h) y (x + y - 2 * e + c - 2 * d) := by rw [add_comm c x, hAe]; exact hD2
  have hX2 : x + y - 2 * e ≤ 2 * r - 2 := by clear * - hx hy hr; omega
  have hD2' : x + y - 2 * e + c - 2 * d ≤ 2 * r - 2 - (x + y - 2 * e) + c := by
    clear * - hd2 h2 hDr; omega
  unfold HexAbove at hC' hC0
  unfold hexLimTerm
  rw [if_pos hC', if_pos hC0, aD, aX, hexLimR_reflect hr hY qD q1 q2 tX tD h1o h2o,
    Rbr_reflect hr hX2 tD.2.1 hD2' tD.1]
  push_cast
  ring

/-- **The limits above the level sum to zero**: the reflection `X ↔ 2r - 2 - X` pairs them with opposite values. -/
theorem sum_hexLimTerm {r : ℕ} (hr : 2 ≤ r) {x y c f g h l : ℕ}
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g)) :
    ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1), hexLimTerm r x y c f g h l e d = 0 := by
  rw [← sum_product (range (x + 1)) (range (c + 1)) (fun p => hexLimTerm r x y c f g h l p.1 p.2)]
  have hT0 : ∀ p : ℕ × ℕ, ¬ HexAbove r x y c f g h l p.1 p.2 → hexLimTerm r x y c f g h l p.1 p.2 = 0 :=
    fun p hp => by unfold hexLimTerm; rw [if_neg (by unfold HexAbove at hp; exact hp)]
  let σ : ℕ × ℕ → ℕ × ℕ := fun p => if HexAbove r x y c f g h l p.1 p.2 then
    (x + y - p.1 + 1 - r, r - 1 + p.2 + 2 * p.1 - x - y) else p
  have hσ : ∀ p, HexAbove r x y c f g h l p.1 p.2 → σ p = (x + y - p.1 + 1 - r, r - 1 + p.2 + 2 * p.1 - x - y) :=
    fun p hp => if_pos hp
  have hσ' : ∀ p, ¬ HexAbove r x y c f g h l p.1 p.2 → σ p = p := fun p hp => if_neg hp
  refine sum_involution (fun p _ => σ p) (fun p _ => ?_) (fun p _ hne => ?_) (fun p hp => ?_) (fun p _ => ?_)
  · by_cases ha : HexAbove r x y c f g h l p.1 p.2
    · rw [hσ p ha, (hexAbove_reflect hr hY hD1 hZ hD2 ha).2.2.2.2.2, add_neg_cancel]
    · rw [hσ' p ha, hT0 p ha, add_zero]
  · by_cases ha : HexAbove r x y c f g h l p.1 p.2
    · intro heq
      have hR := (hexAbove_reflect hr hY hD1 hZ hD2 ha).2.2.2.2.2
      rw [hσ p ha] at heq
      rw [show x + y - p.1 + 1 - r = p.1 from congrArg Prod.fst heq,
        show r - 1 + p.2 + 2 * p.1 - x - y = p.2 from congrArg Prod.snd heq] at hR
      exact hne (by linear_combination (1 / 2 : ℂ) * hR)
    · exact absurd (hT0 p ha) hne
  · by_cases ha : HexAbove r x y c f g h l p.1 p.2
    · obtain ⟨-, a1, a4, -⟩ := hexAbove_reflect hr hY hD1 hZ hD2 ha
      rw [hσ p ha, mem_product, mem_range, mem_range]
      exact ⟨by omega, by omega⟩
    · rw [hσ' p ha]; exact hp
  · by_cases ha : HexAbove r x y c f g h l p.1 p.2
    · obtain ⟨ha', -, -, a9, a10, -⟩ := hexAbove_reflect hr hY hD1 hZ hD2 ha
      show σ (σ p) = p
      rw [hσ p ha, hσ _ ha', a9, a10]
    · show σ (σ p) = p
      rw [hσ' p ha, hσ' p ha]

/-- **The hexagon at the root of unity** `q = e^{iπ/r}`, for spins within the level. -/
theorem hexagon_root {r : ℕ} (hr : 2 ≤ r) {x y c f g h l : ℕ} (hxy : 1 ≤ x + y) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f)
    (hhc : h ≤ c) (hhx : h ≤ x) (hlZ : l ≤ c + x - 2 * h) (hly : l ≤ y)
    (hDl : x + c - 2 * h + y - 2 * l = x + (y + c - 2 * f) - 2 * g)
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g)) :
    ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1), hexTerm (Real.pi / r) x y c f g h l e d =
      twistEig (qE (Real.pi / r / 2)) y c f * twistEig (qE (Real.pi / r / 2)) x c h *
        klCoef (qE (Real.pi / r)) x c y h l f g := by
  refine hexagon_root_of_pairs hr hxy hxc hfy hfc hgx hgY hhc hhx hlZ hly hDl hY hD1 hZ hD2 ?_
  have hlim : Tendsto (fun θ => ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
      if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then 0 else hexTerm θ x y c f g h l e d)
      (𝓝[≠] (Real.pi / r)) (𝓝 (∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then 0 else hexLimTerm r x y c f g h l e d)) := by
    refine tendsto_finset_sum _ fun e _ => tendsto_finset_sum _ fun d _ => ?_
    by_cases hin : InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d
    · simp only [if_pos hin]; exact tendsto_const_nhds
    · simp only [if_neg hin]; exact tendsto_hexTerm_above hr hY hD1 hZ hD2 hin
  convert hlim using 2
  refine (Eq.trans ?_ (sum_hexLimTerm (l := l) hr hY hD1 hZ hD2)).symm
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  by_cases hin : InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d
  · rw [if_pos hin]
    have hna : ¬ HexAbove r x y c f g h l e d := by
      rintro ⟨-, -, h1, -⟩
      have := hin.1.2
      omega
    unfold hexLimTerm
    rw [if_neg (by unfold HexAbove at hna; exact hna)]
  · rw [if_neg hin]

end Lightlike.TV
