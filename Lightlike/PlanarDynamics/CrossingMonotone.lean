import Lightlike.PlanarDynamics.Transversal
import Lightlike.PlanarDynamics.CrossingArc
import Lightlike.PL.JordanCurve

/-!
# An orbit crosses a transversal monotonically

Setting: `f : ℝ × ℝ → ℝ × ℝ` of class `C¹`, a regular point `x₀`, `n = transDir f x₀` (`f x₀` turned by a right
angle) and `δ > 0` with `det (n, f x) > 0` on `B(x₀, δ)` (`exists_transversal`). The transversal is
`Σ = B(x₀, δ) ∩ {φ = 0}`, `φ x = det (n, x − x₀)`, and points of `Σ` are ordered by `ψ x = det (x − x₀, f x₀)`.

## Main result

* `crossings_monotone`: if a solution meets `Σ` at times `t₁ < t₂ < t₃`, and not in between, with
  `γ t₁ ≠ γ t₂`, then `ψ (γ t₂)` lies strictly between `ψ (γ t₁)` and `ψ (γ t₃)`.

The proof is the classical one through the Jordan curve theorem (`Lightlike.PL.jordan_curve_theorem`): the orbit arc
from `γ t₁` to `γ t₂` and the segment of `Σ` back to `γ t₁` form a Jordan curve `C` (`exists_circle_param`,
`injOn_of_successive`). Near the segment the two sides `φ > 0`, `φ < 0` lie in different components of the
complement; the orbit enters the side `φ > 0` at `γ t₂` (the arc arrives there from `φ < 0`), cannot cross the arc
(uniqueness) and crosses the segment only towards `φ > 0`, so it next meets `Σ` beyond `γ t₂`.

## Coordinates

`Ψ s τ = x₀ + s n + τ f x₀` has `φ (Ψ s τ) = τ N` and `ψ (Ψ s τ) = s N`, `N = |f x₀|²`; the tube lemma
`exists_tube` keeps `Ψ s τ` out of a compact set for `s` in a compact interval and small `|τ|`.
-/

open Set Metric Filter Topology

namespace Lightlike.PlanarDynamics

section Coordinates

variable (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ)

/-- The coordinate along the transversal, `ψ x = det (x − x₀, f x₀)`. -/
def psi (x : ℝ × ℝ) : ℝ := det2 (x - x₀) (f x₀)

/-- The affine chart `Ψ s τ = x₀ + s n + τ f x₀`. -/
def chart (s τ : ℝ) : ℝ × ℝ := x₀ + s • transDir f x₀ + τ • f x₀

/-- `N = |f x₀|²`. -/
def normSq : ℝ := (f x₀).1 ^ 2 + (f x₀).2 ^ 2

lemma phi_chart (s τ : ℝ) : phi f x₀ (chart f x₀ s τ) = τ * normSq f x₀ := by
  simp [phi, chart, det2, transDir, normSq]; ring

lemma psi_chart (s τ : ℝ) : psi f x₀ (chart f x₀ s τ) = s * normSq f x₀ := by
  simp [psi, chart, det2, transDir, normSq]; ring

lemma continuous_phi : Continuous (phi f x₀) := by unfold phi det2; fun_prop

lemma continuous_psi : Continuous (psi f x₀) := by unfold psi det2; fun_prop

lemma continuous_chart : Continuous fun p : ℝ × ℝ => chart f x₀ p.1 p.2 := by unfold chart; fun_prop

lemma normSq_pos (hx₀ : f x₀ ≠ 0) : 0 < normSq f x₀ := by
  unfold normSq
  by_contra h; push Not at h; apply hx₀
  exact Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg (f x₀).1, sq_nonneg (f x₀).2])
    (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg (f x₀).1, sq_nonneg (f x₀).2])

/-- Every point is `Ψ (ψ z / N) (φ z / N)`. -/
lemma chart_phi_psi (hx₀ : f x₀ ≠ 0) (z : ℝ × ℝ) :
    chart f x₀ (psi f x₀ z / normSq f x₀) (phi f x₀ z / normSq f x₀) = z := by
  have hN := (normSq_pos f x₀ hx₀).ne'
  simp only [chart, psi, phi, det2, transDir, normSq] at hN ⊢
  ext <;> simp <;> field_simp <;> ring

lemma dist_chart (s τ τ' : ℝ) : dist (chart f x₀ s τ) (chart f x₀ s τ') = |τ - τ'| * ‖f x₀‖ := by
  rw [dist_eq_norm, show chart f x₀ s τ - chart f x₀ s τ' = (τ - τ') • f x₀ by
    simp only [chart]; rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]

/-- **Tube lemma**: if the base `Ψ (J × {0})`, `J` compact, misses a closed set `A`, so does `Ψ (J × (−ε, ε))` for
some `ε > 0`. -/
lemma exists_tube {A : Set (ℝ × ℝ)} (hA : IsClosed A) {a b : ℝ}
    (hbase : ∀ s ∈ Icc a b, chart f x₀ s 0 ∉ A) :
    ∃ ε > 0, ∀ s ∈ Icc a b, ∀ τ, |τ| < ε → chart f x₀ s τ ∉ A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ _ => notMem_empty _⟩
  rcases (Icc a b).eq_empty_or_nonempty with hJ | hJ
  · exact ⟨1, one_pos, fun s hs => by rw [hJ] at hs; exact absurd hs (notMem_empty _)⟩
  have hcont : ContinuousOn (fun s => infDist (chart f x₀ s 0) A) (Icc a b) :=
    ((continuous_infDist_pt A).comp ((continuous_chart f x₀).comp (continuous_id.prodMk continuous_const))).continuousOn
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hJ hcont
  have hpos : 0 < infDist (chart f x₀ s₀ 0) A := (hA.notMem_iff_infDist_pos hne).1 (hbase s₀ hs₀)
  refine ⟨infDist (chart f x₀ s₀ 0) A / (‖f x₀‖ + 1), by positivity, fun s hs τ hτ hmem => ?_⟩
  have h1 : infDist (chart f x₀ s 0) A ≤ dist (chart f x₀ s 0) (chart f x₀ s τ) := infDist_le_dist_of_mem hmem
  rw [dist_chart, zero_sub, abs_neg] at h1
  have h2 : infDist (chart f x₀ s₀ 0) A ≤ infDist (chart f x₀ s 0) A := hmin hs
  have h3 : |τ| * ‖f x₀‖ < infDist (chart f x₀ s₀ 0) A := by
    have hm : 0 ≤ ‖f x₀‖ := norm_nonneg _
    calc |τ| * ‖f x₀‖ ≤ |τ| * (‖f x₀‖ + 1) := by nlinarith [abs_nonneg τ]
      _ < infDist (chart f x₀ s₀ 0) A / (‖f x₀‖ + 1) * (‖f x₀‖ + 1) :=
        mul_lt_mul_of_pos_right hτ (by positivity)
      _ = infDist (chart f x₀ s₀ 0) A := div_mul_cancel₀ _ (by positivity)
  linarith

/-- The transversal `Σ = B(x₀, δ) ∩ {φ = 0}`. -/
def transversal (δ : ℝ) : Set (ℝ × ℝ) := ball x₀ δ ∩ {x | phi f x₀ x = 0}

lemma phi_lineMap (x y : ℝ × ℝ) (c : ℝ) :
    phi f x₀ (AffineMap.lineMap x y c) = (1 - c) * phi f x₀ x + c * phi f x₀ y := by
  simp [phi, det2, AffineMap.lineMap_apply]; ring

lemma psi_lineMap (x y : ℝ × ℝ) (c : ℝ) :
    psi f x₀ (AffineMap.lineMap x y c) = (1 - c) * psi f x₀ x + c * psi f x₀ y := by
  simp [psi, det2, AffineMap.lineMap_apply]; ring

/-- The segment between two points of `Σ` lies in `Σ`. -/
lemma segment_subset_transversal {δ : ℝ} {x y : ℝ × ℝ} (hx : x ∈ transversal f x₀ δ)
    (hy : y ∈ transversal f x₀ δ) : segment ℝ x y ⊆ transversal f x₀ δ := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨(convex_ball x₀ δ).segment_subset hx.1 hy.1 ?_, ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨c, hc, rfl⟩
  · show phi f x₀ _ = 0
    rw [phi_lineMap, show phi f x₀ x = 0 from hx.2, show phi f x₀ y = 0 from hy.2]; ring

end Coordinates

section Jordan

variable {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ}

/-- **The Jordan curve of two successive crossings**: the orbit arc `γ [t₁, t₂]` and the segment from `γ t₂` back
to `γ t₁` bound two components `U`, `V` of the complement, each with frontier the curve. -/
theorem exists_jordan (hf : ContDiff ℝ 1 f) {γ : ℝ → ℝ × ℝ} {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hγ : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (f (γ t)) t) (h₁ : γ t₁ ∈ transversal f x₀ δ)
    (h₂ : γ t₂ ∈ transversal f x₀ δ) (hbetween : ∀ t ∈ Ioo t₁ t₂, γ t ∉ transversal f x₀ δ)
    (hne : γ t₁ ≠ γ t₂) :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₂) (γ t₁))ᶜ ∧
      frontier U = γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₂) (γ t₁) ∧
      frontier V = γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₂) (γ t₁) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set g : ℝ → ℝ × ℝ := fun u => if u ≤ Real.pi then γ (t₁ + u / Real.pi * (t₂ - t₁))
    else AffineMap.lineMap (γ t₂) (γ t₁) ((u - Real.pi) / Real.pi)
  have harc : ∀ u, u ≤ Real.pi → g u = γ (t₁ + u / Real.pi * (t₂ - t₁)) := fun u hu => ite_eq_left hu
  have hseg : ∀ u, Real.pi < u → g u = AffineMap.lineMap (γ t₂) (γ t₁) ((u - Real.pi) / Real.pi) :=
    fun u hu => ite_eq_right (not_le.2 hu)
  -- the time of the arc parameter `u`
  have htime : ∀ u ∈ Icc 0 Real.pi, t₁ + u / Real.pi * (t₂ - t₁) ∈ Icc t₁ t₂ := by
    intro u hu
    have h0 : 0 ≤ u / Real.pi := div_nonneg hu.1 hπ.le
    have h1 : u / Real.pi ≤ 1 := (div_le_one hπ).2 hu.2
    have hd : 0 ≤ t₂ - t₁ := by linarith
    exact ⟨by linarith [mul_nonneg h0 hd], by linarith [mul_le_of_le_one_left hd h1]⟩
  have hcγ : ContinuousOn γ (Icc t₁ t₂) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcont : ContinuousOn g (Icc 0 (2 * Real.pi)) := by
    have hA : ContinuousOn (fun u => γ (t₁ + u / Real.pi * (t₂ - t₁))) (Icc 0 Real.pi) :=
      hcγ.comp (by fun_prop) (fun u hu => htime u hu)
    have hB : ContinuousOn (fun u => AffineMap.lineMap (γ t₂) (γ t₁) ((u - Real.pi) / Real.pi))
        (Icc Real.pi (2 * Real.pi)) := by
      apply Continuous.continuousOn
      exact (AffineMap.lineMap_continuous).comp (by fun_prop)
    have : Icc 0 (2 * Real.pi) = Icc 0 Real.pi ∪ Icc Real.pi (2 * Real.pi) :=
      (Icc_union_Icc_eq_Icc hπ.le (by linarith)).symm
    rw [this]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hA.congr fun u hu => harc u hu.2
    · refine hB.congr fun u hu => ?_
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, harc _ le_rfl]; simp
      · exact hseg u h
  have hSseg : segment ℝ (γ t₂) (γ t₁) ⊆ transversal f x₀ δ := segment_subset_transversal f x₀ h₂ h₁
  have hinj : InjOn γ (Icc t₁ t₂) :=
    injOn_of_successive hf hγ h₁ hbetween hne
  -- the curve is a Jordan curve
  obtain ⟨F, hFc, hFi, hFr⟩ := exists_circle_param hcont (by
      rw [harc 0 hπ.le, hseg _ (by linarith)]; simp [show (2 * Real.pi - Real.pi) / Real.pi = 1 by
        field_simp; ring])
    (by
      intro u hu v hv huv
      have key : ∀ c₁ c₂ : ℝ, AffineMap.lineMap (γ t₂) (γ t₁) c₁ = AffineMap.lineMap (γ t₂) (γ t₁) c₂ →
          c₁ = c₂ := fun c₁ c₂ h => (AffineMap.lineMap_injective ℝ (Ne.symm hne)) h
      -- an arc point on the segment is `γ t₁` or `γ t₂`
      have hcross : ∀ t ∈ Icc t₁ t₂, γ t ∈ transversal f x₀ δ → t = t₁ ∨ t = t₂ := by
        intro t ht hS
        rcases eq_or_lt_of_le ht.1 with h | h
        · exact Or.inl h.symm
        rcases eq_or_lt_of_le ht.2 with h' | h'
        · exact Or.inr h'
        exact absurd hS (hbetween t ⟨h, h'⟩)
      rcases le_or_gt u Real.pi with hu' | hu' <;> rcases le_or_gt v Real.pi with hv' | hv'
      · rw [harc u hu', harc v hv'] at huv
        have := hinj (htime u ⟨hu.1, hu'⟩) (htime v ⟨hv.1, hv'⟩) huv
        have h' : (u / Real.pi) * (t₂ - t₁) = (v / Real.pi) * (t₂ - t₁) := by linarith
        have := mul_right_cancel₀ (sub_ne_zero.2 h12.ne') h'
        field_simp at this; linarith
      · -- arc = segment
        rw [harc u hu', hseg v hv'] at huv
        have hvlt : v < 2 * Real.pi := hv.2
        have hc0 : 0 < (v - Real.pi) / Real.pi := div_pos (by linarith) hπ
        have hc1 : (v - Real.pi) / Real.pi < 1 := (div_lt_one hπ).2 (by linarith)
        have hmem : AffineMap.lineMap (γ t₂) (γ t₁) ((v - Real.pi) / Real.pi) ∈ transversal f x₀ δ :=
          hSseg (by rw [segment_eq_image_lineMap]; exact ⟨_, ⟨hc0.le, hc1.le⟩, rfl⟩)
        rcases hcross _ (htime u ⟨hu.1, hu'⟩) (huv ▸ hmem) with h | h
        · rw [h] at huv
          exact absurd (key _ _ ((AffineMap.lineMap_apply_one (k := ℝ) _ _).trans huv)).symm hc1.ne
        · rw [h] at huv
          exact absurd (key _ _ ((AffineMap.lineMap_apply_zero (k := ℝ) _ _).trans huv)) hc0.ne
      · -- segment = arc
        rw [hseg u hu', harc v hv'] at huv
        have hult : u < 2 * Real.pi := hu.2
        have hc0 : 0 < (u - Real.pi) / Real.pi := div_pos (by linarith) hπ
        have hc1 : (u - Real.pi) / Real.pi < 1 := (div_lt_one hπ).2 (by linarith)
        have hmem : AffineMap.lineMap (γ t₂) (γ t₁) ((u - Real.pi) / Real.pi) ∈ transversal f x₀ δ :=
          hSseg (by rw [segment_eq_image_lineMap]; exact ⟨_, ⟨hc0.le, hc1.le⟩, rfl⟩)
        rcases hcross _ (htime v ⟨hv.1, hv'⟩) (huv ▸ hmem) with h | h
        · rw [h] at huv
          exact absurd (key _ _ (huv.trans (AffineMap.lineMap_apply_one (k := ℝ) _ _).symm)) hc1.ne
        · rw [h] at huv
          exact absurd (key _ _ (huv.trans (AffineMap.lineMap_apply_zero (k := ℝ) _ _).symm)) hc0.ne'
      · rw [hseg u hu', hseg v hv'] at huv
        have := key _ _ huv
        field_simp at this; linarith)
  -- the image of the loop is the arc and the segment
  have himage : g '' Icc 0 (2 * Real.pi) = γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₂) (γ t₁) := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases le_or_gt u Real.pi with h | h
      · exact Or.inl ⟨_, htime u ⟨hu.1, h⟩, (harc u h).symm⟩
      · right; rw [hseg u h, segment_eq_image_lineMap]
        exact ⟨_, ⟨div_nonneg (by linarith) hπ.le, (div_le_one hπ).2 (by linarith [hu.2])⟩, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | hp)
      · refine ⟨(t - t₁) / (t₂ - t₁) * Real.pi, ⟨by
          have := div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 h12).le; positivity, by
          have : (t - t₁) / (t₂ - t₁) ≤ 1 := (div_le_one (sub_pos.2 h12)).2 (by linarith [ht.2])
          nlinarith⟩, ?_⟩
        have hle : (t - t₁) / (t₂ - t₁) * Real.pi ≤ Real.pi := by
          have : (t - t₁) / (t₂ - t₁) ≤ 1 := (div_le_one (sub_pos.2 h12)).2 (by linarith [ht.2])
          nlinarith
        rw [harc _ hle]; congr 1; field_simp; ring
      · rw [segment_eq_image_lineMap] at hp
        obtain ⟨c, hc, rfl⟩ := hp
        rcases eq_or_lt_of_le hc.1 with h0 | h0
        · refine ⟨Real.pi, ⟨hπ.le, by linarith⟩, ?_⟩
          rw [harc _ le_rfl, ← h0, AffineMap.lineMap_apply_zero]; congr 1; field_simp; ring
        · refine ⟨Real.pi + c * Real.pi, ⟨by positivity, by nlinarith [hc.2]⟩, ?_⟩
          rw [hseg _ (by nlinarith)]; congr 1; field_simp; ring
  obtain ⟨U, V, hU, hV, hUc, hVc, hUV, hcov, -, -, hfU, hfV⟩ := Lightlike.PL.jordan_curve_theorem hFc hFi
  rw [hFr, himage] at hcov hfU hfV
  exact ⟨U, V, hU, hV, hUc, hVc, hUV, hcov, hfU, hfV⟩

end Jordan

section Helpers

variable (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ)

/-- Two points of a preconnected subset of the complement lie in the same of two complementary open sets. -/
lemma mem_iff_of_preconnected {U V C S : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hcov : U ∪ V = Cᶜ) (hS : IsPreconnected S) (hSC : S ⊆ Cᶜ) {z w : ℝ × ℝ} (hz : z ∈ S) (hw : w ∈ S) :
    z ∈ U ↔ w ∈ U := by
  rcases hS.subset_or_subset hU hV hUV (hcov ▸ hSC) with h | h
  · exact iff_of_true (h hz) (h hw)
  · exact iff_of_false (Set.disjoint_right.1 hUV (h hz)) (Set.disjoint_right.1 hUV (h hw))

lemma convex_phi_pos (z : ℝ × ℝ) (r : ℝ) : Convex ℝ (ball z r ∩ {x | 0 < phi f x₀ x}) := by
  refine (convex_ball z r).inter ?_
  rw [convex_iff_segment_subset]
  intro a ha b hb
  rw [segment_eq_image_lineMap]
  rintro _ ⟨c, hc, rfl⟩
  show 0 < phi f x₀ _
  rw [phi_lineMap]
  rcases eq_or_lt_of_le hc.1 with h | h
  · rw [← h]; simpa using ha
  · have : 0 ≤ 1 - c := by linarith [hc.2]
    have ha' : (0 : ℝ) < phi f x₀ a := ha
    have hb' : (0 : ℝ) < phi f x₀ b := hb
    positivity

lemma convex_phi_neg (z : ℝ × ℝ) (r : ℝ) : Convex ℝ (ball z r ∩ {x | phi f x₀ x < 0}) := by
  refine (convex_ball z r).inter ?_
  rw [convex_iff_segment_subset]
  intro a ha b hb
  rw [segment_eq_image_lineMap]
  rintro _ ⟨c, hc, rfl⟩
  show phi f x₀ _ < 0
  rw [phi_lineMap]
  have ha' : phi f x₀ a < 0 := ha
  have hb' : phi f x₀ b < 0 := hb
  rcases eq_or_lt_of_le hc.1 with h | h
  · rw [← h]; simpa using ha'
  · have h1 := mul_neg_of_pos_of_neg h hb'
    have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - c by linarith [hc.2]) ha'.le
    linarith

lemma chart_affine (a b c : ℝ) :
    chart f x₀ ((1 - c) * a + c * b) 0 = AffineMap.lineMap (chart f x₀ a 0) (chart f x₀ b 0) c := by
  simp only [chart, AffineMap.lineMap_apply]
  ext <;> simp <;> ring

/-- `|ψ z − ψ w| ≤ (|f₁ x₀| + |f₂ x₀|) ‖z − w‖`. -/
lemma abs_psi_sub_le (z w : ℝ × ℝ) :
    |psi f x₀ z - psi f x₀ w| ≤ (|(f x₀).1| + |(f x₀).2|) * dist z w := by
  have h1 : |(z - w).1| ≤ dist z w := by rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_fst_le (z - w)
  have h2 : |(z - w).2| ≤ dist z w := by rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_snd_le (z - w)
  have e : psi f x₀ z - psi f x₀ w = (z - w).1 * (f x₀).2 - (z - w).2 * (f x₀).1 := by
    simp [psi, det2]; ring
  rw [e]
  calc |(z - w).1 * (f x₀).2 - (z - w).2 * (f x₀).1|
      ≤ |(z - w).1| * |(f x₀).2| + |(z - w).2| * |(f x₀).1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ dist z w * |(f x₀).2| + dist z w * |(f x₀).1| := by gcongr
    _ = (|(f x₀).1| + |(f x₀).2|) * dist z w := by ring

/-- `|φ z − φ w| ≤ (|f₁ x₀| + |f₂ x₀|) ‖z − w‖`. -/
lemma abs_phi_sub_le (z w : ℝ × ℝ) :
    |phi f x₀ z - phi f x₀ w| ≤ (|(f x₀).1| + |(f x₀).2|) * dist z w := by
  have h1 : |(z - w).1| ≤ dist z w := by rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_fst_le (z - w)
  have h2 : |(z - w).2| ≤ dist z w := by rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_snd_le (z - w)
  have e : phi f x₀ z - phi f x₀ w = (f x₀).2 * (z - w).2 + (f x₀).1 * (z - w).1 := by
    simp [phi, det2, transDir]; ring
  rw [e]
  calc |(f x₀).2 * (z - w).2 + (f x₀).1 * (z - w).1|
      ≤ |(f x₀).2| * |(z - w).2| + |(f x₀).1| * |(z - w).1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |(f x₀).2| * dist z w + |(f x₀).1| * dist z w := by gcongr
    _ = (|(f x₀).1| + |(f x₀).2|) * dist z w := by ring

end Helpers

section Periodic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A repeated point between three successive crossings** is only `γ t₃ = γ t₁`: if `γ t = γ t'` with
`t₁ ≤ t' < t ≤ t₃`, uniqueness makes `γ` periodic with period `t − t'`, which shifts the crossing at `t₁` to a
crossing at `t₁ + t − t' ∈ (t₁, t₃]`. -/
lemma repeat_of_crossings {f : E → E} (hf : ContDiff ℝ 1 f) {γ : ℝ → E} {S : Set E} {t₁ t₂ t₃ : ℝ}
    (hγ : ∀ t ∈ Icc t₁ t₃, HasDerivAt γ (f (γ t)) t) (h₁ : γ t₁ ∈ S)
    (hb12 : ∀ t ∈ Ioo t₁ t₂, γ t ∉ S) (hb23 : ∀ t ∈ Ioo t₂ t₃, γ t ∉ S) (hne : γ t₁ ≠ γ t₂)
    {t' t : ℝ} (ht' : t₁ ≤ t') (hlt : t' < t) (ht : t ≤ t₃) (heq : γ t = γ t') : t' = t₁ ∧ t = t₃ := by
  set P := t - t'
  have hP : 0 < P := sub_pos.2 hlt
  have hshift : EqOn (fun s => γ (s + P)) γ (Icc t₁ t') := by
    refine eqOn_of_eq_right hf (fun s hs => ?_) (fun s hs => hγ s ⟨hs.1, hs.2.trans (hlt.le.trans ht)⟩) ?_
    · have := (hγ (s + P) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_add_const s P
      simpa using this
    · simp only [P, add_sub_cancel]; exact heq
  have hc : γ (t₁ + P) = γ t₁ := hshift ⟨le_rfl, ht'⟩
  have hu1 : t₁ < t₁ + P := by linarith
  have hu3 : t₁ + P ≤ t₃ := by linarith
  rcases lt_trichotomy (t₁ + P) t₂ with h | h | h
  · exact absurd (hc ▸ h₁) (hb12 _ ⟨hu1, h⟩)
  · exact absurd (by rw [← h, hc]) hne
  · rcases eq_or_lt_of_le hu3 with h' | h'
    · constructor <;> linarith
    · exact absurd (hc ▸ h₁) (hb23 _ ⟨h, h'⟩)

end Periodic

section ChartFacts

variable (f : ℝ × ℝ → ℝ × ℝ) (x₀ : ℝ × ℝ)

lemma dist_chart2 (s s' τ τ' : ℝ) :
    dist (chart f x₀ s τ) (chart f x₀ s' τ') ≤ |s - s'| * ‖transDir f x₀‖ + |τ - τ'| * ‖f x₀‖ := by
  rw [dist_eq_norm, show chart f x₀ s τ - chart f x₀ s' τ' = (s - s') • transDir f x₀ + (τ - τ') • f x₀ by
    simp only [chart, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

lemma chart_inj (hx₀ : f x₀ ≠ 0) {s s' : ℝ} (h : chart f x₀ s 0 = chart f x₀ s' 0) : s = s' := by
  have := congrArg (psi f x₀) h
  rw [psi_chart, psi_chart] at this
  exact mul_right_cancel₀ (normSq_pos f x₀ hx₀).ne' this

lemma chart_mem_segment {a b s : ℝ} (hs : s ∈ uIcc a b) :
    chart f x₀ s 0 ∈ segment ℝ (chart f x₀ a 0) (chart f x₀ b 0) := by
  rcases eq_or_ne a b with rfl | hab
  · simp at hs; rw [hs]; exact left_mem_segment ℝ _ _
  rw [segment_eq_image_lineMap]
  refine ⟨(s - a) / (b - a), ?_, ?_⟩
  · rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs
      have hba : 0 < b - a := sub_pos.2 (lt_of_le_of_ne h hab)
      exact ⟨div_nonneg (by linarith [hs.1]) hba.le, (div_le_one hba).2 (by linarith [hs.2])⟩
    · rw [uIcc_of_ge h] at hs
      have hba : b - a < 0 := sub_neg.2 (lt_of_le_of_ne h (Ne.symm hab))
      exact ⟨div_nonneg_of_nonpos (by linarith [hs.2]) hba.le, (div_le_one_of_neg hba).2 (by linarith [hs.1])⟩
  · rw [← chart_affine]
    congr 1
    have : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    field_simp; ring

lemma mem_segment_chart {a b : ℝ} {z : ℝ × ℝ} (hz : z ∈ segment ℝ (chart f x₀ a 0) (chart f x₀ b 0)) :
    ∃ s ∈ uIcc a b, z = chart f x₀ s 0 := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  refine ⟨(1 - c) * a + c * b, ?_, (chart_affine f x₀ a b c).symm⟩
  rw [mem_uIcc]
  rcases le_total a b with h | h
  · left; constructor <;> nlinarith [hc.1, hc.2]
  · right; constructor <;> nlinarith [hc.1, hc.2]

/-- A point with `φ = 0` is on the chart's base line, at `s = ψ z / N`. -/
lemma eq_chart_of_phi_eq_zero (hx₀ : f x₀ ≠ 0) {z : ℝ × ℝ} (hz : phi f x₀ z = 0) :
    z = chart f x₀ (psi f x₀ z / normSq f x₀) 0 := by
  conv_lhs => rw [← chart_phi_psi f x₀ hx₀ z]
  rw [hz, zero_div]

end ChartFacts

/-- A time window around `t` in which a curve continuous at `t` stays in an open set. -/
lemma exists_window {γ : ℝ → ℝ × ℝ} {t : ℝ} (hc : ContinuousAt γ t) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (ht : γ t ∈ O) {L : ℝ} (hL : 0 < L) : ∃ η, 0 < η ∧ η < L ∧ ∀ s, |s - t| ≤ η → γ s ∈ O := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hc (hO.mem_nhds ht))
  refine ⟨min (ε / 2) (L / 2), by positivity, by linarith [min_le_right (ε / 2) (L / 2)], fun s hs => h ?_⟩
  rw [mem_ball, Real.dist_eq]; linarith [min_le_left (ε / 2) (L / 2)]

lemma left_notMem_Ioo_min_max (a b : ℝ) : a ∉ Ioo (min a b) (max a b) := by
  intro h
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h; exact lt_irrefl _ h.1
  · rw [max_eq_left hab] at h; exact lt_irrefl _ h.2

lemma right_notMem_Ioo_min_max (a b : ℝ) : b ∉ Ioo (min a b) (max a b) := by
  rw [min_comm, max_comm]; exact left_notMem_Ioo_min_max b a

lemma ne_of_mem_uIcc_of_between {a b s s' : ℝ} (hs : s ∈ Ioo (min a b) (max a b)) (hs' : s' ∈ uIcc s b) :
    s' ≠ a := by
  intro h
  rw [mem_uIcc] at hs'
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hs
    rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hs.1, hs.2]
  · rw [min_eq_right hab, max_eq_left hab] at hs
    rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [hs.1, hs.2]

set_option maxHeartbeats 1200000 in
/-- **An orbit crosses a transversal monotonically.** If a solution of `ẋ = f(x)` (`f` of class `C¹`) meets the
transversal `Σ` at `t₁ < t₂ < t₃`, and not in between, with `γ t₁ ≠ γ t₂`, then `ψ (γ t₂)` lies strictly between
`ψ (γ t₁)` and `ψ (γ t₃)`. -/
theorem crossings_monotone {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : ContDiff ℝ 1 f) (hx₀ : f x₀ ≠ 0)
    (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x))
    {γ : ℝ → ℝ × ℝ} {t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hγ : ∀ t ∈ Icc t₁ t₃, HasDerivAt γ (f (γ t)) t)
    (h₁ : γ t₁ ∈ transversal f x₀ δ) (h₂ : γ t₂ ∈ transversal f x₀ δ) (h₃ : γ t₃ ∈ transversal f x₀ δ)
    (hb12 : ∀ t ∈ Ioo t₁ t₂, γ t ∉ transversal f x₀ δ) (hb23 : ∀ t ∈ Ioo t₂ t₃, γ t ∉ transversal f x₀ δ)
    (hne : γ t₁ ≠ γ t₂) :
    0 < (psi f x₀ (γ t₂) - psi f x₀ (γ t₁)) * (psi f x₀ (γ t₃) - psi f x₀ (γ t₂)) := by
  -- notation
  have hN := normSq_pos f x₀ hx₀
  set N := normSq f x₀ with hNdef
  set s₁ := psi f x₀ (γ t₁) / N
  set s₂ := psi f x₀ (γ t₂) / N
  set s₃ := psi f x₀ (γ t₃) / N
  have hP₁ : γ t₁ = chart f x₀ s₁ 0 := eq_chart_of_phi_eq_zero f x₀ hx₀ h₁.2
  have hP₂ : γ t₂ = chart f x₀ s₂ 0 := eq_chart_of_phi_eq_zero f x₀ hx₀ h₂.2
  have hP₃ : γ t₃ = chart f x₀ s₃ 0 := eq_chart_of_phi_eq_zero f x₀ hx₀ h₃.2
  have hs12 : s₁ ≠ s₂ := fun h => hne (by rw [hP₁, hP₂, h])
  have hγ12 : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (f (γ t)) t := fun t ht => hγ t ⟨ht.1, ht.2.trans h23.le⟩
  have hcont : ∀ t ∈ Icc t₁ t₃, ContinuousAt γ t := fun t ht => (hγ t ht).continuousAt
  set C := γ '' Icc t₁ t₂ ∪ segment ℝ (γ t₂) (γ t₁)
  obtain ⟨U, V, hU, hV, -, -, hUV, hcov, hfU, hfV⟩ := exists_jordan hf h12 hγ12 h₁ h₂ hb12 hne
  have hsameU : ∀ {S : Set (ℝ × ℝ)}, IsPreconnected S → S ⊆ Cᶜ → ∀ {z w}, z ∈ S → w ∈ S → (z ∈ U ↔ w ∈ U) :=
    fun hS hSC _ _ hz hw => mem_iff_of_preconnected hU hV hUV hcov hS hSC hz hw
  have hinj : InjOn γ (Icc t₁ t₂) := injOn_of_successive hf hγ12 h₁ hb12 hne
  have hcross : ∀ t ∈ Icc t₁ t₂, γ t ∈ transversal f x₀ δ → t = t₁ ∨ t = t₂ := by
    intro t ht hS
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr h'
    exact absurd hS (hb12 t ⟨h, h'⟩)
  have hseg_phi : ∀ z ∈ segment ℝ (γ t₂) (γ t₁), phi f x₀ z = 0 := fun z hz =>
    (segment_subset_transversal f x₀ h₂ h₁ hz).2
  have hseg_eq : segment ℝ (γ t₂) (γ t₁) = segment ℝ (chart f x₀ s₂ 0) (chart f x₀ s₁ 0) := by rw [hP₁, hP₂]
  -- windows around the crossings, in which `γ` stays in the ball and `φ ∘ γ` increases
  obtain ⟨η₂, hη₂, hη₂L, hη₂b⟩ := exists_window (hcont t₂ ⟨h12.le, h23.le⟩) isOpen_ball h₂.1
    (lt_min (sub_pos.2 h12) (sub_pos.2 h23))
  have hη₂a : η₂ < t₂ - t₁ := hη₂L.trans_le (min_le_left _ _)
  have hη₂c : η₂ < t₃ - t₂ := hη₂L.trans_le (min_le_right _ _)
  have hmono₂ := strictMonoOn_phi_comp (I := Icc (t₂ - η₂) (t₂ + η₂)) hδ (convex_Icc _ _)
    (fun t ht => hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hη₂b t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hφ₂ : phi f x₀ (γ t₂) = 0 := h₂.2
  have hneg₂ : ∀ t, t₂ - η₂ ≤ t → t < t₂ → phi f x₀ (γ t) < 0 := fun t h h' =>
    hφ₂ ▸ hmono₂ ⟨h, by linarith⟩ ⟨by linarith, by linarith⟩ h'
  have hpos₂ : ∀ t, t₂ < t → t ≤ t₂ + η₂ → 0 < phi f x₀ (γ t) := fun t h h' =>
    hφ₂ ▸ hmono₂ ⟨by linarith, by linarith⟩ ⟨by linarith, h'⟩ h
  obtain ⟨η₁, hη₁, hη₁L, hη₁b⟩ := exists_window (hcont t₁ ⟨le_rfl, (h12.trans h23).le⟩) isOpen_ball h₁.1
    (sub_pos.2 h12)
  have hmono₁ := strictMonoOn_phi_comp (I := Icc t₁ (t₁ + η₁)) hδ (convex_Icc _ _)
    (fun t ht => hγ t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => hη₁b t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hpos₁ : ∀ t, t₁ < t → t ≤ t₁ + η₁ → 0 < phi f x₀ (γ t) := fun t h h' =>
    (show phi f x₀ (γ t₁) = 0 from h₁.2) ▸ hmono₁ ⟨le_rfl, by linarith⟩ ⟨h.le, h'⟩ h
  obtain ⟨η₃, hη₃, hη₃L, hη₃b⟩ := exists_window (hcont t₃ ⟨(h12.trans h23).le, le_rfl⟩) isOpen_ball h₃.1
    (sub_pos.2 h23)
  have hmono₃ := strictMonoOn_phi_comp (I := Icc (t₃ - η₃) t₃) hδ (convex_Icc _ _)
    (fun t ht => hγ t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => hη₃b t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hneg₃ : ∀ t, t₃ - η₃ ≤ t → t < t₃ → phi f x₀ (γ t) < 0 := fun t h h' =>
    (show phi f x₀ (γ t₃) = 0 from h₃.2) ▸ hmono₃ ⟨h, h'.le⟩ ⟨by linarith, le_rfl⟩ h'
  -- the curve is closed
  have hcarc : ContinuousOn γ (Icc t₁ t₂) := fun t ht => (hcont t ⟨ht.1, ht.2.trans h23.le⟩).continuousWithinAt
  have hCcl : IsClosed C := by
    refine ((isCompact_Icc.image_of_continuousOn hcarc).union ?_).isClosed
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  have harcclosed : ∀ a b, Icc a b ⊆ Icc t₁ t₂ → IsClosed (γ '' Icc a b) := fun a b hab =>
    (isCompact_Icc.image_of_continuousOn (hcarc.mono hab)).isClosed
  have hsegS : ∀ {s}, s ∈ uIcc s₁ s₂ → chart f x₀ s 0 ∈ segment ℝ (γ t₂) (γ t₁) := fun hs => by
    rw [hseg_eq]; exact chart_mem_segment f x₀ (uIcc_comm s₁ s₂ ▸ hs)
  have hsegT : segment ℝ (γ t₂) (γ t₁) ⊆ transversal f x₀ δ := segment_subset_transversal f x₀ h₂ h₁
  have hφchart : ∀ s τ, phi f x₀ (chart f x₀ s τ) = τ * N := fun s τ => phi_chart f x₀ s τ
  -- corner at `γ t₂`: the side `φ > 0` misses the curve
  have hP₂A : γ t₂ ∉ γ '' Icc t₁ (t₂ - η₂) := by
    rintro ⟨t, ht, he⟩
    have := hinj ⟨ht.1, by linarith [ht.2]⟩ ⟨h12.le, le_rfl⟩ he
    linarith [ht.2]
  obtain ⟨r₂, hr₂, hcorner₂⟩ : ∃ r₂ > 0, ∀ z ∈ ball (γ t₂) r₂, 0 < phi f x₀ z → z ∉ C := by
    have hne' : (γ '' Icc t₁ (t₂ - η₂)).Nonempty := ⟨γ t₁, t₁, ⟨le_rfl, by linarith⟩, rfl⟩
    refine ⟨_, ((harcclosed _ _ (Icc_subset_Icc le_rfl (by linarith))).notMem_iff_infDist_pos hne').1 hP₂A,
      fun z hz hφ hzC => ?_⟩
    rcases hzC with ⟨t, ht, rfl⟩ | hseg
    · rcases le_or_gt t (t₂ - η₂) with h | h
      · have := infDist_le_dist_of_mem (x := γ t₂) (mem_image_of_mem γ (show t ∈ Icc t₁ (t₂ - η₂) from ⟨ht.1, h⟩))
        rw [mem_ball, dist_comm] at hz; linarith
      · rcases eq_or_lt_of_le ht.2 with h' | h'
        · rw [h'] at hφ; linarith
        · linarith [hneg₂ t h.le h']
    · linarith [hseg_phi z hseg]
  -- corner at `γ t₁`: the side `φ < 0` misses the curve
  have hP₁A : γ t₁ ∉ γ '' Icc (t₁ + η₁) t₂ := by
    rintro ⟨t, ht, he⟩
    have := hinj ⟨by linarith [ht.1], ht.2⟩ ⟨le_rfl, h12.le⟩ he
    linarith [ht.1]
  obtain ⟨r₁, hr₁, hcorner₁⟩ : ∃ r₁ > 0, ∀ z ∈ ball (γ t₁) r₁, phi f x₀ z < 0 → z ∉ C := by
    have hne' : (γ '' Icc (t₁ + η₁) t₂).Nonempty := ⟨γ t₂, t₂, ⟨by linarith, le_rfl⟩, rfl⟩
    refine ⟨_, ((harcclosed _ _ (Icc_subset_Icc (by linarith) le_rfl)).notMem_iff_infDist_pos hne').1 hP₁A,
      fun z hz hφ hzC => ?_⟩
    rcases hzC with ⟨t, ht, rfl⟩ | hseg
    · rcases le_or_gt (t₁ + η₁) t with h | h
      · have := infDist_le_dist_of_mem (x := γ t₁) (mem_image_of_mem γ (show t ∈ Icc (t₁ + η₁) t₂ from ⟨h, ht.2⟩))
        rw [mem_ball, dist_comm] at hz; linarith
      · rcases eq_or_lt_of_le ht.1 with h' | h'
        · rw [← h'] at hφ; linarith [show phi f x₀ (γ t₁) = 0 from h₁.2]
        · linarith [hpos₁ t h' h.le]
    · linarith [hseg_phi z hseg]
  -- interior points of the segment: near them the curve is the line `φ = 0`
  set K := |(f x₀).1| + |(f x₀).2| + 1
  have hK : 0 < K := by positivity
  have hint : ∀ s ∈ Ioo (min s₁ s₂) (max s₁ s₂), ∃ r > 0, ∀ z ∈ ball (chart f x₀ s 0) r,
      (z ∈ C ↔ phi f x₀ z = 0) := by
    intro s hs
    have hsu : s ∈ uIcc s₁ s₂ := Ioo_subset_Icc_self hs
    have hxseg := hsegS hsu
    -- the point is not on the arc
    have hxarc : chart f x₀ s 0 ∉ γ '' Icc t₁ t₂ := by
      rintro ⟨t, ht, he⟩
      rcases hcross t ht (by rw [he]; exact hsegT hxseg) with h | h
      · rw [h, hP₁] at he; have := chart_inj f x₀ hx₀ he
        rw [← this] at hs; exact left_notMem_Ioo_min_max _ _ hs
      · rw [h, hP₂] at he; have := chart_inj f x₀ hx₀ he
        rw [← this] at hs; exact right_notMem_Ioo_min_max _ _ hs
    have hne' : (γ '' Icc t₁ t₂).Nonempty := ⟨γ t₁, t₁, ⟨le_rfl, h12.le⟩, rfl⟩
    have hrA := ((harcclosed _ _ subset_rfl).notMem_iff_infDist_pos hne').1 hxarc
    set d := min (s - min s₁ s₂) (max s₁ s₂ - s)
    have hd : 0 < d := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    refine ⟨min (infDist (chart f x₀ s 0) (γ '' Icc t₁ t₂)) (d * N / K), lt_min hrA (by positivity),
      fun z hz => ⟨fun hzC => ?_, fun hφ => ?_⟩⟩
    · rcases hzC with harc | hseg
      · have h1 := infDist_le_dist_of_mem (x := chart f x₀ s 0) harc
        rw [mem_ball, dist_comm] at hz
        exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le hz (min_le_left _ _))) (lt_irrefl _)
      · exact hseg_phi z hseg
    · right
      rw [eq_chart_of_phi_eq_zero f x₀ hx₀ hφ]
      apply hsegS
      have hlip := abs_psi_sub_le f x₀ z (chart f x₀ s 0)
      rw [psi_chart, ← hNdef] at hlip
      have hzd : dist z (chart f x₀ s 0) < d * N / K :=
        lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _)
      have h1 : (|(f x₀).1| + |(f x₀).2|) * dist z (chart f x₀ s 0) < d * N := by
        have : (|(f x₀).1| + |(f x₀).2|) * dist z (chart f x₀ s 0) ≤ K * dist z (chart f x₀ s 0) := by
          gcongr; linarith
        calc _ ≤ K * dist z (chart f x₀ s 0) := this
          _ < K * (d * N / K) := mul_lt_mul_of_pos_left hzd hK
          _ = d * N := by field_simp
      have h2 : |psi f x₀ z / N - s| < d := by
        rw [div_sub' hN.ne', abs_div, abs_of_pos hN, div_lt_iff₀ hN, mul_comm N s]; linarith
      have hd1 : d ≤ s - min s₁ s₂ := min_le_left _ _
      have hd2 : d ≤ max s₁ s₂ - s := min_le_right _ _
      obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
      rw [mem_uIcc]
      rcases le_total s₁ s₂ with h | h
      · left; rw [min_eq_left h] at hd1; rw [max_eq_right h] at hd2; constructor <;> linarith
      · right; rw [min_eq_right h] at hd1; rw [max_eq_left h] at hd2; constructor <;> linarith
  have hVC : V ⊆ Cᶜ := fun v hv => hcov ▸ Or.inr hv
  have hUC : U ⊆ Cᶜ := fun u hu => hcov ▸ Or.inl hu
  have hdist0 : ∀ s τ, dist (chart f x₀ s τ) (chart f x₀ s 0) = |τ| * ‖f x₀‖ := fun s τ => by
    rw [dist_chart, sub_zero]
  -- the two sides of an interior point lie in different components
  have hside : ∀ s ∈ Ioo (min s₁ s₂) (max s₁ s₂), ∃ r > 0, ∀ τ, 0 < τ → τ * ‖f x₀‖ < r →
      (chart f x₀ s τ ∈ U ↔ chart f x₀ s (-τ) ∉ U) := by
    intro s hs
    obtain ⟨r, hr, hr'⟩ := hint s hs
    refine ⟨r, hr, fun τ hτ hτr => ?_⟩
    have hxC : chart f x₀ s 0 ∈ C := Or.inr (hsegS (Ioo_subset_Icc_self hs))
    have hup : chart f x₀ s τ ∈ ball (chart f x₀ s 0) r ∩ {z | 0 < phi f x₀ z} :=
      ⟨by rw [mem_ball, hdist0, abs_of_pos hτ]; exact hτr, by show 0 < phi f x₀ _; rw [hφchart]; positivity⟩
    have hlo : chart f x₀ s (-τ) ∈ ball (chart f x₀ s 0) r ∩ {z | phi f x₀ z < 0} :=
      ⟨by rw [mem_ball, hdist0, abs_neg, abs_of_pos hτ]; exact hτr,
        by show phi f x₀ _ < 0; rw [hφchart]; nlinarith⟩
    have hHp : ball (chart f x₀ s 0) r ∩ {z | 0 < phi f x₀ z} ⊆ Cᶜ := fun z hz hzC =>
      (ne_of_gt hz.2) ((hr' z hz.1).1 hzC)
    have hHm : ball (chart f x₀ s 0) r ∩ {z | phi f x₀ z < 0} ⊆ Cᶜ := fun z hz hzC =>
      (ne_of_lt hz.2) ((hr' z hz.1).1 hzC)
    have hpp := (convex_phi_pos f x₀ (chart f x₀ s 0) r).isPreconnected
    have hpm := (convex_phi_neg f x₀ (chart f x₀ s 0) r).isPreconnected
    -- a point of the ball off the curve is on one side
    have hclass : ∀ z ∈ ball (chart f x₀ s 0) r, z ∉ C →
        (z ∈ U ↔ chart f x₀ s τ ∈ U) ∨ (z ∈ U ↔ chart f x₀ s (-τ) ∈ U) := by
      intro z hz hzC
      have hφz : phi f x₀ z ≠ 0 := fun h => hzC ((hr' z hz).2 h)
      rcases lt_or_gt_of_ne hφz with h | h
      · exact Or.inr (hsameU hpm hHm ⟨hz, h⟩ hlo)
      · exact Or.inl (hsameU hpp hHp ⟨hz, h⟩ hup)
    have hcl : ∀ W : Set (ℝ × ℝ), frontier W = C → ∃ w ∈ W, w ∈ ball (chart f x₀ s 0) r := by
      intro W hW
      have : chart f x₀ s 0 ∈ closure W := frontier_subset_closure (hW ▸ hxC)
      obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 this r hr
      exact ⟨w, hw, by rw [mem_ball, dist_comm]; exact hd⟩
    constructor
    · intro hu hl
      obtain ⟨v, hv, hvb⟩ := hcl V hfV
      have hvU : v ∈ U := by
        rcases hclass v hvb (hVC hv) with h | h
        · exact h.2 hu
        · exact h.2 hl
      exact Set.disjoint_left.1 hUV hvU hv
    · intro hl
      by_contra hu
      obtain ⟨w, hw, hwb⟩ := hcl U hfU
      rcases hclass w hwb (hUC hw) with h | h
      · exact hu (h.1 hw)
      · exact hl (h.1 hw)
  have htubeset : ∀ a b ε : ℝ, IsPreconnected
      ((fun p : ℝ × ℝ => chart f x₀ p.1 p.2) '' (Icc a b ×ˢ Ioo 0 ε)) := fun a b ε =>
    (isPreconnected_Icc.prod isPreconnected_Ioo).image _ (continuous_chart f x₀).continuousOn
  have htubesetL : ∀ a b ε : ℝ, IsPreconnected
      ((fun p : ℝ × ℝ => chart f x₀ p.1 (-p.2)) '' (Icc a b ×ˢ Ioo 0 ε)) := fun a b ε =>
    (isPreconnected_Icc.prod isPreconnected_Ioo).image _
      ((continuous_chart f x₀).comp (continuous_fst.prodMk continuous_snd.neg)).continuousOn
  have hφarc₂ : ∀ t ∈ Icc t₁ t₂, t₂ - η₂ < t → phi f x₀ (γ t) ≤ 0 := fun t ht h => by
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hφ₂]
    · exact (hneg₂ t h.le h').le
  have hφarc₁ : ∀ t ∈ Icc t₁ t₂, t < t₁ + η₁ → 0 ≤ phi f x₀ (γ t) := fun t ht h => by
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · rw [← h']; exact (show phi f x₀ (γ t₁) = 0 from h₁.2).symm.le
    · exact (hpos₁ t h' h.le).le
  -- upper tube from an interior point to `γ t₂`
  have htubeU : ∀ s ∈ Ioo (min s₁ s₂) (max s₁ s₂), ∃ ε > 0, ∀ τ, 0 < τ → τ < ε →
      (chart f x₀ s τ ∈ U ↔ chart f x₀ s₂ τ ∈ U) := by
    intro s hs
    have hbase : ∀ s' ∈ Icc (min s s₂) (max s s₂), chart f x₀ s' 0 ∉ γ '' Icc t₁ (t₂ - η₂) := by
      rintro s' hs' ⟨t, ht, he⟩
      have hs'u : s' ∈ uIcc s s₂ := hs'
      have hs'12 : s' ∈ uIcc s₁ s₂ :=
        uIcc_subset_uIcc (Ioo_subset_Icc_self hs) right_mem_uIcc hs'u
      have htt : t ∈ Icc t₁ t₂ := ⟨ht.1, by linarith [ht.2]⟩
      rcases hcross t htt (by rw [he]; exact hsegT (hsegS hs'12)) with h | h
      · rw [h, hP₁] at he
        exact ne_of_mem_uIcc_of_between hs hs'u (chart_inj f x₀ hx₀ he).symm
      · linarith [ht.2]
    obtain ⟨ε, hε, hεA⟩ := exists_tube f x₀ (harcclosed _ _ (Icc_subset_Icc le_rfl (by linarith))) hbase
    refine ⟨ε, hε, fun τ hτ hτε => hsameU (htubeset (min s s₂) (max s s₂) ε) ?_
      ⟨(s, τ), ⟨⟨min_le_left _ _, le_max_left _ _⟩, hτ, hτε⟩, rfl⟩
      ⟨(s₂, τ), ⟨⟨min_le_right _ _, le_max_right _ _⟩, hτ, hτε⟩, rfl⟩⟩
    rintro _ ⟨⟨s', τ'⟩, ⟨hs', hτ'0, hτ'ε⟩, rfl⟩ hC
    have hφ' : 0 < phi f x₀ (chart f x₀ s' τ') := by rw [hφchart]; positivity
    rcases hC with ⟨t, ht, he⟩ | hseg
    · rcases le_or_gt t (t₂ - η₂) with h | h
      · exact hεA s' hs' τ' (by rw [abs_of_pos hτ'0]; exact hτ'ε) ⟨t, ⟨ht.1, h⟩, he⟩
      · have := hφarc₂ t ht h; rw [he] at this; linarith
    · linarith [hseg_phi _ hseg]
  -- lower tube from an interior point, under `γ t₁`, to a point of `Σ` beyond it
  have htubeL : ∀ s ∈ Ioo (min s₁ s₂) (max s₁ s₂), ∀ s', s₁ ∈ Ioo (min s' s) (max s' s) →
      chart f x₀ s' 0 ∈ transversal f x₀ δ → ∃ ε > 0, ∀ τ, 0 < τ → τ < ε →
      (chart f x₀ s (-τ) ∈ U ↔ chart f x₀ s' (-τ) ∈ U) := by
    intro s hs s' hs' hs'T
    have hsT : chart f x₀ s 0 ∈ transversal f x₀ δ := hsegT (hsegS (Ioo_subset_Icc_self hs))
    have hs2 : ∀ s'' ∈ uIcc s' s, s'' ≠ s₂ := by
      intro s'' h'' he
      rw [he, mem_uIcc] at h''
      obtain ⟨hs1, hs2'⟩ := hs
      obtain ⟨hs'1, hs'2⟩ := hs'
      rcases le_total s₁ s₂ with h | h <;> rcases le_total s' s with h' | h' <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] at hs1 hs2' hs'1 hs'2 <;>
        rcases h'' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hbase : ∀ s'' ∈ Icc (min s' s) (max s' s), chart f x₀ s'' 0 ∉ γ '' Icc (t₁ + η₁) t₂ := by
      rintro s'' hs'' ⟨t, ht, he⟩
      have hs''T : chart f x₀ s'' 0 ∈ transversal f x₀ δ :=
        segment_subset_transversal f x₀ hs'T hsT (chart_mem_segment f x₀ hs'')
      have htt : t ∈ Icc t₁ t₂ := ⟨by linarith [ht.1], ht.2⟩
      rcases hcross t htt (by rw [he]; exact hs''T) with h | h
      · linarith [ht.1]
      · rw [h, hP₂] at he
        exact hs2 s'' hs'' (chart_inj f x₀ hx₀ he).symm
    obtain ⟨ε, hε, hεA⟩ := exists_tube f x₀ (harcclosed _ _ (Icc_subset_Icc (by linarith) le_rfl)) hbase
    refine ⟨ε, hε, fun τ hτ hτε => hsameU (htubesetL (min s' s) (max s' s) ε) ?_
      ⟨(s, τ), ⟨⟨min_le_right _ _, le_max_right _ _⟩, hτ, hτε⟩, rfl⟩
      ⟨(s', τ), ⟨⟨min_le_left _ _, le_max_left _ _⟩, hτ, hτε⟩, rfl⟩⟩
    rintro _ ⟨⟨s'', τ'⟩, ⟨hs'', hτ'0, hτ'ε⟩, rfl⟩ hC
    have hφ' : phi f x₀ (chart f x₀ s'' (-τ')) < 0 := by rw [hφchart]; nlinarith
    rcases hC with ⟨t, ht, he⟩ | hseg
    · rcases le_or_gt (t₁ + η₁) t with h | h
      · exact hεA s'' hs'' (-τ') (by rw [abs_neg, abs_of_pos hτ'0]; exact hτ'ε) ⟨t, ⟨h, ht.2⟩, he⟩
      · have := hφarc₁ t ht h; rw [he] at this; linarith
    · linarith [hseg_phi _ hseg]
  -- the reference side `W⁺`: just above `γ t₂`
  have hm1 : 0 < ‖f x₀‖ + 1 := by positivity
  have hHp₂ := (convex_phi_pos f x₀ (γ t₂) r₂).isPreconnected
  have hHp₂C : ball (γ t₂) r₂ ∩ {z | 0 < phi f x₀ z} ⊆ Cᶜ := fun z hz => hcorner₂ z hz.1 hz.2
  have hsmall : ∀ {τ r : ℝ}, 0 < τ → τ < r / (‖f x₀‖ + 1) → τ * ‖f x₀‖ < r := by
    intro τ r hτ h
    rw [lt_div_iff₀ hm1] at h; nlinarith [norm_nonneg (f x₀)]
  have hup₂ : ∀ τ, 0 < τ → τ < r₂ / (‖f x₀‖ + 1) →
      chart f x₀ s₂ τ ∈ ball (γ t₂) r₂ ∩ {z | 0 < phi f x₀ z} := fun τ hτ h =>
    ⟨by rw [hP₂, mem_ball, hdist0, abs_of_pos hτ]; exact hsmall hτ h,
      by show 0 < phi f x₀ _; rw [hφchart]; positivity⟩
  set τ₀ := r₂ / (‖f x₀‖ + 1) / 2
  have hτ₀ : 0 < τ₀ := by positivity
  have hq₀ := hup₂ τ₀ hτ₀ (by simp only [τ₀]; exact half_lt_self (by positivity))
  set Wp := chart f x₀ s₂ τ₀ ∈ U
  -- the orbit after `t₂` stays on the side `W⁺`
  have horbC : ∀ t ∈ Ioo t₂ t₃, γ t ∉ C := by
    intro t ht hC
    rcases hC with ⟨t', ht', he⟩ | hseg
    · obtain ⟨-, h⟩ := repeat_of_crossings hf hγ h₁ hb12 hb23 hne ht'.1 (lt_of_le_of_lt ht'.2 ht.1)
        ht.2.le he.symm
      linarith [ht.2]
    · exact hb23 t ht (hsegT hseg)
  have hO : IsPreconnected (γ '' Ioo t₂ t₃) := isPreconnected_Ioo.image γ fun t ht =>
    (hcont t ⟨by linarith [ht.1], ht.2.le⟩).continuousWithinAt
  have hOC : γ '' Ioo t₂ t₃ ⊆ Cᶜ := by rintro _ ⟨t, ht, rfl⟩; exact horbC t ht
  obtain ⟨η', hη', hη'L, hη'b⟩ := exists_window (hcont t₂ ⟨h12.le, h23.le⟩) isOpen_ball (mem_ball_self hr₂)
    (lt_min hη₂ (sub_pos.2 h23))
  have hη'a : η' < η₂ := hη'L.trans_le (min_le_left _ _)
  have hη'c : η' < t₃ - t₂ := hη'L.trans_le (min_le_right _ _)
  have hstar : γ (t₂ + η') ∈ U ↔ Wp := hsameU hHp₂ hHp₂C
    ⟨hη'b _ (by simp [abs_of_pos hη']), hpos₂ _ (by linarith) (by linarith)⟩ hq₀
  have horb : ∀ t ∈ Ioo t₂ t₃, (γ t ∈ U ↔ Wp) := fun t ht =>
    (hsameU hO hOC (mem_image_of_mem γ ht) (mem_image_of_mem γ ⟨by linarith, by linarith⟩)).trans hstar
  -- above an interior point is `W⁺`, below is the other side
  have hlower : ∀ s ∈ Ioo (min s₁ s₂) (max s₁ s₂), ∃ ε > 0, ∀ τ, 0 < τ → τ < ε →
      (chart f x₀ s (-τ) ∈ U ↔ ¬ Wp) := by
    intro s hs
    obtain ⟨ε₁, hε₁, h₁'⟩ := htubeU s hs
    obtain ⟨r, hr, hr'⟩ := hside s hs
    refine ⟨min ε₁ (min (r₂ / (‖f x₀‖ + 1)) (r / (‖f x₀‖ + 1))), by positivity, fun τ hτ hτε => ?_⟩
    have hτ1 : τ < ε₁ := hτε.trans_le (min_le_left _ _)
    have hτ2 : τ < r₂ / (‖f x₀‖ + 1) := hτε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hτ3 : τ < r / (‖f x₀‖ + 1) := hτε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have e1 : chart f x₀ s τ ∈ U ↔ Wp := (h₁' τ hτ hτ1).trans (hsameU hHp₂ hHp₂C (hup₂ τ hτ hτ2) hq₀)
    have e2 := hr' τ hτ (hsmall hτ hτ3)
    tauto
  -- points of the orbit just before `t₃`, close to `γ t₃`, on the side `φ < 0`
  have hbefore : ∀ ρ > 0, ∃ t ∈ Ioo t₂ t₃, γ t ∈ ball (γ t₃) ρ ∧ phi f x₀ (γ t) < 0 := by
    intro ρ hρ
    obtain ⟨η, hη, hηL, hηb⟩ := exists_window (hcont t₃ ⟨(h12.trans h23).le, le_rfl⟩) isOpen_ball
      (mem_ball_self hρ) (lt_min hη₃ (sub_pos.2 h23))
    have hηa : η < η₃ := hηL.trans_le (min_le_left _ _)
    have hηc : η < t₃ - t₂ := hηL.trans_le (min_le_right _ _)
    exact ⟨t₃ - η, ⟨by linarith, by linarith⟩, hηb _ (by simp [abs_of_pos hη]),
      hneg₃ _ (by linarith) (by linarith)⟩
  have hψ : ∀ t, psi f x₀ (γ t) = psi f x₀ (γ t) / N * N := fun t => (div_mul_cancel₀ _ hN.ne').symm
  by_cases hyC : γ t₃ ∈ C
  · exfalso
    -- `γ t₃` is `γ t₁` or an interior point of the segment
    have hcase : γ t₃ = γ t₁ ∨ s₃ ∈ Ioo (min s₁ s₂) (max s₁ s₂) := by
      rcases hyC with ⟨t', ht', he⟩ | hseg
      · obtain ⟨h, -⟩ := repeat_of_crossings hf hγ h₁ hb12 hb23 hne ht'.1 (lt_of_le_of_lt ht'.2 h23)
          le_rfl he.symm
        left; rw [← he, h]
      · rw [hseg_eq] at hseg
        obtain ⟨s, hs, he⟩ := mem_segment_chart f x₀ hseg
        have h3 : s₃ = s := chart_inj f x₀ hx₀ (hP₃ ▸ he)
        by_cases e1 : s = s₁
        · left; rw [hP₃, hP₁, h3, e1]
        by_cases e2 : s = s₂
        · exfalso
          have : γ t₃ = γ t₂ := by rw [hP₃, hP₂, h3, e2]
          obtain ⟨h, -⟩ := repeat_of_crossings hf hγ h₁ hb12 hb23 hne h12.le h23 le_rfl this
          linarith
        right; rw [h3]
        rw [mem_uIcc] at hs
        rcases le_total s₁ s₂ with h | h
        · rw [min_eq_left h, max_eq_right h]
          rcases hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact absurd (le_antisymm a2 (h.trans a1)) e1
          · exact ⟨lt_of_le_of_ne a1 (Ne.symm e1), lt_of_le_of_ne a2 e2⟩
        · rw [min_eq_right h, max_eq_left h]
          rcases hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact ⟨lt_of_le_of_ne a1 (Ne.symm e2), lt_of_le_of_ne a2 e1⟩
          · exact absurd (le_antisymm a2 (h.trans a1)) e2
    rcases hcase with hy1 | hint3
    · -- `γ t₃ = γ t₁`: the side below `γ t₁` is the other side, but the orbit arrives there from `W⁺`
      have hHm₁ := (convex_phi_neg f x₀ (γ t₁) r₁).isPreconnected
      have hHm₁C : ball (γ t₁) r₁ ∩ {z | phi f x₀ z < 0} ⊆ Cᶜ := fun z hz => hcorner₁ z hz.1 hz.2
      obtain ⟨t, ht, htb, htφ⟩ := hbefore r₁ hr₁
      rw [hy1] at htb
      -- an interior point close to `γ t₁`
      set θ := min (1 / 2) (r₁ / (2 * ((|s₂ - s₁| + 1) * (‖transDir f x₀‖ + 1))))
      have hθ : 0 < θ := by positivity
      have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      set s := s₁ + θ * (s₂ - s₁)
      have hsint : s ∈ Ioo (min s₁ s₂) (max s₁ s₂) := by
        rcases lt_or_gt_of_ne hs12 with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [min_eq_right h.le, max_eq_left h.le]
          exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨ε, hε, hε'⟩ := hlower s hsint
      set τ := min (ε / 2) (r₁ / (4 * (‖f x₀‖ + 1)))
      have hτ : 0 < τ := by positivity
      have hτε : τ < ε := (min_le_left _ _).trans_lt (by linarith)
      have hdist : dist (chart f x₀ s (-τ)) (γ t₁) < r₁ := by
        rw [hP₁]
        refine (dist_chart2 f x₀ s s₁ (-τ) 0).trans_lt ?_
        have e1 : |s - s₁| = θ * |s₂ - s₁| := by
          simp only [s, add_sub_cancel_left, abs_mul, abs_of_pos hθ]
        have e2 : |-τ - 0| = τ := by simp [abs_of_pos hτ]
        rw [e1, e2]
        have hθb : θ ≤ r₁ / (2 * ((|s₂ - s₁| + 1) * (‖transDir f x₀‖ + 1))) := min_le_right _ _
        have hτb : τ ≤ r₁ / (4 * (‖f x₀‖ + 1)) := min_le_right _ _
        have h1 : θ * |s₂ - s₁| * ‖transDir f x₀‖ ≤ r₁ / 2 := by
          have hA : 0 ≤ |s₂ - s₁| := abs_nonneg _
          have hB : 0 ≤ ‖transDir f x₀‖ := norm_nonneg _
          calc θ * |s₂ - s₁| * ‖transDir f x₀‖ ≤ θ * ((|s₂ - s₁| + 1) * (‖transDir f x₀‖ + 1)) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hθ.le
            _ ≤ r₁ / (2 * ((|s₂ - s₁| + 1) * (‖transDir f x₀‖ + 1))) *
                ((|s₂ - s₁| + 1) * (‖transDir f x₀‖ + 1)) := by gcongr
            _ = r₁ / 2 := by field_simp
        have h2 : τ * ‖f x₀‖ ≤ r₁ / 4 := by
          have : τ * ‖f x₀‖ ≤ τ * (‖f x₀‖ + 1) := by nlinarith
          calc τ * ‖f x₀‖ ≤ τ * (‖f x₀‖ + 1) := this
            _ ≤ r₁ / (4 * (‖f x₀‖ + 1)) * (‖f x₀‖ + 1) := mul_le_mul_of_nonneg_right hτb hm1.le
            _ = r₁ / 4 := by field_simp
        linarith
      have hlow : chart f x₀ s (-τ) ∈ ball (γ t₁) r₁ ∩ {z | phi f x₀ z < 0} :=
        ⟨hdist, by show phi f x₀ _ < 0; rw [hφchart]; nlinarith⟩
      have := hsameU hHm₁ hHm₁C ⟨htb, htφ⟩ hlow
      have h1 := horb t ht
      have h2 := hε' τ hτ hτε
      tauto
    · -- an interior point: the orbit arrives from below, the side opposite to `W⁺`
      obtain ⟨r, hr, hr'⟩ := hint s₃ hint3
      have hHm := (convex_phi_neg f x₀ (chart f x₀ s₃ 0) r).isPreconnected
      have hHmC : ball (chart f x₀ s₃ 0) r ∩ {z | phi f x₀ z < 0} ⊆ Cᶜ := fun z hz hzC =>
        (ne_of_lt hz.2) ((hr' z hz.1).1 hzC)
      obtain ⟨t, ht, htb, htφ⟩ := hbefore r hr
      rw [hP₃] at htb
      obtain ⟨ε, hε, hε'⟩ := hlower s₃ hint3
      set τ := min (ε / 2) (r / (‖f x₀‖ + 1) / 2)
      have hτ : 0 < τ := by positivity
      have hτε : τ < ε := (min_le_left _ _).trans_lt (by linarith)
      have hτr : τ < r / (‖f x₀‖ + 1) := (min_le_right _ _).trans_lt (half_lt_self (by positivity))
      have hlow : chart f x₀ s₃ (-τ) ∈ ball (chart f x₀ s₃ 0) r ∩ {z | phi f x₀ z < 0} :=
        ⟨by rw [mem_ball, hdist0, abs_neg, abs_of_pos hτ]; exact hsmall hτ hτr,
          by show phi f x₀ _ < 0; rw [hφchart]; nlinarith⟩
      have := hsameU hHm hHmC ⟨htb, htφ⟩ hlow
      have h1 := horb t ht
      have h2 := hε' τ hτ hτε
      tauto
  · -- `γ t₃` is off the curve, so beyond `γ t₁` or beyond `γ t₂` on `Σ`
    have hs3 : s₃ ∉ uIcc s₁ s₂ := fun h => hyC (Or.inr (by rw [hP₃]; exact hsegS h))
    rw [hψ t₁, hψ t₂, hψ t₃]
    have key : 0 < (s₂ - s₁) * (s₃ - s₂) := by
      by_contra hle
      push Not at hle
      -- `γ t₃` lies beyond `γ t₁`: a lower tube joins it to the side below an interior point
      set sm := (s₁ + s₂) / 2 with hsmdef
      have hsm : sm ∈ Ioo (min s₁ s₂) (max s₁ s₂) := by
        rcases lt_or_gt_of_ne hs12 with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨by rw [hsmdef]; linarith, by rw [hsmdef]; linarith⟩
        · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨by rw [hsmdef]; linarith, by rw [hsmdef]; linarith⟩
      have hbeyond : s₁ ∈ Ioo (min s₃ sm) (max s₃ sm) := by
        rw [mem_uIcc] at hs3
        push Not at hs3
        obtain ⟨hA, hB⟩ := hs3
        rcases lt_or_gt_of_ne hs12 with h | h
        · have h3 : s₃ < s₁ := by
            by_contra h'; push Not at h'
            have := hA h'
            nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 this)]
          rw [min_eq_left (by rw [hsmdef]; linarith), max_eq_right (by rw [hsmdef]; linarith)]
          exact ⟨h3, by rw [hsmdef]; linarith⟩
        · have h3 : s₁ < s₃ := by
            by_contra h'; push Not at h'
            have h4 : s₃ < s₂ := by
              by_contra h''; push Not at h''
              have := hB h''; linarith
            nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h4)]
          rw [min_eq_right (by rw [hsmdef]; linarith), max_eq_left (by rw [hsmdef]; linarith)]
          exact ⟨by rw [hsmdef]; linarith, h3⟩
      obtain ⟨ρ, hρ, hρC⟩ := Metric.isOpen_iff.1 hCcl.isOpen_compl (γ t₃) hyC
      obtain ⟨t, ht, htb, -⟩ := hbefore ρ hρ
      obtain ⟨εL, hεL, hL⟩ := htubeL sm hsm s₃ hbeyond (hP₃ ▸ h₃)
      obtain ⟨εm, hεm, hm⟩ := hlower sm hsm
      set τ := min (min (εL / 2) (εm / 2)) (ρ / (‖f x₀‖ + 1) / 2)
      have hτ : 0 < τ := by positivity
      have hτL : τ < εL := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      have hτm : τ < εm := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
      have hτρ : τ < ρ / (‖f x₀‖ + 1) := (min_le_right _ _).trans_lt (half_lt_self (by positivity))
      have hlowy : chart f x₀ s₃ (-τ) ∈ ball (γ t₃) ρ := by
        rw [hP₃, mem_ball, hdist0, abs_neg, abs_of_pos hτ]; exact hsmall hτ hτρ
      have e1 := hsameU (convex_ball (γ t₃) ρ).isPreconnected hρC htb hlowy
      have e2 := hL τ hτ hτL
      have e3 := hm τ hτ hτm
      have e4 := horb t ht
      tauto
    have hN2 : 0 < N * N := mul_pos hN hN
    calc (0 : ℝ) < N * N * ((s₂ - s₁) * (s₃ - s₂)) := mul_pos hN2 key
      _ = _ := by ring

/-- **The crossings of an orbit with a transversal are monotone along it**: for successive crossing times
`u 0 < u 1 < ⋯` (the orbit meets `Σ` at each `u k` and not in between) with `γ (u 0) ≠ γ (u 1)`, the positions
`ψ (γ (u k))` on `Σ` are strictly increasing or strictly decreasing. -/
theorem crossings_strictMono_or_strictAnti {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ} (hf : ContDiff ℝ 1 f)
    (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x)) {γ : ℝ → ℝ × ℝ} {u : ℕ → ℝ}
    (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ) (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ)
    (hne : γ (u 0) ≠ γ (u 1)) :
    StrictMono (fun k => psi f x₀ (γ (u k))) ∨ StrictAnti (fun k => psi f x₀ (γ (u k))) := by
  set d : ℕ → ℝ := fun k => psi f x₀ (γ (u (k + 1))) - psi f x₀ (γ (u k))
  -- points of `Σ` with the same `ψ` coincide
  have hpt : ∀ k l, psi f x₀ (γ (u k)) = psi f x₀ (γ (u l)) → γ (u k) = γ (u l) := by
    intro k l h
    rw [eq_chart_of_phi_eq_zero f x₀ hx₀ (hS k).2, eq_chart_of_phi_eq_zero f x₀ hx₀ (hS l).2, h]
  have hd0 : d 0 ≠ 0 := fun h => hne (hpt 0 1 (by simp only [d] at h; linarith))
  have key : ∀ k, 0 < d 0 * d k := by
    intro k
    induction k with
    | zero => exact mul_self_pos.2 hd0
    | succ k ih =>
      have hdk : d k ≠ 0 := fun h => by rw [h, mul_zero] at ih; exact lt_irrefl _ ih
      have hnek : γ (u k) ≠ γ (u (k + 1)) := fun h => hdk (by simp only [d]; rw [h, sub_self])
      have hmono := crossings_monotone hf hx₀ hδ (hu (Nat.lt_succ_self k)) (hu (Nat.lt_succ_self (k + 1)))
        (fun t ht => hγ t ((hu.monotone (Nat.zero_le k)).trans ht.1)) (hS k) (hS (k + 1)) (hS (k + 2))
        (hb k) (hb (k + 1)) hnek
      have : 0 < d k * d (k + 1) := hmono
      have h3 : 0 < (d 0 * d k) * (d k * d (k + 1)) := mul_pos ih this
      have h4 : (d 0 * d k) * (d k * d (k + 1)) = (d 0 * d (k + 1)) * (d k * d k) := by ring
      rw [h4] at h3
      exact pos_of_mul_pos_left h3 (mul_self_nonneg _)
  rcases lt_or_gt_of_ne hd0 with h | h
  · right
    refine strictAnti_nat_of_succ_lt fun k => ?_
    have := key k
    have : d k < 0 := by nlinarith
    simp only [d] at this; linarith
  · left
    refine strictMono_nat_of_lt_succ fun k => ?_
    have := key k
    have : 0 < d k := by nlinarith
    simp only [d] at this; linarith

/-- **Uniqueness forward in time** for a `C¹` field on the plane: two solutions on `[a, b]` with the same value at `a`
agree on `[a, b]`. -/
lemma eqOn_of_eq_left {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) {γ η : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (f (γ t)) t) (hη : ∀ t ∈ Icc a b, HasDerivAt η (f (η t)) t)
    (ha : γ a = η a) : EqOn γ η (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hab)
  have hcγ : ContinuousOn γ (Icc a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcη : ContinuousOn η (Icc a b) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := ((isCompact_Icc.image_of_continuousOn hcγ).isBounded).subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := ((isCompact_Icc.image_of_continuousOn hcη).isBounded).subset_closedBall 0
  obtain ⟨g, K, L, hK, -, hgf⟩ := exists_cutoff hf (max R₁ R₂)
  have hγg : ∀ t ∈ Icc a b, γ t ∈ closedBall (0 : ℝ × ℝ) (max R₁ R₂) := fun t ht =>
    closedBall_subset_closedBall (le_max_left _ _) (hR₁ ⟨t, ht, rfl⟩)
  have hηg : ∀ t ∈ Icc a b, η t ∈ closedBall (0 : ℝ × ℝ) (max R₁ R₂) := fun t ht =>
    closedBall_subset_closedBall (le_max_right _ _) (hR₂ ⟨t, ht, rfl⟩)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ) (K := K)
    (fun _ _ => hK.lipschitzOnWith) hcγ (fun t ht => ?_) (fun _ _ => mem_univ _) hcη (fun t ht => ?_)
    (fun _ _ => mem_univ _) ha
  · have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    rw [hgf _ (hγg t ht')]; exact (hγ t ht').hasDerivWithinAt
  · have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
    rw [hgf _ (hηg t ht')]; exact (hη t ht').hasDerivWithinAt

/-- **Every orbit crosses a transversal monotonically**: for successive crossing times `u 0 < u 1 < ⋯` of any
solution with `Σ`, the crossing points are all the same point (a closed orbit, met once per period), or their
positions `ψ (γ (u k))` on `Σ` are strictly increasing, or strictly decreasing. -/
theorem crossings_const_or_strictMono_or_strictAnti {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ}
    (hf : ContDiff ℝ 1 f) (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x))
    {γ : ℝ → ℝ × ℝ} {u : ℕ → ℝ} (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ) (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ) :
    (∀ k, γ (u k) = γ (u 0)) ∨ StrictMono (fun k => psi f x₀ (γ (u k))) ∨
      StrictAnti (fun k => psi f x₀ (γ (u k))) := by
  by_cases hne : γ (u 0) = γ (u 1)
  · left
    -- if one step repeats the point, the orbit is periodic and the next step repeats it too
    have step : ∀ k, γ (u k) = γ (u (k + 1)) → γ (u (k + 1)) = γ (u (k + 2)) := by
      intro k hk
      set P := u (k + 1) - u k with hPdef
      have hP : 0 < P := sub_pos.2 (hu (Nat.lt_succ_self k))
      have hu0k : u 0 ≤ u k := hu.monotone (Nat.zero_le k)
      have hper : ∀ t, u k ≤ t → γ (t + P) = γ t := by
        intro t ht
        refine eqOn_of_eq_left hf (a := u k) (b := t) (γ := fun s => γ (s + P)) (η := γ)
          (fun s hs => ?_) (fun s hs => hγ s (hu0k.trans hs.1)) ?_ ⟨ht, le_rfl⟩
        · have := (hγ (s + P) (by linarith [hs.1])).comp_add_const s P
          simpa using this
        · show γ (u k + P) = γ (u k)
          rw [show u k + P = u (k + 1) by simp [P]]; exact hk.symm
      set c := u (k + 1) + P
      have hc : γ c = γ (u (k + 1)) := hper _ (hu.monotone (Nat.le_succ k))
      have hcS : γ c ∈ transversal f x₀ δ := hc ▸ hS (k + 1)
      have h2 : u (k + 2) = c := by
        rcases lt_trichotomy (u (k + 2)) c with h | h | h
        · exfalso
          have hlt : u (k + 1) < u (k + 2) := hu (Nat.lt_succ_self (k + 1))
          have hmem : u (k + 2) - P ∈ Ioo (u k) (u (k + 1)) := ⟨by simp only [P] at h ⊢; linarith,
            by simp only [c] at h; linarith⟩
          have e : γ (u (k + 2)) = γ (u (k + 2) - P) := by
            rw [← hper (u (k + 2) - P) hmem.1.le]; congr 1; ring
          exact hb k _ hmem (e ▸ hS (k + 2))
        · exact h
        · exfalso
          exact hb (k + 1) c ⟨by simp only [c]; linarith, h⟩ hcS
      rw [h2, hc]
    have hall : ∀ k, γ (u k) = γ (u (k + 1)) := by
      intro k
      induction k with
      | zero => exact hne
      | succ k ih => exact step k ih
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← hall k, ih]
  · right
    exact crossings_strictMono_or_strictAnti hf hx₀ hδ hu hγ hS hb hne

/-- **The crossings of every orbit with a transversal form a monotone sequence** on it. -/
theorem crossings_monotone_or_antitone {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {δ : ℝ}
    (hf : ContDiff ℝ 1 f) (hx₀ : f x₀ ≠ 0) (hδ : ∀ x ∈ ball x₀ δ, 0 < det2 (transDir f x₀) (f x))
    {γ : ℝ → ℝ × ℝ} {u : ℕ → ℝ} (hu : StrictMono u) (hγ : ∀ t, u 0 ≤ t → HasDerivAt γ (f (γ t)) t)
    (hS : ∀ k, γ (u k) ∈ transversal f x₀ δ) (hb : ∀ k, ∀ t ∈ Ioo (u k) (u (k + 1)), γ t ∉ transversal f x₀ δ) :
    Monotone (fun k => psi f x₀ (γ (u k))) ∨ Antitone (fun k => psi f x₀ (γ (u k))) := by
  rcases crossings_const_or_strictMono_or_strictAnti hf hx₀ hδ hu hγ hS hb with h | h | h
  · left; intro a b _; simp only [h a, h b, le_refl]
  · exact Or.inl h.monotone
  · exact Or.inr h.antitone

end Lightlike.PlanarDynamics
