import Lightlike.Gauge.Connection.FlatParallelogram
import Lightlike.Gauge.Connection.PathTransport
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Fine chord polygons of a null-homotopic loop have trivial transport

Let `H : [0, 1]² → D` be continuous into an open set `D` on which the curvature vanishes, with the top and the two
sides of the square sent to one point. Cut the square into `M²` cells with `M` large: by uniform continuity each cell
goes into a closed ball inside `D` (a convex set where the connection is flat), so the transports along the two
halves of the boundary of every cell, through straight segments between the images of its corners, agree
(`transport_triangle_convex` twice). Exchanging corners cell by cell (`grid_exchange` with `δ = 0`) and using that the
three constant sides have trivial transport gives: the chord polygon of the bottom edge, `H(τ k, 0) → H(τ (k+1), 0)`,
has transport `1` (`chordPolygon_eq_one`), for any partition `τ` of `[0, 1]` fine enough.
-/

open Set Metric

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]

/-- The transport along a segment of length zero is `1`. -/
lemma IsSegmentTransport.eq_one_of_zero {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {y : E} {U : ℝ → 𝔄}
    (hU : IsSegmentTransport A y 0 U) : U 1 = 1 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ : ℝ => (1 : 𝔄)) (-(A (y + t • (0 : E)) 0 * 1))
      (Icc 0 1) t := fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : 𝔄)
  exact segment_sol_unique hA hU.2 h1 hU.1 ⟨zero_le_one, le_rfl⟩

lemma oprod_eq_one {𝔅 : Type*} [Monoid 𝔅] {f : ℕ → 𝔅} : ∀ n, (∀ k < n, f k = 1) → oprod f n = 1
  | 0, _ => rfl
  | n + 1, h => by rw [oprod_succ, h n (Nat.lt_succ_self n), one_mul, oprod_eq_one n fun k hk => h k (by omega)]

lemma oprod_congr {𝔅 : Type*} [Monoid 𝔅] {f g : ℕ → 𝔅} : ∀ n, (∀ k < n, f k = g k) → oprod f n = oprod g n
  | 0, _ => rfl
  | n + 1, h => by rw [oprod_succ, oprod_succ, h n (Nat.lt_succ_self n), oprod_congr n fun k hk => h k (by omega)]

/-- **Fine chord polygons of a null-homotopy have trivial transport.** -/
theorem chordPolygon_eq_one [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A)
    {D : Set E} (hD : IsOpen D) (hF : ∀ z ∈ D, ∀ ξ η, curvature A z η ξ = 0) {H : ℝ × ℝ → E}
    (hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (hHD : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H p ∈ D)
    {z₀ : E} (htop : ∀ t ∈ Icc (0 : ℝ) 1, H (t, 1) = z₀) (hleft : ∀ s ∈ Icc (0 : ℝ) 1, H (0, s) = z₀)
    (hright : ∀ s ∈ Icc (0 : ℝ) 1, H (1, s) = z₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℕ, 0 < M → 1 / (M : ℝ) ≤ η → ∀ τ : ℕ → ℝ, τ 0 = 0 → τ M = 1 →
      (∀ i ≤ M, τ i ∈ Icc (0 : ℝ) 1) → (∀ i < M, |τ (i + 1) - τ i| ≤ η) → ∀ S : ℕ → ℝ → 𝔄,
      (∀ k < M, IsSegmentTransport A (H (τ k, 0)) (H (τ (k + 1), 0) - H (τ k, 0)) (S k)) →
        oprod (fun k => S k 1) M = 1 := by
  have hAc : Continuous A := hA.continuous
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  set K := H '' Q with hKdef
  have hK : IsCompact K := hQ.image_of_continuousOn hHc
  have hKD : K ⊆ D := by rintro _ ⟨p, hp, rfl⟩; exact hHD p hp
  obtain ⟨r, hr, hrD⟩ := hK.exists_cthickening_subset_open hD hKD
  have ballD : ∀ p ∈ Q, closedBall (H p) r ⊆ D := fun p hp z hz =>
    hrD (mem_cthickening_of_dist_le z (H p) r K ⟨p, hp, rfl⟩ (mem_closedBall.1 hz))
  -- the segments between points of `K` lie in a compact set, where `A` is bounded
  set K2 := (fun w : (E × E) × ℝ => w.1.1 + w.2 • (w.1.2 - w.1.1)) '' ((K ×ˢ K) ×ˢ Icc (0 : ℝ) 1) with hK2
  have hK2c : IsCompact K2 := ((hK.prod hK).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨B₀, hB₀⟩ := hK2c.exists_bound_of_continuousOn hAc.norm.continuousOn
  set Kb := |B₀| with hKb
  have hAK : ∀ z ∈ K2, ‖A z‖ ≤ Kb := fun z hz => ((Real.le_norm_self _).trans (hB₀ z hz)).trans (le_abs_self B₀)
  have segK2 : ∀ p ∈ Q, ∀ q ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, H p + t • (H q - H p) ∈ K2 := fun p hp q hq t ht =>
    ⟨((H p, H q), t), ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, ht⟩, rfl⟩
  set ρ := min r (1 / (2 * Kb + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min hr (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1 (hQ.uniformContinuousOn_of_continuous hHc) ρ hρ0
  refine ⟨δ, hδ, fun M hMpos hMδ τ hτ0 hτM hτI hτs S hS => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hMpos
  set g : ℕ → ℕ → E := fun i j => H (τ i, (j : ℝ) / M) with hgdef
  have inQ : ∀ i j : ℕ, i ≤ M → j ≤ M → (τ i, (j : ℝ) / M) ∈ Q := fun i j hi hj =>
    ⟨hτI i hi, ⟨by positivity, by rw [div_le_one hM0]; exact_mod_cast hj⟩⟩
  have hstep1 : ∀ i : ℕ, |((i + 1 : ℕ) : ℝ) / M - (i : ℝ) / M| ≤ 1 / M := fun i => by
    rw [show ((i + 1 : ℕ) : ℝ) / M - (i : ℝ) / M = 1 / M by push_cast; ring, abs_of_pos (by positivity)]
  have hstep0 : ∀ i : ℕ, |(i : ℝ) / M - (i : ℝ) / M| ≤ 1 / M := fun i => by
    rw [sub_self, abs_zero]; positivity
  have tstep1 : ∀ i < M, |τ (i + 1) - τ i| ≤ δ := hτs
  have tstep0 : ∀ i : ℕ, |τ i - τ i| ≤ δ := fun i => by rw [sub_self, abs_zero]; exact hδ.le
  -- neighbouring grid points are within `ρ`
  have near : ∀ i j i' j' : ℕ, i ≤ M → j ≤ M → i' ≤ M → j' ≤ M →
      |τ i' - τ i| ≤ δ → |(j' : ℝ) / M - (j : ℝ) / M| ≤ 1 / M → dist (g i' j') (g i j) ≤ ρ := by
    intro i j i' j' hi hj hi' hj' h1 h2
    refine huc _ (inQ i' j' hi' hj') _ (inQ i j hi hj) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le h1 (h2.trans hMδ)
  -- a segment between two near grid points has a short transport
  have exT : ∀ i j i' j' : ℕ, ∃ U : ℝ → 𝔄, (i ≤ M → j ≤ M → i' ≤ M → j' ≤ M → dist (g i' j') (g i j) ≤ ρ →
      IsSegmentTransport A (g i j) (g i' j' - g i j) U ∧ ‖U 1‖ ≤ 2) := by
    intro i j i' j'
    by_cases h : i ≤ M ∧ j ≤ M ∧ i' ≤ M ∧ j' ≤ M ∧ dist (g i' j') (g i j) ≤ ρ
    · obtain ⟨hi, hj, hi', hj', hd⟩ := h
      have hlen : ‖g i' j' - g i j‖ ≤ 1 / (2 * Kb + 1) := by
        rw [← dist_eq_norm]; exact hd.trans (min_le_right _ _)
      have hsm : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (g i j + t • (g i' j' - g i j)) (g i' j' - g i j)‖ ≤ 1 / 2 := by
        intro t ht
        have hm := hAK _ (segK2 _ (inQ i j hi hj) _ (inQ i' j' hi' hj') t ht)
        calc ‖A (g i j + t • (g i' j' - g i j)) (g i' j' - g i j)‖
            ≤ ‖A (g i j + t • (g i' j' - g i j))‖ * ‖g i' j' - g i j‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Kb * (1 / (2 * Kb + 1)) := mul_le_mul hm hlen (norm_nonneg _) (by positivity)
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg B₀]
      obtain ⟨U, hU⟩ := exists_segmentTransport hAc _ _ hsm
      exact ⟨U, fun _ _ _ _ _ => ⟨hU, hU.norm_le_two hAc (fun t ht => hsm t ht) le_rfl 1 ⟨zero_le_one, le_rfl⟩⟩⟩
    · exact ⟨0, fun hi hj hi' hj' hd => absurd ⟨hi, hj, hi', hj', hd⟩ h⟩
  choose T hT using exT
  set R : ℕ → ℕ → 𝔄 := fun i j => T i j (i + 1) j 1 with hR
  set V : ℕ → ℕ → 𝔄 := fun i j => T i j i (j + 1) 1 with hV
  have hTR : ∀ i < M, ∀ j ≤ M, IsSegmentTransport A (g i j) (g (i + 1) j - g i j) (T i j (i + 1) j) ∧
      ‖T i j (i + 1) j 1‖ ≤ 2 := fun i hi j hj =>
    hT i j (i + 1) j hi.le hj hi hj (near i j (i + 1) j hi.le hj hi hj (tstep1 i hi) (hstep0 j))
  have hTV : ∀ i ≤ M, ∀ j < M, IsSegmentTransport A (g i j) (g i (j + 1) - g i j) (T i j i (j + 1)) ∧
      ‖T i j i (j + 1) 1‖ ≤ 2 := fun i hi j hj =>
    hT i j i (j + 1) hi hj.le hi hj (near i j i (j + 1) hi hj.le hi hj (tstep0 i) (hstep1 j))
  -- the cells are exact
  have cell : ∀ i < M, ∀ j < M, ‖R i (j + 1) * V i j - V (i + 1) j * R i j‖ ≤ 0 := by
    intro i hi j hj
    have hball := ballD _ (inQ i j hi.le hj.le)
    have mem : ∀ i' j' : ℕ, i' ≤ M → j' ≤ M → |τ i' - τ i| ≤ δ →
        |(j' : ℝ) / M - (j : ℝ) / M| ≤ 1 / M → g i' j' ∈ closedBall (g i j) r := fun i' j' h1 h2 h3 h4 =>
      mem_closedBall.2 ((near i j i' j' hi.le hj.le h1 h2 h3 h4).trans (min_le_left _ _))
    have m00 := mem i j hi.le hj.le (tstep0 i) (hstep0 j)
    have m10 := mem (i + 1) j hi hj.le (tstep1 i hi) (hstep0 j)
    have m01 := mem i (j + 1) hi.le hj (tstep0 i) (hstep1 j)
    have m11 := mem (i + 1) (j + 1) hi hj (tstep1 i hi) (hstep1 j)
    have hdiag := hT i j (i + 1) (j + 1) hi.le hj.le hi hj (near i j (i + 1) (j + 1) hi.le hj.le hi hj
      (tstep1 i hi) (hstep1 j))
    have hR1 := hT i (j + 1) (i + 1) (j + 1) hi.le hj hi hj (near i (j + 1) (i + 1) (j + 1) hi.le hj hi hj
      (tstep1 i hi) (hstep0 (j + 1)))
    have hV1 := hT (i + 1) j (i + 1) (j + 1) hi hj.le hi hj (near (i + 1) j (i + 1) (j + 1) hi hj.le hi hj
      (tstep0 (i + 1)) (hstep1 j))
    have flatB : ∀ z ∈ closedBall (g i j) r, ∀ ξ η, curvature A z η ξ = 0 := fun z hz => hF z (hball hz)
    have e1 := transport_triangle_convex hA (convex_closedBall _ _) flatB m00 m01 m11 (hTV i hi.le j hj).1 hR1.1
      hdiag.1
    have e2 := transport_triangle_convex hA (convex_closedBall _ _) flatB m00 m10 m11 (hTR i hi j hj.le).1 hV1.1
      hdiag.1
    simp only [hR, hV]
    rw [e1, e2, sub_self, norm_zero]
  have hg := grid_exchange (R := R) (V := V) (N := M) (b := 2) (δ := 0) (by norm_num)
    (fun i hi j hj => (hTR i hi j hj).2) (fun i hi j hj => (hTV i hi j hj).2) cell
  simp only [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hg
  -- the constant sides
  have hz : ∀ (i j i' j' : ℕ), g i j = z₀ → g i' j' = z₀ → ∀ U : ℝ → 𝔄,
      IsSegmentTransport A (g i j) (g i' j' - g i j) U → U 1 = 1 := fun i j i' j' h1 h2 U hU => by
    rw [h1, h2, sub_self] at hU; exact hU.eq_one_of_zero hAc
  have gtop : ∀ i ≤ M, g i M = z₀ := fun i hi => by
    simp only [hgdef, div_self hM0.ne']; exact htop _ (hτI i hi)
  have gleft : ∀ j ≤ M, g 0 j = z₀ := fun j hj => by
    simp only [hgdef, hτ0]; exact hleft _ (inQ 0 j (Nat.zero_le _) hj).2
  have gright : ∀ j ≤ M, g M j = z₀ := fun j hj => by
    simp only [hgdef, hτM]; exact hright _ (inQ M j le_rfl hj).2
  have cN : oprod (fun j => V M j) M = 1 := oprod_eq_one M fun j hj =>
    hz M j M (j + 1) (gright j hj.le) (gright (j + 1) hj) _ (hTV M le_rfl j hj).1
  have rN : oprod (fun i => R i M) M = 1 := oprod_eq_one M fun i hi =>
    hz i M (i + 1) M (gtop i hi.le) (gtop (i + 1) hi) _ (hTR i hi M le_rfl).1
  have c0 : oprod (fun j => V 0 j) M = 1 := oprod_eq_one M fun j hj =>
    hz 0 j 0 (j + 1) (gleft j hj.le) (gleft (j + 1) hj) _ (hTV 0 (Nat.zero_le _) j hj).1
  rw [cN, rN, c0, one_mul, one_mul] at hg
  -- the bottom row is the given chord polygon
  rw [← hg]
  refine oprod_congr M fun k hk => ?_
  have hb := (hTR k hk 0 (Nat.zero_le _)).1
  have hSk := hS k hk
  have e0 : ∀ i : ℕ, g i 0 = H (τ i, 0) := fun i => by simp [hgdef]
  rw [e0, e0] at hb
  obtain ⟨Bq, hBq⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hAc.comp (by fun_prop :
    Continuous fun t : ℝ => H (τ k, 0) + t • (H (τ (k + 1), 0) - H (τ k, 0)))).clm_apply
    continuous_const).continuousOn
  exact segmentTransport_unique (B := Real.toNNReal Bq) (fun t ht => (hBq t ht).trans (Real.le_coe_toNNReal _))
    hSk hb ⟨zero_le_one, le_rfl⟩


/-- **A chord against the arc, to second order**: on an interval `[s, r]` where `g` is `C¹` with `‖g'‖ ≤ M_g`, `U`
solves the transport equation along `g`, `‖U‖ ≤ B_U`, `‖A‖ ≤ K_A` and `A` is `L`-Lipschitz near `g s`, the transport
`S` along the chord `g s → g r` satisfies `‖U r - S(1) U s‖ ≤ C (r - s)²`. -/
theorem chord_step [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄} (hAc : Continuous A) {g : ℝ → E}
    (hg : ContDiff ℝ 1 g) {s r : ℝ} (hsr : s ≤ r) {U : ℝ → 𝔄}
    (hUc : ContinuousOn U (Icc s r))
    (hU : ∀ t ∈ Ico s r, HasDerivWithinAt U (-(A (g t) (deriv g t) * U t)) (Ici t) t)
    {Mg BU KA L ρ : ℝ} (hMg0 : 0 ≤ Mg) (hBU0 : 0 ≤ BU) (hKA0 : 0 ≤ KA) (hL0 : 0 ≤ L)
    (hMg : ∀ t ∈ Icc s r, ‖deriv g t‖ ≤ Mg) (hBU : ∀ t ∈ Icc s r, ‖U t‖ ≤ BU)
    (hKAg : ∀ t ∈ Icc s r, ‖A (g t)‖ ≤ KA) (hKAc : ∀ τ ∈ Icc (0 : ℝ) 1, ‖A (g s + τ • (g r - g s))‖ ≤ KA)
    (hLip : ∀ z, ‖z - g s‖ ≤ ρ → ‖A z - A (g s)‖ ≤ L * ‖z - g s‖)
    (hρ : Mg * (r - s) ≤ ρ) (hsmall : KA * (Mg * (r - s)) ≤ 1 / 2) {S : ℝ → 𝔄}
    (hS : IsSegmentTransport A (g s) (g r - g s) S) :
    ‖U r - S 1 * U s‖ ≤
      ((L * Mg ^ 2 * BU + KA ^ 2 * Mg ^ 2 * BU) + (2 * L + 2 * KA ^ 2) * Mg ^ 2 * BU) * (r - s) ^ 2 := by
  set h := r - s with hh
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t => ((hg.differentiable one_ne_zero) t).hasDerivAt
  -- `‖g t - g s‖ ≤ M_g (t - s)`
  have hgmv : ∀ t ∈ Icc s r, ‖g t - g s‖ ≤ Mg * (t - s) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => (hgd t).hasDerivWithinAt)
      (fun t ht => hMg t (Ico_subset_Icc_self ht))
  set Δ := g r - g s with hΔ
  have hΔn : ‖Δ‖ ≤ Mg * h := hgmv r ⟨hsr, le_rfl⟩
  -- `‖U t - U s‖ ≤ K_A M_g B_U (t - s)`
  have hUmv : ∀ t ∈ Icc s r, ‖U t - U s‖ ≤ KA * Mg * BU * (t - s) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment hUc hU fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      rw [norm_neg]
      calc ‖A (g t) (deriv g t) * U t‖ ≤ ‖A (g t) (deriv g t)‖ * ‖U t‖ := norm_mul_le _ _
        _ ≤ (KA * Mg) * BU := mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hKAg t ht') (hMg t ht') (norm_nonneg _) hKA0)) (hBU t ht') (norm_nonneg _) (by positivity)
        _ = KA * Mg * BU := by ring
  -- the arc to first order
  set F : ℝ → 𝔄 := fun t => U t - (1 - A (g s) (g t - g s)) * U s with hF
  have hFd : ∀ t ∈ Ico s r,
      HasDerivWithinAt F (-(A (g t) (deriv g t) * U t) + A (g s) (deriv g t) * U s) (Ici t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => A (g s) (g t - g s)) (A (g s) (deriv g t)) t := by
      exact (A (g s)).hasFDerivAt.comp_hasDerivAt t ((hgd t).sub_const (g s))
    have h2 := ((h1.const_sub 1).mul_const (U s)).hasDerivWithinAt (s := Ici t)
    have h3 := (hU t ht).sub h2
    convert h3 using 1
    simp only [neg_mul, sub_neg_eq_add]
  have hFc : ContinuousOn F (Icc s r) := hUc.sub (by
    have : Continuous fun t => (1 - A (g s) (g t - g s)) * U s :=
      (continuous_const.sub ((A (g s)).continuous.comp (hg.continuous.sub continuous_const))).mul continuous_const
    exact this.continuousOn)
  have hFb : ∀ t ∈ Ico s r, ‖-(A (g t) (deriv g t) * U t) + A (g s) (deriv g t) * U s‖ ≤
      (L * Mg ^ 2 * BU + KA ^ 2 * Mg ^ 2 * BU) * h := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have e : -(A (g t) (deriv g t) * U t) + A (g s) (deriv g t) * U s =
        -((A (g t) - A (g s)) (deriv g t) * U t) - A (g s) (deriv g t) * (U t - U s) := by
      simp only [ContinuousLinearMap.sub_apply, sub_mul, mul_sub]; abel
    rw [e]
    have hts : t - s ≤ h := by rw [hh]; linarith [ht'.2]
    have hgt : ‖g t - g s‖ ≤ Mg * h := (hgmv t ht').trans (mul_le_mul_of_nonneg_left hts hMg0)
    have hL1 : ‖A (g t) - A (g s)‖ ≤ L * (Mg * h) := (hLip _ (hgt.trans (by rw [hh]; exact hρ))).trans
      (mul_le_mul_of_nonneg_left hgt hL0)
    calc ‖-((A (g t) - A (g s)) (deriv g t) * U t) - A (g s) (deriv g t) * (U t - U s)‖
        ≤ ‖(A (g t) - A (g s)) (deriv g t)‖ * ‖U t‖ + ‖A (g s) (deriv g t)‖ * ‖U t - U s‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
          rw [norm_neg]; exact norm_mul_le _ _
      _ ≤ (L * (Mg * h) * Mg) * BU + (KA * Mg) * (KA * Mg * BU * h) := by
          refine add_le_add (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hL1 (hMg t ht') (norm_nonneg _) (by positivity))) (hBU t ht') (norm_nonneg _) (by positivity))
            (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hKAg s ⟨le_rfl, hsr⟩) (hMg t ht')
              (norm_nonneg _) hKA0)) ((hUmv t ht').trans (mul_le_mul_of_nonneg_left hts (by positivity)))
              (norm_nonneg _) (by positivity))
      _ = (L * Mg ^ 2 * BU + KA ^ 2 * Mg ^ 2 * BU) * h := by ring
  have hFr := norm_image_sub_le_of_norm_deriv_right_le_segment hFc hFd hFb r ⟨hsr, le_rfl⟩
  have hFs : F s = 0 := by simp [hF]
  rw [hFs, sub_zero] at hFr
  -- the chord to first order
  set G : ℝ → 𝔄 := fun τ => S τ - (1 - τ • A (g s) Δ) with hG
  have hm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖A (g s + τ • Δ) Δ‖ ≤ KA * (Mg * h) := fun τ hτ =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hKAc τ hτ) hΔn (norm_nonneg _) hKA0)
  have hm2 : KA * (Mg * h) ≤ 1 / 2 := by rw [hh]; exact hsmall
  have hS2 := hS.norm_le_two hAc hm hm2
  have hS1 := hS.norm_sub_one_le hAc hm hm2
  have hGd : ∀ τ ∈ Ico (0 : ℝ) 1, HasDerivWithinAt G (-(A (g s + τ • Δ) Δ * S τ) + A (g s) Δ) (Ici τ) τ := by
    intro τ hτ
    have h1 := (hS.2 τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hτ)
    have h2 : HasDerivWithinAt (fun τ : ℝ => 1 - τ • A (g s) Δ) (-A (g s) Δ) (Ici τ) τ := by
      simpa using (((hasDerivAt_id τ).smul_const (A (g s) Δ)).const_sub 1).hasDerivWithinAt
    convert h1.sub h2 using 1
    abel
  have hGc : ContinuousOn G (Icc 0 1) := hS.continuousOn.sub (by fun_prop)
  have hGb : ∀ τ ∈ Ico (0 : ℝ) 1, ‖-(A (g s + τ • Δ) Δ * S τ) + A (g s) Δ‖ ≤ (2 * L + 2 * KA ^ 2) * Mg ^ 2 * h ^ 2 := by
    intro τ hτ
    have hτ' := Ico_subset_Icc_self hτ
    have e : -(A (g s + τ • Δ) Δ * S τ) + A (g s) Δ =
        -((A (g s + τ • Δ) - A (g s)) Δ * S τ) - A (g s) Δ * (S τ - 1) := by
      simp only [ContinuousLinearMap.sub_apply, sub_mul, mul_sub, mul_one]; abel
    rw [e]
    have hτΔ : ‖g s + τ • Δ - g s‖ ≤ Mg * h := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ'.1]
      calc τ * ‖Δ‖ ≤ 1 * ‖Δ‖ := mul_le_mul_of_nonneg_right hτ'.2 (norm_nonneg _)
        _ ≤ Mg * h := by rw [one_mul]; exact hΔn
    have hL1 : ‖A (g s + τ • Δ) - A (g s)‖ ≤ L * (Mg * h) := (hLip _ (hτΔ.trans (by rw [hh]; exact hρ))).trans
      (mul_le_mul_of_nonneg_left hτΔ hL0)
    have hpos : 0 ≤ KA * (Mg * h) := by positivity
    have hS1τ : ‖S τ - 1‖ ≤ 2 * (KA * (Mg * h)) := (hS1 τ hτ').trans (by nlinarith [hτ'.1, hτ'.2, hpos])
    calc ‖-((A (g s + τ • Δ) - A (g s)) Δ * S τ) - A (g s) Δ * (S τ - 1)‖
        ≤ ‖(A (g s + τ • Δ) - A (g s)) Δ‖ * ‖S τ‖ + ‖A (g s) Δ‖ * ‖S τ - 1‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
          rw [norm_neg]; exact norm_mul_le _ _
      _ ≤ (L * (Mg * h) * (Mg * h)) * 2 + (KA * (Mg * h)) * (2 * (KA * (Mg * h))) := by
          refine add_le_add (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hL1 hΔn (norm_nonneg _) (by positivity))) (hS2 τ hτ') (norm_nonneg _) (by positivity))
            (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hKAg s ⟨le_rfl, hsr⟩) hΔn
              (norm_nonneg _) hKA0)) hS1τ (norm_nonneg _) (by positivity))
      _ = (2 * L + 2 * KA ^ 2) * Mg ^ 2 * h ^ 2 := by ring
  have hG1 := norm_image_sub_le_of_norm_deriv_right_le_segment hGc hGd hGb 1 ⟨zero_le_one, le_rfl⟩
  have hG0 : G 0 = 0 := by simp [hG, hS.1]
  rw [hG0, sub_zero, sub_zero, mul_one] at hG1
  -- assemble
  have e : U r - S 1 * U s = F r - G 1 * U s := by
    simp only [hF, hG, one_smul, hΔ]; noncomm_ring
  rw [e]
  calc ‖F r - G 1 * U s‖ ≤ ‖F r‖ + ‖G 1‖ * ‖U s‖ := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ (L * Mg ^ 2 * BU + KA ^ 2 * Mg ^ 2 * BU) * h * h + (2 * L + 2 * KA ^ 2) * Mg ^ 2 * h ^ 2 * BU := by
        refine add_le_add (by rw [hh] at hFr ⊢; exact hFr) (mul_le_mul hG1 (hBU s ⟨le_rfl, hsr⟩) (norm_nonneg _)
          (by positivity))
    _ = ((L * Mg ^ 2 * BU + KA ^ 2 * Mg ^ 2 * BU) + (2 * L + 2 * KA ^ 2) * Mg ^ 2 * BU) * h ^ 2 := by ring


/-- **A sequence that is propagated by `S` up to `e` per step**: `‖x N - (S (N-1) ⋯ S 0) x 0‖ ≤ N b^N e`. -/
lemma norm_sub_oprod_mul_le {𝔅 : Type*} [NormedRing 𝔅] {x S : ℕ → 𝔅} {b e : ℝ} (hb : 1 ≤ b) (he : 0 ≤ e) :
    ∀ N, (∀ k < N, ‖S k‖ ≤ b) → (∀ k < N, ‖x (k + 1) - S k * x k‖ ≤ e) → ‖x N - oprod S N * x 0‖ ≤ N * (b ^ N * e)
  | 0, _, _ => by simp
  | N + 1, hS, hx => by
    have ih := norm_sub_oprod_mul_le hb he N (fun k hk => hS k (by omega)) (fun k hk => hx k (by omega))
    have e1 : x (N + 1) - oprod S (N + 1) * x 0 = (x (N + 1) - S N * x N) + S N * (x N - oprod S N * x 0) := by
      rw [oprod_succ]; noncomm_ring
    rw [e1]
    have hbN : (1 : ℝ) ≤ b ^ (N + 1) := one_le_pow₀ hb
    calc ‖(x (N + 1) - S N * x N) + S N * (x N - oprod S N * x 0)‖
        ≤ e + b * (N * (b ^ N * e)) :=
          (norm_add_le _ _).trans (add_le_add (hx N (by omega))
            ((norm_mul_le _ _).trans (mul_le_mul (hS N (by omega)) ih (norm_nonneg _) (by linarith))))
      _ = e + N * (b ^ (N + 1) * e) := by ring
      _ ≤ b ^ (N + 1) * e + N * (b ^ (N + 1) * e) := by gcongr; nlinarith
      _ = ((N + 1 : ℕ) : ℝ) * (b ^ (N + 1) * e) := by push_cast; ring

end Lightlike.Gauge
