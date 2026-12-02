import Lightlike.Gauge.Connection.SmallLoopUniform

/-!
# A flat connection has trivial holonomy around a parallelogram

The holonomy of a small parallelogram is `1 + ε² F + O(ε³)` uniformly on a compact set
(`squareHolonomy_eq_unif`). For a flat connection, subdividing a parallelogram into `N²` cells and exchanging the
corners of a lattice path one cell at a time changes the transport by `O(N⁻³)` per cell, so the transports along the
two halves of the boundary differ by `O(N⁻¹)` for every `N`, hence agree.

* `IsSegmentTransport.split`, `IsSegmentTransport.rev_mul`, `IsSegmentTransport.mul_rev`: the transport along a
  segment splits at an interior point, and the transport along the reversed segment is its inverse.
* `grid_exchange`, `staircase_exchange`: exchanging the corners of lattice paths, as algebra in a normed ring.
* `holonomy_parallelogram_flat`: a flat connection has trivial holonomy around a parallelogram.
* `transport_triangle_flat`, `transport_triangle_convex`: a flat connection is path independent on triangles.

The splitting and the inversion follow from the uniqueness of solutions of the linear equation with a given initial
value (`segment_sol_unique`, Mathlib's `ODE_solution_unique_of_mem_Icc_right`).
-/

open Set NNReal

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]

/-- **Uniqueness for the linear segment equation with any initial value.** -/
lemma segment_sol_unique {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {x ξ : E} {U V : ℝ → 𝔄}
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (-(A (x + t • ξ) ξ * U t)) (Icc 0 1) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (-(A (x + t • ξ) ξ * V t)) (Icc 0 1) t)
    (h0 : U 0 = V 0) : EqOn U V (Icc 0 1) := by
  have hcont : Continuous fun t : ℝ => A (x + t • ξ) ξ :=
    (hA.comp (by fun_prop : Continuous fun t : ℝ => x + t • ξ)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  set B : ℝ≥0 := Real.toNNReal C
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (x + t • ξ) ξ‖ ≤ B := fun t ht => (hC t ht).trans (Real.le_coe_toNNReal C)
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith B (fun u : 𝔄 => -(A (x + t • ξ) ξ * u)) univ := by
    intro t ht
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun u v => ?_)
    simp only [dist_eq_norm, neg_sub_neg, ← mul_sub]
    rw [norm_sub_rev u v]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hB t (Ico_subset_Icc_self ht)) (norm_nonneg _))
  have hd : ∀ W : ℝ → 𝔄, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (-(A (x + t • ξ) ξ * W t)) (Icc 0 1) t) →
      ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt W (-(A (x + t • ξ) ξ * W t)) (Ici t) t := fun W hW t ht =>
    (hW t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)
  have hc : ∀ W : ℝ → 𝔄, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (-(A (x + t • ξ) ξ * W t)) (Icc 0 1) t) →
      ContinuousOn W (Icc 0 1) := fun W hW t ht => (hW t ht).continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right hLip (hc U hU) (hd U hU) (fun _ _ => mem_univ _)
    (hc V hV) (hd V hV) (fun _ _ => mem_univ _) h0

/-- **The transport along a segment splits**: for `0 ≤ s ≤ r ≤ 1`, `U r = W 1 · U s` with `W` the transport along the
piece from `x + s ξ` to `x + r ξ`. -/
theorem IsSegmentTransport.split {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {x ξ : E} {U : ℝ → 𝔄}
    (hU : IsSegmentTransport A x ξ U) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) {W : ℝ → 𝔄}
    (hW : IsSegmentTransport A (x + s • ξ) ((r - s) • ξ) W) : U r = W 1 * U s := by
  set V : ℝ → 𝔄 := fun t => U (s + t * (r - s)) with hVdef
  have hmaps : MapsTo (fun t : ℝ => s + t * (r - s)) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V
      (-(A ((x + s • ξ) + t • ((r - s) • ξ)) ((r - s) • ξ) * V t)) (Icc 0 1) t := by
    intro t ht
    have hh : HasDerivWithinAt (fun t : ℝ => s + t * (r - s)) (r - s) (Icc 0 1) t := by
      simpa using ((hasDerivAt_id t).mul_const (r - s)).const_add s |>.hasDerivWithinAt
    have h1 := (hU.2 _ (hmaps ht)).scomp t hh hmaps
    have e : x + (s + t * (r - s)) • ξ = (x + s • ξ) + t • ((r - s) • ξ) := by
      rw [add_smul, smul_smul, mul_comm t (r - s), ← smul_smul]; abel
    refine h1.congr_deriv ?_
    rw [e, map_smul, smul_mul_assoc, smul_neg]
  have hW' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => W t * U s)
      (-(A ((x + s • ξ) + t • ((r - s) • ξ)) ((r - s) • ξ) * (W t * U s))) (Icc 0 1) t := by
    intro t ht
    have := (hW.2 t ht).mul_const (U s)
    rwa [neg_mul, mul_assoc] at this
  have heq := segment_sol_unique hA hV hW' (by simp [hVdef, hW.1])
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  simpa [hVdef] using heq

/-- **The reversed transport is a left inverse**: along `x → x + ζ` and back, `Ũ(1) U(1) = 1`. -/
theorem IsSegmentTransport.rev_mul {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {x ζ : E} {U U' : ℝ → 𝔄}
    (hU : IsSegmentTransport A x ζ U) (hU' : IsSegmentTransport A (x + ζ) (-ζ) U') : U' 1 * U 1 = 1 := by
  set Z : ℝ → 𝔄 := fun t => U (1 - t) with hZdef
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hZ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Z (-(A ((x + ζ) + t • (-ζ)) (-ζ) * Z t)) (Icc 0 1) t := by
    intro t ht
    have hh : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc 0 1) t :=
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
    have h1 := (hU.2 _ (hmaps ht)).scomp t hh hmaps
    have e : x + (1 - t) • ζ = (x + ζ) + t • (-ζ) := by rw [sub_smul, one_smul, smul_neg]; abel
    refine h1.congr_deriv ?_
    rw [e, map_neg, neg_one_smul, neg_mul, neg_neg]
  have hY : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => U' t * U 1)
      (-(A ((x + ζ) + t • (-ζ)) (-ζ) * (U' t * U 1))) (Icc 0 1) t := by
    intro t ht
    have := (hU'.2 t ht).mul_const (U 1)
    rwa [neg_mul, mul_assoc] at this
  have heq := segment_sol_unique hA hZ hY (by simp [hZdef, hU'.1])
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  simp only [hZdef, sub_self] at heq
  rw [← heq, hU.1]

/-- **The reversed transport is a right inverse**: `U(1) Ũ(1) = 1`. -/
theorem IsSegmentTransport.mul_rev {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {x ζ : E} {U U' : ℝ → 𝔄}
    (hU : IsSegmentTransport A x ζ U) (hU' : IsSegmentTransport A (x + ζ) (-ζ) U') : U 1 * U' 1 = 1 := by
  have hU2 : IsSegmentTransport A ((x + ζ) + -ζ) (-(-ζ)) U := by
    simpa only [neg_neg, add_neg_cancel_right] using hU
  exact hU'.rev_mul hA hU2


/-! ### Exchanging the corners of lattice paths, as algebra -/

section oprodDef

variable {𝔅 : Type*} [Monoid 𝔅]

/-- The ordered product `f (n-1) ⋯ f 1 · f 0` (the factor `f 0` applied first). -/
def oprod (f : ℕ → 𝔅) : ℕ → 𝔅
  | 0 => 1
  | n + 1 => f n * oprod f n

@[simp] lemma oprod_zero (f : ℕ → 𝔅) : oprod f 0 = 1 := rfl

lemma oprod_succ (f : ℕ → 𝔅) (n : ℕ) : oprod f (n + 1) = f n * oprod f n := rfl

/-- Peeling the first factor: `oprod f (n + 1) = oprod (f ∘ succ) n · f 0`. -/
lemma oprod_succ' (f : ℕ → 𝔅) : ∀ n, oprod f (n + 1) = oprod (fun k => f (k + 1)) n * f 0
  | 0 => by simp [oprod]
  | n + 1 => by rw [oprod_succ, oprod_succ' f n, oprod_succ, mul_assoc]

lemma oprod_shift_succ (f : ℕ → 𝔅) (i m : ℕ) :
    oprod (fun k => f (i + k)) (m + 1) = oprod (fun k => f (i + 1 + k)) m * f i := by
  rw [oprod_succ', add_zero]
  congr 2
  funext k; congr 1; ring

end oprodDef

section grid

variable {𝔅 : Type*} [NormedRing 𝔅] [NormOneClass 𝔅]

lemma norm_oprod_le {f : ℕ → 𝔅} {b : ℝ} (hb : 0 ≤ b) : ∀ n, (∀ k < n, ‖f k‖ ≤ b) → ‖oprod f n‖ ≤ b ^ n
  | 0, _ => by simp
  | n + 1, h => by
    rw [oprod_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h n (Nat.lt_succ_self n))
      (norm_oprod_le hb n fun k hk => h k (Nat.lt_succ_of_lt hk)) (norm_nonneg _) hb)

/-- **One strip**: if every cell satisfies `‖R₁ i · U i - U (i+1) · R₀ i‖ ≤ δ`, the two ways around the strip differ by
at most `N b^N δ`. -/
lemma strip_exchange {R₀ R₁ U : ℕ → 𝔅} {N : ℕ} {b δ : ℝ} (hb : 1 ≤ b) (hR₀ : ∀ k < N, ‖R₀ k‖ ≤ b)
    (hR₁ : ∀ k < N, ‖R₁ k‖ ≤ b) (hcell : ∀ i < N, ‖R₁ i * U i - U (i + 1) * R₀ i‖ ≤ δ) :
    ‖oprod R₁ N * U 0 - U N * oprod R₀ N‖ ≤ N * (b ^ N * δ) := by
  set S : ℕ → 𝔅 := fun i => oprod (fun k => R₁ (i + k)) (N - i) * U i * oprod R₀ i with hS
  have hS0 : S 0 = oprod R₁ N * U 0 := by simp [hS]
  have hSN : S N = U N * oprod R₀ N := by simp [hS]
  have hstep : ∀ i < N, ‖S i - S (i + 1)‖ ≤ b ^ N * δ := by
    intro i hi
    have hN : N - i = (N - (i + 1)) + 1 := by omega
    have e : S i - S (i + 1) = oprod (fun k => R₁ (i + 1 + k)) (N - (i + 1)) *
        (R₁ i * U i - U (i + 1) * R₀ i) * oprod R₀ i := by
      simp only [hS]
      rw [hN, oprod_shift_succ, oprod_succ]
      noncomm_ring
    rw [e]
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hcell i hi)
    have h1 := norm_oprod_le (f := fun k => R₁ (i + 1 + k)) (by linarith) (N - (i + 1))
      fun k hk => hR₁ _ (by omega)
    have h2 := norm_oprod_le (f := R₀) (by linarith) i fun k hk => hR₀ k (by omega)
    calc ‖oprod (fun k => R₁ (i + 1 + k)) (N - (i + 1)) * (R₁ i * U i - U (i + 1) * R₀ i) * oprod R₀ i‖
        ≤ b ^ (N - (i + 1)) * δ * b ^ i :=
          (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 (hcell i hi)
            (norm_nonneg _) (by positivity))) h2 (norm_nonneg _) (by positivity))
      _ = b ^ (N - (i + 1) + i) * δ := by rw [pow_add]; ring
      _ ≤ b ^ N * δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by omega)) hδ
  have htel : S 0 - S N = ∑ i ∈ Finset.range N, (S i - S (i + 1)) := by
    rw [Finset.sum_range_sub']
  rw [← hS0, ← hSN, htel]
  calc ‖∑ i ∈ Finset.range N, (S i - S (i + 1))‖ ≤ ∑ i ∈ Finset.range N, ‖S i - S (i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range N, b ^ N * δ := Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.1 hi)
    _ = N * (b ^ N * δ) := by simp

/-- **The grid**: horizontal steps `R i j` and vertical steps `V i j` of norm `≤ b`, with every cell satisfying
`‖R i (j+1) · V i j - V (i+1) j · R i j‖ ≤ δ`. Then the path right-then-up and the path up-then-right differ by at most
`N² b^{3N} δ`. -/
theorem grid_exchange {R V : ℕ → ℕ → 𝔅} {N : ℕ} {b δ : ℝ} (hb : 1 ≤ b)
    (hR : ∀ i < N, ∀ j ≤ N, ‖R i j‖ ≤ b) (hV : ∀ i ≤ N, ∀ j < N, ‖V i j‖ ≤ b)
    (hcell : ∀ i < N, ∀ j < N, ‖R i (j + 1) * V i j - V (i + 1) j * R i j‖ ≤ δ) :
    ‖oprod (fun j => V N j) N * oprod (fun i => R i 0) N - oprod (fun i => R i N) N * oprod (fun j => V 0 j) N‖ ≤
      N * (N * (b ^ N * δ)) * b ^ (2 * N) := by
  set Q : ℕ → 𝔅 := fun j => oprod (fun k => V N (j + k)) (N - j) * oprod (fun i => R i j) N *
    oprod (fun k => V 0 k) j with hQ
  have hQ0 : Q 0 = oprod (fun j => V N j) N * oprod (fun i => R i 0) N := by simp [hQ]
  have hQN : Q N = oprod (fun i => R i N) N * oprod (fun j => V 0 j) N := by simp [hQ]
  have hb0 : 0 ≤ b := by linarith
  have hstep : ∀ j < N, ‖Q j - Q (j + 1)‖ ≤ N * (b ^ N * δ) * b ^ (2 * N) := by
    intro j hj
    have hN : N - j = (N - (j + 1)) + 1 := by omega
    have e : Q j - Q (j + 1) = oprod (fun k => V N (j + 1 + k)) (N - (j + 1)) *
        -(oprod (fun i => R i (j + 1)) N * V 0 j - V N j * oprod (fun i => R i j) N) * oprod (fun k => V 0 k) j := by
      simp only [hQ]
      rw [hN, oprod_shift_succ, oprod_succ]
      noncomm_ring
    rw [e]
    have hs := strip_exchange (R₀ := fun i => R i j) (R₁ := fun i => R i (j + 1)) (U := fun i => V i j) (N := N)
      hb (fun k hk => hR k hk j hj.le) (fun k hk => hR k hk (j + 1) hj) (fun i hi => hcell i hi j hj)
    have h1 := norm_oprod_le (f := fun k => V N (j + 1 + k)) hb0 (N - (j + 1)) fun k hk => hV N le_rfl _ (by omega)
    have h2 := norm_oprod_le (f := fun k => V 0 k) hb0 j fun k hk => hV 0 (Nat.zero_le _) k (by omega)
    have hp1 : b ^ (N - (j + 1)) ≤ b ^ N := pow_le_pow_right₀ hb (by omega)
    have hp2 : b ^ j ≤ b ^ N := pow_le_pow_right₀ hb (by omega)
    have hsn : 0 ≤ (N : ℝ) * (b ^ N * δ) := (norm_nonneg _).trans hs
    calc ‖oprod (fun k => V N (j + 1 + k)) (N - (j + 1)) *
          -(oprod (fun i => R i (j + 1)) N * V 0 j - V N j * oprod (fun i => R i j) N) * oprod (fun k => V 0 k) j‖
        ≤ b ^ N * (N * (b ^ N * δ)) * b ^ N := by
          refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (h1.trans hp1) ?_
            (norm_nonneg _) (by positivity))) (h2.trans hp2) (norm_nonneg _) (by positivity))
          rw [norm_neg]; exact hs
      _ = N * (b ^ N * δ) * b ^ (2 * N) := by rw [two_mul, pow_add]; ring
  have htel : Q 0 - Q N = ∑ j ∈ Finset.range N, (Q j - Q (j + 1)) := by rw [Finset.sum_range_sub']
  rw [← hQ0, ← hQN, htel]
  calc ‖∑ j ∈ Finset.range N, (Q j - Q (j + 1))‖ ≤ ∑ j ∈ Finset.range N, ‖Q j - Q (j + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, N * (b ^ N * δ) * b ^ (2 * N) :=
        Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.1 hj)
    _ = N * (N * (b ^ N * δ)) * b ^ (2 * N) := by simp; ring

end grid


section products

variable {𝔅 : Type*} [Ring 𝔅]

/-- Opposite products of mutually inverse factors cancel: if `g k · f (n - 1 - k) = 1` then
`(g (n-1) ⋯ g 0) (f (n-1) ⋯ f 0) = 1`. -/
lemma oprod_mul_eq_one : ∀ (n : ℕ) {f g : ℕ → 𝔅}, (∀ k < n, g k * f (n - 1 - k) = 1) → oprod g n * oprod f n = 1
  | 0, _, _, _ => by simp [oprod]
  | n + 1, f, g, h => by
    have h0 : g 0 * f n = 1 := by simpa using h 0 (Nat.succ_pos n)
    rw [oprod_succ', oprod_succ, mul_assoc, ← mul_assoc (g 0), h0, one_mul]
    exact oprod_mul_eq_one n fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show n + 1 - 1 - (k + 1) = n - 1 - k by omega] at this

end products

/-- **A segment transport is the ordered product of the transports of its `N` pieces.** -/
theorem IsSegmentTransport.eq_oprod {A : E → E →L[ℝ] 𝔄} (hA : Continuous A) {y ζ : E} {U : ℝ → 𝔄}
    (hU : IsSegmentTransport A y ζ U) {N : ℕ} (hN : 0 < N) {W : ℕ → ℝ → 𝔄}
    (hW : ∀ k < N, IsSegmentTransport A (y + ((k : ℝ) / N) • ζ) ((1 / (N : ℝ)) • ζ) (W k)) :
    U 1 = oprod (fun k => W k 1) N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ k ≤ N, U ((k : ℝ) / N) = oprod (fun k => W k 1) k := by
    intro k
    induction k with
    | zero => intro _; simp [hU.1]
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hs : (0 : ℝ) ≤ k / N := by positivity
      have hsr : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN'.le; push_cast; linarith
      have hr : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN']; push_cast; linarith
      have hW' : IsSegmentTransport A (y + ((k : ℝ) / N) • ζ) ((((k + 1 : ℕ) : ℝ) / N - k / N) • ζ) (W k) := by
        have e : ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N := by push_cast; field_simp; ring
        rw [e]; exact hW k (by omega)
      rw [hU.split hA hs hsr hr hW', ih (by omega), oprod_succ]
  have := key N le_rfl
  rwa [div_self hN'.ne'] at this


/-- A short step inside a set where `‖A‖ ≤ K` has a transport of norm `≤ 1 + 2 K ‖ζ‖`. -/
lemma exists_step_transport [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : Continuous A)
    {S : Set E} {K : ℝ} (hK : ∀ z ∈ S, ‖A z‖ ≤ K) {y ζ : E} (hpath : ∀ t ∈ Icc (0 : ℝ) 1, y + t • ζ ∈ S)
    (hsmall : K * ‖ζ‖ ≤ 1 / 2) : ∃ U : ℝ → 𝔄, IsSegmentTransport A y ζ U ∧ ‖U 1‖ ≤ 1 + 2 * (K * ‖ζ‖) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (y + t • ζ) ζ‖ ≤ K * ‖ζ‖ := fun t ht =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hK _ (hpath t ht)) (norm_nonneg _))
  obtain ⟨U, hU⟩ := exists_segmentTransport hA y ζ fun t ht => (hb t ht).trans hsmall
  refine ⟨U, hU, ?_⟩
  have h := hU.norm_sub_one_le hA hb hsmall 1 ⟨zero_le_one, le_rfl⟩
  calc ‖U 1‖ = ‖(U 1 - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖U 1 - 1‖ + ‖(1 : 𝔄)‖ := norm_add_le _ _
    _ ≤ 2 * (K * ‖ζ‖) * 1 + 1 := by rw [norm_one]; linarith
    _ = 1 + 2 * (K * ‖ζ‖) := by ring

/-- **The cell estimate as algebra**: if `R' Rrev = 1`, `V Vrev = 1` and the loop `Vrev Rrev V' R` is within `e` of `1`,
then the two ways around the cell differ by `‖R'‖ ‖V‖ e`. -/
lemma cell_exchange {𝔅 : Type*} [NormedRing 𝔅] {R R' V V' Rrev Vrev : 𝔅} (hR : R' * Rrev = 1) (hV : V * Vrev = 1)
    {e : ℝ} (hH : ‖Vrev * Rrev * V' * R - 1‖ ≤ e) : ‖R' * V - V' * R‖ ≤ ‖R'‖ * ‖V‖ * e := by
  have h : V' * R = R' * V * (Vrev * Rrev * V' * R) := by
    calc V' * R = R' * Rrev * (V' * R) := by rw [hR, one_mul]
      _ = R' * (V * Vrev) * Rrev * (V' * R) := by rw [hV, mul_one]
      _ = _ := by noncomm_ring
  have e2 : R' * V - V' * R = -(R' * V * (Vrev * Rrev * V' * R - 1)) := by rw [h]; noncomm_ring
  rw [e2, norm_neg]
  calc ‖R' * V * (Vrev * Rrev * V' * R - 1)‖ ≤ ‖R' * V‖ * ‖Vrev * Rrev * V' * R - 1‖ := norm_mul_le _ _
    _ ≤ ‖R'‖ * ‖V‖ * e := mul_le_mul (norm_mul_le _ _) hH (norm_nonneg _) (by positivity)


/-- **A flat connection has trivial holonomy around a parallelogram.** If the curvature vanishes on the parallelogram
`x + s ξ + t η` (`s, t ∈ [0, 1]`), the transports along its four sides compose to `1`. -/
theorem holonomy_parallelogram_flat [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄}
    (hA : ContDiff ℝ 2 A) (x ξ η : E)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, curvature A (x + s • ξ + t • η) η ξ = 0)
    {U₁ U₂ U₃ U₄ : ℝ → 𝔄} (h₁ : IsSegmentTransport A x ξ U₁) (h₂ : IsSegmentTransport A (x + ξ) η U₂)
    (h₃ : IsSegmentTransport A (x + ξ + η) (-ξ) U₃) (h₄ : IsSegmentTransport A (x + η) (-η) U₄) :
    U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 = 1 := by
  have hAc : Continuous A := hA.continuous
  set P : ℝ × ℝ → E := fun st => x + st.1 • ξ + st.2 • η with hP
  have hPc : Continuous P := by fun_prop
  set S := P '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hSdef
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image hPc
  have memS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x + s • ξ + t • η ∈ S := fun s hs t ht =>
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  obtain ⟨C, ε₀, hε₀, hsq⟩ := squareHolonomy_eq_unif hA hS ξ η
  obtain ⟨K₀, hK₀⟩ := hS.exists_bound_of_continuousOn hAc.norm.continuousOn
  set K := |K₀| with hKdef
  have hK : ∀ z ∈ S, ‖A z‖ ≤ K := fun z hz => ((Real.le_norm_self _).trans (hK₀ z hz)).trans (le_abs_self K₀)
  set c := K * (‖ξ‖ + ‖η‖) with hc
  have hc0 : 0 ≤ c := by positivity
  set X := U₄ 1 * U₃ 1 * U₂ 1 * U₁ 1 - 1 with hX
  -- the bound for every fine subdivision
  have key : ∀ N : ℕ, 0 < N → (1 : ℝ) / N ≤ ε₀ → c / N ≤ 1 / 4 →
      ‖X‖ ≤ ‖U₄ 1‖ * ‖U₃ 1‖ * (Real.exp (10 * c) * (max C 0 * (1 / N))) := by
    intro N hN hNε hNc
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set ε : ℝ := 1 / N with hεdef
    have hε : 0 < ε := by positivity
    set pt : ℕ → ℕ → E := fun i j => x + ((i : ℝ) / N) • ξ + ((j : ℝ) / N) • η with hpt
    have pR : ∀ i j, pt (i + 1) j = pt i j + ε • ξ := fun i j => by
      simp only [hpt, hεdef]; push_cast; rw [add_div, add_smul]; abel
    have pU : ∀ i j, pt i (j + 1) = pt i j + ε • η := fun i j => by
      simp only [hpt, hεdef]; push_cast; rw [add_div, add_smul]; abel
    have inI : ∀ (i : ℕ) (t : ℝ), i < N → t ∈ Icc (0 : ℝ) 1 → ((i : ℝ) + t) / N ∈ Icc (0 : ℝ) 1 := by
      intro i t hi ht
      have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      exact ⟨by have := ht.1; positivity, by rw [div_le_one hN0]; linarith [ht.2]⟩
    have inI' : ∀ i : ℕ, i ≤ N → (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun i hi =>
      ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hi⟩
    -- smallness of the steps
    have hsξ : K * ‖ε • ξ‖ ≤ c / N := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, hc, hεdef]
      have : ‖ξ‖ ≤ ‖ξ‖ + ‖η‖ := by linarith [norm_nonneg η]
      calc K * (1 / N * ‖ξ‖) = (K * ‖ξ‖) / N := by ring
        _ ≤ (K * (‖ξ‖ + ‖η‖)) / N := by gcongr
    have hsη : K * ‖ε • η‖ ≤ c / N := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, hc, hεdef]
      have : ‖η‖ ≤ ‖ξ‖ + ‖η‖ := by linarith [norm_nonneg ξ]
      calc K * (1 / N * ‖η‖) = (K * ‖η‖) / N := by ring
        _ ≤ (K * (‖ξ‖ + ‖η‖)) / N := by gcongr
    have hsξ' : K * ‖-(ε • ξ)‖ ≤ c / N := by rw [norm_neg]; exact hsξ
    have hsη' : K * ‖-(ε • η)‖ ≤ c / N := by rw [norm_neg]; exact hsη
    set b : ℝ := 1 + 2 * (c / N) with hbdef
    have hcN : 0 ≤ c / N := by positivity
    have hb1 : 1 ≤ b := by rw [hbdef]; linarith
    -- the step transports
    have exR : ∀ i j, ∃ U : ℝ → 𝔄, i < N → j ≤ N → IsSegmentTransport A (pt i j) (ε • ξ) U ∧ ‖U 1‖ ≤ b := by
      intro i j
      by_cases h : i < N ∧ j ≤ N
      · obtain ⟨U, hU, hn⟩ := exists_step_transport hAc hK (y := pt i j) (ζ := ε • ξ) (fun t ht => by
          have e : pt i j + t • (ε • ξ) = x + (((i : ℝ) + t) / N) • ξ + ((j : ℝ) / N) • η := by
            simp only [hpt, hεdef]; module
          rw [e]; exact memS _ (inI i t h.1 ht) _ (inI' j h.2)) (by linarith)
        exact ⟨U, fun _ _ => ⟨hU, hn.trans (by linarith)⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have exV : ∀ i j, ∃ U : ℝ → 𝔄, i ≤ N → j < N → IsSegmentTransport A (pt i j) (ε • η) U ∧ ‖U 1‖ ≤ b := by
      intro i j
      by_cases h : i ≤ N ∧ j < N
      · obtain ⟨U, hU, hn⟩ := exists_step_transport hAc hK (y := pt i j) (ζ := ε • η) (fun t ht => by
          have e : pt i j + t • (ε • η) = x + ((i : ℝ) / N) • ξ + (((j : ℝ) + t) / N) • η := by
            simp only [hpt, hεdef]; module
          rw [e]; exact memS _ (inI' i h.1) _ (inI j t h.2 ht)) (by linarith)
        exact ⟨U, fun _ _ => ⟨hU, hn.trans (by linarith)⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have exRr : ∀ i j, ∃ U : ℝ → 𝔄, i < N → j < N → IsSegmentTransport A (pt (i + 1) (j + 1)) (-(ε • ξ)) U := by
      intro i j
      by_cases h : i < N ∧ j < N
      · obtain ⟨U, hU, -⟩ := exists_step_transport hAc hK (y := pt (i + 1) (j + 1)) (ζ := -(ε • ξ)) (fun t ht => by
          have e : pt (i + 1) (j + 1) + t • -(ε • ξ) =
              x + (((i : ℝ) + (1 - t)) / N) • ξ + (((j + 1 : ℕ) : ℝ) / N) • η := by
            simp only [hpt, hεdef]; push_cast; module
          rw [e]; exact memS _ (inI i (1 - t) h.1 ⟨by linarith [ht.2], by linarith [ht.1]⟩) _ (inI' _ h.2))
          (by linarith)
        exact ⟨U, fun _ _ => hU⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have exVr : ∀ i j, ∃ U : ℝ → 𝔄, i ≤ N → j < N → IsSegmentTransport A (pt i (j + 1)) (-(ε • η)) U := by
      intro i j
      by_cases h : i ≤ N ∧ j < N
      · obtain ⟨U, hU, -⟩ := exists_step_transport hAc hK (y := pt i (j + 1)) (ζ := -(ε • η)) (fun t ht => by
          have e : pt i (j + 1) + t • -(ε • η) = x + ((i : ℝ) / N) • ξ + (((j : ℝ) + (1 - t)) / N) • η := by
            simp only [hpt, hεdef]; push_cast; module
          rw [e]; exact memS _ (inI' i h.1) _ (inI j (1 - t) h.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩))
          (by linarith)
        exact ⟨U, fun _ _ => hU⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose R hR using exR
    choose V hV using exV
    choose Rr hRr using exRr
    choose Vr hVr using exVr
    set Cm := max C 0 with hCm
    have hCm0 : 0 ≤ Cm := le_max_right _ _
    -- the cells
    have cell : ∀ i < N, ∀ j < N, ‖R i (j + 1) 1 * V i j 1 - V (i + 1) j 1 * R i j 1‖ ≤ b * b * (Cm * ε ^ 3) := by
      intro i hi j hj
      have hRij := (hR i j hi hj.le).1
      have hRij1 := hR i (j + 1) hi hj
      have hVij := hV i j hi.le hj
      have hVi1j := hV (i + 1) j hi hj
      have hRrij := hRr i j hi hj
      have hVrij := hVr i j hi.le hj
      have hxS : pt i j ∈ S := memS _ (inI' i hi.le) _ (inI' j hj.le)
      have hcurv : curvature A (pt i j) η ξ = 0 := hF _ (inI' i hi.le) _ (inI' j hj.le)
      have h2 : IsSegmentTransport A (pt i j + ε • ξ) (ε • η) (V (i + 1) j) := by rw [← pR]; exact hVi1j.1
      have h3 : IsSegmentTransport A (pt i j + ε • ξ + ε • η) (-(ε • ξ)) (Rr i j) := by
        rw [← pR, ← pU]; exact hRrij
      have h4 : IsSegmentTransport A (pt i j + ε • η) (-(ε • η)) (Vr i j) := by rw [← pU]; exact hVrij
      have hsq' := hsq (pt i j) hxS ε hε (by rw [hεdef]; exact hNε) _ _ _ _ hRij h2 h3 h4
      rw [hcurv, smul_zero, add_zero] at hsq'
      have hRinv : R i (j + 1) 1 * Rr i j 1 = 1 := hRij1.1.mul_rev hAc (by rw [← pR]; exact hRrij)
      have hVinv : V i j 1 * Vr i j 1 = 1 := hVij.1.mul_rev hAc (by rw [← pU]; exact hVrij)
      refine (cell_exchange hRinv hVinv (hsq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (by positivity)))).trans ?_
      exact mul_le_mul (mul_le_mul hRij1.2 hVij.2 (norm_nonneg _) (by linarith)) le_rfl (by positivity)
        (by nlinarith)
    have hg := grid_exchange (R := fun i j => R i j 1) (V := fun i j => V i j 1) (N := N) hb1
      (fun i hi j hj => (hR i j hi hj).2) (fun i hi j hj => (hV i j hi hj).2) cell
    -- the boundary as products of steps
    have hU1 : U₁ 1 = oprod (fun i => R i 0 1) N := h₁.eq_oprod hAc hN fun k hk => by
      have h := (hR k 0 hk (Nat.zero_le _)).1
      have e1 : pt k 0 = x + ((k : ℝ) / N) • ξ := by simp [hpt]
      have e2 : ε • ξ = (1 / (N : ℝ)) • ξ := by rw [hεdef]
      rwa [e1, e2] at h
    have hU2 : U₂ 1 = oprod (fun j => V N j 1) N := h₂.eq_oprod hAc hN fun k hk => by
      have h := (hV N k le_rfl hk).1
      have e1 : pt N k = x + ξ + ((k : ℝ) / N) • η := by simp only [hpt, div_self hN0.ne', one_smul]
      have e2 : ε • η = (1 / (N : ℝ)) • η := by rw [hεdef]
      rwa [e1, e2] at h
    have hU3 : U₃ 1 = oprod (fun k => Rr (N - 1 - k) (N - 1) 1) N := h₃.eq_oprod hAc hN fun k hk => by
      have h := hRr (N - 1 - k) (N - 1) (by omega) (by omega)
      rw [show N - 1 - k + 1 = N - k by omega, show N - 1 + 1 = N by omega] at h
      have e1 : pt (N - k) N = x + ξ + η + ((k : ℝ) / N) • (-ξ) := by
        simp only [hpt]; rw [Nat.cast_sub hk.le, _root_.sub_div, div_self hN0.ne', sub_smul, one_smul, one_smul]
        module
      have e2 : -(ε • ξ) = (1 / (N : ℝ)) • (-ξ) := by rw [hεdef, smul_neg]
      rwa [e1, e2] at h
    have hU4 : U₄ 1 = oprod (fun k => Vr 0 (N - 1 - k) 1) N := h₄.eq_oprod hAc hN fun k hk => by
      have h := hVr 0 (N - 1 - k) (Nat.zero_le _) (by omega)
      rw [show N - 1 - k + 1 = N - k by omega] at h
      have e1 : pt 0 (N - k) = x + η + ((k : ℝ) / N) • (-η) := by
        simp only [hpt]; rw [Nat.cast_sub hk.le, _root_.sub_div, div_self hN0.ne', sub_smul, one_smul]
        simp only [Nat.cast_zero, zero_div, zero_smul, add_zero]
        module
      have e2 : -(ε • η) = (1 / (N : ℝ)) • (-η) := by rw [hεdef, smul_neg]
      rwa [e1, e2] at h
    have hc3 : U₃ 1 * oprod (fun i => R i N 1) N = 1 := by
      rw [hU3]
      exact oprod_mul_eq_one N fun k hk => by
        have hr := (hR (N - 1 - k) N (by omega) le_rfl).1
        have hrr := hRr (N - 1 - k) (N - 1) (by omega) (by omega)
        rw [show N - 1 + 1 = N by omega, pR] at hrr
        exact hr.rev_mul hAc hrr
    have hc4 : U₄ 1 * oprod (fun j => V 0 j 1) N = 1 := by
      rw [hU4]
      exact oprod_mul_eq_one N fun k hk => by
        have hv := (hV 0 (N - 1 - k) (Nat.zero_le _) (by omega)).1
        have hvr := hVr 0 (N - 1 - k) (Nat.zero_le _) (by omega)
        rw [pU] at hvr
        exact hv.rev_mul hAc hvr
    have hX' : X = U₄ 1 * U₃ 1 * (oprod (fun j => V N j 1) N * oprod (fun i => R i 0 1) N -
        oprod (fun i => R i N 1) N * oprod (fun j => V 0 j 1) N) := by
      have h1 : U₄ 1 * U₃ 1 * (oprod (fun i => R i N 1) N * oprod (fun j => V 0 j 1) N) = 1 := by
        calc U₄ 1 * U₃ 1 * (oprod (fun i => R i N 1) N * oprod (fun j => V 0 j 1) N)
            = U₄ 1 * (U₃ 1 * oprod (fun i => R i N 1) N) * oprod (fun j => V 0 j 1) N := by noncomm_ring
          _ = 1 := by rw [hc3, mul_one, hc4]
      rw [hX, mul_sub, h1, ← hU1, ← hU2]; noncomm_ring
    -- the numbers
    have hNε1 : (N : ℝ) * ε = 1 := by rw [hεdef]; field_simp
    have hbexp : b ≤ Real.exp (2 * (c / N)) := by rw [hbdef]; linarith [Real.add_one_le_exp (2 * (c / N))]
    have hcN' : c / N ≤ c := div_le_self hc0 (by exact_mod_cast hN)
    have hpow : b ^ (3 * N + 2) ≤ Real.exp (10 * c) := by
      calc b ^ (3 * N + 2) ≤ Real.exp (2 * (c / N)) ^ (3 * N + 2) := pow_le_pow_left₀ (by linarith) hbexp _
        _ = Real.exp (((3 * N + 2 : ℕ) : ℝ) * (2 * (c / N))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (10 * c) := by
          apply Real.exp_le_exp.2
          have e : ((3 * N + 2 : ℕ) : ℝ) * (2 * (c / N)) = 6 * ((N : ℝ) * (c / N)) + 4 * (c / N) := by
            push_cast; ring
          rw [e, mul_div_cancel₀ c hN0.ne']
          linarith
    rw [hX']
    refine (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (hg.trans ?_) (norm_nonneg _) (by positivity))
    calc (N : ℝ) * (N * (b ^ N * (b * b * (Cm * ε ^ 3)))) * b ^ (2 * N)
        = ((N : ℝ) * ε) * ((N : ℝ) * ε) * (Cm * ε) * b ^ (3 * N + 2) := by ring
      _ = b ^ (3 * N + 2) * (Cm * ε) := by rw [hNε1]; ring
      _ ≤ Real.exp (10 * c) * (Cm * ε) := mul_le_mul_of_nonneg_right hpow (by positivity)
  -- conclude
  by_contra hne
  have hpos : 0 < ‖X‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set M := ‖U₄ 1‖ * ‖U₃ 1‖ * (Real.exp (10 * c) * max C 0) with hM
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (1 / ε₀) (4 * c)) (M / ‖X‖))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have h1 : (1 : ℝ) / N ≤ ε₀ := by
    rw [div_le_iff₀ hN0]; have := (le_max_left _ _).trans ((le_max_left _ _).trans hN.le)
    rw [div_le_iff₀ hε₀] at this; linarith
  have h2 : c / N ≤ 1 / 4 := by
    rw [div_le_iff₀ hN0]; have := (le_max_right _ _).trans ((le_max_left _ _).trans hN.le); linarith
  have hk := key N hNn h1 h2
  have hM' : M / ‖X‖ < N := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ hpos] at hM'
  have : ‖X‖ ≤ M / N := by
    calc ‖X‖ ≤ ‖U₄ 1‖ * ‖U₃ 1‖ * (Real.exp (10 * c) * (max C 0 * (1 / N))) := hk
      _ = M / N := by rw [hM]; ring
  rw [le_div_iff₀ hN0] at this
  linarith


/-! ### Toward triangles: the first-order expansion of a short step -/

/-- **A short step to first order, uniformly**: for base points in a compact `S`, steps `ε ζ` with `‖A‖ ≤ K` along
them, `‖U 1 - (1 - ε A(y) ζ)‖ ≤ C ε²`. -/
theorem step_first_order [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A)
    {S : Set E} (hS : IsCompact S) (ζ : E) {K : ℝ} (hK0 : 0 ≤ K) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖A (y + t • (ε • ζ))‖ ≤ K) → ∀ U : ℝ → 𝔄, IsSegmentTransport A y (ε • ζ) U →
        ‖U 1 - (1 - ε • A y ζ)‖ ≤ C * ε ^ 2 := by
  obtain ⟨C₂, e₂, he₂, h₂⟩ := legP_add_c_unif hA hS 0 ζ
  set B := K * ‖ζ‖ with hB
  refine ⟨2 * B ^ 3 + C₂, min (min e₂ 1) (1 / (2 * B + 1)), by positivity, fun y hy ε hε hεe hKy U hU => ?_⟩
  have hε1 : ε ≤ 1 := hεe.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεB : ε * B ≤ 1 / 2 := by
    have h := hεe.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have : 0 ≤ B := by positivity
    nlinarith
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (y + ε • (0 : E) + t • (ε • ζ)) (ε • ζ)‖ ≤ ε * B := fun t ht => by
    rw [smul_zero, add_zero]
    calc ‖A (y + t • (ε • ζ)) (ε • ζ)‖ ≤ ‖A (y + t • (ε • ζ))‖ * ‖ε • ζ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (ε * ‖ζ‖) := by
          rw [norm_smul, Real.norm_of_nonneg hε.le]
          exact mul_le_mul_of_nonneg_right (hKy t ht) (by positivity)
      _ = ε * B := by rw [hB]; ring
  have hU' : IsSegmentTransport A (y + ε • (0 : E)) (ε • ζ) U := by rw [smul_zero, add_zero]; exact hU
  obtain ⟨k1, -⟩ := leg_transport hA hε hbd hεB hU'
  have k2 := h₂ y hy ε hε (hεe.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have e : U 1 - (1 - ε • A y ζ) = (U 1 - (1 + legP A y 0 ζ ε)) + (legP A y 0 ζ ε + ε • A y ζ) := by abel
  rw [e]
  have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  calc ‖(U 1 - (1 + legP A y 0 ζ ε)) + (legP A y 0 ζ ε + ε • A y ζ)‖
      ≤ ‖U 1 - (1 + legP A y 0 ζ ε)‖ + ‖legP A y 0 ζ ε + ε • A y ζ‖ := norm_add_le _ _
    _ ≤ 2 * (ε * B) ^ 3 + C₂ * ε ^ 2 := add_le_add k1 k2
    _ = 2 * B ^ 3 * ε ^ 3 + C₂ * ε ^ 2 := by ring
    _ ≤ 2 * B ^ 3 * ε ^ 2 + C₂ * ε ^ 2 := by gcongr
    _ = (2 * B ^ 3 + C₂) * ε ^ 2 := by ring


/-- **Two short steps against the diagonal step**: `‖U₂ U₁ - D‖ ≤ C ε²` for the steps `ε ξ` then `ε η` and the
diagonal `ε (ξ + η)` from a base point of a compact set, with `‖A‖ ≤ K` along them. -/
theorem two_steps_diag [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A)
    {S : Set E} (hS : IsCompact S) (ξ η : E) {K : ℝ} (hK0 : 0 ≤ K) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ y ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → y + ε • ξ ∈ S →
      ‖A y‖ ≤ K →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖A (y + t • (ε • ξ))‖ ≤ K) → (∀ t ∈ Icc (0 : ℝ) 1, ‖A (y + ε • ξ + t • (ε • η))‖ ≤ K) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖A (y + t • (ε • (ξ + η)))‖ ≤ K) →
      ∀ U₁ U₂ D : ℝ → 𝔄, IsSegmentTransport A y (ε • ξ) U₁ → IsSegmentTransport A (y + ε • ξ) (ε • η) U₂ →
        IsSegmentTransport A y (ε • (ξ + η)) D → ‖U₂ 1 * U₁ 1 - D 1‖ ≤ C * ε ^ 2 := by
  obtain ⟨C₁, e₁, he₁, h₁⟩ := step_first_order hA hS ξ hK0
  obtain ⟨C₂, e₂, he₂, h₂⟩ := step_first_order hA hS η hK0
  obtain ⟨C₃, e₃, he₃, h₃⟩ := step_first_order hA hS (ξ + η) hK0
  obtain ⟨L, δ, hL, hδ, hLip⟩ := lipschitz_near_unif hA hS
  set a := ‖ξ‖; set c := ‖η‖
  set C := |C₁| + |C₂| + |C₃| + L * a * c + K * K * a * c + K * c * |C₁| + |C₂| * K * a + |C₂| * |C₁|
  refine ⟨C, min (min (min e₁ e₂) (min e₃ 1)) (δ / (a + 1)), by positivity,
    fun y hy ε hε hεe hy' hAy hk1 hk2 hk3 U₁ U₂ D hU₁ hU₂ hD => ?_⟩
  have hε1 : ε ≤ 1 := hεe.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεe₁ : ε ≤ e₁ := hεe.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεe₂ : ε ≤ e₂ := hεe.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεe₃ : ε ≤ e₃ := hεe.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεδ : ε * a ≤ δ := by
    have h := hεe.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg ξ]
  set u1 := U₁ 1 - (1 - ε • A y ξ) with hu1
  set u2 := U₂ 1 - (1 - ε • A (y + ε • ξ) η) with hu2
  set u3 := D 1 - (1 - ε • A y (ξ + η)) with hu3
  have b1 : ‖u1‖ ≤ C₁ * ε ^ 2 := h₁ y hy ε hε hεe₁ hk1 U₁ hU₁
  have b2 : ‖u2‖ ≤ C₂ * ε ^ 2 := h₂ (y + ε • ξ) hy' ε hε hεe₂ hk2 U₂ hU₂
  have b3 : ‖u3‖ ≤ C₃ * ε ^ 2 := h₃ y hy ε hε hεe₃ hk3 D hD
  set α := ε • A y ξ; set β := ε • A y η; set α' := ε • A (y + ε • ξ) η
  have hD3 : ε • A y (ξ + η) = α + β := by simp only [map_add, smul_add, α, β]
  have eU₁ : U₁ 1 = 1 - α + u1 := by rw [hu1]; abel
  have eU₂ : U₂ 1 = 1 - α' + u2 := by rw [hu2]; abel
  have eD : D 1 = 1 - (α + β) + u3 := by rw [hu3, hD3]; abel
  have key : U₂ 1 * U₁ 1 - D 1 = (β - α') + α' * α + u1 + u2 - u3 - α' * u1 - u2 * α + u2 * u1 := by
    rw [eU₁, eU₂, eD]; noncomm_ring
  have nα : ‖α‖ ≤ ε * (K * a) := by
    simp only [α, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hAy (norm_nonneg _))) hε.le
  have hAy' : ‖A (y + ε • ξ)‖ ≤ K := by simpa using hk2 0 ⟨le_rfl, zero_le_one⟩
  have nα' : ‖α'‖ ≤ ε * (K * c) := by
    simp only [α', norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hAy' (norm_nonneg _))) hε.le
  have nβα' : ‖β - α'‖ ≤ ε * (L * (ε * a) * c) := by
    have e : β - α' = ε • ((A y - A (y + ε • ξ)) η) := by
      simp only [β, α', ContinuousLinearMap.sub_apply, smul_sub]
    rw [e, norm_smul, Real.norm_of_nonneg hε.le]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) hε.le
    have hz : ‖(y + ε • ξ) - y‖ = ε * a := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    rw [norm_sub_rev, ← hz]
    exact hLip y hy _ (by rw [hz]; exact hεδ)
  have hε2 : 0 ≤ ε ^ 2 := by positivity
  have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε4 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  rw [key]
  have hC1 : C₁ ≤ |C₁| := le_abs_self _
  have hC2 : C₂ ≤ |C₂| := le_abs_self _
  have hC3 : C₃ ≤ |C₃| := le_abs_self _
  have n1 : ‖α' * α‖ ≤ K * K * a * c * ε ^ 2 := by
    calc ‖α' * α‖ ≤ ‖α'‖ * ‖α‖ := norm_mul_le _ _
      _ ≤ (ε * (K * c)) * (ε * (K * a)) := mul_le_mul nα' nα (norm_nonneg _) (by positivity)
      _ = K * K * a * c * ε ^ 2 := by ring
  have n2 : ‖α' * u1‖ ≤ K * c * |C₁| * ε ^ 2 := by
    calc ‖α' * u1‖ ≤ ‖α'‖ * ‖u1‖ := norm_mul_le _ _
      _ ≤ (ε * (K * c)) * (|C₁| * ε ^ 2) := mul_le_mul nα' (b1.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = K * c * |C₁| * ε ^ 3 := by ring
      _ ≤ K * c * |C₁| * ε ^ 2 := by gcongr
  have n3 : ‖u2 * α‖ ≤ |C₂| * K * a * ε ^ 2 := by
    calc ‖u2 * α‖ ≤ ‖u2‖ * ‖α‖ := norm_mul_le _ _
      _ ≤ (|C₂| * ε ^ 2) * (ε * (K * a)) := mul_le_mul (b2.trans (by gcongr)) nα (norm_nonneg _) (by positivity)
      _ = |C₂| * K * a * ε ^ 3 := by ring
      _ ≤ |C₂| * K * a * ε ^ 2 := by gcongr
  have n4 : ‖u2 * u1‖ ≤ |C₂| * |C₁| * ε ^ 2 := by
    calc ‖u2 * u1‖ ≤ ‖u2‖ * ‖u1‖ := norm_mul_le _ _
      _ ≤ (|C₂| * ε ^ 2) * (|C₁| * ε ^ 2) :=
          mul_le_mul (b2.trans (by gcongr)) (b1.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = |C₂| * |C₁| * ε ^ 4 := by ring
      _ ≤ |C₂| * |C₁| * ε ^ 2 := by gcongr
  have n0 : ‖β - α'‖ ≤ L * a * c * ε ^ 2 := by
    calc ‖β - α'‖ ≤ ε * (L * (ε * a) * c) := nβα'
      _ = L * a * c * ε ^ 2 := by ring
  calc ‖(β - α') + α' * α + u1 + u2 - u3 - α' * u1 - u2 * α + u2 * u1‖
      ≤ ‖β - α'‖ + ‖α' * α‖ + ‖u1‖ + ‖u2‖ + ‖u3‖ + ‖α' * u1‖ + ‖u2 * α‖ + ‖u2 * u1‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ L * a * c * ε ^ 2 + K * K * a * c * ε ^ 2 + |C₁| * ε ^ 2 + |C₂| * ε ^ 2 + |C₃| * ε ^ 2 +
          K * c * |C₁| * ε ^ 2 + |C₂| * K * a * ε ^ 2 + |C₂| * |C₁| * ε ^ 2 := by
        gcongr
        · exact b1.trans (by gcongr)
        · exact b2.trans (by gcongr)
        · exact b3.trans (by gcongr)
    _ = C * ε ^ 2 := by ring


section staircase

variable {𝔅 : Type*} [NormedRing 𝔅] [NormOneClass 𝔅]

/-- **Products of close factors are close**: `‖∏ f - ∏ g‖ ≤ n B^n e` if all factors have norm `≤ B` (`B ≥ 1`) and
`‖f k - g k‖ ≤ e`. -/
lemma norm_oprod_sub_le {f g : ℕ → 𝔅} {B e : ℝ} (hB : 1 ≤ B) (he : 0 ≤ e) :
    ∀ n, (∀ k < n, ‖f k‖ ≤ B) → (∀ k < n, ‖g k‖ ≤ B) → (∀ k < n, ‖f k - g k‖ ≤ e) →
      ‖oprod f n - oprod g n‖ ≤ n * (B ^ n * e)
  | 0, _, _, _ => by simp
  | n + 1, hf, hg, hfg => by
    have ih := norm_oprod_sub_le hB he n (fun k hk => hf k (by omega)) (fun k hk => hg k (by omega))
      (fun k hk => hfg k (by omega))
    have hgn := norm_oprod_le (f := g) (by linarith) n fun k hk => hg k (by omega)
    have e1 : oprod f (n + 1) - oprod g (n + 1) = f n * (oprod f n - oprod g n) + (f n - g n) * oprod g n := by
      rw [oprod_succ, oprod_succ]; noncomm_ring
    rw [e1]
    have hBn : B ^ n ≤ B ^ (n + 1) := pow_le_pow_right₀ hB (by omega)
    have hB0 : 0 ≤ B := by linarith
    calc ‖f n * (oprod f n - oprod g n) + (f n - g n) * oprod g n‖
        ≤ ‖f n‖ * ‖oprod f n - oprod g n‖ + ‖f n - g n‖ * ‖oprod g n‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ B * (n * (B ^ n * e)) + e * B ^ n :=
          add_le_add (mul_le_mul (hf n (by omega)) ih (norm_nonneg _) hB0)
            (mul_le_mul (hfg n (by omega)) hgn (norm_nonneg _) he)
      _ = n * (B ^ (n + 1) * e) + B ^ n * e := by ring
      _ ≤ n * (B ^ (n + 1) * e) + B ^ (n + 1) * e := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * (B ^ (n + 1) * e) := by push_cast; ring

/-- **The edge pair against the staircase**: with the grid of `grid_exchange`, the path along the bottom and up the
right side differs from the diagonal staircase `V (k+1) k · R k k` by at most `N² b^{4N+1} δ`. -/
theorem staircase_exchange {R V : ℕ → ℕ → 𝔅} {N : ℕ} {b δ : ℝ} (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (hR : ∀ i < N, ∀ j ≤ N, ‖R i j‖ ≤ b) (hV : ∀ i ≤ N, ∀ j < N, ‖V i j‖ ≤ b)
    (hcell : ∀ i < N, ∀ j < i, ‖R i (j + 1) * V i j - V (i + 1) j * R i j‖ ≤ δ) :
    ‖oprod (fun j => V N j) N * oprod (fun i => R i 0) N - oprod (fun k => V (k + 1) k * R k k) N‖ ≤
      N * (N * (b ^ N * δ) * b ^ (3 * N + 1)) := by
  have hb0 : 0 ≤ b := by linarith
  set Z : ℕ → 𝔅 := fun m => oprod (fun k => V (k + 1) k * R k k) m with hZ
  set Q : ℕ → 𝔅 := fun m => oprod (fun l => V N (m + l)) (N - m) * oprod (fun l => R (m + l) m) (N - m) * Z m
    with hQ
  have hQ0 : Q 0 = oprod (fun j => V N j) N * oprod (fun i => R i 0) N := by simp [hQ, hZ]
  have hQN : Q N = oprod (fun k => V (k + 1) k * R k k) N := by simp [hQ, hZ]
  have hZb : ∀ m ≤ N, ‖Z m‖ ≤ (b * b) ^ m := fun m hm =>
    norm_oprod_le (by positivity) m fun k hk => (norm_mul_le _ _).trans
      (mul_le_mul (hV _ (by omega) _ (by omega)) (hR _ (by omega) _ (by omega)) (norm_nonneg _) hb0)
  have hstep : ∀ m < N, ‖Q m - Q (m + 1)‖ ≤ N * (b ^ N * δ) * b ^ (3 * N + 1) := by
    intro m hm
    set n := N - (m + 1) with hn
    have hNm : N - m = n + 1 := by omega
    have hUn : m + 1 + n = N := by omega
    have e : Q m - Q (m + 1) = oprod (fun l => V N (m + 1 + l)) n *
        (V N m * oprod (fun l => R (m + 1 + l) m) n - oprod (fun l => R (m + 1 + l) (m + 1)) n * V (m + 1) m) *
        (R m m * Z m) := by
      have s1 := oprod_shift_succ (fun x => V N x) m n
      have s2 := oprod_shift_succ (fun x => R x m) m n
      simp only [hQ, hZ]
      rw [hNm, s1, s2, show N - (m + 1) = n from rfl, oprod_succ]
      noncomm_ring
    rw [e]
    have hs := strip_exchange (R₀ := fun l => R (m + 1 + l) m) (R₁ := fun l => R (m + 1 + l) (m + 1))
      (U := fun l => V (m + 1 + l) m) (N := n) hb (fun k hk => hR _ (by omega) _ (by omega))
      (fun k hk => hR _ (by omega) _ (by omega)) (fun i hi => by
        have := hcell (m + 1 + i) (by omega) m (by omega)
        rwa [show m + 1 + i + 1 = m + 1 + (i + 1) by ring] at this)
    simp only [add_zero, hUn] at hs
    have hs' : ‖V N m * oprod (fun l => R (m + 1 + l) m) n - oprod (fun l => R (m + 1 + l) (m + 1)) n * V (m + 1) m‖
        ≤ n * (b ^ n * δ) := by rw [norm_sub_rev]; exact hs
    have h1 := norm_oprod_le (f := fun l => V N (m + 1 + l)) hb0 n fun k hk => hV N le_rfl _ (by omega)
    have hRm := hR m hm m hm.le
    have hZm := hZb m hm.le
    have hpn : b ^ n ≤ b ^ N := pow_le_pow_right₀ hb (by omega)
    have hpm : (b * b) ^ m ≤ b ^ (2 * N) := by rw [← sq, ← pow_mul]; exact pow_le_pow_right₀ hb (by omega)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    calc ‖oprod (fun l => V N (m + 1 + l)) n *
          (V N m * oprod (fun l => R (m + 1 + l) m) n - oprod (fun l => R (m + 1 + l) (m + 1)) n * V (m + 1) m) *
          (R m m * Z m)‖
        ≤ b ^ n * (n * (b ^ n * δ)) * (b * (b * b) ^ m) :=
          (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 hs' (norm_nonneg _)
            (by positivity))) ((norm_mul_le _ _).trans (mul_le_mul hRm hZm (norm_nonneg _) hb0))
            (norm_nonneg _) (by positivity))
      _ ≤ b ^ N * (N * (b ^ N * δ)) * (b * b ^ (2 * N)) := by gcongr
      _ = N * (b ^ N * δ) * b ^ (3 * N + 1) := by ring
  have htel : Q 0 - Q N = ∑ m ∈ Finset.range N, (Q m - Q (m + 1)) := by rw [Finset.sum_range_sub']
  rw [← hQ0, ← hQN, htel]
  calc ‖∑ m ∈ Finset.range N, (Q m - Q (m + 1))‖ ≤ ∑ m ∈ Finset.range N, ‖Q m - Q (m + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.range N, N * (b ^ N * δ) * b ^ (3 * N + 1) :=
        Finset.sum_le_sum fun m hm => hstep m (Finset.mem_range.1 hm)
    _ = N * (N * (b ^ N * δ) * b ^ (3 * N + 1)) := by simp

end staircase

/-- **A flat connection is path independent on a triangle**: if the curvature vanishes on the parallelogram spanned by
`ξ, η` at `x`, the transport along `x → x + ξ → x + ξ + η` is the transport along the diagonal `x → x + ξ + η`. -/
theorem transport_triangle_flat [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄}
    (hA : ContDiff ℝ 2 A) (x ξ η : E)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) s, curvature A (x + s • ξ + t • η) η ξ = 0)
    {U₁ U₂ D : ℝ → 𝔄} (h₁ : IsSegmentTransport A x ξ U₁) (h₂ : IsSegmentTransport A (x + ξ) η U₂)
    (hD : IsSegmentTransport A x (ξ + η) D) : U₂ 1 * U₁ 1 = D 1 := by
  have hAc : Continuous A := hA.continuous
  set P : ℝ × ℝ → E := fun st => x + st.1 • ξ + st.2 • η with hP
  have hPc : Continuous P := by fun_prop
  set S := P '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) with hSdef
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image hPc
  have memS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x + s • ξ + t • η ∈ S := fun s hs t ht =>
    ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  obtain ⟨C, ε₀, hε₀, hsq⟩ := squareHolonomy_eq_unif hA hS ξ η
  obtain ⟨K₀, hK₀⟩ := hS.exists_bound_of_continuousOn hAc.norm.continuousOn
  set K := |K₀| with hKdef
  have hK : ∀ z ∈ S, ‖A z‖ ≤ K := fun z hz => ((Real.le_norm_self _).trans (hK₀ z hz)).trans (le_abs_self K₀)
  set c := K * (‖ξ‖ + ‖η‖) with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨C₂, e₂, he₂, h2s⟩ := two_steps_diag hA hS ξ η (abs_nonneg K₀)
  set X := U₂ 1 * U₁ 1 - D 1 with hX
  have key : ∀ N : ℕ, 0 < N → (1 : ℝ) / N ≤ ε₀ → (1 : ℝ) / N ≤ e₂ → c / N ≤ 1 / 4 →
      ‖X‖ ≤ Real.exp (14 * c) * ((max C 0 + |C₂|) * (1 / N)) := by
    intro N hN hNε hNe₂ hNc
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set ε : ℝ := 1 / N with hεdef
    have hε : 0 < ε := by positivity
    set pt : ℕ → ℕ → E := fun i j => x + ((i : ℝ) / N) • ξ + ((j : ℝ) / N) • η with hpt
    have pR : ∀ i j, pt (i + 1) j = pt i j + ε • ξ := fun i j => by
      simp only [hpt, hεdef]; push_cast; rw [add_div, add_smul]; abel
    have pU : ∀ i j, pt i (j + 1) = pt i j + ε • η := fun i j => by
      simp only [hpt, hεdef]; push_cast; rw [add_div, add_smul]; abel
    have inI : ∀ (i : ℕ) (t : ℝ), i < N → t ∈ Icc (0 : ℝ) 1 → ((i : ℝ) + t) / N ∈ Icc (0 : ℝ) 1 := by
      intro i t hi ht
      have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      exact ⟨by have := ht.1; positivity, by rw [div_le_one hN0]; linarith [ht.2]⟩
    have inI' : ∀ i : ℕ, i ≤ N → (i : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun i hi =>
      ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hi⟩
    -- smallness of the steps
    have hsξ : K * ‖ε • ξ‖ ≤ c / N := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, hc, hεdef]
      have : ‖ξ‖ ≤ ‖ξ‖ + ‖η‖ := by linarith [norm_nonneg η]
      calc K * (1 / N * ‖ξ‖) = (K * ‖ξ‖) / N := by ring
        _ ≤ (K * (‖ξ‖ + ‖η‖)) / N := by gcongr
    have hsη : K * ‖ε • η‖ ≤ c / N := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, hc, hεdef]
      have : ‖η‖ ≤ ‖ξ‖ + ‖η‖ := by linarith [norm_nonneg ξ]
      calc K * (1 / N * ‖η‖) = (K * ‖η‖) / N := by ring
        _ ≤ (K * (‖ξ‖ + ‖η‖)) / N := by gcongr
    have hsξ' : K * ‖-(ε • ξ)‖ ≤ c / N := by rw [norm_neg]; exact hsξ
    have hsη' : K * ‖-(ε • η)‖ ≤ c / N := by rw [norm_neg]; exact hsη
    set b : ℝ := 1 + 2 * (c / N) with hbdef
    have hcN : 0 ≤ c / N := by positivity
    have hb1 : 1 ≤ b := by rw [hbdef]; linarith
    -- the step transports
    have exR : ∀ i j, ∃ U : ℝ → 𝔄, i < N → j ≤ N → IsSegmentTransport A (pt i j) (ε • ξ) U ∧ ‖U 1‖ ≤ b := by
      intro i j
      by_cases h : i < N ∧ j ≤ N
      · obtain ⟨U, hU, hn⟩ := exists_step_transport hAc hK (y := pt i j) (ζ := ε • ξ) (fun t ht => by
          have e : pt i j + t • (ε • ξ) = x + (((i : ℝ) + t) / N) • ξ + ((j : ℝ) / N) • η := by
            simp only [hpt, hεdef]; module
          rw [e]; exact memS _ (inI i t h.1 ht) _ (inI' j h.2)) (by linarith)
        exact ⟨U, fun _ _ => ⟨hU, hn.trans (by linarith)⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have exV : ∀ i j, ∃ U : ℝ → 𝔄, i ≤ N → j < N → IsSegmentTransport A (pt i j) (ε • η) U ∧ ‖U 1‖ ≤ b := by
      intro i j
      by_cases h : i ≤ N ∧ j < N
      · obtain ⟨U, hU, hn⟩ := exists_step_transport hAc hK (y := pt i j) (ζ := ε • η) (fun t ht => by
          have e : pt i j + t • (ε • η) = x + ((i : ℝ) / N) • ξ + (((j : ℝ) + t) / N) • η := by
            simp only [hpt, hεdef]; module
          rw [e]; exact memS _ (inI' i h.1) _ (inI j t h.2 ht)) (by linarith)
        exact ⟨U, fun _ _ => ⟨hU, hn.trans (by linarith)⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have exRr : ∀ i j, ∃ U : ℝ → 𝔄, i < N → j < N → IsSegmentTransport A (pt (i + 1) (j + 1)) (-(ε • ξ)) U := by
      intro i j
      by_cases h : i < N ∧ j < N
      · obtain ⟨U, hU, -⟩ := exists_step_transport hAc hK (y := pt (i + 1) (j + 1)) (ζ := -(ε • ξ)) (fun t ht => by
          have e : pt (i + 1) (j + 1) + t • -(ε • ξ) =
              x + (((i : ℝ) + (1 - t)) / N) • ξ + (((j + 1 : ℕ) : ℝ) / N) • η := by
            simp only [hpt, hεdef]; push_cast; module
          rw [e]; exact memS _ (inI i (1 - t) h.1 ⟨by linarith [ht.2], by linarith [ht.1]⟩) _ (inI' _ h.2))
          (by linarith)
        exact ⟨U, fun _ _ => hU⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have exVr : ∀ i j, ∃ U : ℝ → 𝔄, i ≤ N → j < N → IsSegmentTransport A (pt i (j + 1)) (-(ε • η)) U := by
      intro i j
      by_cases h : i ≤ N ∧ j < N
      · obtain ⟨U, hU, -⟩ := exists_step_transport hAc hK (y := pt i (j + 1)) (ζ := -(ε • η)) (fun t ht => by
          have e : pt i (j + 1) + t • -(ε • η) = x + ((i : ℝ) / N) • ξ + (((j : ℝ) + (1 - t)) / N) • η := by
            simp only [hpt, hεdef]; push_cast; module
          rw [e]; exact memS _ (inI' i h.1) _ (inI j (1 - t) h.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩))
          (by linarith)
        exact ⟨U, fun _ _ => hU⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose R hR using exR
    choose V hV using exV
    choose Rr hRr using exRr
    choose Vr hVr using exVr
    set Cm := max C 0 with hCm
    have hCm0 : 0 ≤ Cm := le_max_right _ _
    -- the cells
    have cell : ∀ i < N, ∀ j < i, ‖R i (j + 1) 1 * V i j 1 - V (i + 1) j 1 * R i j 1‖ ≤ b * b * (Cm * ε ^ 3) := by
      intro i hi j hji
      have hj : j < N := hji.trans hi
      have hRij := (hR i j hi hj.le).1
      have hRij1 := hR i (j + 1) hi hj
      have hVij := hV i j hi.le hj
      have hVi1j := hV (i + 1) j hi hj
      have hRrij := hRr i j hi hj
      have hVrij := hVr i j hi.le hj
      have hxS : pt i j ∈ S := memS _ (inI' i hi.le) _ (inI' j hj.le)
      have hcurv : curvature A (pt i j) η ξ = 0 := hF _ (inI' i hi.le) _
        ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hji.le) hN0.le⟩
      have h2 : IsSegmentTransport A (pt i j + ε • ξ) (ε • η) (V (i + 1) j) := by rw [← pR]; exact hVi1j.1
      have h3 : IsSegmentTransport A (pt i j + ε • ξ + ε • η) (-(ε • ξ)) (Rr i j) := by
        rw [← pR, ← pU]; exact hRrij
      have h4 : IsSegmentTransport A (pt i j + ε • η) (-(ε • η)) (Vr i j) := by rw [← pU]; exact hVrij
      have hsq' := hsq (pt i j) hxS ε hε (by rw [hεdef]; exact hNε) _ _ _ _ hRij h2 h3 h4
      rw [hcurv, smul_zero, add_zero] at hsq'
      have hRinv : R i (j + 1) 1 * Rr i j 1 = 1 := hRij1.1.mul_rev hAc (by rw [← pR]; exact hRrij)
      have hVinv : V i j 1 * Vr i j 1 = 1 := hVij.1.mul_rev hAc (by rw [← pU]; exact hVrij)
      refine (cell_exchange hRinv hVinv (hsq'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (by positivity)))).trans ?_
      exact mul_le_mul (mul_le_mul hRij1.2 hVij.2 (norm_nonneg _) (by linarith)) le_rfl (by positivity)
        (by nlinarith)
    have hst := staircase_exchange (R := fun i j => R i j 1) (V := fun i j => V i j 1) (N := N) hb1
      (by positivity) (fun i hi j hj => (hR i j hi hj).2) (fun i hi j hj => (hV i j hi hj).2) cell
    -- the diagonal steps
    have exD : ∀ k, ∃ U : ℝ → 𝔄, k < N → IsSegmentTransport A (pt k k) (ε • (ξ + η)) U ∧ ‖U 1‖ ≤ b := by
      intro k
      by_cases h : k < N
      · have hsd : K * ‖ε • (ξ + η)‖ ≤ c / N := by
          rw [norm_smul, Real.norm_of_nonneg hε.le, hc, hεdef]
          calc K * (1 / N * ‖ξ + η‖) = (K * ‖ξ + η‖) / N := by ring
            _ ≤ (K * (‖ξ‖ + ‖η‖)) / N := by gcongr; exact norm_add_le _ _
        obtain ⟨U, hU, hn⟩ := exists_step_transport hAc hK (y := pt k k) (ζ := ε • (ξ + η)) (fun t ht => by
          have e : pt k k + t • (ε • (ξ + η)) = x + (((k : ℝ) + t) / N) • ξ + (((k : ℝ) + t) / N) • η := by
            simp only [hpt, hεdef]; module
          rw [e]; exact memS _ (inI k t h ht) _ (inI k t h ht)) (by linarith)
        exact ⟨U, fun _ => ⟨hU, hn.trans (by linarith)⟩⟩
      · exact ⟨0, fun h1 => absurd h1 h⟩
    choose Dg hDg using exD
    have hU1 : U₁ 1 = oprod (fun i => R i 0 1) N := h₁.eq_oprod hAc hN fun k hk => by
      have h := (hR k 0 hk (Nat.zero_le _)).1
      have e1 : pt k 0 = x + ((k : ℝ) / N) • ξ := by simp [hpt]
      have e2 : ε • ξ = (1 / (N : ℝ)) • ξ := by rw [hεdef]
      rwa [e1, e2] at h
    have hU2 : U₂ 1 = oprod (fun j => V N j 1) N := h₂.eq_oprod hAc hN fun k hk => by
      have h := (hV N k le_rfl hk).1
      have e1 : pt N k = x + ξ + ((k : ℝ) / N) • η := by simp only [hpt, div_self hN0.ne', one_smul]
      have e2 : ε • η = (1 / (N : ℝ)) • η := by rw [hεdef]
      rwa [e1, e2] at h
    have hDd : D 1 = oprod (fun k => Dg k 1) N := hD.eq_oprod hAc hN fun k hk => by
      have h := (hDg k hk).1
      have e1 : pt k k = x + ((k : ℝ) / N) • (ξ + η) := by simp only [hpt, smul_add]; abel
      have e2 : ε • (ξ + η) = (1 / (N : ℝ)) • (ξ + η) := by rw [hεdef]
      rwa [e1, e2] at h
    -- the staircase against the diagonal, step by step
    have hpair : ∀ k < N, ‖V (k + 1) k 1 * R k k 1 - Dg k 1‖ ≤ C₂ * ε ^ 2 := by
      intro k hk
      have hy : pt k k ∈ S := memS _ (inI' k hk.le) _ (inI' k hk.le)
      have hy' : pt k k + ε • ξ ∈ S := by rw [← pR]; exact memS _ (inI' (k + 1) hk) _ (inI' k hk.le)
      have hAy : ‖A (pt k k)‖ ≤ K := hK _ hy
      have k1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (pt k k + t • (ε • ξ))‖ ≤ K := fun t ht => hK _ (by
        have e : pt k k + t • (ε • ξ) = x + (((k : ℝ) + t) / N) • ξ + ((k : ℝ) / N) • η := by
          simp only [hpt, hεdef]; module
        rw [e]; exact memS _ (inI k t hk ht) _ (inI' k hk.le))
      have k2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (pt k k + ε • ξ + t • (ε • η))‖ ≤ K := fun t ht => hK _ (by
        have e : pt k k + ε • ξ + t • (ε • η) = x + (((k + 1 : ℕ) : ℝ) / N) • ξ + (((k : ℝ) + t) / N) • η := by
          simp only [hpt, hεdef]; push_cast; module
        rw [e]; exact memS _ (inI' (k + 1) hk) _ (inI k t hk ht))
      have k3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (pt k k + t • (ε • (ξ + η)))‖ ≤ K := fun t ht => hK _ (by
        have e : pt k k + t • (ε • (ξ + η)) = x + (((k : ℝ) + t) / N) • ξ + (((k : ℝ) + t) / N) • η := by
          simp only [hpt, hεdef]; module
        rw [e]; exact memS _ (inI k t hk ht) _ (inI k t hk ht))
      have hV' : IsSegmentTransport A (pt k k + ε • ξ) (ε • η) (V (k + 1) k) := by
        rw [← pR]; exact (hV (k + 1) k hk hk).1
      exact h2s (pt k k) hy ε hε (by rw [hεdef]; exact hNe₂) hy' hAy k1 k2 k3 _ _ _ (hR k k hk hk.le).1 hV'
        (hDg k hk).1
    have hb2 : 1 ≤ b * b := by nlinarith
    have hprod := norm_oprod_sub_le (f := fun k => V (k + 1) k 1 * R k k 1) (g := fun k => Dg k 1) hb2
      (e := |C₂| * ε ^ 2) (by positivity) N
      (fun k hk => (norm_mul_le _ _).trans (mul_le_mul (hV (k + 1) k hk hk).2 (hR k k hk hk.le).2 (norm_nonneg _)
        (by linarith)))
      (fun k hk => (hDg k hk).2.trans (by nlinarith))
      (fun k hk => (hpair k hk).trans (by gcongr; exact le_abs_self _))
    have hNε1 : (N : ℝ) * ε = 1 := by rw [hεdef]; field_simp
    have hbexp : b ≤ Real.exp (2 * (c / N)) := by rw [hbdef]; linarith [Real.add_one_le_exp (2 * (c / N))]
    have hcN' : c / N ≤ c := div_le_self hc0 (by exact_mod_cast hN)
    have hpow : b ^ (4 * N + 3) ≤ Real.exp (14 * c) := by
      calc b ^ (4 * N + 3) ≤ Real.exp (2 * (c / N)) ^ (4 * N + 3) := pow_le_pow_left₀ (by linarith) hbexp _
        _ = Real.exp (((4 * N + 3 : ℕ) : ℝ) * (2 * (c / N))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (14 * c) := by
          apply Real.exp_le_exp.2
          have e : ((4 * N + 3 : ℕ) : ℝ) * (2 * (c / N)) = 8 * ((N : ℝ) * (c / N)) + 6 * (c / N) := by
            push_cast; ring
          rw [e, mul_div_cancel₀ c hN0.ne']
          linarith
    have hpow2 : (b * b) ^ N ≤ Real.exp (14 * c) := by
      calc (b * b) ^ N = b ^ (2 * N) := by rw [← sq, ← pow_mul]
        _ ≤ b ^ (4 * N + 3) := pow_le_pow_right₀ hb1 (by omega)
        _ ≤ _ := hpow
    have hX' : X = (oprod (fun j => V N j 1) N * oprod (fun i => R i 0 1) N -
        oprod (fun k => V (k + 1) k 1 * R k k 1) N) +
        (oprod (fun k => V (k + 1) k 1 * R k k 1) N - oprod (fun k => Dg k 1) N) := by
      rw [hX, hU1, hU2, hDd]; abel
    rw [hX']
    refine (norm_add_le _ _).trans ?_
    have hs1 : ‖oprod (fun j => V N j 1) N * oprod (fun i => R i 0 1) N - oprod (fun k => V (k + 1) k 1 * R k k 1) N‖
        ≤ Real.exp (14 * c) * (Cm * ε) := by
      refine hst.trans ?_
      calc (N : ℝ) * (N * (b ^ N * (b * b * (Cm * ε ^ 3))) * b ^ (3 * N + 1))
          = ((N : ℝ) * ε) * ((N : ℝ) * ε) * (Cm * ε) * b ^ (4 * N + 3) := by ring
        _ = b ^ (4 * N + 3) * (Cm * ε) := by rw [hNε1]; ring
        _ ≤ Real.exp (14 * c) * (Cm * ε) := mul_le_mul_of_nonneg_right hpow (by positivity)
    have hs2 : ‖oprod (fun k => V (k + 1) k 1 * R k k 1) N - oprod (fun k => Dg k 1) N‖ ≤
        Real.exp (14 * c) * (|C₂| * ε) := by
      refine hprod.trans ?_
      calc (N : ℝ) * ((b * b) ^ N * (|C₂| * ε ^ 2)) = ((N : ℝ) * ε) * ((b * b) ^ N * (|C₂| * ε)) := by ring
        _ = (b * b) ^ N * (|C₂| * ε) := by rw [hNε1, one_mul]
        _ ≤ Real.exp (14 * c) * (|C₂| * ε) := mul_le_mul_of_nonneg_right hpow2 (by positivity)
    calc ‖_‖ + ‖_‖ ≤ Real.exp (14 * c) * (Cm * ε) + Real.exp (14 * c) * (|C₂| * ε) := add_le_add hs1 hs2
      _ = Real.exp (14 * c) * ((Cm + |C₂|) * ε) := by ring
  -- conclude
  by_contra hne
  have hpos : 0 < ‖X‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set M := Real.exp (14 * c) * (max C 0 + |C₂|) with hM
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (max (1 / ε₀) (1 / e₂)) (4 * c)) (M / ‖X‖))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have h1 : (1 : ℝ) / N ≤ ε₀ := by
    rw [div_le_iff₀ hN0]
    have := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN.le))
    rw [div_le_iff₀ hε₀] at this; linarith
  have h1' : (1 : ℝ) / N ≤ e₂ := by
    rw [div_le_iff₀ hN0]
    have := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN.le))
    rw [div_le_iff₀ he₂] at this; linarith
  have h2 : c / N ≤ 1 / 4 := by
    rw [div_le_iff₀ hN0]; have := (le_max_right _ _).trans ((le_max_left _ _).trans hN.le); linarith
  have hk := key N hNn h1 h1' h2
  have hM' : M / ‖X‖ < N := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ hpos] at hM'
  have : ‖X‖ ≤ M / N := by
    calc ‖X‖ ≤ Real.exp (14 * c) * ((max C 0 + |C₂|) * (1 / N)) := hk
      _ = M / N := by rw [hM]; ring
  rw [le_div_iff₀ hN0] at this
  linarith



/-- **A flat connection is path independent on triangles in a convex set**: for `a, b, c` in a convex `D` on which the
curvature vanishes, the transport along `a → b → c` is the transport along `a → c`. -/
theorem transport_triangle_convex [CompleteSpace 𝔄] [NormOneClass 𝔄] {A : E → E →L[ℝ] 𝔄}
    (hA : ContDiff ℝ 2 A) {D : Set E} (hDc : Convex ℝ D) (hF : ∀ z ∈ D, ∀ ξ η, curvature A z η ξ = 0)
    {a b c : E} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) {U₁ U₂ U₃ : ℝ → 𝔄}
    (h₁ : IsSegmentTransport A a (b - a) U₁) (h₂ : IsSegmentTransport A b (c - b) U₂)
    (h₃ : IsSegmentTransport A a (c - a) U₃) : U₂ 1 * U₁ 1 = U₃ 1 := by
  refine transport_triangle_flat hA a (b - a) (c - b) (fun s hs t ht => hF _ ?_ _ _) h₁
    (by rwa [add_sub_cancel]) (by rwa [show b - a + (c - b) = c - a by abel])
  have e : a + s • (b - a) + t • (c - b) = (1 - s) • a + (s - t) • b + t • c := by module
  rw [e]
  have h := hDc.sum_mem (t := Finset.univ) (w := ![1 - s, s - t, t]) (z := ![a, b, c])
    (fun i _ => by fin_cases i <;> simp <;> linarith [hs.1, hs.2, ht.1, ht.2])
    (by simp [Fin.sum_univ_three]) (fun i _ => by fin_cases i <;> simp [ha, hb, hc])
  simpa [Fin.sum_univ_three] using h

end Lightlike.Gauge
