import Lightlike.Gauge.Connection.FlatHomotopy
import Mathlib.Topology.UnitInterval

/-!
# A flat connection has trivial holonomy on contractible loops

`holonomy_eq_one_of_flat_nullHomotopic`: for a connection `A` of class `C²` whose curvature vanishes on an open set
`D`, the parallel transport along every piecewise `C¹` loop in `D` that is null-homotopic in `D` (the homotopy only
continuous) is `1`. `holonomy_eq_one_of_flat`: a connection that is flat everywhere has trivial holonomy on every
piecewise `C¹` loop.

The proof: subdivide each `C¹` piece of the loop into `m` equal steps; the transport along the loop is the product of
the transports along the chords up to `O(1/m)` (`chord_step`, `norm_sub_oprod_mul_le`), and that product is `1` for `m`
large (`chordPolygon_eq_one`, from the homotopy cut into cells inside flat convex balls).
-/

open Set Metric unitInterval

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]

/-- The partition of `[0, 1]` into `m` equal steps on each piece `[p j, p (j+1)]`. -/
noncomputable def piecePartition (p : ℕ → ℝ) (m : ℕ) (k : ℕ) : ℝ :=
  p (k / m) + ((k % m : ℕ) : ℝ) / m * (p (k / m + 1) - p (k / m))

lemma piecePartition_mul_add (p : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (j l : ℕ) (hl : l < m) :
    piecePartition p m (m * j + l) = p j + (l : ℝ) / m * (p (j + 1) - p j) := by
  unfold piecePartition
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hl, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]

lemma piecePartition_mul_add_succ (p : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (j l : ℕ) (hl : l < m) :
    piecePartition p m (m * j + l + 1) = p j + ((l : ℝ) + 1) / m * (p (j + 1) - p j) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases Nat.lt_or_ge (l + 1) m with h | h
  · rw [add_assoc, piecePartition_mul_add p hm j (l + 1) h]; push_cast; ring
  · have hl1 : l + 1 = m := by omega
    rw [add_assoc, hl1, show m * j + m = m * (j + 1) + 0 by ring, piecePartition_mul_add p hm (j + 1) 0 hm]
    have : ((l : ℝ) + 1) / m = 1 := by rw [div_eq_one_iff_eq hm'.ne']; exact_mod_cast hl1
    rw [this]; push_cast; ring

/-- **A flat connection has trivial holonomy on contractible loops** (full strength: every piecewise `C¹` loop in `D`
that is null-homotopic in `D` through a continuous homotopy). -/
theorem holonomy_eq_one_of_flat_nullHomotopic {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) {D : Set E}
    (hD : IsOpen D) (hF : ∀ x ∈ D, ∀ ξ η, curvature A x η ξ = 0) {γ : ℝ → E} (hγ : PiecewiseC1 γ)
    (_hloop : γ 0 = γ 1) (_hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D)
    (hnull : ∃ H : C(I × I, D), (∀ t : I, (H (t, 0) : E) = γ t) ∧ (∀ t : I, (H (t, 1) : E) = γ 0) ∧
      ∀ s : I, (H (0, s) : E) = γ 0 ∧ (H (1, s) : E) = γ 0)
    {U : ℝ → 𝔄} (hU : IsPathTransport A γ U) : U 1 = 1 := by
  have hAc : Continuous A := hA.continuous
  obtain ⟨H, hH0, hH1, hHs⟩ := hnull
  -- the homotopy on `ℝ²`
  set H' : ℝ × ℝ → E := fun q => (H (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2) : E) with hH'
  have hH'c : Continuous H' :=
    continuous_subtype_val.comp (H.continuous.comp ((continuous_projIcc).prodMap continuous_projIcc))
  have hH'D : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H' q ∈ D := fun q _ => (H _).2
  have hpr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  have hpr0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩
  have hpr1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩
  have hbot : ∀ t ∈ Icc (0 : ℝ) 1, H' (t, 0) = γ t := fun t ht => by
    simp only [hH', hpr t ht, hpr0]; exact hH0 ⟨t, ht⟩
  obtain ⟨η, hη, hB⟩ := chordPolygon_eq_one hA hD hF (H := H') hH'c.continuousOn hH'D (z₀ := γ 0)
    (fun t ht => by simp only [hH', hpr t ht, hpr1]; exact hH1 ⟨t, ht⟩)
    (fun s hs => by simp only [hH', hpr s hs, hpr0]; exact (hHs ⟨s, hs⟩).1)
    (fun s hs => by simp only [hH', hpr s hs, hpr1]; exact (hHs ⟨s, hs⟩).2)
  -- the pieces and the uniform constants
  have hγc := hγ.continuousOn
  obtain ⟨n, p, g, hp, hp0, hpn, hg⟩ := hγ
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [hp0] at hpn; exact absurd hpn (by norm_num)
    · exact h
  have hpI : ∀ j ≤ n, p j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨hp0 ▸ hp.monotone (Nat.zero_le j), hpn ▸ hp.monotone hj⟩
  set G := γ '' Icc (0 : ℝ) 1 with hGdef
  have hG : IsCompact G := isCompact_Icc.image_of_continuousOn hγc
  set K2 := (fun w : (E × E) × ℝ => w.1.1 + w.2 • (w.1.2 - w.1.1)) '' ((G ×ˢ G) ×ˢ Icc (0 : ℝ) 1) with hK2
  have hK2c : IsCompact K2 := ((hG.prod hG).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨B₀, hB₀⟩ := hK2c.exists_bound_of_continuousOn hAc.norm.continuousOn
  set KA := |B₀| with hKA
  have hAK : ∀ z ∈ K2, ‖A z‖ ≤ KA := fun z hz => ((Real.le_norm_self _).trans (hB₀ z hz)).trans (le_abs_self B₀)
  have segK2 : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ a + t • (γ b - γ a) ∈ K2 :=
    fun a ha b hb t ht => ⟨((γ a, γ b), t), ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ht⟩, rfl⟩
  have ptK2 : ∀ a ∈ Icc (0 : ℝ) 1, γ a ∈ K2 := fun a ha => by
    simpa using segK2 a ha a ha 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨L, ρ, hL0, hρ0, hLip⟩ := lipschitz_near_unif hA hG
  have hMgj : ∀ j, ∃ C : ℝ, j < n → ∀ t ∈ Icc (p j) (p (j + 1)), ‖deriv (g j) t‖ ≤ C := by
    intro j
    by_cases hj : j < n
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hg j hj).1.continuous_deriv le_rfl).continuousOn
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Cg hCg using hMgj
  set Mg := ∑ j ∈ Finset.range n, |Cg j| with hMgdef
  have hMg0 : 0 ≤ Mg := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hMg : ∀ j < n, ∀ t ∈ Icc (p j) (p (j + 1)), ‖deriv (g j) t‖ ≤ Mg := fun j hj t ht =>
    ((hCg j hj t ht).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |Cg j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 hj))
  obtain ⟨BU₀, hBU₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.2.1
  set BU := |BU₀| with hBUdef
  have hBU : ∀ t ∈ Icc (0 : ℝ) 1, ‖U t‖ ≤ BU := fun t ht => (hBU₀ t ht).trans (le_abs_self _)
  set Cc := (L * Mg ^ 2 * BU + KA ^ 2 * Mg ^ 2 * BU) + (2 * L + 2 * KA ^ 2) * Mg ^ 2 * BU with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set X := U 1 - 1 with hX
  set c := 2 * (KA * Mg) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ m : ℕ, 0 < m → Mg / m ≤ ρ → KA * (Mg / m) ≤ 1 / 2 → 1 / (m : ℝ) ≤ η →
      ‖X‖ ≤ n * Real.exp (c * n) * Cc / m := by
    intro m hm hmρ hmK hmη
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set τ := piecePartition p m with hτdef
    set M := n * m with hMdef
    have hMpos : 0 < M := Nat.mul_pos hn hm
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hMpos
    -- the steps of the partition
    have dec : ∀ k < M, k / m < n ∧ k % m < m ∧ k = m * (k / m) + k % m := fun k hk =>
      ⟨by rw [Nat.div_lt_iff_lt_mul hm]; simpa [hMdef, mul_comm] using hk, Nat.mod_lt _ hm,
        (Nat.div_add_mod k m).symm⟩
    have pdiff : ∀ j < n, 0 ≤ p (j + 1) - p j ∧ p (j + 1) - p j ≤ 1 := fun j hj =>
      ⟨by linarith [hp (Nat.lt_succ_self j)], by linarith [(hpI (j + 1) hj).2, (hpI j hj.le).1]⟩
    have piece : ∀ k < M, p (k / m) ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ p (k / m + 1) ∧
        τ (k + 1) - τ k ≤ 1 / m := by
      intro k hk
      obtain ⟨hj, hl, hk'⟩ := dec k hk
      set j := k / m; set l := k % m
      have e1 : τ k = p j + (l : ℝ) / m * (p (j + 1) - p j) := by
        rw [hτdef, hk']; exact piecePartition_mul_add p hm j l hl
      have e2 : τ (k + 1) = p j + ((l : ℝ) + 1) / m * (p (j + 1) - p j) := by
        rw [hτdef, hk']; exact piecePartition_mul_add_succ p hm j l hl
      obtain ⟨hd0, hd1⟩ := pdiff j hj
      have hl' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
      have q1 : 0 ≤ (l : ℝ) / m := by positivity
      have q2 : ((l : ℝ) + 1) / m ≤ 1 := by rw [div_le_one hm0]; exact hl'
      have q3 : (l : ℝ) / m ≤ ((l : ℝ) + 1) / m := by gcongr; linarith
      rw [e1, e2]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
      have : p j + ((l : ℝ) + 1) / m * (p (j + 1) - p j) - (p j + (l : ℝ) / m * (p (j + 1) - p j)) =
          (p (j + 1) - p j) / m := by field_simp; ring
      rw [this]; exact div_le_div_of_nonneg_right hd1 hm0.le
    have hτ0 : τ 0 = 0 := by
      simp [hτdef, piecePartition, hp0]
    have hτM : τ M = 1 := by
      rw [hτdef, hMdef, mul_comm, show m * n = m * n + 0 from rfl, piecePartition_mul_add p hm n 0 hm]
      simp [hpn]
    have hτI : ∀ k ≤ M, τ k ∈ Icc (0 : ℝ) 1 := by
      intro k hk
      rcases Nat.lt_or_ge k M with h | h
      · obtain ⟨a1, a2, a3, -⟩ := piece k h
        obtain ⟨hj, -, -⟩ := dec k h
        exact ⟨(hpI _ hj.le).1.trans a1, (a2.trans a3).trans (hpI _ hj).2⟩
      · rw [show k = M by omega, hτM]; exact ⟨zero_le_one, le_rfl⟩
    -- the piece containing a step, and the data of `chord_step` there
    have onpiece : ∀ k < M, ∀ t ∈ Icc (τ k) (τ (k + 1)), γ t = g (k / m) t ∧ t ∈ Icc (0 : ℝ) 1 := by
      intro k hk t ht
      obtain ⟨a1, -, a3, -⟩ := piece k hk
      obtain ⟨hj, -, -⟩ := dec k hk
      exact ⟨(hg _ hj).2 ⟨a1.trans ht.1, ht.2.trans a3⟩, ⟨(hpI _ hj.le).1.trans (a1.trans ht.1),
        (ht.2.trans a3).trans (hpI _ hj).2⟩⟩
    have chordlen : ∀ k < M, ‖γ (τ (k + 1)) - γ (τ k)‖ ≤ Mg / m := by
      intro k hk
      obtain ⟨a1, a2, a3, a4⟩ := piece k hk
      obtain ⟨hj, -, -⟩ := dec k hk
      have hgd : ∀ t, HasDerivAt (g (k / m)) (deriv (g (k / m)) t) t := fun t =>
        (((hg _ hj).1.differentiable one_ne_zero) t).hasDerivAt
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g (k / m)) (a := τ k) (b := τ (k + 1))
        (fun t _ => (hgd t).hasDerivWithinAt) (fun t ht => hMg _ hj t ⟨a1.trans ht.1, ht.2.le.trans a3⟩)
        (τ (k + 1)) ⟨a2, le_rfl⟩
      rw [(onpiece k hk _ ⟨a2, le_rfl⟩).1, (onpiece k hk _ ⟨le_rfl, a2⟩).1]
      calc ‖g (k / m) (τ (k + 1)) - g (k / m) (τ k)‖ ≤ Mg * (τ (k + 1) - τ k) := hmv
        _ ≤ Mg * (1 / m) := mul_le_mul_of_nonneg_left a4 hMg0
        _ = Mg / m := by ring
    -- the chord transports
    have exS : ∀ k, ∃ S : ℝ → 𝔄, k < M → IsSegmentTransport A (γ (τ k)) (γ (τ (k + 1)) - γ (τ k)) S ∧
        ‖S 1‖ ≤ 1 + 2 * (KA * (Mg / m)) := by
      intro k
      by_cases hk : k < M
      · have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (γ (τ k) + t • (γ (τ (k + 1)) - γ (τ k))) (γ (τ (k + 1)) - γ (τ k))‖ ≤
            KA * (Mg / m) := fun t ht =>
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hAK _ (segK2 _ (hτI k hk.le) _ (hτI (k + 1) hk) t ht))
            (chordlen k hk) (norm_nonneg _) (abs_nonneg _))
        obtain ⟨S, hS⟩ := exists_segmentTransport hAc _ _ fun t ht => (hb t ht).trans hmK
        refine ⟨S, fun _ => ⟨hS, ?_⟩⟩
        have h1 := hS.norm_sub_one_le hAc hb hmK 1 ⟨zero_le_one, le_rfl⟩
        calc ‖S 1‖ = ‖(S 1 - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖S 1 - 1‖ + ‖(1 : 𝔄)‖ := norm_add_le _ _
          _ ≤ 2 * (KA * (Mg / m)) * 1 + 1 := by rw [norm_one]; linarith
          _ = 1 + 2 * (KA * (Mg / m)) := by ring
      · exact ⟨0, fun h => absurd h hk⟩
    choose S hS using exS
    -- the steps against the arc
    have step : ∀ k < M, ‖U (τ (k + 1)) - S k 1 * U (τ k)‖ ≤ Cc / m ^ 2 := by
      intro k hk
      obtain ⟨a1, a2, a3, a4⟩ := piece k hk
      obtain ⟨hj, -, -⟩ := dec k hk
      set j := k / m
      have hτs := onpiece k hk (τ k) ⟨le_rfl, a2⟩
      have hτr := onpiece k hk (τ (k + 1)) ⟨a2, le_rfl⟩
      have hSk : IsSegmentTransport A (g j (τ k)) (g j (τ (k + 1)) - g j (τ k)) (S k) := by
        rw [← hτs.1, ← hτr.1]; exact (hS k hk).1
      have hgsG : g j (τ k) ∈ G := hτs.1 ▸ ⟨τ k, hτs.2, rfl⟩
      have := chord_step (g := g j) hAc (hg j hj).1 a2 (U := U) (hU.2.1.mono fun t ht =>
          (onpiece k hk t ht).2)
        (fun t ht => by
          have ht' : t ∈ Icc (τ k) (τ (k + 1)) := Ico_subset_Icc_self ht
          have hγt := onpiece k hk t ht'
          have hI : t ∈ Ico (0 : ℝ) 1 := ⟨hγt.2.1, lt_of_lt_of_le ht.2 hτr.2.2⟩
          have hd := hU.2.2 t hI
          beta_reduce at hd
          rwa [hγt.1, pathVel_eq_of_eqOn (hg j hj).1 (hg j hj).2 ⟨a1.trans ht.1, lt_of_lt_of_le ht.2 a3⟩] at hd)
        hMg0 (abs_nonneg _) (abs_nonneg _) hL0
        (fun t ht => hMg j hj t ⟨a1.trans ht.1, ht.2.trans a3⟩) (fun t ht => hBU t (onpiece k hk t ht).2)
        (fun t ht => by rw [← (onpiece k hk t ht).1]; exact hAK _ (ptK2 _ (onpiece k hk t ht).2))
        (fun t ht => by rw [← hτs.1, ← hτr.1]; exact hAK _ (segK2 _ hτs.2 _ hτr.2 t ht))
        (hLip _ hgsG)
        ((mul_le_mul_of_nonneg_left a4 hMg0).trans (by rw [mul_one_div]; exact hmρ))
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a4 hMg0) (abs_nonneg _)).trans
          (by rw [mul_one_div]; exact hmK)) hSk
      refine this.trans ?_
      have hd2 : (τ (k + 1) - τ k) ^ 2 ≤ (1 / m) ^ 2 := pow_le_pow_left₀ (by linarith) a4 2
      calc Cc * (τ (k + 1) - τ k) ^ 2 ≤ Cc * (1 / m) ^ 2 := mul_le_mul_of_nonneg_left hd2 hCc0
        _ = Cc / m ^ 2 := by ring
    -- propagate along the partition
    set b := 1 + 2 * (KA * (Mg / m)) with hb
    have hKMm : 0 ≤ KA * (Mg / m) := by positivity
    have hb1 : 1 ≤ b := by rw [hb]; linarith
    have hprop := norm_sub_oprod_mul_le (x := fun k => U (τ k)) (S := fun k => S k 1) hb1
      (e := Cc / m ^ 2) (by positivity) M (fun k hk => (hS k hk).2) step
    simp only [hτ0, hτM, hU.1, mul_one] at hprop
    -- the chord polygon has transport `1`
    have hmM : (m : ℝ) ≤ M := by
      have : m ≤ M := by rw [hMdef]; exact Nat.le_mul_of_pos_left m hn
      exact_mod_cast this
    have hMη : 1 / (M : ℝ) ≤ η := (one_div_le_one_div_of_le hm0 hmM).trans hmη
    have hpoly := hB M hMpos hMη
      τ hτ0 hτM hτI (fun k hk => by
        obtain ⟨-, a2, -, a4⟩ := piece k hk
        rw [abs_of_nonneg (by linarith)]; exact a4.trans hmη)
      S (fun k hk => by rw [hbot _ (hτI k hk.le), hbot _ (hτI (k + 1) hk)]; exact (hS k hk).1)
    rw [hpoly] at hprop
    -- the numbers
    have hbexp : b ≤ Real.exp (c / m) := by
      rw [hb, hcdef]; have := Real.add_one_le_exp (2 * (KA * Mg) / m)
      have e : 2 * (KA * (Mg / m)) = 2 * (KA * Mg) / m := by ring
      linarith
    have hpow : b ^ M ≤ Real.exp (c * n) := by
      calc b ^ M ≤ Real.exp (c / m) ^ M := pow_le_pow_left₀ (by linarith) hbexp _
        _ = Real.exp (M * (c / m)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (c * n) := by congr 1; rw [hMdef]; push_cast; field_simp
    calc ‖X‖ = ‖U 1 - 1‖ := rfl
      _ ≤ M * (b ^ M * (Cc / m ^ 2)) := hprop
      _ ≤ M * (Real.exp (c * n) * (Cc / m ^ 2)) := by gcongr
      _ = n * Real.exp (c * n) * Cc / m := by rw [hMdef]; push_cast; field_simp
  -- conclude
  by_contra hne
  have hpos : 0 < ‖X‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set Kc := n * Real.exp (c * n) * Cc with hKc
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (Mg / ρ) (2 * KA * Mg)) (max (1 / η) (Kc / ‖X‖)))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hmn : 0 < m := by exact_mod_cast hm0
  have h1 : Mg / m ≤ ρ := by
    rw [div_le_iff₀ hm0]; have := (le_max_left _ _).trans ((le_max_left _ _).trans hm.le)
    rw [div_le_iff₀ hρ0] at this; linarith
  have h2 : KA * (Mg / m) ≤ 1 / 2 := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hm.le)
    rw [mul_div_assoc', div_le_iff₀ hm0]; linarith
  have h3 : 1 / (m : ℝ) ≤ η := by
    rw [div_le_iff₀ hm0]; have := (le_max_left _ _).trans ((le_max_right _ _).trans hm.le)
    rw [div_le_iff₀ hη] at this; linarith
  have hk := key m hmn h1 h2 h3
  have hK' : Kc / ‖X‖ < m := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hm)
  rw [div_lt_iff₀ hpos] at hK'
  rw [le_div_iff₀ hm0] at hk
  linarith


/-- **A flat connection has trivial holonomy on every loop**: if the curvature vanishes everywhere, the transport along
every piecewise `C¹` loop is `1` (the loop is null-homotopic through the straight-line homotopy to its base point). -/
theorem holonomy_eq_one_of_flat {A : E → E →L[ℝ] 𝔄} (hA : ContDiff ℝ 2 A) (hF : ∀ x ξ η, curvature A x η ξ = 0)
    {γ : ℝ → E} (hγ : PiecewiseC1 γ) (hloop : γ 0 = γ 1) {U : ℝ → 𝔄} (hU : IsPathTransport A γ U) : U 1 = 1 := by
  have hγc : Continuous fun t : I => γ t :=
    hγ.continuousOn.comp_continuous continuous_subtype_val fun t => t.2
  refine holonomy_eq_one_of_flat_nullHomotopic hA isOpen_univ (fun x _ => hF x) hγ hloop (fun _ _ => trivial)
    ⟨⟨fun q => ⟨(1 - (q.2 : ℝ)) • γ q.1 + (q.2 : ℝ) • γ 0, trivial⟩,
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul (hγc.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul continuous_const)).subtype_mk _)⟩,
      fun t => ?_, fun t => ?_, fun s => ⟨?_, ?_⟩⟩ hU
  · simp
  · simp
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero]; module
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one]; rw [← hloop]; module

end Lightlike.Gauge
