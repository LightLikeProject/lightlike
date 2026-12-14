import Lightlike.Gauge.BRST.KoszulChart
import Lightlike.Gauge.BRST.KoszulFlat

/-!
# Local primitives at the regular zeros

In a chart `κ : W → ball y₀ r` in which `Φ` is the first coordinate, a Koszul cycle `c` of degree `p` is cut off by a
bump `χ` equal to `1` on `ball y₀ (r/2)`, solved in the flat model (`flat_exact` for `p ≥ 1`, Hadamard division for
`p = 0`, where `c` vanishes on `Φ⁻¹(0)`), and pulled back by `κ`.
-/

namespace Lightlike.Gauge.BRST

open Set Filter Topology Metric
open scoped ContDiff Manifold

variable {k : ℕ}

theorem iota_mul (u : Fin k → ℝ) (t : ℝ) (A : Finset (Fin k) → ℝ) (T : Finset (Fin k)) :
    iota u (fun S => t * A S) T = t * iota u A T := by
  unfold iota; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The flat primitive** of a cycle of degree `p` (vanishing on `{u = 0}` when `p = 0`). -/
theorem flat_primitive {m p : ℕ} {a : Finset (Fin k) → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    (ha : ∀ S, ContDiff ℝ ∞ (a S)) (hdeg : ∀ S, S.card ≠ p → a S = 0)
    (hc : koszulD (fun z : (Fin k → ℝ) × (Fin m → ℝ) => z.1) a = 0) (h0 : p = 0 → ∀ v, a ∅ (0, v) = 0) :
    ∃ b : Finset (Fin k) → (Fin k → ℝ) × (Fin m → ℝ) → ℝ, (∀ S, ContDiff ℝ ∞ (b S)) ∧
      (∀ S, S.card ≠ p + 1 → b S = 0) ∧ koszulD (fun z : (Fin k → ℝ) × (Fin m → ℝ) => z.1) b = a := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    set g : Fin k → (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun i y => ∫ t in (0 : ℝ)..1, pd i (a ∅) (t • y.1, y.2)
    have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
      contDiff_infty_integral_unit (X := (Fin k → ℝ) × (Fin m → ℝ))
        (f := fun t y => pd i (a ∅) (t • y.1, y.2)) ((contDiff_pd (ha ∅) i).comp (by fun_prop))
    refine ⟨fun S y => ∑ i, if S = {i} then g i y else 0, fun S => ?_, fun S hS => ?_, ?_⟩
    · exact ContDiff.sum fun i _ => by split_ifs; exacts [hg i, contDiff_const]
    · funext y
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : S ≠ {i} := by rintro rfl; exact hS (by simp)
      simp only [hne, ↓reduceIte]
    · funext S y
      rw [koszulD_apply]
      by_cases hS : S = ∅
      · subst hS
        rw [flat_hadamard (ha ∅) (h0 rfl) y]
        unfold iota
        simp only [Finset.compl_empty, koszulSign, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.sum_eq_single i (fun j _ hji => by
          have hne : ({i} : Finset (Fin k)) ≠ {j} := fun h => hji (Finset.singleton_injective h).symm
          simp only [Finset.insert_empty, hne, ↓reduceIte]) (by simp)]
        simp [g]
      · rw [hdeg S (by simpa [Finset.card_eq_zero] using hS)]
        unfold iota
        refine Finset.sum_eq_zero fun i hi => ?_
        dsimp only
        have hne : ∀ j, insert i S ≠ {j} := by
          intro j h
          have h1 := congrArg Finset.card h
          rw [Finset.card_singleton, Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)] at h1
          have hpos : 0 < S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)
          omega
        simp only [hne, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := flat_exact hp ha hdeg hc
    exact ⟨_, h1, h2, h3⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A local primitive at a regular zero.** -/
theorem local_primitive_zero {Φ : M → Fin k → ℝ} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ Φ) {x₀ : M}
    (hreg : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) Φ x₀))
    {c : Finset (Fin k) → M → ℝ} (hc : ∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c S)) {p : ℕ}
    (hdeg : ∀ S, S.card ≠ p → c S = 0) (hcyc : koszulD Φ c = 0) (h0 : p = 0 → ∀ x, Φ x = 0 → c ∅ x = 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ b : Finset (Fin k) → M → ℝ,
      (∀ S, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b S) U) ∧ (∀ S, S.card ≠ p + 1 → b S = 0) ∧
        ∀ S, ∀ x ∈ U, koszulD Φ b S x = c S x := by
  obtain ⟨m, κ, lam, W, y₀, r, hr, hy₀, hκx₀, hWo, hx₀W, hκ, hlam, hκs, hlams, hΦκ⟩ := exists_regular_chart hΦ hreg
  -- the bump
  let χ : ContDiffBump y₀ := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hχsupp : tsupport χ ⊆ ball y₀ r := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by show 3 * r / 4 < r; linarith)
  have hχ1 : ∀ y ∈ ball y₀ (r / 2), χ y = 1 := fun y hy => χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  -- the cut-off cycle in the flat model
  set a : Finset (Fin k) → (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun S y => χ y * c S (lam y) with ha_def
  have hcomp : ∀ S, ContDiffOn ℝ ∞ (fun y => c S (lam y)) (ball y₀ r) := fun S =>
    contMDiffOn_iff_contDiffOn.1 ((hc S).comp_contMDiffOn hlams)
  have ha : ∀ S, ContDiff ℝ ∞ (a S) := by
    intro S
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ ball y₀ r
    · exact χ.contDiff.contDiffAt.mul ((hcomp S).contDiffAt (isOpen_ball.mem_nhds hy))
    · have hev : (fun y => χ y) =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hχsupp h))
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      simp only [ha_def, hz, Pi.zero_apply, zero_mul]
  have hadeg : ∀ S, S.card ≠ p → a S = 0 := fun S hS => by
    funext y; simp [ha_def, hdeg S hS]
  have hχ0 : ∀ y, y ∉ ball y₀ r → χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hχsupp h)
  have hacyc : koszulD (fun z : (Fin k → ℝ) × (Fin m → ℝ) => z.1) a = 0 := by
    funext S y
    rw [koszulD_apply]
    simp only [ha_def]
    rw [iota_mul]
    by_cases hy : y ∈ ball y₀ r
    · have hy1 : y.1 = Φ (lam y) := by rw [hΦκ _ (hlam y hy).1, (hlam y hy).2]
      rw [hy1, ← koszulD_apply, hcyc]; simp
    · rw [hχ0 y hy, zero_mul]; rfl
  have ha0 : p = 0 → ∀ v, a ∅ (0, v) = 0 := by
    intro hp v
    simp only [ha_def]
    by_cases hy : ((0 : Fin k → ℝ), v) ∈ ball y₀ r
    · have : Φ (lam (0, v)) = 0 := by rw [hΦκ _ (hlam _ hy).1, (hlam _ hy).2]
      rw [h0 hp _ this, mul_zero]
    · rw [hχ0 _ hy, zero_mul]
  obtain ⟨bf, hbf, hbfdeg, hbfeq⟩ := flat_primitive ha hadeg hacyc ha0
  -- pull back by `κ`
  have hUo : IsOpen (W ∩ κ ⁻¹' ball y₀ (r / 2)) :=
    hκs.continuousOn.isOpen_inter_preimage hWo isOpen_ball
  have hx₀U : x₀ ∈ W ∩ κ ⁻¹' ball y₀ (r / 2) := by
    refine ⟨hx₀W, ?_⟩
    show κ x₀ ∈ ball y₀ (r / 2); rw [hκx₀]; exact mem_ball_self (by positivity)
  refine ⟨W ∩ κ ⁻¹' ball y₀ (r / 2), hUo, hx₀U, fun S x => bf S (κ x), fun S => ?_, fun S hS => ?_,
    fun S x hx => ?_⟩
  · exact ((hbf S).contMDiff.comp_contMDiffOn hκs).mono inter_subset_left
  · funext x; simp [hbfdeg S hS]
  · rw [koszulD_apply, hΦκ x hx.1]
    have := congrFun (congrFun hbfeq S) (κ x)
    rw [koszulD_apply] at this
    rw [this]
    simp only [ha_def, hχ1 _ hx.2, one_mul, (hκ x hx.1).2]

end Lightlike.Gauge.BRST
