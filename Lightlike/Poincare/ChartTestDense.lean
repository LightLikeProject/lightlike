import Lightlike.Poincare.ConeTestDense
import Lightlike.Poincare.OneParticleContinuity
import Lightlike.Poincare.GeneratorL2

/-!
# The massive test wave functions are dense in `L²` of the mass shell

The test functions `ChartTest n` (`φ : ℝ³ → ℂ^{n+1}` of class `C¹` with compact support) give wave functions
`ψ(Q) = φ(q)` on the mass shell, with `L²(μ; ℂ^{n+1})`-classes `ChartTest.toL2`. For every measure `μ` on the mass
shell that is finite on compacts, these classes are dense in `L²(μ; ℂ^{n+1})` (`ChartTest.dense_toL2`,
`ChartTest.span_toL2_dense`).

The proof has two steps. First, a continuous compactly supported `g` on the shell is approximated in `L²(μ)` by a
continuous compactly supported function (`exists_continuous_close`). Second, since the chart is a global
homeomorphism `ℝ³ ≃ H_m`, `g ∘ chart⁻¹` is a continuous compactly supported function on `ℝ³`; it is mollified
componentwise with a normed smooth bump function of small radius, which gives a `C¹` function with compact support in
a fixed compact neighbourhood `K` of the support, uniformly close to `g ∘ chart⁻¹`. The points of the shell over `K`
form a compact set of finite measure, so uniform closeness gives closeness in `L²(μ)`.

Supporting results for the Pauli–Lubanski operator of the massive representation on `L²`; no catalogue entry.
-/

open MeasureTheory Matrix Lightlike.Lorentz Lightlike.SU2 Filter Topology
open scoped ENNReal NNReal

namespace Lightlike.Poincare

noncomputable section

/-! ## Estimates in `L²` -/

/-- A function supported in a set of finite measure and bounded by `B` has `L²`-norm at most `ν(W)^{1/2} B`. -/
lemma eLpNorm_le_of_support_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {ν : Measure α}
    {u : α → E} (hu : AEStronglyMeasurable u ν) {W : Set α} (hW : ν W ≠ ∞) (hsupp : Function.support u ⊆ W)
    {B : ℝ} (hB : ∀ x, ‖u x‖ ≤ B) : eLpNorm u 2 ν ≤ ν W ^ ((2 : ℝ)⁻¹) * ENNReal.ofReal B := by
  rw [← eLpNorm_restrict_eq_of_support_subset hu hsupp]
  have : IsFiniteMeasure (ν.restrict W) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hW⟩
  have := eLpNorm_le_of_ae_bound (μ := ν.restrict W) (p := 2) hu.restrict (ae_of_all _ hB)
  simpa [Measure.restrict_apply_univ] using this

/-- The distance of two elements of `L²` given by functions is the `L²`-norm of the difference. -/
lemma dist_toLp_lt_of_eLpNorm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {ν : Measure α}
    {u v : α → E} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) {ε : ℝ}
    (h : eLpNorm (u - v) 2 ν < ENNReal.ofReal ε) : dist (hu.toLp u) (hv.toLp v) < ε := by
  rw [Lp.dist_def]
  have he : eLpNorm (⇑(hu.toLp u) - ⇑(hv.toLp v)) 2 ν = eLpNorm (u - v) 2 ν :=
    eLpNorm_congr_ae (hu.coeFn_toLp.sub hv.coeFn_toLp)
  rw [he]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-! ## Smooth approximation of vector-valued functions on `ℝ³` -/

/-- **Smooth approximation**: a continuous compactly supported `φ₀ : ℝ³ → ℂ^{n+1}` is uniformly within `η` of a `C¹`
function that vanishes off the closed `1`-neighbourhood of the topological support of `φ₀`. -/
lemma exists_smooth_close_vec {n : ℕ} {φ₀ : (Fin 3 → ℝ) → Fin (n + 1) → ℂ} (hc : Continuous φ₀)
    (hcs : HasCompactSupport φ₀) {η : ℝ} (hη : 0 < η) :
    ∃ φ : (Fin 3 → ℝ) → Fin (n + 1) → ℂ, ContDiff ℝ 1 φ ∧
      (∀ v, v ∉ Metric.cthickening 1 (tsupport φ₀) → φ v = 0) ∧ ∀ v, ‖φ v - φ₀ v‖ ≤ η := by
  have key : ∀ i : Fin (n + 1), ∃ φ : (Fin 3 → ℝ) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.cthickening 1 (tsupport φ₀) ∧ ∀ v, ‖φ v - φ₀ v i‖ ≤ η := by
    intro i
    refine exists_smooth_close (φ₀ := fun v => φ₀ v i) ((continuous_apply i).comp hc)
      (hcs.comp_left (g := fun x : Fin (n + 1) → ℂ => x i) rfl) (S := tsupport φ₀) ?_ one_pos hη
    intro v hv
    exact subset_tsupport φ₀ fun h0 => hv (by simp [h0])
  choose φc hd _ ht hη' using key
  refine ⟨fun v i => φc i v, contDiff_pi.2 hd, ?_, ?_⟩
  · intro v hv
    funext i
    exact image_eq_zero_of_notMem_tsupport fun hm => hv (ht i hm)
  · intro v
    refine (pi_norm_le_iff_of_nonneg hη.le).2 fun i => ?_
    exact hη' i v

/-! ## Approximation of continuous compactly supported functions on the shell -/

variable {m : ℝ} {μ : Measure (MassShell m)}

/-- **A test wave function approximates a continuous compactly supported function in `L²`**: for every continuous
compactly supported `g` on the mass shell and every `δ > 0` there is a test function `F` with
`‖ψ_F - g‖_{L²(μ)} < δ`, for every measure `μ` finite on compacts. -/
lemma exists_chartTest_close (hm : 0 < m) [IsFiniteMeasureOnCompacts μ] {n : ℕ} {g : MassShell m → Spinor n}
    (hg : Continuous g) (hgc : HasCompactSupport g) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F : ChartTest n, eLpNorm (fun Q => toSp n (F.ψ m Q) - g Q) 2 μ < δ := by
  set g₀ : (Fin 3 → ℝ) → Fin (n + 1) → ℂ := fun v => WithLp.ofLp (g (chartInv hm v)) with hg₀
  have hg₀c : Continuous g₀ :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℂ)).comp (hg.comp (continuous_chartInv hm))
  have hg₀s : HasCompactSupport g₀ := by
    have h1 : HasCompactSupport (g ∘ ⇑(shellHomeo hm)) := hgc.comp_homeomorph (shellHomeo hm)
    exact h1.comp_left (g := fun x : Spinor n => WithLp.ofLp x) rfl
  set K : Set (Fin 3 → ℝ) := Metric.cthickening 1 (tsupport g₀) with hKdef
  have hK : IsCompact K := hg₀s.cthickening
  set W : Set (MassShell m) := chartInv hm '' K with hWdef
  have hW : IsCompact W := hK.image (continuous_chartInv hm)
  obtain ⟨η, hη, hηδ⟩ := exists_pos_mul_lt (hW.measure_lt_top (μ := μ)).ne hδ
  set C : ℝ := ‖toSp n‖ + 1 with hC
  have hCpos : 0 < C := by positivity
  obtain ⟨φ, hφd, hφ0, hφη⟩ := exists_smooth_close_vec hg₀c hg₀s (div_pos hη hCpos)
  let F : ChartTest n := ⟨φ, hφd, HasCompactSupport.intro hK fun v hv => hφ0 v hv⟩
  have hid : ∀ Q : MassShell m, toSp n (F.ψ m Q) - g Q = toSp n (φ (coordV Q.1) - g₀ (coordV Q.1)) := by
    intro Q
    have : g Q = toSp n (g₀ (coordV Q.1)) := by
      simp only [hg₀, toSp_apply, WithLp.toLp_ofLp, chartInv_coordV]
    rw [this, map_sub]
    rfl
  refine ⟨F, lt_of_le_of_lt (eLpNorm_le_of_support_bound (W := W) ?_ (hW.measure_lt_top (μ := μ)).ne ?_ (B := η) ?_)
    hηδ⟩
  · exact (((toSp n).continuous.comp F.continuous_ψ).sub hg).aestronglyMeasurable
  · intro Q hQ
    refine ⟨coordV Q.1, ?_, chartInv_coordV hm Q⟩
    by_contra hQK
    apply hQ
    have h1 : φ (coordV Q.1) = 0 := hφ0 _ hQK
    have h2 : g₀ (coordV Q.1) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm' => hQK (Metric.self_subset_cthickening _ hm')
    show toSp n (F.ψ m Q) - g Q = 0
    rw [hid Q, h1, h2, sub_zero, map_zero]
  · intro Q
    rw [hid Q]
    calc ‖toSp n (φ (coordV Q.1) - g₀ (coordV Q.1))‖
        ≤ ‖toSp n‖ * ‖φ (coordV Q.1) - g₀ (coordV Q.1)‖ := (toSp n).le_opNorm _
      _ ≤ ‖toSp n‖ * (η / C) := by gcongr; exact hφη _
      _ ≤ C * (η / C) := by gcongr; linarith
      _ = η := by field_simp

/-! ## Density -/

namespace ChartTest

variable {n : ℕ}

/-- **The massive test wave functions approximate every element of `L²(μ)`**: for every measure `μ` on the mass shell
that is finite on compacts, and every `f ∈ L²(μ; ℂ^{n+1})`, `ε > 0`, there is a test function with
`‖f - [ψ]‖_{L²(μ)} < ε`. -/
theorem dense_toL2 (hm : 0 < m) [IsFiniteMeasureOnCompacts μ] (f : Lp (Spinor n) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ChartTest n, dist f (F.toL2 hm μ) < ε := by
  have hε2 : 0 < ε / 2 := by positivity
  have hδ : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 hε2
  obtain ⟨g, hgc, hgs, hgm, hfg⟩ := exists_continuous_close hm f hε2
  obtain ⟨F, hF⟩ := exists_chartTest_close (μ := μ) hm hgc hgs hδ
  refine ⟨F, ?_⟩
  have h1 : dist (hgm.toLp g) (F.toL2 hm μ) < ε / 2 := by
    rw [dist_comm]
    exact dist_toLp_lt_of_eLpNorm (memLp_toSp F.continuous_ψ (F.hasCompactSupport_ψ hm)) hgm hF
  calc dist f (F.toL2 hm μ) ≤ dist f (hgm.toLp g) + dist (hgm.toLp g) (F.toL2 hm μ) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfg h1
    _ = ε := by ring

/-- The `L²`-classes of the massive test wave functions are dense in `L²(μ; ℂ^{n+1})`. -/
theorem dense_range_toL2 (hm : 0 < m) [IsFiniteMeasureOnCompacts μ] :
    Dense (Set.range fun F : ChartTest n => F.toL2 hm μ) := by
  rw [Metric.dense_iff]
  intro f r hr
  obtain ⟨F, hF⟩ := dense_toL2 hm f hr
  exact ⟨F.toL2 hm μ, Metric.mem_ball'.2 hF, F, rfl⟩

/-- **The span of the `L²`-classes of the massive test wave functions is dense**: its topological closure is all of
`L²(μ; ℂ^{n+1})`. -/
theorem span_toL2_dense (hm : 0 < m) [IsFiniteMeasureOnCompacts μ] :
    (Submodule.span ℂ (Set.range fun F : ChartTest n => F.toL2 hm μ)).topologicalClosure = ⊤ := by
  exact Submodule.dense_iff_topologicalClosure_eq_top.1 ((dense_range_toL2 hm).mono Submodule.subset_span)

end ChartTest

end

end Lightlike.Poincare
