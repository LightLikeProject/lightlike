import Mathlib
import Lightlike.Geometry.HeatKernel.DuhamelLaplacian

/-!
# The time derivative of Levi's correction term

The Laplace–Beltrami operator is bounded on `C²(M)` measured in the atlas charts
(`Lightlike.ParametrixAtlas.abs_laplaceBeltrami_le`), so the time derivative of the parametrix operators
`∂_τ K_τ f = ∫ R(τ) f − Δ K_τ f` (`Lightlike.ParametrixAtlas.kernelOp_heat`) is bounded uniformly in `τ ∈ (0, 1]` for
`f` with a `C²` bound. This is what makes Levi's correction term `(H # Φ)(t)` differentiable in `t` (Liu Bo,
*Note on Global Analysis on Manifolds*, Lemma 3.2.5, p. 115, read).
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

/-- A first partial derivative is bounded by the norm of the first iterated derivative. -/
theorem abs_pd_le {n : ℕ} (F : (Fin n → ℝ) → ℝ) (j : Fin n) (y : Fin n → ℝ) :
    |pd j F y| ≤ ‖iteratedFDeriv ℝ 1 F y‖ := by
  rw [pd_eq_iteratedFDeriv_one, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 1 F y).le_opNorm _).trans ?_
  have : ∏ _i : Fin 1, ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    rw [Pi.norm_single, norm_one]
  calc _ ≤ ‖iteratedFDeriv ℝ 1 F y‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := mul_one _

/-- A second partial derivative is bounded by the norm of the second iterated derivative. -/
theorem abs_pd_pd_le {n : ℕ} {V : Set (Fin n → ℝ)} (hV : IsOpen V) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {y : Fin n → ℝ} (hy : y ∈ V) (i j : Fin n) : |pd i (pd j F) y| ≤ ‖iteratedFDeriv ℝ 2 F y‖ := by
  rw [pd_pd_eq_iteratedFDeriv_two hV hF hy, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 F y).le_opNorm _).trans ?_
  have h1 : ∀ k : Fin n, ‖(Pi.single k 1 : Fin n → ℝ)‖ ≤ 1 := fun k => by rw [Pi.norm_single, norm_one]
  have : ∏ k : Fin 2, ‖(![Pi.single i 1, Pi.single j 1] : Fin 2 → Fin n → ℝ) k‖ ≤ 1 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc ‖(Pi.single i 1 : Fin n → ℝ)‖ * ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 * 1 :=
          mul_le_mul (h1 i) (h1 j) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ ‖iteratedFDeriv ℝ 2 F y‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := mul_one _

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]

/-- **The Laplace–Beltrami operator is bounded on `C²(M)`**: `|Δ F(x)| ≤ C B` for `F ∈ C²` with `C²` bound `B` in
the atlas charts. -/
theorem abs_laplaceBeltrami_le [CompactSpace M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : M → ℝ, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) 2 F → ∀ B : ℝ, A.IsCBound 2 F B →
      ∀ x, |(NondegMetric.ofRiemannian hR).laplaceBeltrami F x| ≤ C * B := by
  -- the coefficients of the non-divergence form are bounded on the closed chart balls
  have hcoef : ∀ i : A.ι, ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i),
      ∀ k l : Fin n,
        |pd k (coordDensity ((NondegMetric.ofRiemannian hR).coordMetric (A.z i))) y /
            coordDensity ((NondegMetric.ofRiemannian hR).coordMetric (A.z i)) y| ≤ K ∧
        |((NondegMetric.ofRiemannian hR).coordMetric (A.z i) y)⁻¹ k l| ≤ K ∧
        |pd k (fun z => ((NondegMetric.ofRiemannian hR).coordMetric (A.z i) z)⁻¹ k l) y| ≤ K := by
    intro i
    set g := (NondegMetric.ofRiemannian hR).coordMetric (A.z i) with hg
    set U := (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i)).target with hU
    have hgm := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike
    have hUo : IsOpen U := hgm.isOpen
    have hB : closedBall (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) (A.z i)) (A.ρ i) ⊆ U := fun p hp =>
      A.mem_target_of_lt i (by rw [mem_closedBall, dist_eq_norm] at hp; linarith [A.ρ_lt_r i])
    have hρc : ContinuousOn (coordDensity g) U := hgm.contDiffOn_coordDensity.continuousOn
    have hdρ : ∀ k, ContinuousOn (fun y => pd k (coordDensity g) y) U := fun k =>
      ((hgm.contDiffOn_coordDensity.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const)
    have hinv : ∀ k l, ContDiffOn ℝ ∞ (fun y => (g y)⁻¹ k l) U := fun k l => Regge.Conv3.cdo_inv g hgm k l
    have hdinv : ∀ k l, ContinuousOn (fun y => pd k (fun z => (g z)⁻¹ k l) y) U := fun k l =>
      (((hinv k l).continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const)
    have hsum : ContinuousOn (fun y => ∑ k, ∑ l, (|pd k (coordDensity g) y / coordDensity g y| +
        |(g y)⁻¹ k l| + |pd k (fun z => (g z)⁻¹ k l) y|)) U :=
      continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ =>
        ((((hdρ k).div hρc fun y hy => (hgm.coordDensity_pos hy).ne').abs.add (hinv k l).continuousOn.abs).add
          (hdinv k l).abs)
    obtain ⟨K, hK⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (hsum.mono hB)
    refine ⟨|K|, abs_nonneg _, fun y hy k l => ?_⟩
    have h := hK y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
      at h
    have hkl : |pd k (coordDensity g) y / coordDensity g y| + |(g y)⁻¹ k l| + |pd k (fun z => (g z)⁻¹ k l) y| ≤
        ∑ k, ∑ l, (|pd k (coordDensity g) y / coordDensity g y| + |(g y)⁻¹ k l| +
          |pd k (fun z => (g z)⁻¹ k l) y|) :=
      (Finset.single_le_sum (f := fun l => |pd k (coordDensity g) y / coordDensity g y| + |(g y)⁻¹ k l| +
          |pd k (fun z => (g z)⁻¹ k l) y|) (fun _ _ => by positivity) (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun k => ∑ l, (|pd k (coordDensity g) y / coordDensity g y| + |(g y)⁻¹ k l| +
          |pd k (fun z => (g z)⁻¹ k l) y|)) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.mem_univ k))
    have hK' : K ≤ |K| := le_abs_self K
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (pd k (coordDensity g) y / coordDensity g y),
      abs_nonneg ((g y)⁻¹ k l), abs_nonneg (pd k (fun z => (g z)⁻¹ k l) y)]
  choose K hK0 hK using hcoef
  set Kt := ∑ i, K i with hKt
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun j _ => hK0 j
  refine ⟨(n : ℝ) * (Kt * Kt * n + 2 * Kt * n), by positivity, fun F hF B hB x => ?_⟩
  obtain ⟨i, hxi, hxb⟩ := A.exists_mem_ball x
  set κ := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκ
  set g := (NondegMetric.ofRiemannian hR).coordMetric (A.z i) with hg
  have hgm := (NondegMetric.ofRiemannian_isRiemMetric hR (A.z i)).coord.toLightlike
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i 0 (Nat.zero_le _) _ (mem_closedBall_self (A.ρ_pos i).le))
  have hKi : K i ≤ Kt := Finset.single_le_sum (f := K) (fun j _ => hK0 j) (Finset.mem_univ i)
  set y := κ x with hy
  have hyU : y ∈ κ.target := κ.map_source hxi
  have hyB : y ∈ closedBall (κ (A.z i)) (A.ρ i) := ball_subset_closedBall hxb
  have hFs : ContDiffOn ℝ 2 (F ∘ κ.symm) κ.target := contDiffOn_comp_chart_symm (k := 2) hF (A.z i)
  rw [(NondegMetric.ofRiemannian hR).laplaceBeltrami_eq_coord hF (A.z i) hxi,
    NondegMetric.laplaceCoord_eq_coordLaplacian, hgm.coordLaplacian_eq_sum hFs hyU]
  have hP : ∀ j, |pd j (F ∘ κ.symm) y| ≤ B := fun j => (abs_pd_le _ j y).trans (hB i 1 (by norm_num) y hyB)
  have hQ : ∀ k j, |pd k (pd j (F ∘ κ.symm)) y| ≤ B := fun k j =>
    (abs_pd_pd_le (isOpen_extChartAt_target _) hFs hyU k j).trans (hB i 2 le_rfl y hyB)
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k : Fin n, |pd k (coordDensity g) y / coordDensity g y * ∑ j, (g y)⁻¹ k j * pd j (F ∘ κ.symm) y +
      ∑ j, (pd k (fun z => (g z)⁻¹ k j) y * pd j (F ∘ κ.symm) y + (g y)⁻¹ k j * pd k (pd j (F ∘ κ.symm)) y)| ≤
        Kt * Kt * n * B + 2 * Kt * n * B := by
    intro k
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine (mul_le_mul ((hK i y hyB k k).1.trans hKi) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hKt0).trans ?_
      have : ∑ j, |(g y)⁻¹ k j * pd j (F ∘ κ.symm) y| ≤ ∑ _j : Fin n, Kt * B := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (((hK i y hyB k j).2.1).trans hKi) (hP j) (abs_nonneg _) hKt0
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      calc Kt * ∑ j, |(g y)⁻¹ k j * pd j (F ∘ κ.symm) y| ≤ Kt * (n * (Kt * B)) := mul_le_mul_of_nonneg_left this hKt0
        _ = Kt * Kt * n * B := by ring
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ j, |pd k (fun z => (g z)⁻¹ k j) y * pd j (F ∘ κ.symm) y + (g y)⁻¹ k j * pd k (pd j (F ∘ κ.symm)) y| ≤
          2 * Kt * B := fun j => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul (((hK i y hyB k j).2.2).trans hKi) (hP j) (abs_nonneg _) hKt0
        have h2 := mul_le_mul (((hK i y hyB k j).2.1).trans hKi) (hQ k j) (abs_nonneg _) hKt0
        linarith
      calc ∑ j, |pd k (fun z => (g z)⁻¹ k j) y * pd j (F ∘ κ.symm) y + (g y)⁻¹ k j * pd k (pd j (F ∘ κ.symm)) y|
          ≤ ∑ _j : Fin n, 2 * Kt * B := Finset.sum_le_sum fun j _ => this j
        _ = 2 * Kt * n * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ∑ k, |pd k (coordDensity g) y / coordDensity g y * ∑ j, (g y)⁻¹ k j * pd j (F ∘ κ.symm) y +
        ∑ j, (pd k (fun z => (g z)⁻¹ k j) y * pd j (F ∘ κ.symm) y + (g y)⁻¹ k j * pd k (pd j (F ∘ κ.symm)) y)|
      ≤ ∑ _k : Fin n, (Kt * Kt * n * B + 2 * Kt * n * B) := Finset.sum_le_sum fun k _ => hterm k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The time derivative `∂_τ (K_τ Φ(s, ·, y))(x) = ∫ ∂_τ H(τ, x, z) Φ(s, z, y) dvol(z)`. -/
def dK (x y : M) (τ s : ℝ) : ℝ :=
  ∫ z, deriv (fun s' => A.kernel s' x z) τ *
    levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y
    ∂(NondegMetric.ofRiemannian hR).volumeMeasure

/-- **The time derivative of `K_τ Φ(s, ·, y)`**: it is `dK`, bounded uniformly for `τ, s ∈ (0, 1]` when
`N ≥ n/2 + 2`, and jointly continuous on `(0, ∞) × (0, 1]`. -/
theorem dK_props [CompactSpace M] (hN : (n : ℝ) / 2 + 2 ≤ N) (x y : M) :
    (∀ τ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun τ' => A.kernelOp τ'
      (fun z => levi_series (NondegMetric.ofRiemannian hR).volumeMeasure A.heatErr s z y) x) (A.dK x y τ s) τ) ∧
    (∃ B : ℝ, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, |A.dK x y τ s| ≤ B) ∧
    ContinuousOn (fun p : ℝ × ℝ => A.dK x y p.1 p.2) (Ioi 0 ×ˢ Ioc 0 1) := by
  set μ := (NondegMetric.ofRiemannian hR).volumeMeasure with hμ
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set Φ := levi_series μ A.heatErr with hΦ
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨hΦc, ⟨BΦ, hΦb⟩, -⟩ := A.levi_heatErr hN'
  obtain ⟨BC, hBC⟩ := A.levi_series_isCBound 2 (by exact_mod_cast hN)
  obtain ⟨Cop, hCop0, hCop⟩ := A.kernelOp_isCBound 2
  obtain ⟨CL, hCL0, hCL⟩ := A.abs_laplaceBeltrami_le
  obtain ⟨CR, hCR0, hCR⟩ := A.abs_heatErr_le
  have hα : 0 ≤ (N : ℝ) - n / 2 := by linarith
  have hfc : ∀ s ∈ Ioc (0 : ℝ) 1, Continuous fun z => Φ s z y := fun s hs =>
    continuous_of_continuousOn_leviDom' hΦc hs y
  have hd : ∀ τ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun τ' => A.kernelOp τ' (fun z => Φ s z y) x)
      (A.dK x y τ s) τ := fun τ hτ s hs => A.hasDerivAt_kernelOp hτ (hfc s hs) x
  refine ⟨hd, ⟨CR * BΦ * μ.real univ + CL * (Cop * BC), fun τ hτ s hs => ?_⟩, ?_⟩
  · -- `dK = ∫ R f − Δ K f`
    obtain ⟨D, hD, hDeq⟩ := A.kernelOp_heat hτ.1 (hfc s hs) x
    have hDe : D = A.dK x y τ s := (hD.unique (hd τ hτ.1 s hs))
    rw [← hDe, eq_sub_of_add_eq hDeq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ z, |A.heatErr τ x z * Φ s z y| ∂μ ≤ ∫ _z, CR * BΦ ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) (integrable_const _)
              (Eventually.of_forall fun z => ?_)
            show |A.heatErr τ x z * Φ s z y| ≤ CR * BΦ
            rw [abs_mul]
            refine mul_le_mul ((hCR τ hτ x z).trans ?_) (hΦb s hs z y) (abs_nonneg _) hCR0
            calc CR * τ ^ ((N : ℝ) - n / 2) ≤ CR * 1 :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_one hτ.1.le hτ.2 hα) hCR0
              _ = CR := mul_one _
        _ = CR * BΦ * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    · exact hCL _ ((A.contMDiff_kernelOp hτ.1 (hfc s hs)).of_le (by norm_num)) _
        (hCop τ hτ _ (hBC s hs y).1 BC (hBC s hs y).2) x
  · -- joint continuity
    obtain ⟨-, hdc⟩ := A.hasDerivAt_kernel_time x
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    set S' := Ioo (p.1 / 2) (2 * p.1) ×ˢ Ioc (0 : ℝ) 1 with hS'
    have hK : IsCompact (Icc (p.1 / 2) (2 * p.1) ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
    have hKsub : Icc (p.1 / 2) (2 * p.1) ×ˢ (univ : Set M) ⊆ Ioi 0 ×ˢ univ := fun q hq =>
      ⟨show 0 < q.1 by linarith [hq.1.1, hp0], mem_univ _⟩
    obtain ⟨D0, hD0⟩ := hK.exists_bound_of_continuousOn (hdc.mono hKsub)
    have hS'c : ContinuousOn (fun q : ℝ × ℝ => A.dK x y q.1 q.2) S' := by
      refine continuousOn_of_dominated (bound := fun _ => D0 * BΦ) (fun q hq => ?_) (fun q hq => ?_)
        (integrable_const _) (Eventually.of_forall fun z => ?_)
      · have h1 : Continuous fun z => deriv (fun s' => A.kernel s' x z) q.1 :=
          continuousOn_univ.1 (hdc.comp (f := fun z : M => ((q.1, z) : ℝ × M))
            (continuous_const.prodMk continuous_id).continuousOn fun _ _ =>
              ⟨show 0 < q.1 by linarith [hq.1.1, hp0], mem_univ _⟩)
        exact (h1.mul (hfc q.2 hq.2)).aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hD0 (q.1, z) ⟨⟨hq.1.1.le, hq.1.2.le⟩, mem_univ _⟩) (hΦb q.2 hq.2 z y) (abs_nonneg _)
          ((norm_nonneg _).trans (hD0 (q.1, z) ⟨⟨hq.1.1.le, hq.1.2.le⟩, mem_univ _⟩))
      · have h1 : ContinuousOn (fun q : ℝ × ℝ => deriv (fun s' => A.kernel s' x z) q.1) S' :=
          hdc.comp (f := fun q : ℝ × ℝ => ((q.1, z) : ℝ × M)) (Continuous.continuousOn (by fun_prop))
            fun q hq => ⟨show 0 < q.1 by linarith [hq.1.1, hp0], mem_univ _⟩
        have h2 : ContinuousOn (fun q : ℝ × ℝ => Φ q.2 z y) S' :=
          hΦc.comp (f := fun q : ℝ × ℝ => ((q.2, z, y) : ℝ × M × M)) (Continuous.continuousOn (by fun_prop))
            fun q hq => ⟨hq.2, mem_univ _⟩
        exact h1.mul h2
    have hpS' : p ∈ S' := ⟨⟨by linarith, by linarith⟩, hp.2⟩
    refine (hS'c.continuousWithinAt hpS').mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioo (p.1 / 2) (2 * p.1) ×ˢ univ, (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hpS'.1, mem_univ _⟩,
      fun q hq => ⟨hq.1.1, hq.2.2⟩⟩

end ParametrixAtlas

end Lightlike
