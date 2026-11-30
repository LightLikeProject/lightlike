import Mathlib
import Lightlike.Geometry.HeatKernel.HeatOperator

/-!
# Eigenvectors of the heat operator

If `P_{1/2} w = μ w` with `μ > 0`, then `P_t w = μ^{2t} w` for every `t ∈ (0, 1)`
(`Lightlike.ParametrixAtlas.heatOp_eigen`). So an eigenbasis of the single compact self-adjoint operator `P_{1/2}`
diagonalizes the whole heat semigroup, with `P_t = e^{-tλ}` on it, `λ = -2 log μ`.

The proof is operator-theoretic:
- *Square roots* (`Lightlike.ParametrixAtlas.heatOp_half_eigen`): if `P_s w = c w` with `c > 0`, then
  `(P_{s/2} + √c)(P_{s/2} − √c) w = 0`, and `P_{s/2} + √c` is injective because `P_{s/2}` is positive. So
  `P_{s/2} w = √c w`.
- *Dyadic times*: iterating and the semigroup law give `P_d w = μ^{2d} w` for dyadic `d ∈ (0, 1)`.
- *Density*: `t ↦ ⟪P_t w, w⟫` is continuous on `(0, 1)` (`Lightlike.ParametrixAtlas.continuousAt_inner_heatOp`,
  dominated convergence). The norm identity `‖P_τ w − μ^{2τ} w‖² = ⟪P_{2τ} w, w⟫ − μ^{4τ} ‖w‖²` then gives the claim.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel and its semigroup law).
* P. Garrett, *Compact operators* (notes 09b, 2020), §3 (the spectral theorem for compact self-adjoint operators).
-/

open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M]
  {hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  {N : ℕ}

namespace ParametrixAtlas

variable (A : ParametrixAtlas hR N)
variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M]

/-- A bound for the Levi kernel on `[a, 1] × M × M`. -/
theorem exists_heatKerC_bound (hN : (n : ℝ) / 2 + 2 ≤ N) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, ∀ t ∈ Icc a 1, ∀ p : M × M, ‖A.heatKerC t p‖ ≤ B := by
  have hN' : (n : ℝ) / 2 ≤ N := by linarith
  obtain ⟨C, hC0, hC⟩ := A.abs_levi_conv_kernel_le hN'
  have hK : IsCompact (Icc a 1 ×ˢ (univ : Set (M × M))) := isCompact_Icc.prod isCompact_univ
  obtain ⟨BH, hBH⟩ := hK.exists_bound_of_continuousOn
    (A.contMDiffOn_kernel.continuousOn.mono (prod_mono (fun t ht => lt_of_lt_of_le ha ht.1) subset_rfl))
  refine ⟨BH + C, fun t ht p => ?_⟩
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha ht.1, ht.2⟩
  rw [A.heatKerC_apply hN ht1, Complex.norm_real, Real.norm_eq_abs, leviKernel]
  have h1 := hBH (t, p) ⟨ht, mem_univ _⟩
  rw [Real.norm_eq_abs] at h1
  have h2 := hC t ht1 p.1 p.2
  have h3 : t ^ ((N : ℝ) - n / 2 + 1) ≤ 1 := Real.rpow_le_one ht1.1.le ht1.2 (by linarith)
  have h4 : C * t ^ ((N : ℝ) - n / 2 + 1) ≤ C := by nlinarith
  exact (abs_sub _ _).trans (by linarith)

/-- `t ↦ K(t, x, y)` is continuous on `(0, 1)`. -/
theorem continuousAt_heatKerC (hN : (n : ℝ) / 2 + 2 ≤ N) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (p : M × M) :
    ContinuousAt (fun t => A.heatKerC t p) t₀ := by
  obtain ⟨D, hD, -⟩ := A.levi_kernel_heat hN p.1 p.2 ht₀
  have h := Complex.continuous_ofReal.continuousAt.comp hD.continuousAt
  refine h.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
  exact (A.heatKerC_apply hN ⟨ht.1, ht.2.le⟩ p).symm

/-- `⟪P_t f, g⟫ = ∫ conj((P_t f)(x)) g(x)`, with the continuous representative of `P_t f`. -/
theorem inner_heatOp (t : ℝ) (f g : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure) :
    have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
    inner ℂ (A.heatOp t f) g = ∫ x, starRingEnd ℂ (OperatorAlgebras.kernelToC
      (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f x) * g x
        ∂(NondegMetric.ofRiemannian hR).volumeMeasure := by
  intro _
  rw [show A.heatOp t f = ContinuousMap.toLp (E := ℂ) 2 (NondegMetric.ofRiemannian hR).volumeMeasure ℂ
    (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f) from rfl,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (NondegMetric.ofRiemannian hR).volumeMeasure)
    (𝕜 := ℂ) (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f)] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]

/-- **`t ↦ ⟪P_t f, g⟫` is continuous on `(0, 1)`**, by dominated convergence. -/
theorem continuousAt_inner_heatOp (hN : (n : ℝ) / 2 + 2 ≤ N) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (f g : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure) :
    ContinuousAt (fun t => inner ℂ (A.heatOp t f) g) t₀ := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  obtain ⟨B, hB⟩ := A.exists_heatKerC_bound hN (a := t₀ / 2) (by linarith [ht₀.1])
  have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (t₀ / 2) 1 := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht₀.1] : t₀ / 2 < t₀) ht₀.2] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hf1 : Integrable (fun y => f y) (NondegMetric.ofRiemannian hR).volumeMeasure := (Lp.memLp f).integrable one_le_two
  have hg1 : Integrable (fun y => g y) (NondegMetric.ofRiemannian hR).volumeMeasure := (Lp.memLp g).integrable one_le_two
  have hT : ∀ t x, OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f x = ∫ y, A.heatKerC t (x, y) * f y ∂(NondegMetric.ofRiemannian hR).volumeMeasure :=
    fun t x => by rw [OperatorAlgebras.kernelToC_apply, OperatorAlgebras.inner_kernelVecOf]
  have hTb : ∀ t ∈ Icc (t₀ / 2) 1, ∀ x, ‖OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f x‖ ≤
      B * ∫ y, ‖f y‖ ∂(NondegMetric.ofRiemannian hR).volumeMeasure := fun t ht x => by
    rw [hT, ← MeasureTheory.integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hf1.norm.const_mul B) (Eventually.of_forall fun y => ?_))
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB t ht _) (norm_nonneg _)
  have hTc : ∀ x, ContinuousAt (fun t => OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f x) t₀ := fun x => by
    simp_rw [hT]
    refine continuousAt_of_dominated (bound := fun y => B * ‖f y‖) ?_ ?_ (hf1.norm.const_mul B) ?_
    · exact Eventually.of_forall fun t =>
        ((A.heatKerC t).continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hf1.aestronglyMeasurable
    · filter_upwards [hnear] with t ht
      exact Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB t ht _) (norm_nonneg _)
    · exact Eventually.of_forall fun y => (A.continuousAt_heatKerC hN ht₀ (x, y)).mul continuousAt_const
  rw [show (fun t => inner ℂ (A.heatOp t f) g) = fun t => ∫ x, starRingEnd ℂ
      (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f x) * g x ∂(NondegMetric.ofRiemannian hR).volumeMeasure from funext fun t => A.inner_heatOp t f g]
  refine continuousAt_of_dominated (bound := fun x => (B * ∫ y, ‖f y‖ ∂(NondegMetric.ofRiemannian hR).volumeMeasure) * ‖g x‖) ?_ ?_
    (hg1.norm.const_mul _) ?_
  · exact Eventually.of_forall fun t =>
      (Complex.continuous_conj.comp (OperatorAlgebras.kernelToC (NondegMetric.ofRiemannian hR).volumeMeasure (A.heatKerC t) f).continuous).aestronglyMeasurable.mul
        hg1.aestronglyMeasurable
  · filter_upwards [hnear] with t ht
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right (hTb t ht x) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (Complex.continuous_conj.continuousAt.comp (hTc x)).mul continuousAt_const

/-- `P_t` is symmetric. -/
theorem heatOp_symm (hN : (n : ℝ) / 2 + 2 ≤ N) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (f g : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure) :
    inner ℂ (A.heatOp t f) g = inner ℂ f (A.heatOp t g) := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  exact OperatorAlgebras.isSymmetric_kernelOp _ (A.heatKerC t) (A.heatKerC_symm hN ht) f g

/-- **Square roots**: if `P_s w = c w` with `c > 0`, then `P_{s/2} w = √c w`. -/
theorem heatOp_half_eigen (hN : (n : ℝ) / 2 + 2 ≤ N) {s c : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc : 0 < c)
    {w : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} (hw : A.heatOp s w = (c : ℂ) • w) :
    A.heatOp (s / 2) w = ((Real.sqrt c : ℝ) : ℂ) • w := by
  have hs2 : s / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set Q := A.heatOp (s / 2) with hQ
  have hQQ : ∀ v, Q (Q v) = A.heatOp s v := fun v => by
    have h := A.heatOp_comp hN hs2.1 hs2.1 (by linarith [hs.2])
    rw [add_halves] at h
    rw [hQ, ← ContinuousLinearMap.comp_apply, h]
  set r : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hr
  have hrr : r • r • w = (c : ℂ) • w := by
    rw [smul_smul, hr, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  set u := Q w - r • w with hu
  have hQu : Q u = -(r • u) := by
    rw [hu, map_sub, map_smul, hQQ, hw, smul_sub, hrr]
    abel
  have hpos := (A.heatOp_props hN hs2).2.2.2.1 u
  rw [hQu, inner_neg_left, inner_smul_left, hr, Complex.conj_ofReal] at hpos
  simp only [map_neg, RCLike.re_to_complex, Complex.re_ofReal_mul] at hpos
  have hnu := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [RCLike.re_to_complex] at hnu
  rw [hnu] at hpos
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hu0 : ‖u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u‖]
  have : u = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg u])
  exact sub_eq_zero.1 this

variable {A} in
/-- **Dyadic times**: if `P_{1/2} w = μ w` with `μ > 0`, then `P_{j/2^{k+1}} w = μ^{j/2^k} w` for
`1 ≤ j < 2^{k+1}`. -/
theorem heatOp_dyadic (hN : (n : ℝ) / 2 + 2 ≤ N) {μ : ℝ} (hμ : 0 < μ)
    {w : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} (hw : A.heatOp (1 / 2) w = (μ : ℂ) • w) (k : ℕ) :
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) / 2 ^ (k + 1) < 1 →
      A.heatOp ((j : ℝ) / 2 ^ (k + 1)) w = ((μ ^ ((j : ℝ) / 2 ^ k) : ℝ) : ℂ) • w := by
  have hbase : ∀ k : ℕ, A.heatOp (1 / 2 ^ (k + 1)) w = ((μ ^ ((1 : ℝ) / 2 ^ k) : ℝ) : ℂ) • w := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      have hs : (1 : ℝ) / 2 ^ (k + 1) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)⟩
      have h := A.heatOp_half_eigen hN hs (Real.rpow_pos_of_pos hμ _) ih
      rw [show (1 : ℝ) / 2 ^ (k + 1) / 2 = 1 / 2 ^ (k + 1 + 1) by ring, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hμ.le, show (1 : ℝ) / 2 ^ k * (1 / 2) = 1 / 2 ^ (k + 1) by ring] at h
      exact h
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using hbase k
  | succ j hj ih =>
    intro hlt
    have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hj1 : (j : ℝ) / 2 ^ (k + 1) < 1 := lt_of_le_of_lt
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ)) hpos.le) (by exact_mod_cast hlt)
    have h := A.heatOp_comp hN (s := 1 / 2 ^ (k + 1)) (t := (j : ℝ) / 2 ^ (k + 1)) (by positivity)
      (div_pos (by exact_mod_cast hj) hpos) (by rw [← add_div]; push_cast at hlt; exact hlt)
    rw [show (j : ℝ) / 2 ^ (k + 1) + 1 / 2 ^ (k + 1) = ((j + 1 : ℕ) : ℝ) / 2 ^ (k + 1) by push_cast; ring] at h
    rw [← h, ContinuousLinearMap.comp_apply, hbase k, map_smul, ih hj1, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add hμ]
    congr 3
    push_cast; ring

variable {A} in
/-- **The eigenvectors of `P_{1/2}` diagonalize the heat semigroup**: if `P_{1/2} w = μ w` with `μ > 0`, then
`P_t w = μ^{2t} w` for every `t ∈ (0, 1)`. -/
theorem heatOp_eigen (hN : (n : ℝ) / 2 + 2 ≤ N) {μ : ℝ} (hμ : 0 < μ)
    {w : Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure} (hw : A.heatOp (1 / 2) w = (μ : ℂ) • w) :
    ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t w = ((μ ^ (2 * t) : ℝ) : ℂ) • w := by
  -- the diagonal values `⟪P_t w, w⟫ = μ^{2t} ‖w‖²`
  have hdiag : ∀ t ∈ Ioo (0 : ℝ) 1, inner ℂ (A.heatOp t w) w = ((μ ^ (2 * t) : ℝ) : ℂ) * inner ℂ w w := by
    intro t ht
    set d : ℕ → ℝ := fun k => (⌊t * 2 ^ (k + 1)⌋₊ : ℝ) / 2 ^ (k + 1) with hd
    have hdt : Tendsto d atTop (𝓝 t) := by
      have h0 : Tendsto (fun k : ℕ => t - (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
            (tendsto_add_atTop_nat 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_) (fun k => ?_)
      · have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        have h1 := Nat.lt_floor_add_one (t * 2 ^ (k + 1))
        simp only [hd]
        rw [le_div_iff₀ hp, one_div_pow, sub_mul, one_div_mul_cancel hp.ne']
        linarith
      · have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        have h1 := Nat.floor_le (mul_nonneg ht.1.le (by positivity) : 0 ≤ t * 2 ^ (k + 1))
        simp only [hd]
        rw [div_le_iff₀ hp]
        exact h1
    have hlim1 : Tendsto (fun k => inner ℂ (A.heatOp (d k) w) w) atTop (𝓝 (inner ℂ (A.heatOp t w) w)) :=
      (A.continuousAt_inner_heatOp hN ht w w).tendsto.comp hdt
    have hlim2 : Tendsto (fun k => ((μ ^ (2 * d k) : ℝ) : ℂ) * inner ℂ w w) atTop
        (𝓝 (((μ ^ (2 * t) : ℝ) : ℂ) * inner ℂ w w)) :=
      ((Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_const_rpow hμ.ne').comp (continuousAt_const.mul continuousAt_id))).tendsto.comp
          hdt).mul_const _
    refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
    filter_upwards [hdt.eventually (lt_mem_nhds ht.1)] with k hk
    have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    have hj : 1 ≤ ⌊t * 2 ^ (k + 1)⌋₊ := by
      by_contra h
      push Not at h
      have : ⌊t * 2 ^ (k + 1)⌋₊ = 0 := by omega
      simp only [hd, this, Nat.cast_zero, zero_div] at hk
      exact lt_irrefl _ hk
    have hdle : d k ≤ t := by
      simp only [hd]; rw [div_le_iff₀ hp]; exact Nat.floor_le (mul_nonneg ht.1.le (by positivity))
    rw [show A.heatOp (d k) w = _ from heatOp_dyadic hN hμ hw k _ hj (lt_of_le_of_lt hdle ht.2),
      inner_smul_left, Complex.conj_ofReal]
    congr 3
    simp only [hd]; rw [pow_succ]; field_simp
  -- the norm identity for `τ ∈ (0, 1/2)`
  have hhalf : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), A.heatOp τ w = ((μ ^ (2 * τ) : ℝ) : ℂ) • w := by
    intro τ hτ
    have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    have h2τ : 2 * τ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    set c : ℝ := μ ^ (2 * τ) with hc
    have hcc : c * c = μ ^ (2 * (2 * τ)) := by
      rw [hc, ← Real.rpow_add hμ]; ring_nf
    have hPP : inner ℂ (A.heatOp τ w) (A.heatOp τ w) = ((c * c : ℝ) : ℂ) * inner ℂ w w := by
      have h := A.heatOp_comp hN hτ.1 hτ.1 (by linarith [hτ.2])
      rw [A.heatOp_symm hN hτ1 w, show A.heatOp τ (A.heatOp τ w) = A.heatOp (2 * τ) w by
        rw [← ContinuousLinearMap.comp_apply, h, show τ + τ = 2 * τ by ring], ← A.heatOp_symm hN h2τ,
        hdiag _ h2τ, hcc]
    have hPw : inner ℂ (A.heatOp τ w) w = (c : ℂ) * inner ℂ w w := hdiag τ hτ1
    have hwP : inner ℂ w (A.heatOp τ w) = (c : ℂ) * inner ℂ w w := by
      rw [← A.heatOp_symm hN hτ1]; exact hPw
    have hz : inner ℂ (A.heatOp τ w - (c : ℂ) • w) (A.heatOp τ w - (c : ℂ) • w) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, Complex.conj_ofReal, hPP, hPw, hwP]
      push_cast; ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hz)
  intro t ht
  have ht2 : t / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := A.heatOp_comp hN ht2.1 ht2.1 (by linarith [ht.2])
  rw [add_halves] at h
  rw [← h, ContinuousLinearMap.comp_apply, hhalf _ ht2, map_smul, hhalf _ ht2, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add hμ]
  congr 3; ring

end ParametrixAtlas

end Lightlike
