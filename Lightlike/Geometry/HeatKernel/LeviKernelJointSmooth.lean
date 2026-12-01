import Mathlib
import Lightlike.Geometry.HeatKernel.HeatKernelExpansion
import Lightlike.Geometry.HeatKernel.HeatTraceBasis
import Lightlike.Geometry.HeatKernel.SmoothSeriesOn
import Lightlike.Geometry.HeatKernel.SeriesTermBounds

/-!
# The heat kernel is smooth

The heat kernel is smooth on `(0, ∞) × M × M`. It is defined on all of `(0, ∞)` by its eigenfunction series
`∑_k e^{-tλ_k} (Re φ_k(x) Re φ_k(y) + Im φ_k(x) Im φ_k(y))` (`Lightlike.ParametrixAtlas.eigenSeries`), which converges
for every `t > 0`. This series is `C^∞` jointly in `(t, x, y)` on `(0, ∞) × M × M`
(`Lightlike.ParametrixAtlas.contMDiffOn_eigenSeries`), and on `(0, 1)` it is the Levi kernel
(`ParametrixAtlas.leviKernel_hasSum`), so the Levi kernel is `C^∞` on `(0, 1) × M × M`
(`Lightlike.ParametrixAtlas.contMDiffOn_leviKernel`). The heat operator, and hence the eigenbasis, does not depend on
the parametrix atlas (`Lightlike.ParametrixAtlas.heatOp_congr`).

## Proof

`C^∞` at a point is `C^ℓ` for every `ℓ`, and `K` does not depend on the order of the parametrix atlas
(`ParametrixAtlas.leviKernel_unique`). So it suffices to show that the series is `C^ℓ` at every point for an atlas of order
`N ≥ n/2 + ℓ + 2` (`Lightlike.ParametrixAtlas.contMDiffAt_eigenSeries_of_le`).
- In the atlas charts at `x₀` and `y₀`, the series is
  `∑_k e^{-tλ_k} (U_k(a) W_k(c) + V_k(a) Z_k(c))` (`ParametrixAtlas.leviKernel_hasSum`), with `U_k, …` the chart
  expressions of the real and imaginary parts of the eigenfunctions.
- On the box `(t₀/2, t₀ + 1) × B × B'` the derivatives of order `≤ ℓ` of the terms are bounded by
  `2 · 4^ℓ (CV)² (1 + λ_k)^ℓ e^{-(m/2 - m/8)λ_k}`, `m = min(t₀, 1)`. This uses the chart bounds `C V e^{(m/16)λ_k}`
  of the eigenfunctions
  (`ParametrixAtlas.eigen_isCBound`, `ParametrixAtlas.integral_abs_re_le`) and the Leibniz bound
  (`Lightlike.norm_iteratedFDeriv_mul_le_of_bound`).
- These bounds are summable because `∑_k e^{-cλ_k} < ∞` for `c > 0` (`ParametrixAtlas.exists_heat_eigenbasis`) and
  `(1 + λ)^ℓ ≤ K e^{(m/8)λ}` (`Lightlike.one_add_pow_le_exp`).
- So the series is `C^ℓ` on the box (`Lightlike.contDiffOn_tsum_of_isPreconnected`), and `K` is `C^ℓ` at the point,
  composed with the charts.

## References

* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6 (the heat kernel is smooth on `(0, ∞) × M × M`).
* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256.
-/

open Set Filter Metric MeasureTheory Manifold
open scoped ContDiff Topology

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

/-- **The heat operator does not depend on the parametrix atlas** on `(0, 1)`. -/
theorem heatOp_congr {N N' : ℕ} (A : ParametrixAtlas hR N) (A' : ParametrixAtlas hR N')
    (hN : (n : ℝ) / 2 + 2 ≤ N) (hN' : (n : ℝ) / 2 + 2 ≤ N') {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.heatOp t = A'.heatOp t := by
  have hK : A.heatKerC t = A'.heatKerC t := by
    ext p
    rw [A.heatKerC_apply hN ⟨ht.1, ht.2.le⟩, A'.heatKerC_apply hN' ⟨ht.1, ht.2.le⟩,
      A.leviKernel_unique A' hN hN' ht]
  simp only [heatOp, hK]

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] in
theorem IsCBound.mono {ℓ : ℕ} {f : M → ℝ} {B B' : ℝ} (h : A.IsCBound ℓ f B) (hB : B ≤ B') : A.IsCBound ℓ f B' :=
  fun i j hj p hp => (h i j hj p hp).trans hB

/-- The eigenfunction series `∑_k e^{-tλ_k} (Re φ_k(x) Re φ_k(y) + Im φ_k(x) Im φ_k(y))` of the heat kernel. -/
def eigenSeries {ι : Type} (lam : ι → ℝ) (φ : ι → C(M, ℂ)) (t : ℝ) (x y : M) : ℝ :=
  ∑' k, Real.exp (-t * lam k) * ((φ k x).re * (φ k y).re + (φ k x).im * (φ k y).im)

/-- **The eigenfunction series is `C^ℓ`** at every point of `(0, ∞) × M × M`, for an eigenbasis of the heat semigroup
and an atlas of order `N ≥ n/2 + ℓ + 2`. -/
theorem contMDiffAt_eigenSeries_of_le (ℓ : ℕ) (hN : (n : ℝ) / 2 + ℓ + 2 ≤ N) {ι : Type} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (lam : ι → ℝ)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hPt : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t (b i) = ((Real.exp (-t * lam i) : ℝ) : ℂ) • b i)
    (φ : ι → C(M, ℂ)) (hbφ : ∀ i, (b i : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ i)
    (hsum : ∀ c > 0, Summable fun i => Real.exp (-c * lam i)) {P : ℝ × M × M} (hP : 0 < P.1) :
    ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ℓ
      (fun Q : ℝ × M × M => eigenSeries lam φ Q.1 Q.2.1 Q.2.2) P := by
  obtain ⟨t₀, x₀, y₀⟩ := P
  simp only at hP
  have hN2 : (n : ℝ) / 2 + 2 ≤ N := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  set m₀ : ℝ := min t₀ 1 with hm₀
  have hm₀0 : 0 < m₀ := lt_min hP one_pos
  have hm₀1 : m₀ ≤ 1 := min_le_right _ _
  have hm₀t : m₀ ≤ t₀ := min_le_left _ _
  set σ : ℝ := m₀ / 16 with hσdef
  have hσ : σ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC0, hC⟩ := A.eigen_isCBound ℓ hN hσ
  set V := ((NondegMetric.ofRiemannian hR).volumeMeasure.real univ + 1) / 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hS := fun k => A.solOp_eigen_of_heatOp hN2 (hPt k) (hbφ k)
  have hreal : ∀ k, (ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ (fun y => (φ k y).re) ∧
        A.IsCBound ℓ (fun y => (φ k y).re) (C * V * Real.exp (σ * lam k))) ∧
      (ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ (fun y => (φ k y).im) ∧
        A.IsCBound ℓ (fun y => (φ k y).im) (C * V * Real.exp (σ * lam k))) := fun k => by
    obtain ⟨hre, him⟩ := integral_abs_re_le (b.orthonormal.1 k) (hbφ k)
    have h1 := hC (lam k) _ (Complex.continuous_re.comp (φ k).continuous) fun x => (hS k σ hσ x).1
    have h2 := hC (lam k) _ (Complex.continuous_im.comp (φ k).continuous) fun x => (hS k σ hσ x).2
    have hE : 0 ≤ C * Real.exp (σ * lam k) := by positivity
    refine ⟨⟨h1.1, h1.2.mono A ?_⟩, ⟨h2.1, h2.2.mono A ?_⟩⟩
    · calc C * Real.exp (σ * lam k) * ∫ y, |(φ k y).re| ∂(NondegMetric.ofRiemannian hR).volumeMeasure
          ≤ C * Real.exp (σ * lam k) * V := mul_le_mul_of_nonneg_left hre hE
        _ = C * V * Real.exp (σ * lam k) := by ring
    · calc C * Real.exp (σ * lam k) * ∫ y, |(φ k y).im| ∂(NondegMetric.ofRiemannian hR).volumeMeasure
          ≤ C * Real.exp (σ * lam k) * V := mul_le_mul_of_nonneg_left him hE
        _ = C * V * Real.exp (σ * lam k) := by ring
  -- the charts
  obtain ⟨i, hxi, hxb⟩ := A.exists_mem_ball x₀
  obtain ⟨j, hyj, hyb⟩ := A.exists_mem_ball y₀
  set κi := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z i) with hκi
  set κj := extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z j) with hκj
  set Bi := ball (κi (A.z i)) (A.ρ i) with hBi
  set Bj := ball (κj (A.z j)) (A.ρ j) with hBj
  have hBit : Bi ⊆ κi.target := fun a ha => A.mem_target_of_lt i (by
    rw [hBi, mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r i])
  have hBjt : Bj ⊆ κj.target := fun a ha => A.mem_target_of_lt j (by
    rw [hBj, mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r j])
  set s : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) := Ioo (t₀ / 2) (t₀ + 1) ×ˢ Bi ×ˢ Bj with hs
  have hso : IsOpen s := isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)
  have hsc : IsPreconnected s := ((convex_Ioo _ _).prod ((convex_ball _ _).prod (convex_ball _ _))).isPreconnected
  have hq₀ : ((t₀, κi x₀, κj y₀) : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ∈ s :=
    ⟨⟨by linarith, by linarith⟩, hxb, hyb⟩
  -- the chart expressions of the eigenfunctions
  set U : ι → (Fin n → ℝ) → ℝ := fun k a => (φ k (κi.symm a)).re with hU
  set U' : ι → (Fin n → ℝ) → ℝ := fun k a => (φ k (κi.symm a)).im with hU'
  set W : ι → (Fin n → ℝ) → ℝ := fun k c => (φ k (κj.symm c)).re with hW
  set W' : ι → (Fin n → ℝ) → ℝ := fun k c => (φ k (κj.symm c)).im with hW'
  have hchart : ∀ {f : M → ℝ} {B : ℝ} (z : A.ι), ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ℓ f → A.IsCBound ℓ f B →
      ContDiffOn ℝ ℓ (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z z)).symm)
        (ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z z) (A.z z)) (A.ρ z)) ∧
      ∀ m ≤ ℓ, ∀ a ∈ ball (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z z) (A.z z)) (A.ρ z),
        ‖iteratedFDeriv ℝ m (f ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) (A.z z)).symm) a‖ ≤ B :=
    fun z hf hb => ⟨(contDiffOn_comp_chart_symm (k := ℓ) hf (A.z z)).mono fun a ha => A.mem_target_of_lt z (by
      rw [mem_ball, dist_eq_norm] at ha; linarith [A.ρ_lt_r z]),
      fun m hm a ha => hb z m hm a (ball_subset_closedBall ha)⟩
  have hUb := fun k => hchart i (hreal k).1.1 (hreal k).1.2
  have hU'b := fun k => hchart i (hreal k).2.1 (hreal k).2.2
  have hWb := fun k => hchart j (hreal k).1.1 (hreal k).1.2
  have hW'b := fun k => hchart j (hreal k).2.1 (hreal k).2.2
  -- the projections
  set L₁ : ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _ with hL₁
  set L₂ : ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _) with hL₂
  set L₃ : ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _) with hL₃
  have hn1 : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simpa [hL₁] using norm_fst_le q
  have hn2 : ‖L₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simpa [hL₂] using (norm_fst_le q.2).trans (norm_snd_le q)
  have hn3 : ‖L₃‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simpa [hL₃] using (norm_snd_le q.2).trans (norm_snd_le q)
  -- the terms
  set e : ι → ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun k => (fun t => Real.exp (-t * lam k)) ∘ L₁ with he
  set β : ι → ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun k q =>
    (U k ∘ L₂) q * (W k ∘ L₃) q + (U' k ∘ L₂) q * (W' k ∘ L₃) q with hβ
  set g : ι → ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun k q => e k q * β k q with hg
  have hsL₂ : ∀ q ∈ s, L₂ q ∈ Bi := fun q hq => hq.2.1
  have hsL₃ : ∀ q ∈ s, L₃ q ∈ Bj := fun q hq => hq.2.2
  have hcomp : ∀ {h : (Fin n → ℝ) → ℝ} {B : Set (Fin n → ℝ)} (L : ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)),
      ContDiffOn ℝ ℓ h B → (∀ q ∈ s, L q ∈ B) → ContDiffOn ℝ ℓ (h ∘ L) s := fun L hh hsB =>
    hh.comp L.contDiff.contDiffOn hsB
  have hes : ∀ k, ContDiffOn ℝ ℓ (e k) s := fun k =>
    ((Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const)).comp L₁.contDiff).contDiffOn.of_le le_top
  have hβs : ∀ k, ContDiffOn ℝ ℓ (β k) s := fun k =>
    ((hcomp L₂ (hUb k).1 hsL₂).mul (hcomp L₃ (hWb k).1 hsL₃)).add
      ((hcomp L₂ (hU'b k).1 hsL₂).mul (hcomp L₃ (hW'b k).1 hsL₃))
  have hgs : ∀ k, ContDiffOn ℝ ℓ (g k) s := fun k => (hes k).mul (hβs k)
  -- the bounds
  set D : ι → ℝ := fun k => C * V * Real.exp (σ * lam k) with hD
  have hfac : ∀ {h : (Fin n → ℝ) → ℝ} {B : Set (Fin n → ℝ)} (hB : IsOpen B)
      (L : ℝ × (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)), ‖L‖ ≤ 1 → ContDiffOn ℝ ℓ h B →
      (∀ q ∈ s, L q ∈ B) → ∀ {Bd : ℝ}, (∀ m ≤ ℓ, ∀ a ∈ B, ‖iteratedFDeriv ℝ m h a‖ ≤ Bd) →
      ∀ q ∈ s, ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (h ∘ L) q‖ ≤ Bd := fun hB L hL hh hsB Bd hbd q hq m hm =>
    (norm_iteratedFDeriv_comp_clm_le L hL hB hh (hsB q hq) hm).trans (hbd m hm _ (hsB q hq))
  have hβb : ∀ k, ∀ q ∈ s, ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (β k) q‖ ≤ 2 * (2 ^ ℓ * (D k * D k)) := by
    intro k q hq m hm
    have hq' := hso.mem_nhds hq
    have hp1 := hcomp L₂ (hUb k).1 hsL₂
    have hp2 := hcomp L₃ (hWb k).1 hsL₃
    have hp3 := hcomp L₂ (hU'b k).1 hsL₂
    have hp4 := hcomp L₃ (hW'b k).1 hsL₃
    have hca : ContDiffAt ℝ m (fun q => (U k ∘ L₂) q * (W k ∘ L₃) q) q :=
      ((hp1.mul hp2).contDiffAt hq').of_le (by exact_mod_cast hm)
    have hcb : ContDiffAt ℝ m (fun q => (U' k ∘ L₂) q * (W' k ∘ L₃) q) q :=
      ((hp3.mul hp4).contDiffAt hq').of_le (by exact_mod_cast hm)
    rw [show β k = (fun q => (U k ∘ L₂) q * (W k ∘ L₃) q) + fun q => (U' k ∘ L₂) q * (W' k ∘ L₃) q from rfl,
      iteratedFDeriv_add_apply hca hcb]
    have b1 : ‖iteratedFDeriv ℝ m (fun q => (U k ∘ L₂) q * (W k ∘ L₃) q) q‖ ≤ 2 ^ m * (D k * D k) :=
      norm_iteratedFDeriv_mul_le_of_bound hso (hp1.of_le (by exact_mod_cast hm))
      (hp2.of_le (by exact_mod_cast hm)) hq (A := D k) (B := D k)
      (fun i hi => hfac isOpen_ball L₂ hn2 (hUb k).1 hsL₂ (hUb k).2 q hq i (hi.trans hm))
      (fun i hi => hfac isOpen_ball L₃ hn3 (hWb k).1 hsL₃ (hWb k).2 q hq i (hi.trans hm))
    have b2 : ‖iteratedFDeriv ℝ m (fun q => (U' k ∘ L₂) q * (W' k ∘ L₃) q) q‖ ≤ 2 ^ m * (D k * D k) :=
      norm_iteratedFDeriv_mul_le_of_bound hso (hp3.of_le (by exact_mod_cast hm))
      (hp4.of_le (by exact_mod_cast hm)) hq (A := D k) (B := D k)
      (fun i hi => hfac isOpen_ball L₂ hn2 (hU'b k).1 hsL₂ (hU'b k).2 q hq i (hi.trans hm))
      (fun i hi => hfac isOpen_ball L₃ hn3 (hW'b k).1 hsL₃ (hW'b k).2 q hq i (hi.trans hm))
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hm
    have hDD : 0 ≤ D k * D k := mul_self_nonneg _
    have h3 := mul_le_mul_of_nonneg_right hpow hDD
    refine (norm_add_le _ _).trans ?_
    linarith
  have heb : ∀ k, ∀ q ∈ s, ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (e k) q‖ ≤
      (1 + lam k) ^ ℓ * Real.exp (-(m₀ / 2) * lam k) := by
    intro k q hq m hm
    refine (norm_iteratedFDeriv_comp_clm_le (E := ℝ) (f := fun t : ℝ => Real.exp (-t * lam k)) L₁ hn1 isOpen_univ
      ((Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const)).contDiffOn.of_le le_top)
      (mem_univ _) hm).trans ?_
    rw [norm_iteratedFDeriv_exp_neg_mul, abs_of_nonneg (hlam0 k)]
    have ht : m₀ / 2 < q.1 := lt_of_le_of_lt (by linarith) hq.1.1
    refine mul_le_mul ?_ (Real.exp_le_exp.2 (by rw [show L₁ q = q.1 from rfl]; nlinarith [hlam0 k]))
      (Real.exp_pos _).le (pow_nonneg (by linarith [hlam0 k]) _)
    calc lam k ^ m ≤ (1 + lam k) ^ m := pow_le_pow_left₀ (hlam0 k) (by linarith) m
      _ ≤ (1 + lam k) ^ ℓ := pow_le_pow_right₀ (by linarith [hlam0 k]) hm
  set v : ι → ℝ := fun k => 2 ^ ℓ * ((1 + lam k) ^ ℓ * Real.exp (-(m₀ / 2) * lam k) *
    (2 * (2 ^ ℓ * (D k * D k)))) with hv
  have hgv : ∀ m ≤ ℓ, ∀ k, ∀ q ∈ s, ‖iteratedFDeriv ℝ m (g k) q‖ ≤ v k := fun m hm k q hq => by
    have h := norm_iteratedFDeriv_mul_le_of_bound hso ((hes k).of_le (by exact_mod_cast hm))
      ((hβs k).of_le (by exact_mod_cast hm)) hq (fun i hi => heb k q hq i (hi.trans hm))
      (fun i hi => hβb k q hq i (hi.trans hm))
    have hpow : (2 : ℝ) ^ m ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hm
    have hnn : 0 ≤ (1 + lam k) ^ ℓ * Real.exp (-(m₀ / 2) * lam k) * (2 * (2 ^ ℓ * (D k * D k))) := by
      have := hlam0 k; positivity
    exact h.trans (mul_le_mul_of_nonneg_right hpow hnn)
  -- summability
  have hvs : Summable v := by
    set Kc := max 1 (ℓ / (m₀ / 8)) ^ ℓ with hKc
    refine ((hsum (m₀ / 4) (by linarith)).mul_left (2 ^ ℓ * (Kc * (2 * (2 ^ ℓ * (C * V) ^ 2))))).of_nonneg_of_le
      (fun k => by have := hlam0 k; positivity) fun k => ?_
    have hpol := one_add_pow_le_exp (hlam0 k) (by linarith : (0 : ℝ) < m₀ / 8) ℓ
    have hexp : Real.exp (-(m₀ / 2) * lam k) * (D k * D k) * Real.exp (m₀ / 8 * lam k) =
        (C * V) ^ 2 * Real.exp (-(m₀ / 4) * lam k) := by
      rw [hD]
      have : Real.exp (-(m₀ / 2) * lam k) * Real.exp (σ * lam k) * Real.exp (σ * lam k) *
          Real.exp (m₀ / 8 * lam k) = Real.exp (-(m₀ / 4) * lam k) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hσdef]; ring_nf
      rw [← this]; ring
    have hE0 : 0 ≤ Real.exp (-(m₀ / 2) * lam k) * (D k * D k) := by positivity
    calc v k = 2 ^ ℓ * ((1 + lam k) ^ ℓ * (Real.exp (-(m₀ / 2) * lam k) * (D k * D k)) * (2 * 2 ^ ℓ)) := by
          rw [hv]; ring
      _ ≤ 2 ^ ℓ * ((Kc * Real.exp (m₀ / 8 * lam k)) * (Real.exp (-(m₀ / 2) * lam k) * (D k * D k)) *
            (2 * 2 ^ ℓ)) := by gcongr
      _ = 2 ^ ℓ * (Kc * (2 * (2 ^ ℓ * (C * V) ^ 2))) * Real.exp (-(m₀ / 4) * lam k) := by
          rw [show Kc * Real.exp (m₀ / 8 * lam k) * (Real.exp (-(m₀ / 2) * lam k) * (D k * D k)) =
            Kc * (Real.exp (-(m₀ / 2) * lam k) * (D k * D k) * Real.exp (m₀ / 8 * lam k)) by ring, hexp]
          ring
  -- the series is `C^ℓ` on the box
  have hser : ContDiffOn ℝ ℓ (fun q => ∑' k, g k q) s :=
    contDiffOn_tsum_of_isPreconnected hso hsc ℓ hgs (v := fun _ => v) (fun _ _ => hvs) hgv
  set F : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q => eigenSeries lam φ q.1 (κi.symm q.2.1) (κj.symm q.2.2)
    with hF
  have hFg : EqOn F (fun q => ∑' k, g k q) s := fun q _ => by
    show eigenSeries lam φ q.1 (κi.symm q.2.1) (κj.symm q.2.2) = ∑' k, g k q
    refine tsum_congr fun k => ?_
    simp only [hg, he, hβ, hU, hU', hW, hW', Function.comp_apply, hL₁, hL₂, hL₃,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd']
  have hFd : ContDiffAt ℝ ℓ F (t₀, κi x₀, κj y₀) := ((hser.congr hFg).contDiffAt (hso.mem_nhds hq₀))
  -- back to the manifold
  set Φ : ℝ × M × M → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun Q => (Q.1, κi Q.2.1, κj Q.2.2) with hΦ
  have hxi' : x₀ ∈ (chartAt (Fin n → ℝ) (A.z i)).source := by rwa [← extChartAt_source 𝓘(ℝ, Fin n → ℝ)]
  have hyj' : y₀ ∈ (chartAt (Fin n → ℝ) (A.z j)).source := by rwa [← extChartAt_source 𝓘(ℝ, Fin n → ℝ)]
  have hΦd : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)))
      𝓘(ℝ, ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ℓ Φ (t₀, x₀, y₀) :=
    contMDiffAt_fst.prodMk_space ((((contMDiffAt_extChartAt' hxi').comp _ contMDiffAt_fst).comp _
      contMDiffAt_snd).prodMk_space (((contMDiffAt_extChartAt' hyj').comp _ contMDiffAt_snd).comp _ contMDiffAt_snd))
  have hcomp' := ContDiffAt.comp_contMDiffAt (f := Φ) (x := (t₀, x₀, y₀)) hFd hΦd
  refine hcomp'.congr_of_eventuallyEq ?_
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ (κi.source ×ˢ κj.source)) :=
    isOpen_univ.prod ((isOpen_extChartAt_source (A.z i)).prod (isOpen_extChartAt_source (A.z j)))
  filter_upwards [hopen.mem_nhds ⟨mem_univ _, hxi, hyj⟩] with Q hQ
  simp only [Function.comp_apply, hF, hΦ]
  rw [κi.left_inv hQ.2.1, κj.left_inv hQ.2.2]

/-- **The eigenfunction series is smooth** on `(0, ∞) × M × M`. -/
theorem contMDiffOn_eigenSeries (hN : (n : ℝ) / 2 + 2 ≤ N) {ι : Type} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (lam : ι → ℝ)
    (hlam0 : ∀ i, 0 ≤ lam i)
    (hPt : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, A.heatOp t (b i) = ((Real.exp (-t * lam i) : ℝ) : ℂ) • b i)
    (φ : ι → C(M, ℂ)) (hbφ : ∀ i, (b i : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ i)
    (hsum : ∀ c > 0, Summable fun i => Real.exp (-c * lam i)) :
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × M × M => eigenSeries lam φ P.1 P.2.1 P.2.2) (Ioi 0 ×ˢ univ) := by
  intro P hP
  refine (contMDiffAt_infty.2 fun ℓ => ?_).contMDiffWithinAt
  obtain ⟨A'⟩ := exists_parametrixAtlas hR (ℓ + n + 3)
  have hN' : (n : ℝ) / 2 + ℓ + 2 ≤ ((ℓ + n + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hN'2 : (n : ℝ) / 2 + 2 ≤ ((ℓ + n + 3 : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hPt' : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, A'.heatOp t (b i) = ((Real.exp (-t * lam i) : ℝ) : ℂ) • b i :=
    fun i t ht => by rw [A'.heatOp_congr A hN'2 hN ht]; exact hPt i t ht
  exact A'.contMDiffAt_eigenSeries_of_le ℓ hN' b lam hlam0 hPt' φ hbφ hsum hP.1

/-- **The heat kernel is smooth**: `(t, x, y) ↦ K(t, x, y)` is `C^∞` on `(0, 1) × M × M`. -/
theorem contMDiffOn_leviKernel (hN : (n : ℝ) / 2 + 2 ≤ N) :
    ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
      (fun P : ℝ × M × M => A.leviKernel P.1 P.2.1 P.2.2) (Ioo 0 1 ×ˢ univ) := by
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  obtain ⟨ι, b, lam, hlam0, hPt, hφ, htr, hfin⟩ := A.exists_heat_eigenbasis hN
  have := countable_of_finite_sublevel lam hfin
  choose φ hbφ _ using hφ
  have hsum : ∀ c > 0, Summable fun i => Real.exp (-c * lam i) := fun c hc => by
    have h' : min c (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hc (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    refine (htr _ h').summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun i => Real.exp_le_exp.2 ?_
    have := hlam0 i; have := min_le_left c (1 / 2); nlinarith
  refine (A.contMDiffOn_eigenSeries hN b lam hlam0 hPt φ hbφ hsum).congr_mono ?_
    (prod_mono Ioo_subset_Ioi_self subset_rfl)
  intro P hP
  exact ((A.leviKernel_hasSum hN b lam hPt φ hbφ fun t ht => (htr t ht).summable) P.1 hP.1 P.2.1 P.2.2).tsum_eq.symm

end ParametrixAtlas

end Lightlike
