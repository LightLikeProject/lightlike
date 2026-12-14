import Lightlike.GR.KerrHorizonKillingField.KerrSurfaceGravityLimit

/-!
# The surface gravity of extremal Kerr is zero, as a limit at the horizon

For `a² = M²` the horizon is the double root `r₊ = r₋ = M` of `Δ = (r − M)²`, and the norm of `χ = ∂_t + Ω_H ∂_φ` has a
double root there: `N = (r − M)² R` with the explicit
`R = (rs + Ms + 2M − Ms²)(rs + Ms² + Ms − 2M)/(4M² Σ)`, `s = sin θ` (`kerrChiNorm_ext`). The quotient of
`kerr_surfaceGravity` becomes `−(r − M)² ((2R + (r − M)∂_r R)² + (∂_θ R)²)/(4ΣR)`:

* where `R(M, θ) ≠ 0` it tends to `0` by continuity;
* where `R(M, θ) = 0`, i.e. `sin²θ + 2 sin θ − 2 = 0` (`cos²θ = 2√3 − 3`), the second factor is `s (r − M)`, so
  `R = (r − M) S` with `S(M, θ) > 0`, and one factor `r − M` remains: the quotient again tends to `0`.

So `(∇N·∇N)/(−4N) → 0 = κ²` (`kerr_surfaceGravity_extremal`), and with the non-extremal case the limit is `κ²` for all
`a² ≤ M²` (`kerr_surfaceGravity_of_le`). Numerically (SymPy, `M = a = 1`): `∂_r R(1, θ₀) = 0.3660…` and the quotient at
`θ₀` behaves like `−0.65 (r − 1)`.
-/

open Filter Topology Real

noncomputable section

namespace Lightlike

variable {M a : ℝ}

/-- The factor `R = N/(r − M)²` of the norm of `χ` for extremal Kerr. -/
def kerrChiRext (M r θ : ℝ) : ℝ :=
  (r * sin θ + M * sin θ + 2 * M - M * sin θ ^ 2) * (r * sin θ + M * sin θ ^ 2 + M * sin θ - 2 * M) /
    (4 * M ^ 2 * (r ^ 2 + M ^ 2 * cos θ ^ 2))

lemma kerrRplus_ext (ha : a ^ 2 = M ^ 2) : kerrRplus M a = M := by
  unfold kerrRplus; rw [ha, sub_self, Real.sqrt_zero, add_zero]

lemma kerrKappa_ext (ha : a ^ 2 = M ^ 2) : kerrKappa M a = 0 := by
  unfold kerrKappa; rw [kerrRplus_ext ha]; simp

/-- **Factorisation of `N` for extremal Kerr**: `N = (r − M)² R`. -/
theorem kerrChiNorm_ext (hM : 0 < M) (ha : a ^ 2 = M ^ 2) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    kerrChiNorm M a r θ = (r - M) ^ 2 * kerrChiRext M r θ := by
  have hS : 0 < r ^ 2 + M ^ 2 * cos θ ^ 2 := by positivity
  have hc := sin_sq_add_cos_sq θ
  have hrp := kerrRplus_ext ha
  unfold kerrChiNorm kerrChiRext kerrOmega
  rw [hrp]
  simp only [kerrMetric, kerrS]
  simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ha with rfl | rfl
  · have hS' : r ^ 2 + a ^ 2 * cos θ ^ 2 ≠ 0 := hS.ne'
    field_simp
    have hc2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith
    rw [hc2]
    ring
  · have hS' : r ^ 2 + (-M) ^ 2 * cos θ ^ 2 ≠ 0 := by rw [neg_sq]; exact hS.ne'
    field_simp
    have hc2 : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith
    rw [hc2]
    ring

/-- `R` is smooth at `(M, θ)`. -/
lemma contDiffAt_kerrChiRext (hM : 0 < M) (θ : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => kerrChiRext M p.1 p.2) (M, θ) := by
  have hden : 4 * M ^ 2 * (M ^ 2 + M ^ 2 * cos θ ^ 2) ≠ 0 := by positivity
  unfold kerrChiRext
  exact ContDiffAt.div (by fun_prop) (by fun_prop) hden

/-- The point `(0, r, θ, 0)` lies in the Kerr domain for extremal Kerr, `r > M`, `0 < θ < π`. -/
lemma mem_kerrU_ext (hM : 0 < M) (ha : a ^ 2 = M ^ 2) {r θ : ℝ} (hr : M < r) (hθ0 : 0 < θ) (hθπ : θ < π) :
    ![0, r, θ, 0] ∈ kerrU M a := by
  refine ⟨(kerrS_pos a (by simp; linarith)).ne', ?_, by simpa using hθ0, by simpa using hθπ⟩
  have hD : kerrD M a ![0, r, θ, 0] = (r - M) ^ 2 := by simp [kerrD, ha]; ring
  rw [hD]; exact pow_ne_zero 2 (by linarith)

/-- **Extremal Kerr, from both sides**: `(∇N·∇N)/(−4N) → 0 = κ²` as `r → r₊ = M`, `r ≠ M`, for `0 < θ < π`. -/
theorem kerr_surfaceGravity_extremal_ne (hM : 0 < M) (ha : a ^ 2 = M ^ 2) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ))
      (𝓝[≠] (kerrRplus M a)) (𝓝 (kerrKappa M a ^ 2)) := by
  rw [kerrRplus_ext ha, kerrKappa_ext ha]
  set F : ℝ × ℝ → ℝ := fun q => kerrChiRext M q.1 q.2 with hF
  have hFc := contDiffAt_kerrChiRext hM θ
  set R : ℝ → ℝ := fun r => kerrChiRext M r θ with hR
  set Rr : ℝ → ℝ := fun r => deriv (fun s => F (s, θ)) r with hRr
  set Rθ : ℝ → ℝ := fun r => deriv (fun t => F (r, t)) θ with hRθ
  set Sg : ℝ → ℝ := fun r => r ^ 2 + M ^ 2 * cos θ ^ 2 with hSdef
  have hRc : ContinuousAt R M :=
    ContinuousAt.comp (g := F) (f := fun r : ℝ => (r, θ)) (x := M) hFc.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have hRrc : ContinuousAt Rr M := continuousAt_deriv_fst hFc
  have hRθc : ContinuousAt Rθ M := continuousAt_deriv_snd hFc
  have hSc : ContinuousAt Sg M := by simp only [hSdef]; fun_prop
  have hSM : 0 < Sg M := by simp only [hSdef]; positivity
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  -- on `r > M` near `M`, the quotient in terms of `R`
  have hdiff : ∀ᶠ r in 𝓝 M, DifferentiableAt ℝ F (r, θ) := eventually_differentiableAt_slice hFc
  have hpos : ∀ᶠ r in 𝓝 M, 0 < r := lt_mem_nhds hM
  have hform : ∀ r, r ≠ M → DifferentiableAt ℝ F (r, θ) → (∀ᶠ s in 𝓝 r, 0 < s) → R r ≠ 0 →
      ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ) =
      -(r - M) ^ 2 * ((2 * R r + (r - M) * Rr r) ^ 2 + Rθ r ^ 2) / (4 * Sg r * R r) := by
    intro r hr hdr hposr hR0
    have hr0 : 0 < r := hposr.self_of_nhds
    have hU : ![0, r, θ, 0] ∈ kerrU M a := by
      refine ⟨(kerrS_pos a (by simpa using hr0)).ne', ?_, by simpa using hθ0, by simpa using hθπ⟩
      have hD : kerrD M a ![0, r, θ, 0] = (r - M) ^ 2 := by simp [kerrD, ha]; ring
      rw [hD]; exact pow_ne_zero 2 (sub_ne_zero.2 hr)
    have hNr : kerrChiNormDr M a r θ = 2 * (r - M) * R r + (r - M) ^ 2 * Rr r := by
      have hev : (fun s => kerrChiNorm M a s θ) =ᶠ[𝓝 r] fun s => (s - M) ^ 2 * F (s, θ) := by
        filter_upwards [hposr] with s hs' using kerrChiNorm_ext hM ha hs' θ
      have hd : HasDerivAt (fun s => F (s, θ)) (Rr r) r := by
        have := (hdr.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ)))
        rw [hRr]; simp only
        rw [deriv_slice_fst hdr]; exact this
      have hsq : HasDerivAt (fun s => (s - M) ^ 2) (2 * (r - M)) r := by
        have h := (hasDerivAt_pow 2 (r - M)).comp r ((hasDerivAt_id' r).sub_const M)
        refine HasDerivAt.congr_deriv (f := fun s => (s - M) ^ 2) h ?_
        simp
      have hprod := hsq.fun_mul hd
      simp only [kerrChiNormDr]
      rw [hev.deriv_eq, hprod.deriv]
    have hNθ : kerrChiNormDθ M a r θ = (r - M) ^ 2 * Rθ r := by
      have hfun : (fun t => kerrChiNorm M a r t) = fun t => (r - M) ^ 2 * F (r, t) := by
        funext t; exact kerrChiNorm_ext hM ha hr0 t
      simp only [kerrChiNormDθ, hfun]
      rw [deriv_const_mul]
      exact (hdr.comp θ ((differentiableAt_const r).prodMk differentiableAt_id))
    have hN : kerrChiNorm M a r θ = (r - M) ^ 2 * R r := kerrChiNorm_ext hM ha hr0 θ
    have hD : kerrD M a ![0, r, θ, 0] = (r - M) ^ 2 := by simp [kerrD, ha]; ring
    have hS : kerrS a ![0, r, θ, 0] = Sg r := by simp [kerrS, hSdef, ha]
    have hSr : 0 < Sg r := by simp only [hSdef]; positivity
    have hrM : r - M ≠ 0 := sub_ne_zero.2 hr
    rw [kerr_inv_rr hU, kerr_inv_θθ hU, hNr, hNθ, hN, hD, hS]
    field_simp
  by_cases hRM : R M = 0
  · -- the angles where `R(M, θ) = 0`: `R = (r − M) S`
    have hroot : sin θ ^ 2 + 2 * sin θ - 2 = 0 := by
      have h := hRM
      simp only [hR, kerrChiRext] at h
      have hden : 4 * M ^ 2 * (M ^ 2 + M ^ 2 * cos θ ^ 2) ≠ 0 := by positivity
      rw [div_eq_zero_iff, or_iff_left hden] at h
      have hF1 : M * sin θ + M * sin θ + 2 * M - M * sin θ ^ 2 ≠ 0 := by
        have : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
        nlinarith
      have h2 := (mul_eq_zero.1 h).resolve_left hF1
      have : M * (sin θ ^ 2 + 2 * sin θ - 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hM.ne'
    set S : ℝ → ℝ := fun r => sin θ * (r * sin θ + M * sin θ + 2 * M - M * sin θ ^ 2) /
      (4 * M ^ 2 * (r ^ 2 + M ^ 2 * cos θ ^ 2)) with hSdef'
    have hRS : ∀ r, R r = (r - M) * S r := fun r => by
      simp only [hR, hSdef', kerrChiRext]
      have hF2 : r * sin θ + M * sin θ ^ 2 + M * sin θ - 2 * M = sin θ * (r - M) := by
        linear_combination M * hroot
      rw [hF2]; ring
    have hSMpos : 0 < S M := by
      simp only [hSdef']
      have : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
      have h1 : 0 < M * sin θ + M * sin θ + 2 * M - M * sin θ ^ 2 := by nlinarith
      exact div_pos (mul_pos hs h1) (by positivity)
    have hScont : ContinuousAt S M := by
      simp only [hSdef']
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    set G : ℝ → ℝ := fun r => -(r - M) * ((2 * R r + (r - M) * Rr r) ^ 2 + Rθ r ^ 2) / (4 * Sg r * S r) with hG
    have hGc : ContinuousAt G M := by
      refine ContinuousAt.div ?_ ((continuousAt_const.mul hSc).mul hScont)
        (mul_ne_zero (mul_ne_zero four_ne_zero hSM.ne') hSMpos.ne')
      exact ((continuousAt_id.sub continuousAt_const).neg).mul
        (((continuousAt_const.mul hRc).add ((continuousAt_id.sub continuousAt_const).mul hRrc)).pow 2
          |>.add (hRθc.pow 2))
    have hG0 : G M = 0 ^ 2 := by simp [hG]
    rw [← hG0]
    refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hSev : ∀ᶠ r in 𝓝 M, 0 < S r := hScont.eventually (lt_mem_nhds hSMpos)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdiff, nhdsWithin_le_nhds hpos.eventually_nhds,
      nhdsWithin_le_nhds hSev] with r hr hdr hposr hSr
    have hr' : r ≠ M := hr
    have hrM : r - M ≠ 0 := sub_ne_zero.2 hr'
    have hR0 : R r ≠ 0 := by rw [hRS r]; exact mul_ne_zero hrM hSr.ne'
    rw [hform r hr' hdr hposr hR0]
    simp only [hG]
    rw [hRS r]
    have hr0 : 0 < r := hposr.self_of_nhds
    have hSgr : 0 < Sg r := by simp only [hSdef]; positivity
    field_simp
  · -- the other angles: continuity
    set G : ℝ → ℝ := fun r => -(r - M) ^ 2 * ((2 * R r + (r - M) * Rr r) ^ 2 + Rθ r ^ 2) / (4 * Sg r * R r) with hG
    have hGc : ContinuousAt G M := by
      refine ContinuousAt.div ?_ ((continuousAt_const.mul hSc).mul hRc)
        (mul_ne_zero (mul_ne_zero four_ne_zero hSM.ne') hRM)
      exact (((continuousAt_id.sub continuousAt_const).pow 2).neg).mul
        (((continuousAt_const.mul hRc).add ((continuousAt_id.sub continuousAt_const).mul hRrc)).pow 2
          |>.add (hRθc.pow 2))
    have hG0 : G M = 0 ^ 2 := by simp [hG]
    rw [← hG0]
    refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hRev : ∀ᶠ r in 𝓝 M, R r ≠ 0 := hRc.eventually_ne hRM
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hdiff, nhdsWithin_le_nhds hpos.eventually_nhds,
      nhdsWithin_le_nhds hRev] with r hr hdr hposr hR0
    exact (hform r hr hdr hposr hR0).symm

/-- **The surface gravity of extremal Kerr is the limit `(∇N·∇N)/(−4N) → 0 = κ²`** at the horizon `r₊ = M`, for
`0 < θ < π`. -/
theorem kerr_surfaceGravity_extremal (hM : 0 < M) (ha : a ^ 2 = M ^ 2) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ))
      (𝓝[>] (kerrRplus M a)) (𝓝 (kerrKappa M a ^ 2)) :=
  (kerr_surfaceGravity_extremal_ne hM ha hθ0 hθπ).mono_left (nhdsWithin_mono _ fun _ hr => ne_of_gt hr)

/-- **The surface gravity of Kerr from both sides of the outer horizon, for all `a² ≤ M²`**: `(∇N·∇N)/(−4N) → κ²` as
`r → r₊`, `r ≠ r₊`, `0 < θ < π`. -/
theorem kerr_surfaceGravity_of_le_ne (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ))
      (𝓝[≠] (kerrRplus M a)) (𝓝 (kerrKappa M a ^ 2)) := by
  rcases h.lt_or_eq with hlt | heq
  · exact kerr_surfaceGravity_ne hM hlt hθ0 hθπ
  · exact kerr_surfaceGravity_extremal_ne hM heq hθ0 hθπ

/-- **The surface gravity of Kerr from the horizon Killing field, for all `a² ≤ M²`**:
`(∇N·∇N)/(−4N) → κ²` as `r ↓ r₊`, `0 < θ < π` (non-extremal: `kerr_surfaceGravity`; extremal, `κ = 0`:
`kerr_surfaceGravity_extremal`). -/
theorem kerr_surfaceGravity_of_le (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ))
      (𝓝[>] (kerrRplus M a)) (𝓝 (kerrKappa M a ^ 2)) := by
  rcases h.lt_or_eq with hlt | heq
  · exact kerr_surfaceGravity hM hlt hθ0 hθπ
  · exact kerr_surfaceGravity_extremal hM heq hθ0 hθπ

end Lightlike
