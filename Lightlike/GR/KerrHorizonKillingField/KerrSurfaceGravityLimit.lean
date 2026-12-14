import Lightlike.GR.KerrHorizonKillingField.KerrSurfaceGravity
import Lightlike.GR.KerrHorizonKillingField.PartialDeriv

/-!
# The surface gravity of Kerr as a limit at the horizon

For the horizon Killing field `χ = ∂_t + Ω_H ∂_φ` of the Kerr metric in Boyer–Lindquist coordinates, with squared norm
`N = χ·χ` (`kerrChiNorm`), the surface gravity is computed from the Killing field, not set by a formula:

`kerr_surfaceGravity`: for `a² < M²` and `0 < θ < π`,
`(g^{rr} (∂_r N)² + g^{θθ} (∂_θ N)²) / (−4N) → κ²` as `r ↓ r₊`, with `κ = kerrKappa M a`.

Since `N` depends only on `r` and `θ`, the numerator is `g^{μν} ∂_μ N ∂_ν N = ∇N·∇N`: this is the limit
`κ² = lim (∇N·∇N)/(−4N)` at the horizon, which follows from `∇_μ N = −2κ χ_μ` on a non-degenerate Killing horizon. The
inverse metric entries are `g^{rr} = Δ/Σ` and `g^{θθ} = 1/Σ` (`kerr_inv_rr`, `kerr_inv_θθ`, from the block form of
the metric). The proof writes `N = (r − r₊) Q` (`kerrChiNorm_eq`) and `Δ = (r − r₊)(r − r₋)`; the quotient is
`−((r − r₋)(∂_r N)² + (r − r₊)(∂_θ Q)²)/(4ΣQ)`, continuous at `r₊` with value `−(r₊ − r₋) Q(r₊, θ)/(4Σ)`, and
`Q(r₊, θ) = −(r₊ − r₋) Σ/(r₊² + a²)²` (`kerrChiQ_rplus`), which gives `(r₊ − M)²/(r₊² + a²)² = κ²`, independent of `θ`.

The value is `κ = √(M² − a²)/(2M r₊)` (`kerrKappa_eq`, `KerrHorizon.lean`).
-/

open Filter Topology Real Matrix

noncomputable section

namespace Lightlike

variable (M a : ℝ)

/-- `∂_r N` at `(r, θ)`. -/
def kerrChiNormDr (r θ : ℝ) : ℝ := deriv (fun s => kerrChiNorm M a s θ) r

/-- `∂_θ N` at `(r, θ)`. -/
def kerrChiNormDθ (r θ : ℝ) : ℝ := deriv (fun t => kerrChiNorm M a r t) θ

/-! ## The inverse metric in the `r` and `θ` directions -/

/-- For an invertible matrix whose column `i` is zero off the diagonal, `(G⁻¹)_{ii} = 1/G_{ii}`. -/
lemma inv_entry_of_column {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : IsUnit G.det) (i : Fin 4)
    (hcol : ∀ k, k ≠ i → G k i = 0) : G⁻¹ i i = 1 / G i i := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul G hG) i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hcol k hk, mul_zero]) (by simp),
    Matrix.one_apply_eq] at h
  have hii : G i i ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  linarith

variable {M a}

/-- The point `(0, r, θ, 0)` lies in the Kerr domain for `r > r₊`, `a² < M²`, `0 < θ < π`. -/
lemma mem_kerrU_of_gt (hM : 0 < M) (hlt : a ^ 2 < M ^ 2) {r θ : ℝ} (hr : kerrRplus M a < r) (hθ0 : 0 < θ)
    (hθπ : θ < π) : ![0, r, θ, 0] ∈ kerrU M a := by
  have hs := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  have hp : 0 < kerrRplus M a := by unfold kerrRplus; linarith
  have hD : kerrD M a ![0, r, θ, 0] = (r - kerrRplus M a) * (r - (2 * M - kerrRplus M a)) := by
    have := rplus_sq_add M a hlt.le
    simp [kerrD]; nlinarith [this]
  refine ⟨(kerrS_pos a (by simp; linarith)).ne', ?_, by simpa using hθ0, by simpa using hθπ⟩
  rw [hD]
  have h1 : 0 < r - kerrRplus M a := by linarith
  have h2 : 0 < r - (2 * M - kerrRplus M a) := by unfold kerrRplus at *; linarith
  exact (mul_pos h1 h2).ne'

/-- `g^{rr} = Δ/Σ`. -/
theorem kerr_inv_rr {y : Fin 4 → ℝ} (hy : y ∈ kerrU M a) :
    (kerrMetric M a y)⁻¹ 1 1 = kerrD M a y / kerrS a y := by
  rw [inv_entry_of_column ((isCoordMetric_kerr M a).isUnit_det y hy) 1 (fun k hk => by
    fin_cases k <;> simp_all [kerrMetric])]
  simp [kerrMetric]

/-- `g^{θθ} = 1/Σ`. -/
theorem kerr_inv_θθ {y : Fin 4 → ℝ} (hy : y ∈ kerrU M a) : (kerrMetric M a y)⁻¹ 2 2 = 1 / kerrS a y := by
  rw [inv_entry_of_column ((isCoordMetric_kerr M a).isUnit_det y hy) 2 (fun k hk => by
    fin_cases k <;> simp_all [kerrMetric])]
  simp [kerrMetric]

/-! ## The factor `Q` at the horizon -/

/-- **`Q` on the horizon**: `Q(r₊, θ) = −(r₊ − r₋) Σ(r₊, θ)/(r₊² + a²)²` with `r₋ = 2M − r₊`. -/
theorem kerrChiQ_rplus (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) (θ : ℝ) :
    kerrChiQ M a (kerrRplus M a) θ = -(kerrRplus M a - (2 * M - kerrRplus M a)) *
      (kerrRplus M a ^ 2 + a ^ 2 * cos θ ^ 2) / (kerrRplus M a ^ 2 + a ^ 2) ^ 2 := by
  have h1 := rplus_sq_add M a h
  have hp : 0 < kerrRplus M a := by
    unfold kerrRplus; have := Real.sqrt_nonneg (M ^ 2 - a ^ 2); linarith
  have hS : 0 < kerrRplus M a ^ 2 + a ^ 2 * cos θ ^ 2 := by positivity
  have hA : 0 < kerrRplus M a ^ 2 + a ^ 2 := by positivity
  have hD : kerrRplus M a ^ 2 - 2 * M * kerrRplus M a + a ^ 2 = 0 := by linarith
  unfold kerrChiQ
  rw [hD, sub_self]
  field_simp
  ring

/-! ## The limit -/

/-- `Q` is smooth at `(r₊, θ)` as a function of `(r, θ)`. -/
lemma contDiffAt_kerrChiQ (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) (θ : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => kerrChiQ M a p.1 p.2) (kerrRplus M a, θ) := by
  have hp : 0 < kerrRplus M a := by
    unfold kerrRplus; have := Real.sqrt_nonneg (M ^ 2 - a ^ 2); linarith
  have hD : kerrRplus M a ^ 2 - 2 * M * kerrRplus M a + a ^ 2 = 0 := by
    have := rplus_sq_add M a h; linarith
  have hden : ((kerrRplus M a ^ 2 + a ^ 2) ^ 2 - (kerrRplus M a ^ 2 - 2 * M * kerrRplus M a + a ^ 2) * a ^ 2 *
      sin θ ^ 2) * (kerrRplus M a ^ 2 + a ^ 2 * cos θ ^ 2) ≠ 0 := by
    rw [hD, zero_mul, zero_mul, sub_zero]; positivity
  unfold kerrChiQ
  exact ContDiffAt.div (by fun_prop) (by fun_prop) hden

/-- **The limit from both sides**: for non-extremal Kerr, `(∇N·∇N)/(−4N) → κ²` as `r → r₊`, `r ≠ r₊`, from
outside (`r > r₊`) and from inside (`r₋ < r < r₊`), for `0 < θ < π`. -/
theorem kerr_surfaceGravity_ne (hM : 0 < M) (hlt : a ^ 2 < M ^ 2) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ))
      (𝓝[≠] (kerrRplus M a)) (𝓝 (kerrKappa M a ^ 2)) := by
  set p := kerrRplus M a with hpdef
  set m := 2 * M - p with hmdef
  have h1 := rplus_sq_add M a hlt.le
  have hs := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  have hsp : 0 < √(M ^ 2 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hp : 0 < p := by rw [hpdef]; unfold kerrRplus; linarith
  have hpm : 0 < p - m := by rw [hmdef, hpdef]; unfold kerrRplus; linarith
  set F : ℝ × ℝ → ℝ := fun q => kerrChiQ M a q.1 q.2 with hF
  have hFc := contDiffAt_kerrChiQ hM hlt.le θ
  set Q : ℝ → ℝ := fun r => kerrChiQ M a r θ with hQ
  set Qr : ℝ → ℝ := fun r => deriv (fun s => F (s, θ)) r with hQr
  set Qθ : ℝ → ℝ := fun r => deriv (fun t => F (r, t)) θ with hQθ
  set Sg : ℝ → ℝ := fun r => r ^ 2 + a ^ 2 * cos θ ^ 2 with hSdef
  have hQp : Q p = -(p - m) * Sg p / (p ^ 2 + a ^ 2) ^ 2 := kerrChiQ_rplus hM hlt.le θ
  have hSp : 0 < Sg p := by simp only [hSdef]; positivity
  have hA : 0 < p ^ 2 + a ^ 2 := by positivity
  have hQp0 : Q p ≠ 0 := by
    rw [hQp]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hpm.ne') hSp.ne') (pow_ne_zero 2 hA.ne')
  have hQc : ContinuousAt Q p :=
    ContinuousAt.comp (g := F) (f := fun r : ℝ => (r, θ)) (x := p) hFc.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have hQrc : ContinuousAt Qr p := continuousAt_deriv_fst hFc
  have hQθc : ContinuousAt Qθ p := continuousAt_deriv_snd hFc
  -- the limit expression, continuous at `r₊`
  set G : ℝ → ℝ := fun r => -((r - m) * (Q r + (r - p) * Qr r) ^ 2 + (r - p) * Qθ r ^ 2) / (4 * Sg r * Q r)
    with hGdef
  have hGc : ContinuousAt G p := by
    have hSc : ContinuousAt Sg p := by simp only [hSdef]; fun_prop
    refine ContinuousAt.div ?_ ((continuousAt_const.mul hSc).mul hQc) ?_
    · exact ((((continuousAt_id.sub continuousAt_const).mul ((hQc.add ((continuousAt_id.sub continuousAt_const).mul
        hQrc)).pow 2)).add ((continuousAt_id.sub continuousAt_const).mul (hQθc.pow 2))).neg)
    · exact mul_ne_zero (mul_ne_zero four_ne_zero hSp.ne') hQp0
  have hGp : G p = kerrKappa M a ^ 2 := by
    simp only [hGdef, sub_self, zero_mul, add_zero]
    rw [hQp]
    unfold kerrKappa
    rw [← hpdef]
    have hm : m = 2 * M - p := hmdef
    field_simp
    rw [hm]
    ring
  rw [← hGp]
  refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  -- on `r > r₊` near `r₊` the quotient equals `G`
  have hQev : ∀ᶠ r in 𝓝 p, Q r ≠ 0 := hQc.eventually_ne hQp0
  have hdiff : ∀ᶠ r in 𝓝 p, DifferentiableAt ℝ F (r, θ) := eventually_differentiableAt_slice hFc
  have hpos : ∀ᶠ r in 𝓝 p, 0 < r := lt_mem_nhds hp
  have hmev : ∀ᶠ r in 𝓝 p, m < r := lt_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hQev, nhdsWithin_le_nhds hdiff,
    nhdsWithin_le_nhds (hpos.eventually_nhds), nhdsWithin_le_nhds hmev] with r hr hQr0 hdr hposr hmr
  have hr' : r ≠ p := hr
  have hr0 : 0 < r := hposr.self_of_nhds
  have hU : ![0, r, θ, 0] ∈ kerrU M a := by
    refine ⟨(kerrS_pos a (by simpa using hr0)).ne', ?_, by simpa using hθ0, by simpa using hθπ⟩
    have hD : kerrD M a ![0, r, θ, 0] = (r - p) * (r - m) := by
      simp [kerrD]; rw [hmdef]; nlinarith [h1]
    rw [hD]
    exact mul_ne_zero (sub_ne_zero.2 hr') (by linarith)
  -- the derivatives of `N`
  have hNr : kerrChiNormDr M a r θ = Q r + (r - p) * Qr r := by
    have hev : (fun s => kerrChiNorm M a s θ) =ᶠ[𝓝 r] fun s => (s - p) * F (s, θ) := by
      filter_upwards [hposr] with s hs using kerrChiNorm_eq M a hM hlt.le hs θ
    have hd : HasDerivAt (fun s => F (s, θ)) (Qr r) r := by
      have := (hdr.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ)))
      rw [hQr]; simp only
      rw [deriv_slice_fst hdr]; exact this
    have hprod : HasDerivAt (fun s => (s - p) * F (s, θ)) (1 * F (r, θ) + (r - p) * Qr r) r :=
      ((hasDerivAt_id' r).sub_const p).fun_mul hd
    simp only [kerrChiNormDr]
    rw [hev.deriv_eq, hprod.deriv]
    simp [hQ, hF]
  have hNθ : kerrChiNormDθ M a r θ = (r - p) * Qθ r := by
    have hfun : (fun t => kerrChiNorm M a r t) = fun t => (r - p) * F (r, t) := by
      funext t; exact kerrChiNorm_eq M a hM hlt.le hr0 t
    simp only [kerrChiNormDθ, hfun]
    rw [deriv_const_mul]
    exact (hdr.comp θ ((differentiableAt_const r).prodMk differentiableAt_id))
  have hN : kerrChiNorm M a r θ = (r - p) * Q r := kerrChiNorm_eq M a hM hlt.le hr0 θ
  have hD : kerrD M a ![0, r, θ, 0] = (r - p) * (r - m) := by
    simp [kerrD]; rw [hmdef]; nlinarith [h1]
  have hS : kerrS a ![0, r, θ, 0] = Sg r := by simp [kerrS, hSdef]
  have hSr : 0 < Sg r := by simp only [hSdef]; positivity
  have hrp : r - p ≠ 0 := sub_ne_zero.2 hr'
  rw [kerr_inv_rr hU, kerr_inv_θθ hU, hNr, hNθ, hN, hD, hS]
  simp only [hGdef]
  field_simp

/-- **The surface gravity of Kerr is the limit `(∇N·∇N)/(−4N) → κ²` at the horizon**, for `N = χ·χ`,
`χ = ∂_t + Ω_H ∂_φ`, `a² < M²` and `0 < θ < π`. -/
theorem kerr_surfaceGravity (hM : 0 < M) (hlt : a ^ 2 < M ^ 2) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M a ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M a r θ ^ 2 +
        (kerrMetric M a ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M a r θ ^ 2) / (-4 * kerrChiNorm M a r θ))
      (𝓝[>] (kerrRplus M a)) (𝓝 (kerrKappa M a ^ 2)) :=
  (kerr_surfaceGravity_ne hM hlt hθ0 hθπ).mono_left (nhdsWithin_mono _ fun _ hr => ne_of_gt hr)

/-- **Trust check: at `a = 0` the limit is Schwarzschild's** `κ² = 1/(16 M²)`, `κ = 1/(4M)`. -/
theorem schwarzschild_surfaceGravity_limit (hM : 0 < M) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < π) :
    Tendsto (fun r => ((kerrMetric M 0 ![0, r, θ, 0])⁻¹ 1 1 * kerrChiNormDr M 0 r θ ^ 2 +
        (kerrMetric M 0 ![0, r, θ, 0])⁻¹ 2 2 * kerrChiNormDθ M 0 r θ ^ 2) / (-4 * kerrChiNorm M 0 r θ))
      (𝓝[>] (2 * M)) (𝓝 ((1 / (4 * M)) ^ 2)) := by
  have h := kerr_surfaceGravity (a := 0) hM (by nlinarith) hθ0 hθπ
  rw [(kerr_schwarzschild_limit M hM).1, (kerr_schwarzschild_limit M hM).2.2] at h
  exact h

end Lightlike
