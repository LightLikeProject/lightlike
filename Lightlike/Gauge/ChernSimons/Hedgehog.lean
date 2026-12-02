import Lightlike.Gauge.ChernSimons.LargeGauge
import Lightlike.NCG.QuaternionMatrix
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A gauge transformation of winding number one

The hedgehog `g(x) = cos F + i (sin F / |x|) (x₃σ₁ + x₂σ₂ + x₁σ₃)`, `F = F(|x|²)`, with a smooth profile `F` equal to
`π` for `|x| ≤ 1` and to `0` for `|x| ≥ √2`, is a smooth map into `SU(2)` with smooth inverse, equal to `1` outside a
ball (`basicMap`, `basicMap_eq_one`). So it satisfies the hypotheses of `chernSimons_gaugeTr`. Its winding number
`∫ w(g)` is `1` (`integral_windingDensity_basicMap`), and under it the Chern–Simons action changes by exactly `−8π²κ`
(`chernSimons_gaugeTr_basicMap`).

The map is the image of the unit quaternion `q(x) = (c(|x|²), x · h(|x|²))`, `c = cos F`, `h = sin F / √s`, under the
`*`-algebra homomorphism `Lightlike.NCG.quatToMat : ℍ → M₂(ℂ)`. Since `tr (quatToMat p) = 2 Re p`, the trace of a
product of three such matrices is twice the real part of the quaternion product, and the winding density is
`c'(|x|²) h(|x|²) / π²` (`windingDensity_basicMap`). That identity uses `c² + s h² = 1` and its derivative. In polar
coordinates the integral is `4π ∫₀^∞ r² c'(r²) h(r²) / π² dr = −(2/π) [Φ/2 − sin (2Φ)/4]₀^∞ = 1` with `Φ(r) = F(r²)`.

Numerical check before the proof (SymPy, the matrix hedgehog `cos f + i sin f x̂·σ` for two profiles at a rational
point): its winding density is `+ sin² f f' / (2π² r²)`, so `f` from `−π` to `0` gives `+1` and from `π` to `0` gives
`−1`; the map here is that hedgehog with `f` from `π` to `0` composed with the reflection `(x₁, x₂, x₃) ↦ (x₃, x₂, x₁)`,
hence again `+1`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped ContDiff Real Quaternion

noncomputable section

namespace Lightlike.Gauge.ChernSimons

/-! ## Quaternions as `2 × 2` matrices (`Lightlike.NCG.quatToMat`) -/

open Lightlike.NCG (quatToMat quatToMat_apply)

/-- `quatToMat` as a real combination of four constant matrices. -/
lemma quatToMat_decomp (p : ℍ[ℝ]) :
    quatToMat p = (p.re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (p.imI : ℂ) • !![Complex.I, 0; 0, -Complex.I] +
      (p.imJ : ℂ) • !![0, 1; -1, 0] + (p.imK : ℂ) • !![0, Complex.I; Complex.I, 0] := by
  rw [quatToMat_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- The trace of the matrix of a quaternion is twice its real part. -/
lemma trace_quatToMat (p : ℍ[ℝ]) : trace (quatToMat p) = ((2 * p.re : ℝ) : ℂ) := by
  rw [quatToMat_apply]; simp [Matrix.trace, Fin.sum_univ_two, Complex.ext_iff]; ring

/-- The ε-sum written out. -/
lemma epsSum_expand (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    epsSum f = f 0 1 2 + f 1 2 0 + f 2 0 1 - f 0 2 1 - f 2 1 0 - f 1 0 2 := by
  simp [epsSum, Fin.sum_univ_three, Lightlike.Canonical.eps3, Matrix.det_fin_three, Pi.single_apply]
  ring

/-- The cubic form of three quaternion matrices is twice the real part of the ε-sum of quaternion products. -/
lemma cubic_quatToMat (a : Fin 3 → ℍ[ℝ]) :
    cubic (fun μ => quatToMat (a μ)) (fun μ => quatToMat (a μ)) (fun μ => quatToMat (a μ)) =
      ((2 * ((a 0 * a 1 * a 2).re + (a 1 * a 2 * a 0).re + (a 2 * a 0 * a 1).re - (a 0 * a 2 * a 1).re -
        (a 2 * a 1 * a 0).re - (a 1 * a 0 * a 2).re) : ℝ) : ℂ) := by
  unfold cubic
  rw [epsSum_expand]
  simp only [← map_mul, trace_quatToMat]
  push_cast; ring

/-! ## The profile -/

/-- The profile `F(s) = π (1 − smoothTransition (s − 1))` (`s = |x|²`): `π` for `s ≤ 1`, `0` for `s ≥ 2`. -/
def profile (s : ℝ) : ℝ := π * (1 - Real.smoothTransition (s - 1))

/-- `c(s) = cos F(s)`. -/
def cProf (s : ℝ) : ℝ := Real.cos (profile s)

/-- `h(s) = sin F(s) / √s` (`0` for `s ≤ 1`). -/
def hProf (s : ℝ) : ℝ := Real.sin (profile s) / √s

lemma profile_of_le {s : ℝ} (hs : s ≤ 1) : profile s = π := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (by linarith : s - 1 ≤ 0)]

lemma profile_of_ge {s : ℝ} (hs : 2 ≤ s) : profile s = 0 := by
  simp [profile, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - 1)]

lemma contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

lemma contDiff_cProf : ContDiff ℝ ∞ cProf := Real.contDiff_cos.comp contDiff_profile

lemma hProf_of_le {s : ℝ} (hs : s ≤ 1) : hProf s = 0 := by simp [hProf, profile_of_le hs]

lemma hProf_of_ge {s : ℝ} (hs : 2 ≤ s) : hProf s = 0 := by simp [hProf, profile_of_ge hs]

lemma cProf_of_ge {s : ℝ} (hs : 2 ≤ s) : cProf s = 1 := by simp [cProf, profile_of_ge hs]

lemma contDiff_hProf : ContDiff ℝ ∞ hProf := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s 1 with hs | hs
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [Iio_mem_nhds hs] with t ht using hProf_of_le (le_of_lt ht)
  · exact ((Real.contDiff_sin.comp contDiff_profile).contDiffAt).div (Real.contDiffAt_sqrt (by linarith))
      (Real.sqrt_pos.2 (by linarith)).ne'

/-- **The constraint** `c² + s h² = 1`. -/
lemma cProf_sq_add (s : ℝ) : cProf s ^ 2 + s * hProf s ^ 2 = 1 := by
  rcases le_or_gt s 1 with hs | hs
  · simp [cProf, hProf_of_le hs, profile_of_le hs]
  · have h0 : (0 : ℝ) < s := by linarith
    have : s * hProf s ^ 2 = Real.sin (profile s) ^ 2 := by
      rw [hProf, div_pow, Real.sq_sqrt h0.le]; field_simp
    rw [this, cProf, Real.cos_sq_add_sin_sq]

/-- **The derivative of the constraint**: `2 c c' + h² + 2 s h h' = 0`. -/
lemma cProf_constraint_deriv (s : ℝ) :
    2 * cProf s * deriv cProf s + hProf s ^ 2 + 2 * s * hProf s * deriv hProf s = 0 := by
  have hc := (contDiff_cProf.differentiable (by simp) s).hasDerivAt
  have hh := (contDiff_hProf.differentiable (by simp) s).hasDerivAt
  have hd := (hc.pow 2).add ((hasDerivAt_id s).mul (hh.pow 2))
  have h1 : (cProf ^ 2 + id * hProf ^ 2) = fun _ => (1 : ℝ) := funext fun t => by
    simpa using cProf_sq_add t
  rw [h1] at hd
  have := hd.unique (hasDerivAt_const s (1 : ℝ))
  simp at this
  linear_combination this

lemma deriv_cProf (s : ℝ) : deriv cProf s = -Real.sin (profile s) * deriv profile s := by
  have hp := (contDiff_profile.differentiable (by simp) s).hasDerivAt
  exact (hp.cos).deriv.trans (by ring)

/-! ## The map -/

/-- `|x|²`. -/
def rsq (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The quaternion `(c(|x|²), x h(|x|²))` of unit norm. -/
def hedgeQ (x : Fin 3 → ℝ) : ℍ[ℝ] := ⟨cProf (rsq x), x 0 * hProf (rsq x), x 1 * hProf (rsq x), x 2 * hProf (rsq x)⟩

/-- **The basic gauge transformation** (the hedgehog) `cos F + i (sin F / |x|) (x₃σ₁ + x₂σ₂ + x₁σ₃)`, a smooth map
`ℝ³ → SU(2)`. -/
def basicMap (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := quatToMat (hedgeQ x)

/-- The inverse of the basic gauge transformation. -/
def basicInv (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := quatToMat (star (hedgeQ x))

lemma normSq_hedgeQ (x : Fin 3 → ℝ) : Quaternion.normSq (hedgeQ x) = 1 := by
  rw [Quaternion.normSq_def']
  have := cProf_sq_add (rsq x)
  simp only [hedgeQ, rsq] at this ⊢
  linear_combination this

lemma basicInv_mul (x : Fin 3 → ℝ) : basicInv x * basicMap x = 1 := by
  rw [basicInv, basicMap, ← map_mul, Quaternion.star_mul_self, normSq_hedgeQ]; simp

lemma basicMap_mul (x : Fin 3 → ℝ) : basicMap x * basicInv x = 1 := by
  rw [basicInv, basicMap, ← map_mul, Quaternion.self_mul_star, normSq_hedgeQ]; simp

lemma contDiff_rsq : ContDiff ℝ ∞ rsq := by unfold rsq; fun_prop

lemma contDiff_ofReal_comp {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun y => (f y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma matSmooth_smul {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    MatSmooth (fun y => (f y : ℂ) • M) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]; exact (contDiff_ofReal_comp hf).mul contDiff_const

lemma matSmooth_quatToMat {Q : (Fin 3 → ℝ) → ℍ[ℝ]} (h0 : ContDiff ℝ ∞ fun y => (Q y).re)
    (h1 : ContDiff ℝ ∞ fun y => (Q y).imI) (h2 : ContDiff ℝ ∞ fun y => (Q y).imJ)
    (h3 : ContDiff ℝ ∞ fun y => (Q y).imK) : MatSmooth fun y => quatToMat (Q y) := by
  simp only [quatToMat_decomp]
  exact (((matSmooth_smul h0 _).add (matSmooth_smul h1 _)).add (matSmooth_smul h2 _)).add (matSmooth_smul h3 _)

lemma contDiff_hedge_im (k : Fin 3) : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => y k * hProf (rsq y) :=
  (contDiff_pi.1 contDiff_id k).mul (contDiff_hProf.comp contDiff_rsq)

lemma matSmooth_basicMap : MatSmooth basicMap :=
  matSmooth_quatToMat (Q := hedgeQ) (contDiff_cProf.comp contDiff_rsq) (contDiff_hedge_im 0) (contDiff_hedge_im 1)
    (contDiff_hedge_im 2)

lemma matSmooth_basicInv : MatSmooth basicInv := by
  have h0 : ContDiff ℝ ∞ fun y => (star (hedgeQ y)).re := by
    simpa [hedgeQ, Function.comp_def] using contDiff_cProf.comp contDiff_rsq
  have h1 : ContDiff ℝ ∞ fun y => (star (hedgeQ y)).imI := by simpa [hedgeQ] using (contDiff_hedge_im 0).neg
  have h2 : ContDiff ℝ ∞ fun y => (star (hedgeQ y)).imJ := by simpa [hedgeQ] using (contDiff_hedge_im 1).neg
  have h3 : ContDiff ℝ ∞ fun y => (star (hedgeQ y)).imK := by simpa [hedgeQ] using (contDiff_hedge_im 2).neg
  exact matSmooth_quatToMat (Q := fun y => star (hedgeQ y)) h0 h1 h2 h3

/-! ## Derivatives -/

lemma dC_ofReal {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (μ : Fin 3) :
    dC μ (fun y => (f y : ℂ)) x = (fderiv ℝ f x (Pi.single μ 1) : ℂ) := by
  unfold dC
  rw [show (fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ f from rfl,
    fderiv_comp x Complex.ofRealCLM.differentiableAt hf]
  simp

lemma dM_smul {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (μ : Fin 3) : dM μ (fun y => (f y : ℂ) • M) x = (fderiv ℝ f x (Pi.single μ 1) : ℂ) • M := by
  ext i j
  simp only [dM, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [dC_mul (f := fun y => (f y : ℂ)) (g := fun _ => M i j) (Complex.ofRealCLM.differentiableAt.comp x hf)
    (differentiableAt_const _), dC_const, dC_ofReal hf]
  ring

/-- The partial derivative `∂_μ f x`. -/
def pd3 (μ : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ := fderiv ℝ f x (Pi.single μ 1)

lemma dM_quatToMat {Q : (Fin 3 → ℝ) → ℍ[ℝ]} (h0 : ContDiff ℝ ∞ fun y => (Q y).re)
    (h1 : ContDiff ℝ ∞ fun y => (Q y).imI) (h2 : ContDiff ℝ ∞ fun y => (Q y).imJ)
    (h3 : ContDiff ℝ ∞ fun y => (Q y).imK) (x : Fin 3 → ℝ) (μ : Fin 3) :
    dM μ (fun y => quatToMat (Q y)) x = quatToMat ⟨pd3 μ (fun y => (Q y).re) x, pd3 μ (fun y => (Q y).imI) x,
      pd3 μ (fun y => (Q y).imJ) x, pd3 μ (fun y => (Q y).imK) x⟩ := by
  have d : ∀ {f : (Fin 3 → ℝ) → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f x := fun hf =>
    hf.differentiable (by simp) x
  simp only [quatToMat_decomp]
  rw [dM_add (((matSmooth_smul h0 _).add (matSmooth_smul h1 _)).add (matSmooth_smul h2 _)) (matSmooth_smul h3 _),
    dM_add ((matSmooth_smul h0 _).add (matSmooth_smul h1 _)) (matSmooth_smul h2 _),
    dM_add (matSmooth_smul h0 _) (matSmooth_smul h1 _), dM_smul (d h0), dM_smul (d h1), dM_smul (d h2),
    dM_smul (d h3)]
  rfl

lemma hasFDerivAt_rsq (x : Fin 3 → ℝ) :
    HasFDerivAt rsq (((2 : ℕ) • x 0 ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
      ((2 : ℕ) • x 1 ^ (2 - 1)) • ContinuousLinearMap.proj 1 + ((2 : ℕ) • x 2 ^ (2 - 1)) •
        ContinuousLinearMap.proj 2) x :=
  (((hasFDerivAt_apply 0 x).pow 2).add ((hasFDerivAt_apply 1 x).pow 2)).add ((hasFDerivAt_apply 2 x).pow 2)

lemma pd3_comp_rsq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Fin 3 → ℝ) (μ : Fin 3) :
    pd3 μ (fun y => φ (rsq y)) x = deriv φ (rsq x) * (2 * x μ) := by
  have h := ((hφ.differentiable (by simp) (rsq x)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_rsq x))
  unfold pd3
  rw [show (fun y => φ (rsq y)) = φ ∘ rsq from rfl, h.fderiv]
  fin_cases μ <;> simp

lemma pd3_mul_comp_rsq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Fin 3 → ℝ) (k μ : Fin 3) :
    pd3 μ (fun y => y k * φ (rsq y)) x =
      (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) k * φ (rsq x) + x k * (deriv φ (rsq x) * (2 * x μ)) := by
  have h := ((hφ.differentiable (by simp) (rsq x)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_rsq x))
  have hm := (hasFDerivAt_apply k x).mul h
  unfold pd3
  rw [show (fun y => y k * φ (rsq y)) = (fun f : Fin 3 → ℝ => f k) * (φ ∘ rsq) from rfl, hm.fderiv]
  have := pd3_comp_rsq hφ x μ
  unfold pd3 at this
  rw [show (fun y => φ (rsq y)) = φ ∘ rsq from rfl, h.fderiv] at this
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Function.comp_apply] at this ⊢
  rw [this]; ring

/-- The derivative quaternion `∂_μ q`. -/
def hedgeDQ (μ : Fin 3) (x : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨deriv cProf (rsq x) * (2 * x μ),
    (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) 0 * hProf (rsq x) + x 0 * (deriv hProf (rsq x) * (2 * x μ)),
    (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) 1 * hProf (rsq x) + x 1 * (deriv hProf (rsq x) * (2 * x μ)),
    (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) 2 * hProf (rsq x) + x 2 * (deriv hProf (rsq x) * (2 * x μ))⟩

lemma dM_basicMap (x : Fin 3 → ℝ) (μ : Fin 3) : dM μ basicMap x = quatToMat (hedgeDQ μ x) := by
  rw [show basicMap = fun y => quatToMat (hedgeQ y) from rfl,
    dM_quatToMat (Q := hedgeQ) (contDiff_cProf.comp contDiff_rsq) (contDiff_hedge_im 0) (contDiff_hedge_im 1)
      (contDiff_hedge_im 2)]
  simp only [hedgeQ]
  rw [pd3_comp_rsq contDiff_cProf, pd3_mul_comp_rsq contDiff_hProf, pd3_mul_comp_rsq contDiff_hProf,
    pd3_mul_comp_rsq contDiff_hProf]
  rfl

/-- The polynomial identity behind the winding density of the hedgehog. -/
lemma hedge_cubic_identity (x0 x1 x2 c h c' h' : ℝ) (hC : c ^ 2 + (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * h ^ 2 = 1)
    (hE : 2 * c * c' + h ^ 2 + 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) * h * h' = 0) :
    let q : ℍ[ℝ] := ⟨c, x0 * h, x1 * h, x2 * h⟩
    let x : Fin 3 → ℝ := ![x0, x1, x2]
    let d : Fin 3 → ℍ[ℝ] := fun μ => ⟨c' * (2 * x μ),
      (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) 0 * h + x0 * (h' * (2 * x μ)),
      (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) 1 * h + x1 * (h' * (2 * x μ)),
      (Pi.single μ (1 : ℝ) : Fin 3 → ℝ) 2 * h + x2 * (h' * (2 * x μ))⟩
    let a : Fin 3 → ℍ[ℝ] := fun μ => star q * d μ
    2 * ((a 0 * a 1 * a 2).re + (a 1 * a 2 * a 0).re + (a 2 * a 0 * a 1).re - (a 0 * a 2 * a 1).re -
        (a 2 * a 1 * a 0).re - (a 1 * a 0 * a 2).re) = 24 * c' * h := by
  intro q x d a
  simp only [a, d, q, x, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Pi.single_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
  norm_num
  linear_combination (-12 * c * h * (c ^ 2 + h ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2))) * hE +
    (24 * c' * h * (c ^ 2 + h ^ 2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) + 1)) * hC


/-- **The winding density of the hedgehog**: `w(g)(x) = c'(|x|²) h(|x|²) / π²`. -/
theorem windingDensity_basicMap (x : Fin 3 → ℝ) :
    windingDensity basicMap basicInv x = ((deriv cProf (rsq x) * hProf (rsq x) / π ^ 2 : ℝ) : ℂ) := by
  have hq : ∀ μ, basicInv x * dM μ basicMap x = quatToMat (star (hedgeQ x) * hedgeDQ μ x) := fun μ => by
    rw [dM_basicMap, basicInv, map_mul]
  unfold windingDensity
  simp only [hq]
  rw [cubic_quatToMat]
  have key := hedge_cubic_identity (x 0) (x 1) (x 2) (cProf (rsq x)) (hProf (rsq x)) (deriv cProf (rsq x))
    (deriv hProf (rsq x)) (cProf_sq_add (rsq x)) (by simpa [rsq] using cProf_constraint_deriv (rsq x))
  have key2 : 2 * (
      ((star (hedgeQ x) * hedgeDQ 0 x) * (star (hedgeQ x) * hedgeDQ 1 x) *
        (star (hedgeQ x) * hedgeDQ 2 x)).re
      + ((star (hedgeQ x) * hedgeDQ 1 x) * (star (hedgeQ x) * hedgeDQ 2 x) *
        (star (hedgeQ x) * hedgeDQ 0 x)).re
      + ((star (hedgeQ x) * hedgeDQ 2 x) * (star (hedgeQ x) * hedgeDQ 0 x) *
        (star (hedgeQ x) * hedgeDQ 1 x)).re
      - ((star (hedgeQ x) * hedgeDQ 0 x) * (star (hedgeQ x) * hedgeDQ 2 x) *
        (star (hedgeQ x) * hedgeDQ 1 x)).re
      - ((star (hedgeQ x) * hedgeDQ 2 x) * (star (hedgeQ x) * hedgeDQ 1 x) *
        (star (hedgeQ x) * hedgeDQ 0 x)).re
      - ((star (hedgeQ x) * hedgeDQ 1 x) * (star (hedgeQ x) * hedgeDQ 0 x) *
        (star (hedgeQ x) * hedgeDQ 2 x)).re) =
      24 * deriv cProf (rsq x) * hProf (rsq x) := key
  rw [key2]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- **The hedgehog is `1` outside a ball**: `g(x) = 1` for `‖x‖ > 2`. -/
theorem basicMap_eq_one {x : Fin 3 → ℝ} (hx : x ∉ Metric.closedBall 0 2) : basicMap x = 1 := by
  have h2 : 2 ≤ rsq x := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    obtain ⟨i, hi⟩ : ∃ i, 2 < |x i| := by
      by_contra h
      simp only [not_exists, not_lt] at h
      exact absurd hx (not_lt.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
        simpa [Real.norm_eq_abs] using h i))
    have hi2 : 4 < x i ^ 2 := by nlinarith [abs_nonneg (x i), sq_abs (x i)]
    unfold rsq
    fin_cases i <;> simp at hi2 <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hq : hedgeQ x = 1 := by
    ext <;> simp [hedgeQ, cProf_of_ge h2, hProf_of_ge h2]
  rw [basicMap, hq, map_one]


/-! ## The winding number -/

/-- **Polar coordinates** for a function of `|x|²` on `ℝ³`: `∫ G(|x|²) = 4π ∫₀^∞ r² G(r²) dr`. -/
lemma integral_rsq_eq (G : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, G (rsq x) = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * G (r ^ 2) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [← hmp.integral_comp' (fun x => G (rsq x))]
  have hn : ∀ y : EuclideanSpace ℝ (Fin 3), rsq ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm y) = ‖y‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [rsq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [hn]
  rw [integral_fun_norm_addHaar volume (fun r => G (r ^ 2)), finrank_euclideanSpace_fin]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = 4 / 3 * π := by
    rw [measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hg : Real.Gamma (3 / 2 + 1) = 3 / 4 * √π := by
      rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hs : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hs0 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [hg, show √π ^ 3 = √π ^ 2 * √π by ring, hs]
    field_simp
  rw [hvol]
  simp only [nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

/-- The profile along a ray, `Φ(r) = F(r²)`. -/
lemma hasDerivAt_profile_sq (r : ℝ) :
    HasDerivAt (fun t => profile (t ^ 2)) (deriv profile (r ^ 2) * (2 * r)) r := by
  have h := (contDiff_profile.differentiable (by simp) (r ^ 2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)
  simpa [Function.comp_def, mul_comm] using h

/-- The antiderivative `−(1/2π²)(Φ/2 − sin(2Φ)/4)` of the radial integrand. -/
def radialPrim (r : ℝ) : ℝ := -(1 / (2 * π ^ 2)) * (profile (r ^ 2) / 2 - Real.sin (2 * profile (r ^ 2)) / 4)

lemma hasDerivAt_radialPrim {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt radialPrim (r ^ 2 * (deriv cProf (r ^ 2) * hProf (r ^ 2) / π ^ 2)) r := by
  have hΦ := hasDerivAt_profile_sq r
  have h := ((hΦ.div_const 2).sub (((hΦ.const_mul 2).sin).div_const 4)).const_mul (-(1 / (2 * π ^ 2)))
  refine h.congr_deriv ?_
  rw [deriv_cProf, hProf, Real.sqrt_sq hr]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0; simp
  · have hc : Real.cos (2 * profile (r ^ 2)) = 1 - 2 * Real.sin (profile (r ^ 2)) ^ 2 := by
      rw [Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq (profile (r ^ 2))
    rw [hc]
    field_simp
    ring

/-- **The radial integral**: `∫₀^∞ r² c'(r²) h(r²) / π² dr = 1/(4π)`. -/
lemma radial_integral :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv cProf (r ^ 2) * hProf (r ^ 2) / π ^ 2) = 1 / (4 * π) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 2 ⊆ Ioi 0)
    fun r hr => by
      have h2 : 2 < r := by simpa using hr
      rw [hProf_of_ge (by nlinarith)]; simp,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hcont : Continuous fun r : ℝ => r ^ 2 * (deriv cProf (r ^ 2) * hProf (r ^ 2) / π ^ 2) :=
    (continuous_pow 2).mul ((((contDiff_cProf.continuous_deriv (by simp)).comp (continuous_pow 2)).mul
      (contDiff_hProf.continuous.comp (continuous_pow 2))).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := radialPrim)
    (fun r hr => hasDerivAt_radialPrim (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hr; exact hr.1)) (hcont.intervalIntegrable _ _)]
  have h4 : profile ((2 : ℝ) ^ 2) = 0 := profile_of_ge (by norm_num)
  have h0 : profile ((0 : ℝ) ^ 2) = π := profile_of_le (by norm_num)
  simp only [radialPrim, h4, h0]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp [Real.sin_two_pi]
  field_simp
  ring

/-- **The basic gauge transformation has winding number one**: `∫_{ℝ³} w(g) = 1`. -/
theorem integral_windingDensity_basicMap : ∫ x, windingDensity basicMap basicInv x = 1 := by
  simp only [windingDensity_basicMap]
  rw [integral_complex_ofReal, integral_rsq_eq (fun s => deriv cProf s * hProf s / π ^ 2), radial_integral]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- **Under the basic gauge transformation the Chern–Simons action changes by `−8π²κ`** (for every smooth `A` of
compact support): `chernSimons_gaugeTr` with `N = 1`. -/
theorem chernSimons_gaugeTr_basicMap {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ μ, MatSmooth fun y => A y μ) (hAc : ∀ μ i j, HasCompactSupport fun y => A y μ i j) (κ : ℝ) :
    chernSimons κ (gaugeTr A basicMap basicInv) = chernSimons κ A - 8 * (π : ℂ) ^ 2 * κ := by
  rw [chernSimons_gaugeTr hA hAc matSmooth_basicMap matSmooth_basicInv basicInv_mul basicMap_mul
    (isCompact_closedBall 0 2) (fun x hx => basicMap_eq_one hx) κ, integral_windingDensity_basicMap, mul_one]

end Lightlike.Gauge.ChernSimons
