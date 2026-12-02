import Lightlike.GR.PenroseTransform

/-!
# A twistor function of the wrong homogeneity gives a section-dependent integral

The Penrose transform of a twistor function `f` is the contour integral `∮ ⟨λ dλ⟩ f(μ(x, λ), λ)` along a section
`λ(z)` of the line of `x` (`penroseScalar`, helicity `0`). Rescaling the section, `λ ↦ s λ` with `s` nonvanishing on
the contour, keeps its points in projective twistor space but multiplies the integrand by `s ^ (d + 2)` when `f` has
homogeneity `d` (`penroseScalar_integrand_rescale`). So only for `d = −2` is the integral a function of `x` alone
(`penroseScalar_rescale`); for any other degree it depends on the section and defines no field.

This file gives one witness. The function `f(μ, λ) = 1/λ₀` is homogeneous of degree `−1` (`wrongDegreeF_homog`).
Along the affine section `λ(z) = (1, z)` over the unit circle its transform is `0` at every `x`
(`penroseScalar_wrongDegree_affine`); along the rescaled section `z⁻¹ (1, z) = (1/z, 1)`, the same points of the
line, it is `−2πi` (`penroseScalar_wrongDegree_rescaled`). So the two integrals differ
(`penroseScalar_wrongDegree_ne`). Control: the degree `−2` function `1/λ₀²` gives the same integral along both
sections (`penroseScalar_rightDegree_eq`).

**Convention.** The degree is stated as in `PenroseTransform.lean`, Adamo's: a field of helicity `h` (Adamo (3.15))
comes from `f` of homogeneity `2h − 2`. The milestone's `−2h − 2` is Penrose's convention, with the opposite sign of
helicity; at helicity `0` both give `−2`, so the degree `−1` of the witness is wrong in either convention.
-/

open MeasureTheory Metric Set Complex

noncomputable section

namespace Lightlike.Spinor

/-- The twistor function `f(μ, λ) = 1/λ₀`, homogeneous of degree `−1`. -/
def wrongDegreeF (p : TwistorPair) : ℂ := (p.2 0)⁻¹

/-- `1/λ₀` is homogeneous of degree `−1`. -/
lemma wrongDegreeF_homog (r : ℂ) (p : TwistorPair) :
    wrongDegreeF (r • p) = r ^ (-1 : ℤ) * wrongDegreeF p := by
  simp [wrongDegreeF]; ring

/-- The rescaled section `λ(z) = z⁻¹ (1, z) = (1/z, 1)`: on the unit circle, the same points of the line as the
affine section. -/
def rescaledSection (z : ℂ) : Fin 2 → ℂ := z⁻¹ • affineSection z

/-- The contour integral of a constant over the unit circle vanishes. -/
lemma circleIntegral_neg_one : (∮ _z in C(0, 1), (-1 : ℂ)) = 0 := by
  have h := circleIntegral.integral_sub_zpow_of_ne (show (0 : ℤ) ≠ -1 by norm_num) (0 : ℂ) 0 1
  simp only [zpow_zero] at h
  have e : (fun _ : ℂ => (-1 : ℂ)) = fun z => (-1) * (fun _ : ℂ => (1 : ℂ)) z := by funext; ring
  rw [e, circleIntegral.integral_const_mul, h, mul_zero]

/-- **Along the affine section, the transform of `1/λ₀` is `0`.** -/
theorem penroseScalar_wrongDegree_affine (x : SpinorCoord) :
    penroseScalar wrongDegreeF affineSection 0 1 x = 0 := by
  unfold penroseScalar
  have h : ∀ z, angle (affineSection z) (deriv affineSection z) * wrongDegreeF (twistorPt affineSection x z) =
      -1 := fun z => by
    rw [angle_affineSection, twistorPt_affineSection]; simp [wrongDegreeF]
  simp only [h]
  exact circleIntegral_neg_one

/-- **Along the rescaled section, the transform of `1/λ₀` is `−2πi`.** -/
theorem penroseScalar_wrongDegree_rescaled (x : SpinorCoord) :
    penroseScalar wrongDegreeF rescaledSection 0 1 x = -(2 * Real.pi * I) := by
  have hrs : rescaledSection = fun z => (fun w : ℂ => w⁻¹) z • affineSection z := rfl
  unfold penroseScalar
  rw [hrs]
  have h : ∀ z ∈ sphere (0 : ℂ) 1,
      angle ((fun z => (fun w : ℂ => w⁻¹) z • affineSection z) z)
          (deriv (fun z => (fun w : ℂ => w⁻¹) z • affineSection z) z) *
        wrongDegreeF (twistorPt (fun z => (fun w : ℂ => w⁻¹) z • affineSection z) x z) = (-1) * (z - 0)⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [penroseScalar_integrand_rescale (d := -1) (fun r p _ => wrongDegreeF_homog r p)
      (s := fun w : ℂ => w⁻¹) (inv_ne_zero hz0) (differentiableAt_inv hz0)
      (hasDerivAt_affineSection z).differentiableAt x]
    rw [angle_affineSection, twistorPt_affineSection]
    simp [wrongDegreeF]
  rw [circleIntegral.integral_congr zero_le_one h, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (by simp : (0 : ℂ) ∈ ball 0 1)]
  ring

/-- **The transform of a function of the wrong degree depends on the section**: `1/λ₀` (degree `−1`, where
helicity `0` needs `−2`) gives different integrals along two sections with the same points, so it defines no
field. -/
theorem penroseScalar_wrongDegree_ne (x : SpinorCoord) :
    penroseScalar wrongDegreeF rescaledSection 0 1 x ≠ penroseScalar wrongDegreeF affineSection 0 1 x := by
  rw [penroseScalar_wrongDegree_rescaled, penroseScalar_wrongDegree_affine, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero

/-- **Control: the right degree gives the same integral.** The function `1/λ₀²`, homogeneous of degree `−2`, has
the same transform along the affine and the rescaled section (`penroseScalar_rescale`). -/
theorem penroseScalar_rightDegree_eq :
    penroseScalar (fun p : TwistorPair => (p.2 0 ^ 2)⁻¹) rescaledSection 0 1 =
      penroseScalar (fun p : TwistorPair => (p.2 0 ^ 2)⁻¹) affineSection 0 1 := by
  have hrs : rescaledSection = fun z => (fun w : ℂ => w⁻¹) z • affineSection z := rfl
  rw [hrs]
  refine penroseScalar_rescale (fun r p hr => ?_) zero_le_one (fun z hz => ?_) (fun z hz => ?_)
    (fun z _ => (hasDerivAt_affineSection z).differentiableAt)
  · simp [mul_pow, zpow_neg, zpow_ofNat]; ring
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact inv_ne_zero hz0
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    exact differentiableAt_inv hz0

end Lightlike.Spinor
