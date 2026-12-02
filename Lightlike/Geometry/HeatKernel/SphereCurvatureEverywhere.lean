import Mathlib
import Lightlike.Geometry.HeatKernel.StereoCurvature

/-!
# The scalar curvature of the round 2-sphere is `2` at every point of the stereographic chart

`scalarCurvature_stereo` evaluates the scalar curvature of the round unit sphere at the origin of the stereographic
chart only, where the conformal factor `f = 4/(1 + |y|²)²` has a critical point. Here the derivative of the Christoffel
symbols of `f · δ` is computed at a general point (`pd_christoffel_conf_gen`), and for the round 2-sphere the scalar
curvature is `2` at every point of the chart (`scalarCurvature_stereo_two_everywhere`).
-/

open Lightlike Matrix
open scoped ContDiff

noncomputable section

namespace Lightlike.HeatKernel

variable {n : ℕ}

lemma pd_inv_two_mul {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ y, f y ≠ 0) (μ : Fin n)
    (x : Fin n → ℝ) : pd μ (fun y => 1 / (2 * f y)) x = -(pd μ f x) / (2 * f x ^ 2) := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) x := ((hf.differentiable (by simp)) x).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-1 / (2 * f x ^ 2)) (f x) := by
    have h := ((hasDerivAt_id (f x)).const_mul 2).inv (mul_ne_zero two_ne_zero (hpos x))
    convert h using 1
    · funext t; simp
    · simp only [id]; field_simp
  have hc := hg.comp_hasFDerivAt x hfd
  have hF : (fun y => 1 / (2 * f y)) = (fun t : ℝ => 1 / (2 * t)) ∘ f := rfl
  unfold pd
  rw [hF, hc.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- **The derivative of the Christoffel symbols of `f · δ` at any point.** -/
lemma pd_christoffel_conf_gen {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ y, f y ≠ 0)
    (x : Fin n → ℝ) (μ ρ ν σ : Fin n) :
    pd μ (christoffel (confMetric f) ρ ν σ) x =
      (-(pd μ f x) / (2 * f x ^ 2)) *
        ((if ρ = σ then pd ν f x else 0) + (if ρ = ν then pd σ f x else 0) - (if ν = σ then pd ρ f x else 0)) +
      (1 / (2 * f x)) *
        ((if ρ = σ then pd μ (pd ν f) x else 0) + (if ρ = ν then pd μ (pd σ f) x else 0) -
          (if ν = σ then pd μ (pd ρ f) x else 0)) := by
  have hfun : christoffel (confMetric f) ρ ν σ = fun y => (1 / (2 * f y)) *
      ((if ρ = σ then pd ν f y else 0) + (if ρ = ν then pd σ f y else 0) -
        (if ν = σ then pd ρ f y else 0)) :=
    funext fun y => christoffel_conf f y (hpos y) ρ ν σ
  have hd : ∀ a, DifferentiableAt ℝ (pd a f) x := fun a =>
    ((contDiff_pd hf a).differentiable (by simp)).differentiableAt
  have hfd : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hu : DifferentiableAt ℝ (fun y => 1 / (2 * f y)) x := by
    have : (fun y => 1 / (2 * f y)) = Inv.inv ∘ (fun y => 2 * f y) := by
      funext y; simp
    rw [this]
    exact (differentiableAt_inv (mul_ne_zero two_ne_zero (hpos x))).comp x (hfd.const_mul 2)
  have h1 := diff_ite (ρ = σ) _ x (hd ν)
  have h2 := diff_ite (ρ = ν) _ x (hd σ)
  have h3 := diff_ite (ν = σ) _ x (hd ρ)
  have h12 : DifferentiableAt ℝ (fun y => (if ρ = σ then pd ν f y else 0) +
      (if ρ = ν then pd σ f y else 0)) x := h1.add h2
  have h123 : DifferentiableAt ℝ (fun y => (if ρ = σ then pd ν f y else 0) +
      (if ρ = ν then pd σ f y else 0) - (if ν = σ then pd ρ f y else 0)) x := h12.sub h3
  rw [hfun, pd_mul μ hu h123, pd_sub μ h12 h3, pd_add μ h1 h2, pd_ite, pd_ite, pd_ite,
    pd_inv_two_mul hf hpos μ x]
  ring

/-- **The scalar curvature of `f · δ` in dimension 2 at any point**: `R = (|∇f|² - f Δf) / f³`. -/
theorem scalarCurvature_conf_two {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ y, f y ≠ 0)
    (x : Fin 2 → ℝ) (hsym : pd 0 (pd 1 f) x = pd 1 (pd 0 f) x) :
    scalarCurvature (confMetric f) x =
      (pd 0 f x ^ 2 + pd 1 f x ^ 2 - f x * (pd 0 (pd 0 f) x + pd 1 (pd 1 f) x)) / f x ^ 3 := by
  have hx := hpos x
  unfold scalarCurvature ricci riemann
  rw [confMetric_inv f x hx]
  simp only [pd_christoffel_conf_gen hf hpos, christoffel_conf f x hx, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue]
  simp only [show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte]
  rw [hsym]
  field_simp
  ring

lemma pd_inv_stereoQ_cube (a : Fin n) (y : Fin n → ℝ) :
    pd a (fun y => 1 / stereoQ n y ^ 3) y = -6 * y a / stereoQ n y ^ 4 := by
  have ht : stereoQ n y ≠ 0 := (stereoQ_pos y).ne'
  have hg : HasDerivAt (fun t : ℝ => 1 / t ^ 3) (-3 / (stereoQ n y) ^ 4) (stereoQ n y) := by
    have h := (hasDerivAt_pow 3 (stereoQ n y)).inv (pow_ne_zero 3 ht)
    convert h using 1
    · funext t; simp
    · field_simp
      ring
  have hq : HasFDerivAt (stereoQ n) (fderiv ℝ (stereoQ n) y) y :=
    ((contDiff_stereoQ.differentiable (by simp)) y).hasFDerivAt
  have hc := hg.comp_hasFDerivAt y hq
  have hF : (fun y => 1 / stereoQ n y ^ 3) = (fun t : ℝ => 1 / t ^ 3) ∘ stereoQ n := rfl
  have := pd_stereoQ a y
  unfold pd at this ⊢
  rw [hF, hc.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, this]
  field_simp
  ring

/-- The second derivatives of the conformal factor `4/(1 + |y|²)²` at any point. -/
lemma hess_stereoF_gen (a b : Fin n) (y : Fin n → ℝ) :
    pd a (pd b (stereoF n)) y =
      (if a = b then -16 / stereoQ n y ^ 3 else 0) + 96 * y a * y b / stereoQ n y ^ 4 := by
  have hfun : pd b (stereoF n) = fun y => (-16 * y b) * (1 / stereoQ n y ^ 3) :=
    funext (pd_stereoF b)
  have hA : DifferentiableAt ℝ (fun y : Fin n → ℝ => -16 * y b) y := by fun_prop
  have hB : DifferentiableAt ℝ (fun y : Fin n → ℝ => 1 / stereoQ n y ^ 3) y :=
    ((contDiff_const.div (contDiff_stereoQ.pow 3)
      (fun y => pow_ne_zero 3 (stereoQ_pos y).ne')).differentiable (by simp)) y
  have hA' : pd a (fun y : Fin n → ℝ => -16 * y b) y = if a = b then -16 else 0 := by
    have := pd_coord a b y
    unfold pd at this ⊢
    rw [fderiv_const_mul (by fun_prop), _root_.smul_apply, this]
    by_cases h : a = b <;> simp [h]
  have hq := (stereoQ_pos (n := n) y).ne'
  rw [hfun, pd_mul a hA hB, hA', pd_inv_stereoQ_cube]
  by_cases h : a = b
  · subst h; simp; field_simp; ring
  · simp [h]; field_simp; ring

/-- **The round 2-sphere has scalar curvature `2` at every point of the stereographic chart.** -/
theorem scalarCurvature_stereo_two_everywhere (y : Fin 2 → ℝ) :
    scalarCurvature (confMetric (stereoF 2)) y = 2 := by
  have hsym : pd 0 (pd 1 (stereoF 2)) y = pd 1 (pd 0 (stereoF 2)) y := by
    rw [hess_stereoF_gen, hess_stereoF_gen]; simp; ring
  rw [scalarCurvature_conf_two contDiff_stereoF stereoF_pos y hsym, hess_stereoF_gen, hess_stereoF_gen,
    pd_stereoF, pd_stereoF]
  have hq : stereoQ 2 y = 1 + y 0 ^ 2 + y 1 ^ 2 := by simp [stereoQ, Fin.sum_univ_two]; ring
  have hf : stereoF 2 y = 4 / stereoQ 2 y ^ 2 := rfl
  have hpos := stereoQ_pos (n := 2) y
  rw [hf]
  simp only [↓reduceIte]
  field_simp
  rw [hq]
  ring

end Lightlike.HeatKernel
