import Lightlike.Gauge.ChernSimons.TraceForms

/-!
# The Chern–Simons density on `ℝ³` and its gauge transformation

For a smooth matrix-valued 1-form `A_μ(x) ∈ gl(k, ℂ)` on `ℝ³` the Chern–Simons density is
`L(A) = ε^{μνρ} tr(A_μ ∂_ν A_ρ + (2/3) A_μ A_ν A_ρ)` (`csDensity`, Dunne, arXiv:hep-th/9902115, (55)), and the
Chern–Simons functional is `κ ∫ L(A)` (`chernSimons`). A smooth gauge transformation `g` with smooth inverse `h`
acts by `A_μ ↦ h A_μ g + h ∂_μ g` (`gaugeTr`, Dunne (57) with `g⁻¹ = h`).

**Dunne's (58)** (`csDensity_gaugeTr`): `L(A^g) = L(A) − ε^{μνρ} ∂_μ tr(∂_ν g g⁻¹ A_ρ) − 8π² w(g)` with the winding
number density `w(g) = (1/24π²) ε^{μνρ} tr(g⁻¹∂_μ g g⁻¹∂_ν g g⁻¹∂_ρ g)` (`windingDensity`, Dunne (59)), for every
smooth `g` with smooth inverse: a pointwise identity with no boundary condition. The proof computes the derivatives
(`dM_mul`, the derivative of the inverse `dM_inv`, the symmetry of second derivatives `dM_comm`) and reduces to the
matrix identity `csForm_gauge`.

Numerical check before the proof (SymPy, 2×2 polynomial fields, `g = 1 +` polynomial, at a rational point): the
residual of (58) is exactly `0`, and with the wrong sign of the total-derivative term it is `−5.97`.

**Representation.** The gauge transformation is a pair of smooth maps `g, h : ℝ³ → gl(k, ℂ)` with `h g = g h = 1`,
i.e. a smooth map into `GL(k, ℂ)` together with its (smooth) inverse.
-/

open Matrix MeasureTheory
open scoped ContDiff Real

noncomputable section

namespace Lightlike.Gauge.ChernSimons

variable {k : ℕ}

/-- The derivative `∂_μ f` of a complex function on `ℝ³`. -/
def dC (μ : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ := fderiv ℝ f x (Pi.single μ 1)

/-- The entrywise derivative `∂_μ M` of a matrix-valued function on `ℝ³`. -/
def dM (μ : Fin 3) (M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ) (x : Fin 3 → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => dC μ (fun y => M y i j) x

/-- A matrix-valued function with smooth entries. -/
def MatSmooth (M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ) : Prop := ∀ i j, ContDiff ℝ ∞ (fun y => M y i j)

lemma MatSmooth.add {M N : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (hN : MatSmooth N) :
    MatSmooth (fun y => M y + N y) := fun i j => by simp only [Matrix.add_apply]; exact (hM i j).add (hN i j)

lemma MatSmooth.mul {M N : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (hN : MatSmooth N) :
    MatSmooth (fun y => M y * N y) := fun i j => by
  simp only [Matrix.mul_apply]; exact ContDiff.sum fun l _ => (hM i l).mul (hN l j)

lemma contDiff_dC {f : (Fin 3 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (μ : Fin 3) : ContDiff ℝ ∞ (dC μ f) := by
  unfold dC
  exact (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma MatSmooth.dM {M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (μ : Fin 3) :
    MatSmooth (fun y => dM μ M y) := fun i j => by
  exact contDiff_dC (hM i j) μ

lemma MatSmooth.diff {M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (x : Fin 3 → ℝ) (i j : Fin k) :
    DifferentiableAt ℝ (fun y => M y i j) x := ((hM i j).differentiable (by simp)) x

lemma dC_add {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (μ : Fin 3) : dC μ (fun y => f y + g y) x = dC μ f x + dC μ g x := by
  simp only [dC, fderiv_fun_add hf hg, _root_.add_apply]

lemma dC_mul {f g : (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (μ : Fin 3) : dC μ (fun y => f y * g y) x = dC μ f x * g x + f x * dC μ g x := by
  simp only [dC, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]
  ring

lemma dC_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → ℂ} {x : Fin 3 → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (μ : Fin 3) :
    dC μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dC μ (f i) x := by
  simp only [dC, fderiv_fun_sum hf, _root_.sum_apply]

lemma dC_const (c : ℂ) (x : Fin 3 → ℝ) (μ : Fin 3) : dC μ (fun _ => c) x = 0 := by
  simp [dC]

/-- **The product rule** for matrix-valued functions. -/
lemma dM_mul {M N : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (hN : MatSmooth N)
    (x : Fin 3 → ℝ) (μ : Fin 3) : dM μ (fun y => M y * N y) x = dM μ M x * N x + M x * dM μ N x := by
  ext i j
  simp only [dM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [dC_sum (f := fun l y => M y i l * N y l j) _ fun l _ => (hM.diff x i l).mul (hN.diff x l j),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => dC_mul (hM.diff x i l) (hN.diff x l j) μ

lemma dM_add {M N : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (hN : MatSmooth N)
    (x : Fin 3 → ℝ) (μ : Fin 3) : dM μ (fun y => M y + N y) x = dM μ M x + dM μ N x := by
  ext i j
  simp only [dM, Matrix.of_apply, Matrix.add_apply]
  exact dC_add (hM.diff x i j) (hN.diff x i j) μ

/-- **The derivative of the inverse**: `∂_μ h = −h ∂_μ g h` for `h g = g h = 1`. -/
lemma dM_inv {g h : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hg : MatSmooth g) (hh : MatSmooth h)
    (hl : ∀ y, h y * g y = 1) (hr : ∀ y, g y * h y = 1) (x : Fin 3 → ℝ) (μ : Fin 3) :
    dM μ h x = -(h x * dM μ g x * h x) := by
  have h0 : dM μ (fun y => h y * g y) x = 0 := by
    simp only [hl]; ext i j; simp [dM, dC_const]
  rw [dM_mul hh hg] at h0
  have := congrArg (· * h x) h0
  simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hr, Matrix.mul_one] at this
  rw [← sub_eq_zero, sub_neg_eq_add, ← this, Matrix.mul_assoc]

/-- **Second derivatives commute.** -/
lemma dM_comm {g : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hg : MatSmooth g) (x : Fin 3 → ℝ) (μ ν : Fin 3) :
    dM μ (fun y => dM ν g y) x = dM ν (fun y => dM μ g y) x := by
  ext i j
  simp only [dM, Matrix.of_apply, dC]
  have hd : ∀ (w : Fin 3 → ℝ), fderiv ℝ (fun y => fderiv ℝ (fun z => g z i j) y w) x =
      (fderiv ℝ (fderiv ℝ (fun z => g z i j)) x).flip w := fun w => by
    rw [fderiv_clm_apply (((hg i j).fderiv_right (m := ∞) le_rfl).differentiable (by simp) x)
      (differentiableAt_const w)]
    simp
  rw [hd, hd, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact ((hg i j).contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- The derivative of a trace. -/
lemma dC_trace {M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) (x : Fin 3 → ℝ) (μ : Fin 3) :
    dC μ (fun y => trace (M y)) x = trace (dM μ M x) := by
  simp only [Matrix.trace, Matrix.diag, dM, Matrix.of_apply]
  exact dC_sum (f := fun i y => M y i i) _ (fun i _ => hM.diff x i i) μ

/-! ## The Chern–Simons density -/

/-- **The Chern–Simons density** `ε^{μνρ} tr(A_μ ∂_ν A_ρ + (2/3) A_μ A_ν A_ρ)` (Dunne (55)). -/
def csDensity (A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ) (x : Fin 3 → ℝ) : ℂ :=
  csForm (A x) (fun ν ρ => dM ν (fun y => A y ρ) x)

/-- **The Chern–Simons functional** `κ ∫_{ℝ³} ε^{μνρ} tr(A_μ ∂_ν A_ρ + (2/3) A_μ A_ν A_ρ)`. -/
def chernSimons (κ : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ) : ℂ := κ * ∫ x, csDensity A x

/-- **The gauge transformation** `A_μ ↦ g⁻¹ A_μ g + g⁻¹ ∂_μ g` (Dunne (57)), with `h = g⁻¹`. -/
def gaugeTr (A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ) (g h : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ)
    (x : Fin 3 → ℝ) (μ : Fin 3) : Matrix (Fin k) (Fin k) ℂ :=
  h x * A x μ * g x + h x * dM μ g x

/-- **The winding number density** `w(g) = (1/24π²) ε^{μνρ} tr(g⁻¹∂_μ g g⁻¹∂_ν g g⁻¹∂_ρ g)` (Dunne (59)). -/
def windingDensity (g h : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ) (x : Fin 3 → ℝ) : ℂ :=
  1 / (24 * (π : ℂ) ^ 2) * cubic (fun μ => h x * dM μ g x) (fun μ => h x * dM μ g x) (fun μ => h x * dM μ g x)

/-- The derivative of a gauge-transformed field. -/
lemma dM_gaugeTr {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ} {g h : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ}
    (hA : ∀ μ, MatSmooth fun y => A y μ) (hg : MatSmooth g) (hh : MatSmooth h) (hl : ∀ y, h y * g y = 1)
    (hr : ∀ y, g y * h y = 1) (x : Fin 3 → ℝ) (ν ρ : Fin 3) :
    dM ν (fun y => gaugeTr A g h y ρ) x =
      -(h x * dM ν g x * h x * A x ρ * g x) + h x * dM ν (fun y => A y ρ) x * g x + h x * A x ρ * dM ν g x -
        h x * dM ν g x * h x * dM ρ g x + h x * dM ν (fun y => dM ρ g y) x := by
  unfold gaugeTr
  rw [dM_add ((hh.mul (hA ρ)).mul hg) (hh.mul (hg.dM ρ)), dM_mul (hh.mul (hA ρ)) hg, dM_mul hh (hA ρ),
    dM_mul hh (hg.dM ρ), dM_inv hg hh hl hr]
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **Dunne's (58)**: for a smooth gauge field `A` and a smooth gauge transformation `g` with smooth inverse `h`,
`L(A^g) = L(A) − ε^{μνρ} ∂_μ tr(∂_ν g g⁻¹ A_ρ) − 8π² w(g)`, at every point of `ℝ³`. -/
theorem csDensity_gaugeTr {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ}
    {g h : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hA : ∀ μ, MatSmooth fun y => A y μ) (hg : MatSmooth g)
    (hh : MatSmooth h) (hl : ∀ y, h y * g y = 1) (hr : ∀ y, g y * h y = 1) (x : Fin 3 → ℝ) :
    csDensity (gaugeTr A g h) x = csDensity A x -
      epsSum (fun μ ν ρ => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x) -
        8 * (π : ℂ) ^ 2 * windingDensity g h x := by
  have htot : ∀ μ ν ρ, dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x =
      trace (dM μ (fun y => dM ν g y) x * h x * A x ρ - dM ν g x * h x * dM μ g x * h x * A x ρ +
        dM ν g x * h x * dM μ (fun y => A y ρ) x) := fun μ ν ρ => by
    rw [dC_trace (((hg.dM ν).mul hh).mul (hA ρ)), dM_mul ((hg.dM ν).mul hh) (hA ρ), dM_mul (hg.dM ν) hh,
      dM_inv hg hh hl hr]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  simp only [htot]
  unfold csDensity windingDensity
  simp only [show (fun μ => gaugeTr A g h x μ) = fun μ => h x * A x μ * g x + h x * dM μ g x from rfl]
  have hdg : (fun ν ρ => dM ν (fun y => gaugeTr A g h y ρ) x) = fun ν ρ =>
      -(h x * dM ν g x * h x * A x ρ * g x) + h x * dM ν (fun y => A y ρ) x * g x + h x * A x ρ * dM ν g x -
        h x * dM ν g x * h x * dM ρ g x + h x * dM ν (fun y => dM ρ g y) x := by
    funext ν ρ; exact dM_gaugeTr hA hg hh hl hr x ν ρ
  rw [hdg, csForm_gauge (A x) (fun ν ρ => dM ν (fun y => A y ρ) x) (g x) (h x) (hl x) (hr x) (fun μ => dM μ g x)
      (fun μ ν => dM μ (fun y => dM ν g y) x) (fun μ ν => dM_comm hg x ν μ)]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring


/-! ## Trust check: the abelian case -/

lemma mul_comm_fin_one (X Y : Matrix (Fin 1) (Fin 1) ℂ) : X * Y = Y * X := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- **In the abelian case there is no winding term**: for `1 × 1` matrices the winding density vanishes, so the
Chern–Simons density changes only by the total derivative (Dunne §2.6: the new term is special to the nonabelian
case). -/
theorem windingDensity_abelian (g h : (Fin 3 → ℝ) → Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 3 → ℝ) :
    windingDensity g h x = 0 := by
  unfold windingDensity cubic
  rw [epsSum_eq_zero_of_symm23 _ fun μ ν ρ => by
    rw [Matrix.mul_assoc, mul_comm_fin_one (h x * dM ρ g x), ← Matrix.mul_assoc], mul_zero]

end Lightlike.Gauge.ChernSimons
