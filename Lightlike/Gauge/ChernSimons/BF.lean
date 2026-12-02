import Lightlike.Spacetime.VariationIntegral

/-!
# The field equations of BF theory

On an open set `U ⊆ ℝⁿ`, a gauge field is a matrix-valued 1-form `A_μ(x) ∈ 𝔤 ⊆ gl(k, ℝ)`, with curvature
`F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` (`curv`), and the `(n − 2)`-form `B` of BF theory enters through its dual
bivector density `B^{μν} = −B^{νμ} ∈ 𝔤`. The BF Lagrangian `tr(B ∧ F)` is then the density `Σ_{μν} tr(B^{μν} F_μν)`
(`bfDensity`). Here `𝔤` is a Lie subalgebra of matrices on which the trace pairing is nondegenerate
(`IsTraceLieAlg`: all of `gl(k)`, `so(k)`, …).

**The field equations** (`bf_critical_iff`, Baez, arXiv:gr-qc/9905087, §2): `(A, B)` is a critical point of the BF
action under compactly supported `𝔤`-valued variations of `A` and `B` iff `F = 0` and `d_A B = 0`, the latter in
the dual form `Σ_μ (∂_μ B^{μν} + [A_μ, B^{μν}]) = 0` (`covDiv`).
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace Lightlike.Gauge.BF

variable {n k : ℕ}

/-- The coordinate derivative `∂_μ M` of a matrix-valued function, entry by entry. -/
def pdM (μ : Fin n) (M : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => Lightlike.pd μ (fun y => M y i j) x

/-- The curvature `F_μν = ∂_μ A_ν − ∂_ν A_μ + A_μ A_ν − A_ν A_μ` of a matrix-valued 1-form. (The same formula as
`Canonical.gaugeCurv`, with the size of the matrices independent of the dimension.) -/
def curv (A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  pdM μ (fun y => A y ν) x - pdM ν (fun y => A y μ) x + A x μ * A x ν - A x ν * A x μ

/-- The covariant divergence `Σ_μ (∂_μ B^{μν} + [A_μ, B^{μν}])` of a bivector density: the dual form of `d_A B`. -/
def covDiv (A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) (ν : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ μ, (pdM μ (fun y => B y μ ν) x + (A x μ * B x μ ν - B x μ ν * A x μ))

/-- **The BF density** `Σ_{μν} tr(B^{μν} F_μν)`, the coordinate form of `tr(B ∧ F)`. -/
def bfDensity (A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ, ∑ ν, trace (B x μ ν * curv A x μ ν)

/-- **A matrix Lie algebra with a nondegenerate trace pairing**: a subspace of `gl(k, ℝ)` closed under commutators,
on which `(X, Y) ↦ tr(XY)` is nondegenerate. -/
structure IsTraceLieAlg (𝔤 : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) : Prop where
  bracket_mem : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤
  nondeg : ∀ X ∈ 𝔤, (∀ Y ∈ 𝔤, trace (X * Y) = 0) → X = 0

/-- **`(A, B)` is a critical point of the BF action on `U`**: for all smooth `𝔤`-valued variations `δA`, `δB` (with
`δB` antisymmetric) supported in a compact `T ⊆ U`, the derivative of `t ↦ ∫_T bfDensity(A + tδA, B + tδB)` at
`t = 0` vanishes. -/
def IsBFCritical (𝔤 : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ))
    (A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ (dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ),
    (∀ μ i j, ContDiff ℝ ∞ (fun y => dA y μ i j)) → (∀ μ ν i j, ContDiff ℝ ∞ (fun y => dB y μ ν i j)) →
    (∀ y μ, dA y μ ∈ 𝔤) → (∀ y μ ν, dB y μ ν ∈ 𝔤) → (∀ y μ ν, dB y ν μ = -dB y μ ν) →
    ∀ {T : Set (Fin n → ℝ)}, IsCompact T → T ⊆ U →
      (∀ μ i j, tsupport (fun y => dA y μ i j) ⊆ T) → (∀ μ ν i j, tsupport (fun y => dB y μ ν i j) ⊆ T) →
      HasDerivAt (fun t : ℝ => ∫ x in T, bfDensity (fun y μ => A y μ + t • dA y μ)
        (fun y μ ν => B y μ ν + t • dB y μ ν) x) 0 0

/-! ## The density along a variation -/

/-- The linear part of the curvature of `A + t δA`: `D_μ δA_ν − D_ν δA_μ`. -/
def curvVar (A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  pdM μ (fun y => dA y ν) x - pdM ν (fun y => dA y μ) x +
    (A x μ * dA x ν + dA x μ * A x ν - A x ν * dA x μ - dA x ν * A x μ)

lemma pdM_add_smul {M N : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (hN : ∀ i j, DifferentiableAt ℝ (fun y => N y i j) x)
    (t : ℝ) (μ : Fin n) : pdM μ (fun y => M y + t • N y) x = pdM μ M x + t • pdM μ N x := by
  ext i j
  simp only [pdM, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Lightlike.pd_add (hM i j) ((hN i j).const_mul t), Lightlike.pd_const_mul t (hN i j)]

/-- **The curvature of `A + t δA`**: `F + t (D_μ δA_ν − D_ν δA_μ) + t² [δA_μ, δA_ν]`. -/
lemma curv_add_smul {A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ}
    (hA : ∀ μ i j, DifferentiableAt ℝ (fun y => A y μ i j) x)
    (hdA : ∀ μ i j, DifferentiableAt ℝ (fun y => dA y μ i j) x) (t : ℝ) (μ ν : Fin n) :
    curv (fun y μ => A y μ + t • dA y μ) x μ ν =
      curv A x μ ν + t • curvVar A dA x μ ν + t ^ 2 • (dA x μ * dA x ν - dA x ν * dA x μ) := by
  unfold curv curvVar
  rw [pdM_add_smul (hA ν) (hdA ν), pdM_add_smul (hA μ) (hdA μ)]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  module

/-- The first variation of the BF density: `Σ tr(δB F) + tr(B (D_μ δA_ν − D_ν δA_μ))`. -/
def bfVar (A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (B dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ, ∑ ν, (trace (dB x μ ν * curv A x μ ν) + trace (B x μ ν * curvVar A dA x μ ν))

/-- The quadratic coefficient of the BF density along a variation. -/
def bfQuad (A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (B dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ, ∑ ν, (trace (dB x μ ν * curvVar A dA x μ ν) + trace (B x μ ν * (dA x μ * dA x ν - dA x ν * dA x μ)))

/-- The cubic coefficient of the BF density along a variation. -/
def bfCubic (dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ μ, ∑ ν, trace (dB x μ ν * (dA x μ * dA x ν - dA x ν * dA x μ))

/-- **The BF density along a variation is a cubic polynomial in `t`.** -/
lemma bfDensity_add_smul {A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (B dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) {x : Fin n → ℝ}
    (hA : ∀ μ i j, DifferentiableAt ℝ (fun y => A y μ i j) x)
    (hdA : ∀ μ i j, DifferentiableAt ℝ (fun y => dA y μ i j) x) (t : ℝ) :
    bfDensity (fun y μ => A y μ + t • dA y μ) (fun y μ ν => B y μ ν + t • dB y μ ν) x =
      bfDensity A B x + t * bfVar A dA B dB x + t ^ 2 * bfQuad A dA B dB x + t ^ 3 * bfCubic dA dB x := by
  unfold bfDensity bfVar bfQuad bfCubic
  simp only [curv_add_smul hA hdA t, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    trace_add, trace_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-! ## Continuity of the coefficients -/

/-- Entrywise continuity of a matrix-valued function on a set. -/
def MatCont (S : Set (Fin n → ℝ)) (M : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ i j, ContinuousOn (fun y => M y i j) S

lemma MatCont.add {S : Set (Fin n → ℝ)} {M N : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ} (hM : MatCont S M)
    (hN : MatCont S N) : MatCont S (fun y => M y + N y) := fun i j => by
  simp only [Matrix.add_apply]; exact (hM i j).add (hN i j)

lemma MatCont.sub {S : Set (Fin n → ℝ)} {M N : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ} (hM : MatCont S M)
    (hN : MatCont S N) : MatCont S (fun y => M y - N y) := fun i j => by
  simp only [Matrix.sub_apply]; exact (hM i j).sub (hN i j)

lemma MatCont.mul {S : Set (Fin n → ℝ)} {M N : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ} (hM : MatCont S M)
    (hN : MatCont S N) : MatCont S (fun y => M y * N y) := fun i j => by
  simp only [Matrix.mul_apply]; exact continuousOn_finsetSum _ fun l _ => (hM i l).mul (hN l j)

lemma MatCont.trace {S : Set (Fin n → ℝ)} {M : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ} (hM : MatCont S M) :
    ContinuousOn (fun y => Matrix.trace (M y)) S := by
  simp only [Matrix.trace, Matrix.diag]; exact continuousOn_finsetSum _ fun i _ => hM i i

lemma matCont_pdM {U : Set (Fin n → ℝ)} (hU : IsOpen U) {M : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U) (μ : Fin n) : MatCont U (fun y => pdM μ M y) := fun i j =>
  (Lightlike.contDiffOn_pd (hM i j) hU μ).continuousOn

lemma matCont_of_contDiffOn {U : Set (Fin n → ℝ)} {M : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) U) : MatCont U M := fun i j => (hM i j).continuousOn

lemma matCont_curv {U : Set (Fin n → ℝ)} (hU : IsOpen U) {A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U) (μ ν : Fin n) : MatCont U (fun y => curv A y μ ν) :=
  (((matCont_pdM hU (hA ν) μ).sub (matCont_pdM hU (hA μ) ν)).add
    ((matCont_of_contDiffOn (hA μ)).mul (matCont_of_contDiffOn (hA ν)))).sub
    ((matCont_of_contDiffOn (hA ν)).mul (matCont_of_contDiffOn (hA μ)))

lemma matCont_curvVar {U : Set (Fin n → ℝ)} (hU : IsOpen U) {A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U) (hdA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => dA y μ i j) U)
    (μ ν : Fin n) : MatCont U (fun y => curvVar A dA y μ ν) := by
  have a := fun ρ => matCont_of_contDiffOn (hA ρ)
  have d := fun ρ => matCont_of_contDiffOn (hdA ρ)
  exact ((matCont_pdM hU (hdA ν) μ).sub (matCont_pdM hU (hdA μ) ν)).add
    (((((a μ).mul (d ν)).add ((d μ).mul (a ν))).sub ((a ν).mul (d μ))).sub ((d ν).mul (a μ)))

lemma matCont_covDiv {U : Set (Fin n → ℝ)} (hU : IsOpen U) {A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    {B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U) (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) U)
    (ν : Fin n) : MatCont U (fun y => covDiv A B y ν) := fun i j => by
  simp only [covDiv, Matrix.sum_apply]
  exact continuousOn_finsetSum _ fun μ _ => ((matCont_pdM hU (hB μ ν) μ).add
    (((matCont_of_contDiffOn (hA μ)).mul (matCont_of_contDiffOn (hB μ ν))).sub
      ((matCont_of_contDiffOn (hB μ ν)).mul (matCont_of_contDiffOn (hA μ))))) i j

/-! ## The first variation of the action -/

/-- **The derivative of the BF action along a variation** is the integral of the first variation `bfVar`. -/
lemma hasDerivAt_integral_bfDensity {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    {B dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U) (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) U)
    (hdA : ∀ μ i j, ContDiff ℝ ∞ (fun y => dA y μ i j)) (hdB : ∀ μ ν i j, ContDiff ℝ ∞ (fun y => dB y μ ν i j))
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) (hTU : T ⊆ U) :
    HasDerivAt (fun t : ℝ => ∫ x in T, bfDensity (fun y μ => A y μ + t • dA y μ)
      (fun y μ ν => B y μ ν + t • dB y μ ν) x) (∫ x in T, bfVar A dA B dB x) 0 := by
  have hdA' : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => dA y μ i j) U := fun μ i j => (hdA μ i j).contDiffOn
  have hdB' : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => dB y μ ν i j) U := fun μ ν i j => (hdB μ ν i j).contDiffOn
  have bB := fun μ ν => matCont_of_contDiffOn (hB μ ν)
  have bdB := fun μ ν => matCont_of_contDiffOn (hdB' μ ν)
  have bdA := fun μ => matCont_of_contDiffOn (hdA' μ)
  have c0 : ContinuousOn (bfDensity A B) U := continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
    ((bB μ ν).mul (matCont_curv hU hA μ ν)).trace
  have c1 : ContinuousOn (bfVar A dA B dB) U := continuousOn_finsetSum _ fun μ _ =>
    continuousOn_finsetSum _ fun ν _ => (((bdB μ ν).mul (matCont_curv hU hA μ ν)).trace).add
      (((bB μ ν).mul (matCont_curvVar hU hA hdA' μ ν)).trace)
  have c2 : ContinuousOn (bfQuad A dA B dB) U := continuousOn_finsetSum _ fun μ _ =>
    continuousOn_finsetSum _ fun ν _ => (((bdB μ ν).mul (matCont_curvVar hU hA hdA' μ ν)).trace).add
      (((bB μ ν).mul (((bdA μ).mul (bdA ν)).sub ((bdA ν).mul (bdA μ)))).trace)
  have c3 : ContinuousOn (bfCubic dA dB) U := continuousOn_finsetSum _ fun μ _ =>
    continuousOn_finsetSum _ fun ν _ => ((bdB μ ν).mul (((bdA μ).mul (bdA ν)).sub ((bdA ν).mul (bdA μ)))).trace
  have i0 := (c0.mono hTU).integrableOn_compact (μ := volume) hT
  have i1 := (c1.mono hTU).integrableOn_compact (μ := volume) hT
  have i2 := (c2.mono hTU).integrableOn_compact (μ := volume) hT
  have i3 := (c3.mono hTU).integrableOn_compact (μ := volume) hT
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hφ : ∀ t : ℝ, ∫ x in T, bfDensity (fun y μ => A y μ + t • dA y μ) (fun y μ ν => B y μ ν + t • dB y μ ν) x =
      (∫ x in T, bfDensity A B x) + t * (∫ x in T, bfVar A dA B dB x) + t ^ 2 * (∫ x in T, bfQuad A dA B dB x) +
        t ^ 3 * (∫ x in T, bfCubic dA dB x) := fun t => by
    rw [setIntegral_congr_fun hTm fun x hx => bfDensity_add_smul B dB
      (fun μ i j => Lightlike.differentiableAt_of_contDiffOn (hA μ i j) hU (hTU hx))
      (fun μ i j => ((hdA μ i j).differentiable (by simp)) x) t]
    rw [integral_add (μ := volume.restrict T)
        (f := fun x => bfDensity A B x + t * bfVar A dA B dB x + t ^ 2 * bfQuad A dA B dB x)
        (g := fun x => t ^ 3 * bfCubic dA dB x)
        (by exact (i0.add (i1.const_mul t)).add (i2.const_mul (t ^ 2))) (i3.const_mul (t ^ 3)),
      integral_add (μ := volume.restrict T) (f := fun x => bfDensity A B x + t * bfVar A dA B dB x)
        (g := fun x => t ^ 2 * bfQuad A dA B dB x) (by exact i0.add (i1.const_mul t)) (i2.const_mul (t ^ 2)),
      integral_add (μ := volume.restrict T) (f := bfDensity A B) (g := fun x => t * bfVar A dA B dB x) i0
        (i1.const_mul t),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hd : HasDerivAt (fun t : ℝ => (∫ x in T, bfDensity A B x) + t * (∫ x in T, bfVar A dA B dB x) +
      t ^ 2 * (∫ x in T, bfQuad A dA B dB x) + t ^ 3 * (∫ x in T, bfCubic dA dB x))
      (∫ x in T, bfVar A dA B dB x) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x in T, bfVar A dA B dB x)).const_add
      (∫ x in T, bfDensity A B x)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∫ x in T, bfQuad A dA B dB x))).fun_add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x in T, bfCubic dA dB x))
    simpa using this
  exact hd.congr_of_eventuallyEq (Eventually.of_forall hφ)

/-! ## Integration by parts -/

/-- A function smooth on `U` times a smooth function supported in `U` is smooth (`Canonical.contDiff_mul_of_tsupport`
on `ℝⁿ`). -/
lemma contDiff_mul_of_tsupport' {U : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U) : ContDiff ℝ ∞ (fun y => f y * g y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hy)).mul hg.contDiffAt
  · have hny : y ∉ tsupport g := fun h => hy (hs h)
    have hz : (fun y => f y * g y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hny] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-- The integral over `T` of a coordinate derivative of a smooth function supported in a compact `T` vanishes
(`Canonical.setIntegral_pd_eq_zero` on `ℝⁿ`). -/
lemma setIntegral_pd_eq_zero' {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {T : Set (Fin n → ℝ)} (hT : IsCompact T)
    (hs : tsupport g ⊆ T) (α : Fin n) : ∫ x in T, Lightlike.pd α g x = 0 := by
  have hc : HasCompactSupport g := hT.of_isClosed_subset (isClosed_tsupport g) hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · exact Lightlike.integral_pd_eq_zero g (hg.of_le (by simp)) hc α
  · have hny : x ∉ tsupport g := fun h => hx (hs h)
    rw [Lightlike.pd_congr (notMem_tsupport_iff_eventuallyEq.1 hny) α]
    exact Lightlike.pd_const α 0 x

/-- The pairing `tr(B^{μν} δA_ν)` of the fields with a variation. -/
def pairing (B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ) (μ ν : Fin n) (y : Fin n → ℝ) : ℝ :=
  trace (B y μ ν * dA y ν)

/-- The product rule for `tr(B δA)`. -/
lemma pd_pairing {B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ}
    {dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ} (μ ν : Fin n)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y => B y μ ν i j) x)
    (hdA : ∀ i j, DifferentiableAt ℝ (fun y => dA y ν i j) x) :
    Lightlike.pd μ (pairing B dA μ ν) x =
      trace (pdM μ (fun y => B y μ ν) x * dA x ν) + trace (B x μ ν * pdM μ (fun y => dA y ν) x) := by
  have h : pairing B dA μ ν = fun y => ∑ i, ∑ l, B y μ ν i l * dA y ν l i := by
    funext y; simp [pairing, Matrix.trace, Matrix.mul_apply]
  rw [h, Lightlike.pd_sum (f := fun i y => ∑ l, B y μ ν i l * dA y ν l i) _
    fun i _ => DifferentiableAt.fun_sum fun l _ => (hB i l).mul (hdA l i)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pdM, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lightlike.pd_sum (f := fun l y => B y μ ν i l * dA y ν l i) _ fun l _ => (hB i l).mul (hdA l i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Lightlike.pd_mul (f₁ := fun y => B y μ ν i l) (f₂ := fun y => dA y ν l i) (hB i l) (hdA l i)]

/-- A sum over ordered pairs of an antisymmetric pairing with a difference: `Σ tr(B_μν (Y_μν − Y_νμ)) =
2 Σ tr(B_μν Y_μν)`. -/
lemma sum_antisymm_pair (B Y : Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (hB : ∀ μ ν, B ν μ = -B μ ν) :
    ∑ μ, ∑ ν, trace (B μ ν * (Y μ ν - Y ν μ)) = 2 * ∑ μ, ∑ ν, trace (B μ ν * Y μ ν) := by
  have hswap : ∑ μ, ∑ ν, trace (B μ ν * Y ν μ) = -∑ μ, ∑ ν, trace (B μ ν * Y μ ν) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [hB, Matrix.neg_mul, trace_neg]
  simp only [Matrix.mul_sub, trace_sub, Finset.sum_sub_distrib, hswap]
  ring

/-- **The first variation, integrated by parts at a point**: for `B` antisymmetric at `x`,
`bfVar = Σ tr(δB F) − 2 Σ_ν tr(covDiv_ν δA_ν) + 2 Σ ∂_μ tr(B^{μν} δA_ν)`. -/
lemma bfVar_eq {A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    {B dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ} {x : Fin n → ℝ}
    (hBa : ∀ μ ν, B x ν μ = -B x μ ν) (hB : ∀ μ ν i j, DifferentiableAt ℝ (fun y => B y μ ν i j) x)
    (hdA : ∀ μ i j, DifferentiableAt ℝ (fun y => dA y μ i j) x) :
    bfVar A dA B dB x = ∑ μ, ∑ ν, trace (dB x μ ν * curv A x μ ν) -
      2 * ∑ ν, trace (covDiv A B x ν * dA x ν) + 2 * ∑ μ, ∑ ν, Lightlike.pd μ (pairing B dA μ ν) x := by
  set Y : Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ := fun μ ν =>
    pdM μ (fun y => dA y ν) x + (A x μ * dA x ν - dA x ν * A x μ) with hY
  have hcv : ∀ μ ν, curvVar A dA x μ ν = Y μ ν - Y ν μ := fun μ ν => by
    simp only [curvVar, hY]; abel
  have hpt : ∀ μ ν, trace (B x μ ν * Y μ ν) = Lightlike.pd μ (pairing B dA μ ν) x -
      trace ((pdM μ (fun y => B y μ ν) x + (A x μ * B x μ ν - B x μ ν * A x μ)) * dA x ν) := fun μ ν => by
    rw [pd_pairing μ ν (hB μ ν) (hdA ν)]
    simp only [hY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, trace_add, trace_sub,
      ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_cycle (B x μ ν) (dA x ν) (A x μ)]
    ring
  have hdiv : ∑ ν, trace (covDiv A B x ν * dA x ν) = ∑ μ, ∑ ν,
      trace ((pdM μ (fun y => B y μ ν) x + (A x μ * B x μ ν - B x μ ν * A x μ)) * dA x ν) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [covDiv, Finset.sum_mul, trace_sum]
  unfold bfVar
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [hcv]
  rw [sum_antisymm_pair (fun μ ν => B x μ ν) Y hBa]
  simp only [hpt, Finset.sum_sub_distrib, hdiv]
  ring

/-- The total-derivative term `tr(B^{μν} δA_ν)` is smooth on `ℝⁿ` and supported in `T`. -/
lemma pairing_contDiff_support {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ} {dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) U) (hdA : ∀ μ i j, ContDiff ℝ ∞ (fun y => dA y μ i j))
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) (hTU : T ⊆ U) (hsA : ∀ μ i j, tsupport (fun y => dA y μ i j) ⊆ T)
    (μ ν : Fin n) : ContDiff ℝ ∞ (pairing B dA μ ν) ∧ tsupport (pairing B dA μ ν) ⊆ T := by
  have h : pairing B dA μ ν = fun y => ∑ i, ∑ l, B y μ ν i l * dA y ν l i := by
    funext y; simp [pairing, Matrix.trace, Matrix.mul_apply]
  rw [h]
  refine ⟨ContDiff.sum fun i _ => ContDiff.sum fun l _ =>
    contDiff_mul_of_tsupport' hU (hB μ ν i l) (hdA ν l i) ((hsA ν l i).trans hTU), ?_⟩
  refine closure_minimal (fun y hy => ?_) hT.isClosed
  by_contra hyT
  apply hy
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
  have : dA y ν l i = 0 := by
    by_contra h0
    exact hyT (hsA ν l i (subset_closure h0))
  rw [this, mul_zero]

/-- **The first variation, integrated by parts on `T`.** -/
lemma integral_bfVar {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {A dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    {B dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U) (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) U)
    (hBa : ∀ y ∈ U, ∀ μ ν, B y ν μ = -B y μ ν)
    (hdA : ∀ μ i j, ContDiff ℝ ∞ (fun y => dA y μ i j)) (hdB : ∀ μ ν i j, ContDiff ℝ ∞ (fun y => dB y μ ν i j))
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) (hTU : T ⊆ U) (hsA : ∀ μ i j, tsupport (fun y => dA y μ i j) ⊆ T) :
    ∫ x in T, bfVar A dA B dB x =
      ∫ x in T, (∑ μ, ∑ ν, trace (dB x μ ν * curv A x μ ν) - 2 * ∑ ν, trace (covDiv A B x ν * dA x ν)) := by
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hP := fun μ ν => pairing_contDiff_support hU hB hdA hT hTU hsA μ ν
  rw [setIntegral_congr_fun hTm fun x hx => bfVar_eq (hBa x (hTU hx))
    (fun μ ν i j => Lightlike.differentiableAt_of_contDiffOn (hB μ ν i j) hU (hTU hx))
    (fun μ i j => ((hdA μ i j).differentiable (by simp)) x)]
  have hpdc : ∀ μ ν, Continuous (Lightlike.pd μ (pairing B dA μ ν)) := fun μ ν =>
    continuousOn_univ.1 (Lightlike.contDiffOn_pd (hP μ ν).1.contDiffOn isOpen_univ μ).continuousOn
  have hdA' : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => dA y μ i j) U := fun μ i j => (hdA μ i j).contDiffOn
  have hdB' : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => dB y μ ν i j) U := fun μ ν i j => (hdB μ ν i j).contDiffOn
  have cR : ContinuousOn (fun x => ∑ μ, ∑ ν, trace (dB x μ ν * curv A x μ ν) -
      2 * ∑ ν, trace (covDiv A B x ν * dA x ν)) U :=
    (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((matCont_of_contDiffOn (hdB' μ ν)).mul (matCont_curv hU hA μ ν)).trace).sub
      (continuousOn_const.mul (continuousOn_finsetSum _ fun ν _ =>
        ((matCont_covDiv hU hA hB ν).mul (matCont_of_contDiffOn (hdA' ν))).trace))
  have iR := (cR.mono hTU).integrableOn_compact (μ := volume) hT
  have iP : IntegrableOn (fun x => ∑ μ, ∑ ν, Lightlike.pd μ (pairing B dA μ ν) x) T volume :=
    (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => hpdc μ ν).continuousOn.integrableOn_compact hT
  rw [integral_add (μ := volume.restrict T) iR (iP.const_mul 2), integral_const_mul,
    integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => (hpdc μ ν).continuousOn.integrableOn_compact hT]
  have h0 : ∀ μ, ∫ x in T, ∑ ν, Lightlike.pd μ (pairing B dA μ ν) x = 0 := fun μ => by
    rw [integral_finsetSum _ fun ν _ => (hpdc μ ν).continuousOn.integrableOn_compact hT]
    exact Finset.sum_eq_zero fun ν _ => setIntegral_pd_eq_zero' (hP μ ν).1 hT (hP μ ν).2 μ
  simp [h0]

/-! ## Values in the Lie algebra -/

/-- **The coordinate derivative of a `𝔤`-valued function lies in `𝔤`** (a limit of difference quotients in the
closed subspace `𝔤`). -/
lemma pdM_mem {𝔤 : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {M : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ} (hM : ∀ y ∈ U, M y ∈ 𝔤) {x : Fin n → ℝ} (hx : x ∈ U)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (μ : Fin n) : pdM μ M x ∈ 𝔤 := by
  set v : Fin n → ℝ := Pi.single μ 1 with hv
  have hline : ∀ i j, HasDerivAt (fun h : ℝ => M (x + h • v) i j) (pdM μ M x i j) 0 := fun i j => by
    have h1 : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt (fun y => M y i j) (fderiv ℝ (fun y => M y i j) x) (x + (0 : ℝ) • v) := by
      simpa using (hd i j).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope : Tendsto (fun h : ℝ => h⁻¹ • (M (x + h • v) - M x)) (𝓝[≠] 0) (𝓝 (pdM μ M x)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine (hasDerivAt_iff_tendsto_slope.1 (hline i j)).congr' ?_
    filter_upwards with h
    simp [slope_def_field, Matrix.smul_apply, Matrix.sub_apply, div_eq_inv_mul]
  have hcl : IsClosed (𝔤 : Set (Matrix (Fin k) (Fin k) ℝ)) := Submodule.closed_of_finiteDimensional 𝔤
  refine hcl.mem_of_tendsto hslope ?_
  have hc : Tendsto (fun h : ℝ => x + h • v) (𝓝 0) (𝓝 x) := by
    simpa using ((continuous_id.smul continuous_const).const_add x).tendsto (0 : ℝ) |>.mono_right le_rfl
  filter_upwards [(hc.eventually_mem (hU.mem_nhds hx)).filter_mono nhdsWithin_le_nhds] with h hh
  exact 𝔤.smul_mem _ (𝔤.sub_mem (hM _ hh) (hM x hx))

/-- The curvature of a `𝔤`-valued connection is `𝔤`-valued. -/
lemma curv_mem {𝔤 : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)} (h𝔤 : IsTraceLieAlg 𝔤) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U) (hAg : ∀ y ∈ U, ∀ μ, A y μ ∈ 𝔤) {x : Fin n → ℝ}
    (hx : x ∈ U) (μ ν : Fin n) : curv A x μ ν ∈ 𝔤 := by
  have hd := fun ρ i j => Lightlike.differentiableAt_of_contDiffOn (hA ρ i j) hU hx
  unfold curv
  rw [add_sub_assoc]
  exact 𝔤.add_mem (𝔤.sub_mem (pdM_mem hU (fun y hy => hAg y hy ν) hx (hd ν) μ)
    (pdM_mem hU (fun y hy => hAg y hy μ) hx (hd μ) ν)) (h𝔤.bracket_mem _ (hAg x hx μ) _ (hAg x hx ν))

/-- The covariant divergence of a `𝔤`-valued bivector density is `𝔤`-valued. -/
lemma covDiv_mem {𝔤 : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)} (h𝔤 : IsTraceLieAlg 𝔤) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ}
    {B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ}
    (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) U) (hAg : ∀ y ∈ U, ∀ μ, A y μ ∈ 𝔤)
    (hBg : ∀ y ∈ U, ∀ μ ν, B y μ ν ∈ 𝔤) {x : Fin n → ℝ} (hx : x ∈ U) (ν : Fin n) : covDiv A B x ν ∈ 𝔤 :=
  𝔤.sum_mem fun μ _ => 𝔤.add_mem (pdM_mem hU (fun y hy => hBg y hy μ ν) hx
    (fun i j => Lightlike.differentiableAt_of_contDiffOn (hB μ ν i j) hU hx) μ)
    (h𝔤.bracket_mem _ (hAg x hx μ) _ (hBg x hx μ ν))

lemma curv_antisymm (A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    curv A x ν μ = -curv A x μ ν := by
  unfold curv; abel

/-! ## The fundamental lemma on `ℝⁿ` -/

lemma eq_zero_of_ae_of_continuousOn' {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (h : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∈ U → f x = 0) : ∀ x ∈ U, f x = 0 := by
  intro x hx
  by_contra hne
  have hV : IsOpen (U ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos : 0 < volume (U ∩ f ⁻¹' {0}ᶜ) := hV.measure_pos volume ⟨x, hx, hne⟩
  have hnull : volume {y | ¬(y ∈ U → f y = 0)} = 0 := ae_iff.1 h
  have hsub : U ∩ f ⁻¹' {0}ᶜ ⊆ {y | ¬(y ∈ U → f y = 0)} := fun y ⟨hy, hfy⟩ => by
    simp only [Set.mem_ofPred_eq, not_imp]; exact ⟨hy, hfy⟩
  exact (measure_mono_null hsub hnull ▸ hpos).false

/-- **The fundamental lemma on an open set of `ℝⁿ`** (`Canonical.eq_zero_of_forall_bump` on `ℝⁿ`). -/
lemma eq_zero_of_forall_bump' {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in tsupport φ, φ x * f x = 0) : ∀ x ∈ U, f x = 0 := by
  refine eq_zero_of_ae_of_continuousOn' hU hf ?_
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hU.measurableSet) ?_
  intro φ hφ hφc hφU
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]]
  simpa [smul_eq_mul] using h φ hφ hφc hφU

/-! ## The field equations -/

section Main

variable {𝔤 : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)} {U : Set (Fin n → ℝ)}
  {A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ} {B : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ}

/-- The single-slot variation `δB^{ρσ} = φ X (ρσ = μν) − φ X (ρσ = νμ)`. -/
def bumpB (φ : (Fin n → ℝ) → ℝ) (X : Matrix (Fin k) (Fin k) ℝ) (μ ν : Fin n) (y : Fin n → ℝ) (ρ σ : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  (if ρ = μ then if σ = ν then φ y • X else 0 else 0) - (if ρ = ν then if σ = μ then φ y • X else 0 else 0)

/-- The single-slot variation `δA_ρ = φ X (ρ = ν)`. -/
def bumpA (φ : (Fin n → ℝ) → ℝ) (X : Matrix (Fin k) (Fin k) ℝ) (ν : Fin n) (y : Fin n → ℝ) (ρ : Fin n) :
    Matrix (Fin k) (Fin k) ℝ :=
  if ρ = ν then φ y • X else 0

lemma curvVar_zero (A : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    curvVar A (fun _ _ => 0) x μ ν = 0 := by
  have h : ∀ ρ, pdM ρ (fun _ => (0 : Matrix (Fin k) (Fin k) ℝ)) x = 0 := fun ρ => by
    ext i j; simp [pdM, Lightlike.pd_const]
  simp [curvVar, h]

variable (hU : IsOpen U) (h𝔤 : IsTraceLieAlg 𝔤) (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => A y μ i j) U)
  (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) U) (hAg : ∀ y ∈ U, ∀ μ, A y μ ∈ 𝔤)
  (hBg : ∀ y ∈ U, ∀ μ ν, B y μ ν ∈ 𝔤) (hBa : ∀ y ∈ U, ∀ μ ν, B y ν μ = -B y μ ν)

include hU hA hB hBa in
/-- At a critical point the integrated first variation vanishes along every variation. -/
lemma integral_eq_zero_of_critical (hc : IsBFCritical 𝔤 A B U)
    (dA : (Fin n → ℝ) → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (dB : (Fin n → ℝ) → Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ)
    (hdA : ∀ μ i j, ContDiff ℝ ∞ (fun y => dA y μ i j)) (hdB : ∀ μ ν i j, ContDiff ℝ ∞ (fun y => dB y μ ν i j))
    (hdAg : ∀ y μ, dA y μ ∈ 𝔤) (hdBg : ∀ y μ ν, dB y μ ν ∈ 𝔤) (hdBa : ∀ y μ ν, dB y ν μ = -dB y μ ν)
    {T : Set (Fin n → ℝ)} (hT : IsCompact T) (hTU : T ⊆ U)
    (hsA : ∀ μ i j, tsupport (fun y => dA y μ i j) ⊆ T) (hsB : ∀ μ ν i j, tsupport (fun y => dB y μ ν i j) ⊆ T) :
    ∫ x in T, (∑ μ, ∑ ν, trace (dB x μ ν * curv A x μ ν) - 2 * ∑ ν, trace (covDiv A B x ν * dA x ν)) = 0 := by
  rw [← integral_bfVar hU hA hB hBa hdA hdB hT hTU hsA]
  exact (hasDerivAt_integral_bfDensity hU hA hB hdA hdB hT hTU).unique
    (hc dA dB hdA hdB hdAg hdBg hdBa hT hTU hsA hsB)

lemma tsupport_smul_subset (φ : (Fin n → ℝ) → ℝ) (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : ∀ y, f y = c * φ y) :
    tsupport f ⊆ tsupport φ := by
  refine closure_minimal (fun y hy => subset_closure ?_) (isClosed_tsupport φ)
  intro h0; apply hy; rw [hf, h0, mul_zero]

lemma sum_trace_bumpB (φ : (Fin n → ℝ) → ℝ) (X : Matrix (Fin k) (Fin k) ℝ) (μ ν : Fin n) (y : Fin n → ℝ)
    (F : Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (hF : F ν μ = -F μ ν) :
    ∑ ρ, ∑ σ, trace (bumpB φ X μ ν y ρ σ * F ρ σ) = φ y * (2 * trace (X * F μ ν)) := by
  simp only [bumpB, Matrix.sub_mul, trace_sub, Finset.sum_sub_distrib, ite_mul, Matrix.zero_mul,
    Matrix.smul_mul, apply_ite trace, trace_zero, trace_smul, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hF, Matrix.mul_neg, trace_neg]
  ring

lemma sum_trace_bumpA (φ : (Fin n → ℝ) → ℝ) (X : Matrix (Fin k) (Fin k) ℝ) (ν : Fin n) (y : Fin n → ℝ)
    (D : Fin n → Matrix (Fin k) (Fin k) ℝ) :
    ∑ ρ, trace (D ρ * bumpA φ X ν y ρ) = φ y * trace (D ν * X) := by
  simp only [bumpA, mul_ite, Matrix.mul_zero, apply_ite trace, trace_zero, Matrix.mul_smul, trace_smul,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hU h𝔤 hA hB hAg hBa in
/-- At a critical point the curvature vanishes. -/
lemma curv_eq_zero_of_critical (hc : IsBFCritical 𝔤 A B U) {x : Fin n → ℝ} (hx : x ∈ U) (μ ν : Fin n) :
    curv A x μ ν = 0 := by
  refine h𝔤.nondeg _ (curv_mem h𝔤 hU hA hAg hx μ ν) fun X hX => ?_
  have hf : ∀ y ∈ U, 2 * trace (X * curv A y μ ν) = 0 := by
    have hcont : ContinuousOn (fun y => 2 * trace (X * curv A y μ ν)) U :=
      continuousOn_const.mul (MatCont.trace (MatCont.mul (M := fun _ => X) (N := fun y => curv A y μ ν)
        (fun _ _ => continuousOn_const) (matCont_curv hU hA μ ν)))
    refine eq_zero_of_forall_bump' hU hcont ?_
    intro φ hφ hφc hφU
    have hent : ∀ ρ σ i j y, bumpB φ X μ ν y ρ σ i j =
        ((if ρ = μ then if σ = ν then X i j else 0 else 0) - (if ρ = ν then if σ = μ then X i j else 0 else 0)) *
          φ y := fun ρ σ i j y => by
      unfold bumpB; split_ifs <;> simp [mul_comm]
    have h := integral_eq_zero_of_critical hU hA hB hBa hc (fun _ _ => 0) (bumpB φ X μ ν)
      (fun _ _ _ => contDiff_const)
      (fun ρ σ i j => by simp_rw [hent]; exact contDiff_const.mul hφ)
      (fun _ _ => 𝔤.zero_mem)
      (fun y ρ σ => by unfold bumpB; split_ifs <;> simp [𝔤.smul_mem _ hX, 𝔤.zero_mem])
      (fun y ρ σ => by unfold bumpB; split_ifs <;> simp_all)
      hφc (by simpa using hφU) (fun _ _ _ => by simp)
      (fun ρ σ i j => tsupport_smul_subset φ _ (hent ρ σ i j))
    rw [← h]
    refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun y _ => ?_
    simp only [trace_zero, Finset.sum_const_zero, mul_zero, sub_zero]
    rw [sum_trace_bumpB φ X μ ν y (fun ρ σ => curv A y ρ σ) (curv_antisymm A y μ ν)]
  have := hf x hx
  rw [Matrix.trace_mul_comm]
  linarith

include hU h𝔤 hA hB hAg hBg hBa in
/-- At a critical point the covariant divergence vanishes. -/
lemma covDiv_eq_zero_of_critical (hc : IsBFCritical 𝔤 A B U) {x : Fin n → ℝ} (hx : x ∈ U) (ν : Fin n) :
    covDiv A B x ν = 0 := by
  refine h𝔤.nondeg _ (covDiv_mem h𝔤 hU hB hAg hBg hx ν) fun X hX => ?_
  have hf : ∀ y ∈ U, -2 * trace (covDiv A B y ν * X) = 0 := by
    have hcont : ContinuousOn (fun y => -2 * trace (covDiv A B y ν * X)) U :=
      continuousOn_const.mul (MatCont.trace (MatCont.mul (M := fun y => covDiv A B y ν) (N := fun _ => X)
        (matCont_covDiv hU hA hB ν) (fun _ _ => continuousOn_const)))
    refine eq_zero_of_forall_bump' hU hcont ?_
    intro φ hφ hφc hφU
    have hent : ∀ ρ i j y, bumpA φ X ν y ρ i j = (if ρ = ν then X i j else 0) * φ y := fun ρ i j y => by
      unfold bumpA; split_ifs <;> simp [mul_comm]
    have h := integral_eq_zero_of_critical hU hA hB hBa hc (bumpA φ X ν) (fun _ _ _ => 0)
      (fun ρ i j => by simp_rw [hent]; exact contDiff_const.mul hφ)
      (fun _ _ _ _ => contDiff_const)
      (fun y ρ => by unfold bumpA; split_ifs <;> simp [𝔤.smul_mem _ hX, 𝔤.zero_mem])
      (fun _ _ _ => 𝔤.zero_mem) (fun _ _ _ => by simp)
      hφc (by simpa using hφU)
      (fun ρ i j => tsupport_smul_subset φ _ (hent ρ i j))
      (fun _ _ _ _ => by simp)
    rw [← h]
    refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun y _ => ?_
    simp only [Matrix.zero_mul, trace_zero, Finset.sum_const_zero, zero_sub]
    rw [sum_trace_bumpA φ X ν y (fun ρ => covDiv A B y ρ)]
    ring
  have := hf x hx
  linarith

include hU h𝔤 hA hB hAg hBg hBa in
/-- **The field equations of BF theory** (Baez, arXiv:gr-qc/9905087, §2): for a smooth `𝔤`-valued connection `A`
and a smooth `𝔤`-valued antisymmetric bivector density `B` on an open `U ⊆ ℝⁿ`, with `𝔤` a matrix Lie algebra
with a nondegenerate trace pairing, `(A, B)` is a critical point of the BF action `∫ tr(B ∧ F)` under compactly
supported `𝔤`-valued variations iff `F = 0` and `d_A B = 0` on `U`, the latter as
`Σ_μ (∂_μ B^{μν} + [A_μ, B^{μν}]) = 0`.

Representation choices: `B` is the dual bivector density `B^{μν}` of the `(n − 2)`-form of BF theory, and the gauge
algebra is a matrix Lie algebra `𝔤 ⊆ gl(k, ℝ)` with nondegenerate trace pairing. -/
theorem bf_critical_iff :
    IsBFCritical 𝔤 A B U ↔ (∀ x ∈ U, ∀ μ ν, curv A x μ ν = 0) ∧ (∀ x ∈ U, ∀ ν, covDiv A B x ν = 0) := by
  constructor
  · intro hc
    exact ⟨fun x hx μ ν => curv_eq_zero_of_critical hU h𝔤 hA hB hAg hBa hc hx μ ν,
      fun x hx ν => covDiv_eq_zero_of_critical hU h𝔤 hA hB hAg hBg hBa hc hx ν⟩
  · rintro ⟨hF, hD⟩ dA dB hdA hdB _ _ _ T hT hTU hsA hsB
    have hd := hasDerivAt_integral_bfDensity hU hA hB hdA hdB hT hTU
    rw [integral_bfVar hU hA hB hBa hdA hdB hT hTU hsA] at hd
    have h0 : ∫ x in T, (∑ μ, ∑ ν, trace (dB x μ ν * curv A x μ ν) -
        2 * ∑ ν, trace (covDiv A B x ν * dA x ν)) = 0 :=
      calc _ = ∫ _ in T, (0 : ℝ) := setIntegral_congr_fun hT.isClosed.measurableSet fun x hx => by
            simp only [hF x (hTU hx), hD x (hTU hx), Matrix.zero_mul, trace_zero,
              Finset.sum_const_zero, mul_zero, sub_zero]
        _ = 0 := by simp
    rwa [h0] at hd

end Main

/-! ## Trust checks -/

/-- `gl(k, ℝ)` is a matrix Lie algebra with a nondegenerate trace pairing (`tr(X Xᵀ) = Σ X_ij²`). -/
lemma isTraceLieAlg_top : IsTraceLieAlg (⊤ : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) where
  bracket_mem _ _ _ _ := Submodule.mem_top
  nondeg X _ h := by
    have h0 := h Xᵀ Submodule.mem_top
    have hsq : trace (X * Xᵀ) = ∑ i, ∑ j, X i j ^ 2 := by
      simp [Matrix.trace, Matrix.mul_apply, sq]
    rw [hsq] at h0
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (X i j))).1
      h0 i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (X i j))).1 hi j (Finset.mem_univ _)
    simpa using hij

/-- **Non-vacuity**: on `ℝⁿ` with `𝔤 = gl(k)`, the zero connection with any constant antisymmetric `B` is a
critical point of the BF action. -/
theorem bf_critical_const (B₀ : Fin n → Fin n → Matrix (Fin k) (Fin k) ℝ) (hB₀ : ∀ μ ν, B₀ ν μ = -B₀ μ ν) :
    IsBFCritical ⊤ (fun _ _ => (0 : Matrix (Fin k) (Fin k) ℝ)) (fun _ => B₀) Set.univ := by
  have hpd : ∀ (μ : Fin n) (C : Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ), pdM μ (fun _ => C) x = 0 :=
    fun μ C x => by ext i j; simp [pdM, Lightlike.pd_const]
  refine (bf_critical_iff (𝔤 := ⊤) (U := Set.univ) (A := fun _ _ => (0 : Matrix (Fin k) (Fin k) ℝ))
    (B := fun _ => B₀) isOpen_univ isTraceLieAlg_top (fun _ _ _ => contDiffOn_const)
    (fun _ _ _ _ => contDiffOn_const) (fun _ _ _ => Submodule.mem_top) (fun _ _ _ _ => Submodule.mem_top)
    (fun _ _ μ ν => hB₀ μ ν)).2 ⟨fun x _ μ ν => ?_, fun x _ ν => ?_⟩
  · unfold curv
    rw [hpd, hpd]
    simp
  · unfold covDiv
    simp only [hpd, Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, Finset.sum_const_zero]

/-- The abelian connection `A_1 = x₀` on `ℝ²` (`gl(1)`): its curvature `F_01 = ∂_0 A_1` is `1`. -/
def shearA : (Fin 2 → ℝ) → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun y μ => if μ = 1 then y 0 • 1 else 0

lemma curv_shearA (x : Fin 2 → ℝ) : curv shearA x 0 1 = 1 := by
  have h1 : pdM 0 (fun y => shearA y 1) x = 1 := by
    ext i j
    have hf : (fun y : Fin 2 → ℝ => shearA y 1 i j) = fun y => y 0 * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
      funext y; simp [shearA]
    simp only [pdM, Matrix.of_apply, hf]
    rw [Lightlike.pd_mul (differentiableAt_apply 0 x) (differentiableAt_const _), Lightlike.pd_const]
    simp only [Lightlike.pd, (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, one_mul, mul_zero, add_zero]
  have h0 : pdM 1 (fun y => shearA y 0) x = 0 := by
    ext i j; simp [pdM, shearA, Lightlike.pd_const]
  unfold curv
  rw [h1, h0]
  simp [shearA]

/-- **Wrong-input control**: a connection with nonzero curvature is not a critical point of the BF action, whatever
`B` is. -/
theorem not_bf_critical_shearA (B : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
    (hB : ∀ μ ν i j, ContDiffOn ℝ ∞ (fun y => B y μ ν i j) Set.univ) (hBa : ∀ y μ ν, B y ν μ = -B y μ ν) :
    ¬ IsBFCritical ⊤ shearA B Set.univ := by
  intro h
  have hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => shearA y μ i j) Set.univ := fun μ i j => by
    unfold shearA; split_ifs <;> simp <;> fun_prop
  have := ((bf_critical_iff (𝔤 := ⊤) (U := Set.univ) (A := shearA) (B := B) isOpen_univ isTraceLieAlg_top hA hB
    (fun _ _ _ => Submodule.mem_top) (fun _ _ _ _ => Submodule.mem_top) (fun y _ μ ν => hBa y μ ν)).1 h).1
    0 (Set.mem_univ _) 0 1
  rw [curv_shearA] at this
  exact one_ne_zero this


end Lightlike.Gauge.BF
