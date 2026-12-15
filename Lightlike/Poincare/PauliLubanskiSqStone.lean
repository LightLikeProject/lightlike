import Lightlike.Poincare.PauliLubanskiStone

/-!
# The Pauli–Lubanski operator from the Stone generators applied twice

For an invariant measure `μ` on the mass shell, finite on compacts, the Pauli–Lubanski operator built from the Stone
generators of the Lorentz one-parameter groups acts on a chart test function `ψ` by `W^μ ψ = (1/i) plMat ψ`
(`pauliLubanski_stone`). The matrix function `v ↦ plMat(P(v))` is smooth on `ℝ³` (`matSmooth_plMat`: the standard
lift `L(P) = (P/m + 1)/√(tr(P/m) + 2)` is smooth in the chart, its inverse is the adjugate, and `dSpin` is linear), so
`(1/i) plMat ψ` is again a chart test function (`ChartTest.plTest`) and lies in the domain of the Stone generators.
Hence `W^μ` applies a second time, `W^μ (W^μ ψ) = (1/i)² plMat (plMat ψ)` (`ChartTest.plStone_eq`), and the Minkowski
sum is `Σ_μ η_{μμ} W^μ (W^μ ψ) = −m² s(s+1) ψ` with `s = n/2`, by the identity `Σ_μ η_{μμ} (i plMat^μ)² = −m² s(s+1)`
at every momentum (`ChartTest.pauliLubanski_sq_stone_twice`, `ChartTest.pauliLubanski_sq_stone`).

Supporting results for the Pauli–Lubanski operator on `L²`; no catalogue entry.
-/

open MeasureTheory Matrix Lightlike.Lorentz Lightlike.SU2 Filter Topology Lightlike.OperatorAlgebras.Spectral.Stone

namespace Lightlike.Poincare

noncomputable section

/-! ## Smoothness of matrix functions of the chart -/

/-- The inclusion `ℝ → ℂ` is `C^k`. -/
@[fun_prop]
lemma contDiff_ofReal_fp {k : WithTop ℕ∞} : ContDiff ℝ k Complex.ofReal := Complex.ofRealCLM.contDiff

/-- The Euclidean square `|p|²` of the spatial momentum is `C^k`. -/
lemma contDiff_sqV_k {k : WithTop ℕ∞} : ContDiff ℝ k sqV := by
  unfold sqV
  fun_prop

/-- A matrix-valued function of the spatial momentum is `C^k` when every entry is. -/
def MatSmooth {a b : Type*} (k : WithTop ℕ∞) (f : (Fin 3 → ℝ) → Matrix a b ℂ) : Prop :=
  ∀ i j, ContDiff ℝ k fun v => f v i j

/-- A product of `C^k` matrix functions is `C^k`. -/
lemma MatSmooth.mul {a b c : Type*} [Fintype b] {k : WithTop ℕ∞} {f : (Fin 3 → ℝ) → Matrix a b ℂ}
    {g : (Fin 3 → ℝ) → Matrix b c ℂ} (hf : MatSmooth k f) (hg : MatSmooth k g) :
    MatSmooth k fun v => f v * g v := fun i j => by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (hf i l).mul (hg l j)

/-- A sum of `C^k` matrix functions is `C^k`. -/
lemma MatSmooth.add {a b : Type*} {k : WithTop ℕ∞} {f g : (Fin 3 → ℝ) → Matrix a b ℂ} (hf : MatSmooth k f)
    (hg : MatSmooth k g) : MatSmooth k fun v => f v + g v := fun i j => by
  simp only [Matrix.add_apply]
  exact (hf i j).add (hg i j)

/-- A `C^k` scalar function times a `C^k` matrix function is `C^k`. -/
lemma MatSmooth.smul {a b : Type*} {k : WithTop ℕ∞} {c : (Fin 3 → ℝ) → ℂ} {f : (Fin 3 → ℝ) → Matrix a b ℂ}
    (hc : ContDiff ℝ k c) (hf : MatSmooth k f) : MatSmooth k fun v => c v • f v := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul (hf i j)

/-- A constant matrix function is `C^k`. -/
lemma MatSmooth.const {a b : Type*} {k : WithTop ℕ∞} (A : Matrix a b ℂ) : MatSmooth k fun _ => A :=
  fun _ _ => contDiff_const

/-- The adjugate of a `C^k` function with values in `2 × 2` matrices is `C^k`: its entries are entries of the
matrix up to sign. -/
lemma MatSmooth.adjugate {k : WithTop ℕ∞} {f : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ} (hf : MatSmooth k f) :
    MatSmooth k fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hf _ _, (hf _ _).neg]

/-- The differential `dSpin n` of the spin representation is linear, so it preserves `C^k` functions. -/
lemma MatSmooth.spin (n : ℕ) {k : WithTop ℕ∞} {f : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : MatSmooth k f) : MatSmooth k fun v => dSpin n (f v) := fun a b => by
  have e : (fun v => dSpin n (f v) a b) =
      fun v => ∑ i, ∑ j, f v i j * dSpin n (Matrix.single i j 1) a b := by
    funext v
    rw [dSpin_expand n (f v)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hf i j).mul contDiff_const

/-! ## The Pauli–Lubanski matrix in the chart -/

/-- The energy `√(m² + |v|²)` of the point of the shell with spatial momentum `v`. -/
def shellEnergy (m : ℝ) (v : Fin 3 → ℝ) : ℝ := Real.sqrt (m ^ 2 + sqV v)

/-- The energy `√(m² + |v|²)` is positive. -/
lemma shellEnergy_pos {m : ℝ} (hm : 0 < m) (v : Fin 3 → ℝ) : 0 < shellEnergy m v :=
  Real.sqrt_pos.2 (by have := sqV_nonneg v; positivity)

/-- The energy is `C^k` on `ℝ³`. -/
lemma contDiff_shellEnergy {m : ℝ} (hm : 0 < m) {k : WithTop ℕ∞} : ContDiff ℝ k (shellEnergy m) :=
  (contDiff_const.add contDiff_sqV_k).sqrt fun p => by have := sqV_nonneg p; positivity

/-- The Hermitian momentum `p⁰ + p·σ` is a `C^k` function of `(p⁰, p)`. -/
lemma matSmooth_momH {k : WithTop ℕ∞} {s : (Fin 3 → ℝ) → ℝ} (hs : ContDiff ℝ k s) :
    MatSmooth k fun v => momH (s v) v := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [Lightlike.Poincare.momH] <;> fun_prop

/-- The Pauli–Lubanski generators `X^μ_P` are `C^k` functions of `(p⁰, p)`. -/
lemma matSmooth_plGen {k : WithTop ℕ∞} {s : (Fin 3 → ℝ) → ℝ} (hs : ContDiff ℝ k s) (μ' : Fin 4) :
    MatSmooth k fun v => plGen (s v) v μ' := fun i j => by
  fin_cases μ' <;> fin_cases i <;> fin_cases j <;> simp [Lightlike.Poincare.plGen, pauliM] <;> fun_prop

/-- The trace of `P/m` for `P = p⁰ + p·σ` is `2 p⁰ / m`. -/
lemma trN_momH (m p0 : ℝ) (p : Fin 3 → ℝ) : trN m (momH p0 p) = 2 * p0 / m := by
  unfold trN normP
  simp only [Matrix.trace_fin_two, Matrix.smul_apply, smul_eq_mul, Lightlike.Poincare.momH, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [← mul_add, Complex.re_ofReal_mul]
  have : ((p0 : ℂ) + (p 2 : ℂ) + ((p0 : ℂ) - (p 2 : ℂ))).re = 2 * p0 := by
    simp only [add_add_sub_cancel]
    simp [two_mul]
  rw [this]
  ring

/-- The standard lift `L(P) = (P/m + 1)/√(tr(P/m) + 2)` of the point `P = p⁰ + p·σ` of the shell, with
`p⁰ = √(m² + |v|²)`, is a `C^k` function of `v`. -/
lemma matSmooth_stdLiftMat {m : ℝ} (hm : 0 < m) {k : WithTop ℕ∞} :
    MatSmooth k fun v => stdLiftMat m (momH (shellEnergy m v) v) := by
  have hs := contDiff_shellEnergy hm (k := k)
  have hpos : ∀ v, 0 < 2 * shellEnergy m v / m + 2 := fun v => by
    have := shellEnergy_pos hm v; positivity
  have hc : ContDiff ℝ k
      fun v : Fin 3 → ℝ => ((1 / Real.sqrt (2 * shellEnergy m v / m + 2) : ℝ) : ℂ) := by
    refine contDiff_ofReal_fp.comp (contDiff_const.div ?_ fun v => (Real.sqrt_pos.2 (hpos v)).ne')
    exact ((contDiff_const.mul hs).div_const m |>.add contDiff_const).sqrt fun v => (hpos v).ne'
  have e : (fun v => stdLiftMat m (momH (shellEnergy m v) v)) = fun v =>
      ((1 / Real.sqrt (2 * shellEnergy m v / m + 2) : ℝ) : ℂ) •
        (((1 / m : ℝ) : ℂ) • momH (shellEnergy m v) v + (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext v
    rw [Lightlike.Poincare.stdLiftMat, trN_momH, normP]
  rw [e]
  exact (matSmooth_momH hs |>.smul (contDiff_const (c := ((1 / m : ℝ) : ℂ)))).add (MatSmooth.const 1)
    |>.smul hc

/-- The point of the shell over `v` has energy `√(m² + |v|²)`. -/
lemma coord0_chartInv {m : ℝ} (hm : 0 < m) (v : Fin 3 → ℝ) :
    coord0 (chartInv hm v).1 = shellEnergy m v := by
  rw [coord0_eq_sqrt, coordV_chartInv]
  rfl

/-- The matrix `plMat` of the Pauli–Lubanski operator at the point of the shell over `v`, in terms of `v`:
`dSpin(L⁻¹ X^μ L)` with `L` the standard lift and `L⁻¹` its adjugate. -/
lemma plMat_chartInv {m : ℝ} (hm : 0 < m) (n : ℕ) (v : Fin 3 → ℝ) (μ' : Fin 4) :
    plMat hm n (chartInv hm v) μ' = dSpin n ((stdLiftMat m (momH (shellEnergy m v) v)).adjugate *
      plGen (shellEnergy m v) v μ' * stdLiftMat m (momH (shellEnergy m v) v)) := by
  unfold plMat
  rw [Matrix.SpecialLinearGroup.coe_inv, coord0_chartInv, coordV_chartInv]
  rfl

/-- **The Pauli–Lubanski matrix is smooth in the chart**: `v ↦ plMat(P(v))` is `C^k` on `ℝ³`. -/
lemma matSmooth_plMat {m : ℝ} (hm : 0 < m) (n : ℕ) {k : WithTop ℕ∞} (μ' : Fin 4) :
    MatSmooth k fun v => plMat hm n (chartInv hm v) μ' := by
  have e : (fun v => plMat hm n (chartInv hm v) μ') = fun v =>
      dSpin n ((stdLiftMat m (momH (shellEnergy m v) v)).adjugate *
        plGen (shellEnergy m v) v μ' * stdLiftMat m (momH (shellEnergy m v) v)) :=
    funext fun v => plMat_chartInv hm n v μ'
  rw [e]
  have hL := matSmooth_stdLiftMat hm (k := k)
  exact (((hL.adjugate.mul (matSmooth_plGen (contDiff_shellEnergy hm) μ')).mul hL).spin n)

/-! ## The test function `W^μ ψ` -/

variable {m : ℝ} {μ : Measure (MassShell m)}

namespace ChartTest

variable {n : ℕ}

/-- **The test function `plMat ψ`**: the wave function `Q ↦ plMat(Q) ψ(Q)` is again a test function in the chart,
since `v ↦ plMat(P(v))` is smooth (`matSmooth_plMat`). -/
def mulPl (F : ChartTest n) (hm : 0 < m) (μ' : Fin 4) : ChartTest n where
  φ := fun v => plMat hm n (chartInv hm v) μ' *ᵥ F.φ v
  contDiff := contDiff_pi.2 fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ => (matSmooth_plMat hm n μ' i j).mul ((contDiff_pi.1 F.contDiff) j)
  hasCompactSupport := F.hasCompactSupport.mono' fun v hv =>
    subset_tsupport _ (fun h => hv (by simp [h]))

/-- The wave function of `plMat ψ` is `Q ↦ plMat(Q) ψ(Q)`. -/
lemma mulPl_ψ (F : ChartTest n) (hm : 0 < m) (μ' : Fin 4) (Q : MassShell m) :
    (F.mulPl hm μ').ψ m Q = plMat hm n Q μ' *ᵥ F.ψ m Q := by
  simp only [ψ, mulPl, chartInv_coordV]

/-- The class of the test function `plMat ψ` in `L²` is the class of `Q ↦ plMat(Q) ψ(Q)`. -/
lemma toL2_mulPl (F : ChartTest n) (hm : 0 < m) [IsFiniteMeasureOnCompacts μ] (μ' : Fin 4) :
    (F.mulPl hm μ').toL2 hm μ = (F.memLp_plMat hm (μ := μ) μ').toLp _ := by
  unfold toL2
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun Q => by simp only [mulPl_ψ])

/-- **The Pauli–Lubanski operator from the Stone generators**: `W^μ ψ = ½ ε^{μνρσ} A_{νρ} (p_σ ψ)` for a test
function `ψ`, where `A_{νρ}` is the Stone generator of `t ↦ U(γ_{νρ}(t))`. -/
def plStone (hm : 0 < m) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ A : SL2C, MeasurePreserving (shellAct A) μ μ) (μ' : Fin 4) (F : ChartTest n) :
    Lp (Spinor n) 2 μ :=
  ∑ ν, ∑ ρ, ∑ σ, ((1 / 2 * levi μ' ν ρ σ : ℝ) : ℂ) •
    generator (lorGroupL2 hm n hμ ν ρ)
      ⟨(F.mulP hm σ).toL2 hm μ, (generator_lorGroupL2 hm hμ (F.mulP hm σ) ν ρ).fst⟩

/-- **`W^μ ψ = (1/i) plMat ψ` in `L²`**: the Pauli–Lubanski operator built from the Stone generators acts on a test
function `ψ` as `(1/i)` times the class of the test function `plMat ψ`. -/
theorem plStone_eq (hm : 0 < m) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ A : SL2C, MeasurePreserving (shellAct A) μ μ) (μ' : Fin 4) (F : ChartTest n) :
    plStone hm hμ μ' F = Complex.I⁻¹ • (F.mulPl hm μ').toL2 hm μ := by
  rw [toL2_mulPl]
  exact F.pauliLubanski_stone hm hμ μ'

/-- The `L²` class of a test function is almost everywhere its wave function. -/
lemma coeFn_toL2 (F : ChartTest n) (hm : 0 < m) [IsFiniteMeasureOnCompacts μ] :
    ⇑(F.toL2 hm μ) =ᵐ[μ] fun Q => toSp n (F.ψ m Q) :=
  (memLp_toSp (μ := μ) F.continuous_ψ (F.hasCompactSupport_ψ hm)).coeFn_toLp

/-- **`W²` pointwise**: `Σ_μ η_{μμ} (1/i)² plMat(Q)^μ plMat(Q)^μ ψ(Q) = −m² s(s+1) ψ(Q)`, from the Fierz identity
`Σ_μ η_{μμ} (i plMat^μ)² = −m² s(s+1)` at `Q`. -/
lemma sum_plMat_sq (hm : 0 < m) (F : ChartTest n) (Q : MassShell m) :
    ∑ μ', minkW μ' • (Complex.I⁻¹ • (Complex.I⁻¹ • (plMat hm n Q μ' *ᵥ (plMat hm n Q μ' *ᵥ F.ψ m Q)))) =
      (-(m : ℂ) ^ 2 * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • F.ψ m Q := by
  have h := pauliLubanski_sq_apply hm n Q (F.ψ m)
  rw [Matrix.sum_mulVec] at h
  rw [← h]
  refine Finset.sum_congr rfl fun μ' _ => ?_
  have hI : (Complex.I⁻¹ * Complex.I⁻¹ : ℂ) = Complex.I * Complex.I := by rw [Complex.inv_I]; ring
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Matrix.mulVec_smul, smul_smul]
  rw [hI]

/-- **`W_μ W^μ = −m² s(s+1)`, from the Stone generators**: applying the Pauli–Lubanski operator built from the Stone
generators to the test function `plMat ψ`, with `W^μ ψ = (1/i) (plMat ψ)` (`plStone_eq`) and
`W^μ (plMat ψ) = (1/i) plMat (plMat ψ)`, the Minkowski sum `Σ_μ η_{μμ} (1/i) W^μ (plMat^μ ψ)` is `−m² s(s+1) ψ`
in `L²(μ)`, `s = n/2`. -/
theorem pauliLubanski_sq_stone (hm : 0 < m) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ A : SL2C, MeasurePreserving (shellAct A) μ μ) (F : ChartTest n) :
    ∑ μ', minkW μ' • (Complex.I⁻¹ • plStone hm hμ μ' (F.mulPl hm μ')) =
      (-(m : ℂ) ^ 2 * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • F.toL2 hm μ := by
  have e : ∀ μ', plStone hm hμ μ' (F.mulPl hm μ') =
      Complex.I⁻¹ • ((F.mulPl hm μ').mulPl hm μ').toL2 hm μ :=
    fun μ' => (F.mulPl hm μ').plStone_eq hm hμ μ'
  simp only [e]
  apply Lp.ext
  have hT : ∀ᵐ Q ∂μ, ∀ μ', (minkW μ' • (Complex.I⁻¹ • (Complex.I⁻¹ •
      ((F.mulPl hm μ').mulPl hm μ').toL2 hm μ)) : Lp (Spinor n) 2 μ) Q =
      minkW μ' • (Complex.I⁻¹ • (Complex.I⁻¹ •
        toSp n (plMat hm n Q μ' *ᵥ (plMat hm n Q μ' *ᵥ F.ψ m Q)))) := by
    simp only [ae_all_iff]
    intro μ'
    filter_upwards [Lp.coeFn_smul (minkW μ') (Complex.I⁻¹ • (Complex.I⁻¹ •
      ((F.mulPl hm μ').mulPl hm μ').toL2 hm μ)),
      Lp.coeFn_smul Complex.I⁻¹ (Complex.I⁻¹ • ((F.mulPl hm μ').mulPl hm μ').toL2 hm μ),
      Lp.coeFn_smul Complex.I⁻¹ (((F.mulPl hm μ').mulPl hm μ').toL2 hm μ),
      ((F.mulPl hm μ').mulPl hm μ').coeFn_toL2 hm (μ := μ)] with Q e1 e2 e3 e4
    rw [e1, Pi.smul_apply, e2, Pi.smul_apply, e3, Pi.smul_apply, e4, mulPl_ψ, mulPl_ψ]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun μ' => minkW μ' • (Complex.I⁻¹ • (Complex.I⁻¹ •
      ((F.mulPl hm μ').mulPl hm μ').toL2 hm μ))), hT,
    Lp.coeFn_smul (-(m : ℂ) ^ 2 * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) (F.toL2 hm μ),
    F.coeFn_toL2 hm (μ := μ)] with Q h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4]
  simp only [h2]
  have hv := congrArg (toSp n) (F.sum_plMat_sq hm Q)
  simpa only [map_sum, toSp_smul] using hv

/-! ## The Pauli–Lubanski operator applied twice, as the operator on test functions -/

/-- A constant multiple `c ψ` of a test function is a test function. -/
def smulC (c : ℂ) (F : ChartTest n) : ChartTest n where
  φ := fun v => c • F.φ v
  contDiff := F.contDiff.const_smul c
  hasCompactSupport := F.hasCompactSupport.comp_left (g := fun x : Fin (n + 1) → ℂ => c • x) (by simp)

/-- The wave function of `c ψ` is `c ψ`. -/
lemma smulC_ψ (c : ℂ) (F : ChartTest n) (Q : MassShell m) : (F.smulC c).ψ m Q = c • F.ψ m Q := rfl

/-- **The test function `W^μ ψ = (1/i) plMat ψ`** of the Pauli–Lubanski operator on a test function `ψ`. -/
def plTest (F : ChartTest n) (hm : 0 < m) (μ' : Fin 4) : ChartTest n :=
  (F.mulPl hm μ').smulC Complex.I⁻¹

/-- The wave function of `W^μ ψ` is `Q ↦ (1/i) plMat(Q) ψ(Q)`. -/
lemma plTest_ψ (F : ChartTest n) (hm : 0 < m) (μ' : Fin 4) (Q : MassShell m) :
    (F.plTest hm μ').ψ m Q = Complex.I⁻¹ • (plMat hm n Q μ' *ᵥ F.ψ m Q) := by
  rw [plTest, smulC_ψ, mulPl_ψ]

/-- **`W^μ ψ` is again a test function**: the Pauli–Lubanski operator built from the Stone generators maps the test
function `ψ` to the class of the test function `(1/i) plMat ψ`. -/
theorem plStone_eq_plTest (hm : 0 < m) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ A : SL2C, MeasurePreserving (shellAct A) μ μ) (μ' : Fin 4) (F : ChartTest n) :
    plStone hm hμ μ' F = (F.plTest hm μ').toL2 hm μ := by
  rw [plStone_eq]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul Complex.I⁻¹ ((F.mulPl hm μ').toL2 hm μ),
    (F.mulPl hm μ').coeFn_toL2 hm (μ := μ), (F.plTest hm μ').coeFn_toL2 hm (μ := μ)] with Q e1 e2 e3
  rw [e1, Pi.smul_apply, e2, e3, plTest_ψ, mulPl_ψ, toSp_smul]

/-- **`W_μ W^μ = −m² s(s+1)` for the operator `W^μ` applied twice**: for a test function `ψ`, `W^μ ψ` is the test
function `(1/i) plMat ψ` (`plStone_eq_plTest`), to which `W^μ` applies again; the Minkowski sum
`Σ_μ η_{μμ} W^μ (W^μ ψ)` of the Pauli–Lubanski operator built from the Stone generators is `−m² s(s+1) ψ` in `L²(μ)`,
`s = n/2`. -/
theorem pauliLubanski_sq_stone_twice (hm : 0 < m) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ A : SL2C, MeasurePreserving (shellAct A) μ μ) (F : ChartTest n) :
    ∑ μ', minkW μ' • plStone hm hμ μ' (F.plTest hm μ') =
      (-(m : ℂ) ^ 2 * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • F.toL2 hm μ := by
  have e : ∀ μ', plStone hm hμ μ' (F.plTest hm μ') =
      Complex.I⁻¹ • ((F.plTest hm μ').mulPl hm μ').toL2 hm μ :=
    fun μ' => (F.plTest hm μ').plStone_eq hm hμ μ'
  simp only [e]
  apply Lp.ext
  have hT : ∀ᵐ Q ∂μ, ∀ μ', (minkW μ' • (Complex.I⁻¹ • ((F.plTest hm μ').mulPl hm μ').toL2 hm μ) :
      Lp (Spinor n) 2 μ) Q =
      minkW μ' • (Complex.I⁻¹ •
        toSp n (plMat hm n Q μ' *ᵥ (Complex.I⁻¹ • (plMat hm n Q μ' *ᵥ F.ψ m Q)))) := by
    simp only [ae_all_iff]
    intro μ'
    filter_upwards [Lp.coeFn_smul (minkW μ') (Complex.I⁻¹ • ((F.plTest hm μ').mulPl hm μ').toL2 hm μ),
      Lp.coeFn_smul Complex.I⁻¹ (((F.plTest hm μ').mulPl hm μ').toL2 hm μ),
      ((F.plTest hm μ').mulPl hm μ').coeFn_toL2 hm (μ := μ)] with Q e1 e2 e3
    rw [e1, Pi.smul_apply, e2, Pi.smul_apply, e3, mulPl_ψ, plTest_ψ]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun μ' => minkW μ' • (Complex.I⁻¹ •
      ((F.plTest hm μ').mulPl hm μ').toL2 hm μ)), hT,
    Lp.coeFn_smul (-(m : ℂ) ^ 2 * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) (F.toL2 hm μ),
    F.coeFn_toL2 hm (μ := μ)] with Q h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4]
  simp only [h2]
  have hv := congrArg (toSp n) (F.sum_plMat_sq hm Q)
  simpa only [map_sum, toSp_smul, Matrix.mulVec_smul] using hv

end ChartTest

end

end Lightlike.Poincare
