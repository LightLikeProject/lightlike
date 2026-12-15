import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic

/-!
# Wigner matrices and the moments of the semicircle law (statements)

Anderson–Guionnet–Zeitouni, *An Introduction to Random Matrices*, §2.1, (2.1.1)–(2.1.2): independent families of
i.i.d. centred real random variables `Z_{i,j}` (`i < j`) and `Y_i` with `E Z_{1,2}² = 1` and all moments finite; the
Wigner matrix `X_N` has entries `X_N(i, j) = X_N(j, i) = Z_{i,j}/√N` for `i < j` and `X_N(i, i) = Y_i/√N`.

* p1: `WignerEntries`, `wignerMatrix` (real symmetric); `HermitianWignerEntries`, `hermitianWignerMatrix`
  (Hermitian: complex entries above the diagonal with `E Z = 0`, `E |Z|² = 1`, real diagonal).
* m1: `WignerMomentsConverge`: for every `k`, the expected moments `m_k^N = (1/N) E tr X_N^k` converge to `C_{k/2}`
  for even `k` and to `0` for odd `k` (AGZ, Lemma 2.1.6).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Lightlike.RandomGeometry.Wigner

/-- The independent entries: the pairs `i < j` above the diagonal, and the diagonal places `i`. -/
abbrev EntryIndex : Type := {p : ℕ × ℕ // p.1 < p.2} ⊕ ℕ

/-- **Wigner entries** (AGZ (2.1.1)): independent families of i.i.d. centred real random variables `Z i j` (`i < j`)
and `Y i`, with `E (Z 0 1)² = 1` and all absolute moments finite. -/
structure WignerEntries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- the entries above the diagonal, used for `i < j` -/
  Z : ℕ → ℕ → Ω → ℝ
  /-- the diagonal entries -/
  Y : ℕ → Ω → ℝ
  indep : iIndepFun (fun e : EntryIndex => Sum.elim (fun p => Z p.1.1 p.1.2) Y e) μ
  identZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) μ μ
  identY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ
  meanZ : ∫ ω, Z 0 1 ω ∂μ = 0
  meanY : ∫ ω, Y 0 ω ∂μ = 0
  varZ : ∫ ω, Z 0 1 ω ^ 2 ∂μ = 1
  momZ : ∀ k : ℕ, Integrable (fun ω => |Z 0 1 ω| ^ k) μ
  momY : ∀ k : ℕ, Integrable (fun ω => |Y 0 ω| ^ k) μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The Wigner matrix** `X_N` (AGZ (2.1.2)), already scaled by `1/√N`. -/
noncomputable def wignerMatrix (W : WignerEntries μ) (N : ℕ) (ω : Ω) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  if (i : ℕ) < j then W.Z i j ω / √N else if (j : ℕ) < i then W.Z j i ω / √N else W.Y i ω / √N

/-- **Hermitian Wigner entries**: as `WignerEntries`, with complex entries `Z i j` (`i < j`) of mean `0` and
`E |Z 0 1|² = 1`, and real diagonal entries `Y i`. -/
structure HermitianWignerEntries {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- the entries above the diagonal, used for `i < j` -/
  Z : ℕ → ℕ → Ω → ℂ
  /-- the diagonal entries -/
  Y : ℕ → Ω → ℝ
  indep : iIndepFun (fun e : EntryIndex => Sum.elim (fun p => Z p.1.1 p.1.2) (fun i ω => (Y i ω : ℂ)) e) μ
  identZ : ∀ i j, i < j → IdentDistrib (Z i j) (Z 0 1) μ μ
  identY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ
  meanZ : ∫ ω, Z 0 1 ω ∂μ = 0
  meanY : ∫ ω, Y 0 ω ∂μ = 0
  varZ : ∫ ω, ‖Z 0 1 ω‖ ^ 2 ∂μ = 1
  momZ : ∀ k : ℕ, Integrable (fun ω => ‖Z 0 1 ω‖ ^ k) μ
  momY : ∀ k : ℕ, Integrable (fun ω => |Y 0 ω| ^ k) μ

/-- **The Hermitian Wigner matrix**: `Z i j/√N` above the diagonal, its conjugate below, `Y i/√N` on it. -/
noncomputable def hermitianWignerMatrix (W : HermitianWignerEntries μ) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ := fun i j =>
  if (i : ℕ) < j then W.Z i j ω / (√N : ℝ) else if (j : ℕ) < i then star (W.Z j i ω) / (√N : ℝ)
  else (W.Y i ω : ℂ) / (√N : ℝ)

/-- The Hermitian Wigner matrix is Hermitian. -/
theorem hermitianWignerMatrix_isHermitian (W : HermitianWignerEntries μ) (N : ℕ) (ω : Ω) :
    (hermitianWignerMatrix W N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermitianWignerMatrix]
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · simp [h, not_lt.2 h.le, star_div₀]
  · have : i = j := Fin.ext h
    subst this
    simp [star_div₀]
  · simp [h, not_lt.2 h.le, star_div₀]

/-- The expected moment `m_k^N = (1/N) E tr X_N^k`. -/
noncomputable def expMoment (W : WignerEntries μ) (N k : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ ω, (wignerMatrix W N ω ^ k).trace ∂μ

/-- The moments of the standard semicircle law: `C_{k/2}` for even `k`, `0` for odd `k`. -/
def semicircleMoment (k : ℕ) : ℕ := if Even k then catalan (k / 2) else 0

/-- m1: **Wigner's theorem by moments** (AGZ, Lemma 2.1.6): for every Wigner matrix on a probability space and every
`k`, `m_k^N → m_k`. -/
def WignerMomentsConverge : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : WignerEntries μ) (k : ℕ),
    Tendsto (fun N => expMoment W N k) atTop (𝓝 (semicircleMoment k))

lemma catalan_four : catalan 4 = 14 := by
  rw [catalan_succ]
  simp [Fin.sum_univ_succ, catalan_zero, catalan_one, catalan_two, catalan_three]

/-- t1: the semicircle moments at `k = 2, 4, 6, 8` are `1, 2, 5, 14`. -/
theorem semicircleMoment_two_four_six_eight :
    semicircleMoment 2 = 1 ∧ semicircleMoment 4 = 2 ∧ semicircleMoment 6 = 5 ∧ semicircleMoment 8 = 14 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [semicircleMoment, Nat.even_iff, catalan_one, catalan_two, catalan_three, catalan_four]

namespace WignerEntries

variable (W : WignerEntries μ)

lemma wignerMatrix_symm (N : ℕ) (ω : Ω) (i j : Fin N) : wignerMatrix W N ω j i = wignerMatrix W N ω i j := by
  unfold wignerMatrix
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · simp [h, not_lt.2 h.le]
  · have : i = j := Fin.ext h
    subst this; rfl
  · simp [h, not_lt.2 h.le]

lemma integrable_Z_sq {i j : ℕ} (h : i < j) : Integrable (fun ω => W.Z i j ω ^ 2) μ := by
  have hint : Integrable (fun ω => W.Z 0 1 ω ^ 2) μ := by
    refine (W.momZ 2).congr (Eventually.of_forall fun ω => ?_)
    simp [sq_abs]
  exact ((W.identZ i j h).comp (continuous_pow 2).measurable).integrable_iff.2 hint

lemma integral_Z_sq {i j : ℕ} (h : i < j) : ∫ ω, W.Z i j ω ^ 2 ∂μ = 1 :=
  ((W.identZ i j h).comp (continuous_pow 2).measurable).integral_eq.trans W.varZ

lemma integrable_Y_sq (i : ℕ) : Integrable (fun ω => W.Y i ω ^ 2) μ := by
  have hint : Integrable (fun ω => W.Y 0 ω ^ 2) μ := by
    refine (W.momY 2).congr (Eventually.of_forall fun ω => ?_)
    simp [sq_abs]
  exact ((W.identY i).comp (continuous_pow 2).measurable).integrable_iff.2 hint

lemma integral_Y_sq (i : ℕ) : ∫ ω, W.Y i ω ^ 2 ∂μ = ∫ ω, W.Y 0 ω ^ 2 ∂μ :=
  ((W.identY i).comp (continuous_pow 2).measurable).integral_eq

lemma integrable_Y (i : ℕ) : Integrable (W.Y i) μ := by
  have hint : Integrable (W.Y 0) μ := by
    have h := W.momY 1
    simp only [pow_one] at h
    exact (integrable_norm_iff (W.identY 0).aemeasurable_fst.aestronglyMeasurable).1 h
  exact (W.identY i).integrable_iff.2 hint

lemma integral_Y (i : ℕ) : ∫ ω, W.Y i ω ∂μ = 0 := (W.identY i).integral_eq.trans W.meanY

/-- The entries of `X_N²` on average: `E X_N(i, j)² = 1/N` off the diagonal and `E Y₀²/N` on it. -/
lemma integral_wignerMatrix_sq (N : ℕ) (i j : Fin N) :
    Integrable (fun ω => wignerMatrix W N ω i j ^ 2) μ ∧
      ∫ ω, wignerMatrix W N ω i j ^ 2 ∂μ =
        (N : ℝ)⁻¹ + if i = j then ((∫ ω, W.Y 0 ω ^ 2 ∂μ) - 1) / N else 0 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : ((√(N : ℝ)) ^ 2) = N := Real.sq_sqrt hN
  have key : ∀ f : Ω → ℝ, Integrable (fun ω => f ω ^ 2) μ →
      Integrable (fun ω => (f ω / √(N : ℝ)) ^ 2) μ ∧
        ∫ ω, (f ω / √(N : ℝ)) ^ 2 ∂μ = (∫ ω, f ω ^ 2 ∂μ) / N := fun f hf => by
    have e : (fun ω => (f ω / √(N : ℝ)) ^ 2) = fun ω => f ω ^ 2 / N := by
      funext ω; rw [div_pow, hsq]
    rw [e]
    exact ⟨hf.div_const _, integral_div _ _⟩
  unfold wignerMatrix
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · have hij : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    simp only [h, ite_true, hij, ite_false, add_zero]
    obtain ⟨h1, h2⟩ := key _ (W.integrable_Z_sq h)
    exact ⟨h1, by rw [h2, W.integral_Z_sq h, one_div]⟩
  · have hij : i = j := Fin.ext h
    subst hij
    simp only [lt_irrefl, ite_false, ite_true]
    obtain ⟨h1, h2⟩ := key _ (W.integrable_Y_sq i)
    refine ⟨h1, ?_⟩
    rw [h2, W.integral_Y_sq]
    rcases eq_or_ne (N : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp; ring
  · have hij : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
    simp only [not_lt.2 h.le, ite_false, h, ite_true, hij, add_zero]
    obtain ⟨h1, h2⟩ := key _ (W.integrable_Z_sq h)
    exact ⟨h1, by rw [h2, W.integral_Z_sq h, one_div]⟩

/-- **The second moment**: `m_2^N = 1 + (E Y₀² − 1)/N`. -/
theorem expMoment_two (N : ℕ) (hN : 1 ≤ N) :
    expMoment W N 2 = 1 + ((∫ ω, W.Y 0 ω ^ 2 ∂μ) - 1) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have htr : ∀ ω, (wignerMatrix W N ω ^ 2).trace = ∑ i, ∑ j, wignerMatrix W N ω i j ^ 2 := fun ω => by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [W.wignerMatrix_symm N ω i j]
  simp only [expMoment, htr]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (W.integral_wignerMatrix_sq N i j).1]
  simp_rw [integral_finsetSum _ fun j _ => (W.integral_wignerMatrix_sq N _ j).1,
    fun i j => (W.integral_wignerMatrix_sq N i j).2]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

/-- t1 at `k = 2`: **the second moment tends to `1 = C_1`**. -/
theorem tendsto_expMoment_two : Tendsto (fun N => expMoment W N 2) atTop (𝓝 (semicircleMoment 2 : ℝ)) := by
  have h : semicircleMoment 2 = 1 := semicircleMoment_two_four_six_eight.1
  rw [h, Nat.cast_one]
  have hlim : Tendsto (fun N : ℕ => 1 + ((∫ ω, W.Y 0 ω ^ 2 ∂μ) - 1) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (W.expMoment_two N hN).symm

/-- t1 at `k = 1`: **the first moment vanishes**, `m_1^N = 0 = m_1`. -/
theorem expMoment_one (N : ℕ) : expMoment W N 1 = semicircleMoment 1 := by
  have h : semicircleMoment 1 = 0 := by simp [semicircleMoment, Nat.even_iff]
  rw [h, Nat.cast_zero, expMoment]
  simp only [pow_one, Matrix.trace, Matrix.diag, wignerMatrix, lt_irrefl, ite_false]
  rw [integral_finsetSum _ fun (i : Fin N) _ => (W.integrable_Y (i : ℕ)).div_const (√(N : ℝ))]
  simp [integral_div, W.integral_Y]

end WignerEntries

end Lightlike.RandomGeometry.Wigner
