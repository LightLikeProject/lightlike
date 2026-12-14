import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Lightlike.OperatorAlgebras.FiniteKMS
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Modular theory of a faithful state on a matrix algebra, and the KMS condition

For a matrix algebra `M_n(ℂ)` and a faithful state `ω(a) = Tr(ρ a)` with `ρ = exp (-H)`, the modular flow is
`σ_z(a) = exp (-i z H) a exp (i z H)` and the state is KMS at inverse temperature `1` for it: the correlation
functions `F(z) = Tr (e^{-H} b σ_z(a))` take the values `ω(b σ_s(a))` on the real line and `ω(σ_s(a) b)` on the line
`Im z = -1` (Witten, *Notes on some entanglement properties of quantum field theory*, arXiv:1803.04993, Section 4.2,
equations (4.46) and (4.47)). The modular operator of the vector `Ψ = ρ^{1/2}` in the Hilbert–Schmidt space is
`Δ(y) = ρ y ρ⁻¹` and `S(y) = ρ^{-1/2} y† ρ^{1/2}` is the antilinear involution with `S (a Ψ) = a† Ψ` and `Δ = S† S`
(Section 4.1, equations (4.4) and (4.11)).

The KMS condition itself is `Lightlike.OperatorAlgebras.IsKMS` of `FiniteKMS.lean`; `isKMS_boltz` shows that the modular
state satisfies it at inverse temperature `1`, and `not_isKMS_of_ne` that a non-Gibbs qubit state does not.
-/

open NormedSpace Matrix

noncomputable section

namespace Lightlike.OperatorAlgebras

variable {n : ℕ}

/-- The complexified Boltzmann factor `exp (z H)` of a matrix `H`. -/
def boltz (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := exp (z • H)

lemma boltz_add (H : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ) : boltz H (z + w) = boltz H z * boltz H w := by
  unfold boltz
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left z).smul_right w)

lemma boltz_comm (H : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ) : boltz H z * boltz H w = boltz H w * boltz H z := by
  rw [← boltz_add, ← boltz_add, add_comm]

lemma boltz_zero (H : Matrix (Fin n) (Fin n) ℂ) : boltz H 0 = 1 := by
  simp [boltz]

lemma boltz_neg_mul (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : boltz H (-z) * boltz H z = 1 := by
  rw [← boltz_add, neg_add_cancel, boltz_zero]

lemma boltz_mul_neg (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : boltz H z * boltz H (-z) = 1 := by
  rw [← boltz_add, add_neg_cancel, boltz_zero]

/-- **The state** `ω_H(a) = Tr (e^{-H} a)` (a state when `Tr e^{-H} = 1`; faithful when `H` is Hermitian). -/
def omega (H : Matrix (Fin n) (Fin n) ℂ) (a : Matrix (Fin n) (Fin n) ℂ) : ℂ := trace (boltz H (-1) * a)

/-- **The modular flow** `σ_z(a) = e^{-i z H} a e^{i z H}`, entire in `z`. -/
def flow (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  boltz H (-(Complex.I * z)) * a * boltz H (Complex.I * z)

/-- **The KMS condition at inverse temperature `1`** for the modular flow of `ω_H`:
`ω(b σ_{s - i}(a)) = ω(σ_s(a) b)` for every complex `s` (Witten, (4.47)). -/
theorem kms (H a b : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    omega H (b * flow H (s - Complex.I) a) = omega H (flow H s a * b) := by
  unfold omega flow
  set P := boltz H (-(Complex.I * s)) with hP
  set Q := boltz H (Complex.I * s) with hQ
  set e1 := boltz H (-1) with he1
  set E := boltz H 1 with hE
  have h1 : boltz H (-(Complex.I * (s - Complex.I))) = P * e1 := by
    rw [hP, he1, ← boltz_add]; congr 1; linear_combination Complex.I_sq
  have h2 : boltz H (Complex.I * (s - Complex.I)) = Q * E := by
    rw [hQ, hE, ← boltz_add]; congr 1; linear_combination (-1 : ℂ) * Complex.I_sq
  have hEe : E * e1 = 1 := by rw [hE, he1, boltz_mul_neg]
  have hPe : e1 * P = P * e1 := boltz_comm H _ _
  rw [h1, h2]
  calc trace (e1 * (b * (P * e1 * a * (Q * E))))
      = trace ((e1 * (b * (P * e1 * a))) * (Q * E)) := by simp only [Matrix.mul_assoc]
    _ = trace ((Q * E) * (e1 * (b * (P * e1 * a)))) := Matrix.trace_mul_comm _ _
    _ = trace (Q * (b * (P * e1 * a))) := by
        congr 1
        calc (Q * E) * (e1 * (b * (P * e1 * a))) = Q * ((E * e1) * (b * (P * e1 * a))) := by
              simp only [Matrix.mul_assoc]
          _ = Q * (b * (P * e1 * a)) := by rw [hEe, Matrix.one_mul]
    _ = trace ((Q * b) * (e1 * (P * a))) := by
        congr 1
        rw [← hPe]; simp only [Matrix.mul_assoc]
    _ = trace ((e1 * (P * a)) * (Q * b)) := Matrix.trace_mul_comm _ _
    _ = trace (e1 * (P * a * Q * b)) := by simp only [Matrix.mul_assoc]


/-- The Boltzmann factor of a Hermitian matrix at a real exponent is Hermitian. -/
lemma boltz_conjTranspose {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (boltz H (r : ℂ))ᴴ = boltz H (r : ℂ) := by
  unfold boltz
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  simp

/-- **The Tomita operator** `S(y) = ρ^{-1/2} y† ρ^{1/2}` for `ρ = e^{-H}`, an antilinear map on the
Hilbert–Schmidt space `M_n(ℂ)`: `S (a ρ^{1/2}) = a† ρ^{1/2}` (Witten, (4.4)). -/
def tomita (H : Matrix (Fin n) (Fin n) ℂ) (y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  boltz H ((1 / 2 : ℝ) : ℂ) * yᴴ * boltz H (((-1 / 2 : ℝ)) : ℂ)

/-- **The modular operator** `Δ(y) = ρ y ρ⁻¹` (Witten, (4.11)). -/
def modOp (H : Matrix (Fin n) (Fin n) ℂ) (y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  boltz H (-1) * y * boltz H 1

/-- `S` is an involution. -/
theorem tomita_tomita {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (y : Matrix (Fin n) (Fin n) ℂ) :
    tomita H (tomita H y) = y := by
  have hA := boltz_conjTranspose hH (1 / 2)
  have hB := boltz_conjTranspose hH (-1 / 2)
  have hAB : boltz H ((1 / 2 : ℝ) : ℂ) * boltz H (((-1 / 2 : ℝ)) : ℂ) = 1 := by
    rw [← boltz_add]; push_cast; ring_nf; simpa using boltz_zero H
  have hBA : boltz H (((-1 / 2 : ℝ)) : ℂ) * boltz H ((1 / 2 : ℝ) : ℂ) = 1 := by
    rw [← boltz_add]; push_cast; ring_nf; simpa using boltz_zero H
  unfold tomita
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA, hB]
  calc boltz H ((1 / 2 : ℝ) : ℂ) * (boltz H (((-1 / 2 : ℝ)) : ℂ) * (y * boltz H ((1 / 2 : ℝ) : ℂ))) *
        boltz H (((-1 / 2 : ℝ)) : ℂ)
      = (boltz H ((1 / 2 : ℝ) : ℂ) * boltz H (((-1 / 2 : ℝ)) : ℂ)) * y *
          (boltz H ((1 / 2 : ℝ) : ℂ) * boltz H (((-1 / 2 : ℝ)) : ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = y := by rw [hAB, Matrix.one_mul, Matrix.mul_one]

/-- **`Δ = S† S`** for the Hilbert–Schmidt inner product `⟪x, y⟫ = Tr (x† y)`: `⟪S y, S z⟫ = ⟪z, Δ y⟫`
(Witten, (4.11) and the definition of `Δ_Ψ` as `S_Ψ† S_Ψ`). -/
theorem inner_tomita {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (y z : Matrix (Fin n) (Fin n) ℂ) :
    trace ((tomita H y)ᴴ * tomita H z) = trace (zᴴ * modOp H y) := by
  have hA := boltz_conjTranspose hH (1 / 2)
  have hB := boltz_conjTranspose hH (-1 / 2)
  have hAA : boltz H ((1 / 2 : ℝ) : ℂ) * boltz H ((1 / 2 : ℝ) : ℂ) = boltz H 1 := by
    rw [← boltz_add]; congr 1; push_cast; ring
  have hBB : boltz H (((-1 / 2 : ℝ)) : ℂ) * boltz H (((-1 / 2 : ℝ)) : ℂ) = boltz H (-1) := by
    rw [← boltz_add]; congr 1; push_cast; ring
  unfold tomita modOp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA, hB]
  set A := boltz H ((1 / 2 : ℝ) : ℂ)
  set B := boltz H (((-1 / 2 : ℝ)) : ℂ)
  calc trace (B * (y * A) * (A * zᴴ * B))
      = trace (B * (B * (y * (A * A) * zᴴ))) := by
        rw [show B * (y * A) * (A * zᴴ * B) = (B * (y * A * (A * zᴴ))) * B by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = trace ((B * B) * (y * (A * A)) * zᴴ) := by simp only [Matrix.mul_assoc]
    _ = trace (zᴴ * (boltz H (-1) * y * boltz H 1)) := by
        rw [hAA, hBB, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- `S (a ρ^{1/2}) = a† ρ^{1/2}`: the defining property of the Tomita operator (Witten, (4.4)). -/
theorem tomita_apply {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (a : Matrix (Fin n) (Fin n) ℂ) :
    tomita H (a * boltz H (((-1 / 2 : ℝ)) : ℂ)) = aᴴ * boltz H (((-1 / 2 : ℝ)) : ℂ) := by
  have hB := boltz_conjTranspose hH (-1 / 2)
  have hAB : boltz H ((1 / 2 : ℝ) : ℂ) * boltz H (((-1 / 2 : ℝ)) : ℂ) = 1 := by
    rw [← boltz_add]; push_cast; ring_nf; simpa using boltz_zero H
  unfold tomita
  rw [Matrix.conjTranspose_mul, hB]
  calc boltz H ((1 / 2 : ℝ) : ℂ) * (boltz H (((-1 / 2 : ℝ)) : ℂ) * aᴴ) * boltz H (((-1 / 2 : ℝ)) : ℂ)
      = (boltz H ((1 / 2 : ℝ) : ℂ) * boltz H (((-1 / 2 : ℝ)) : ℂ)) * aᴴ * boltz H (((-1 / 2 : ℝ)) : ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hAB, Matrix.one_mul]

/-- **The modular flow is multiplicative**: `σ_z (a b) = σ_z(a) σ_z(b)` (conjugation by an invertible matrix). -/
theorem flow_mul (H a b : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : flow H z (a * b) = flow H z a * flow H z b := by
  unfold flow
  have h : boltz H (Complex.I * z) * boltz H (-(Complex.I * z)) = 1 := boltz_mul_neg H _
  calc boltz H (-(Complex.I * z)) * (a * b) * boltz H (Complex.I * z)
      = boltz H (-(Complex.I * z)) * a * (boltz H (Complex.I * z) * boltz H (-(Complex.I * z))) * b *
          boltz H (Complex.I * z) := by rw [h]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The modular flow is a one-parameter group**: `σ_{z + w} = σ_z ∘ σ_w`. -/
theorem flow_add (H a : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ) : flow H (z + w) a = flow H z (flow H w a) := by
  unfold flow
  have e1 : -(Complex.I * (z + w)) = -(Complex.I * z) + -(Complex.I * w) := by ring
  have e2 : Complex.I * (z + w) = Complex.I * w + Complex.I * z := by ring
  rw [e1, e2, boltz_add, boltz_add]
  simp only [Matrix.mul_assoc]

/-- **The state is invariant under its modular flow**: `ω(σ_z(a)) = ω(a)`. -/
theorem omega_flow (H a : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : omega H (flow H z a) = omega H a := by
  unfold omega flow
  have hc : boltz H (-1) * boltz H (-(Complex.I * z)) = boltz H (-(Complex.I * z)) * boltz H (-1) := boltz_comm H _ _
  have h : boltz H (Complex.I * z) * boltz H (-(Complex.I * z)) = 1 := boltz_mul_neg H _
  calc trace (boltz H (-1) * (boltz H (-(Complex.I * z)) * a * boltz H (Complex.I * z)))
      = trace ((boltz H (Complex.I * z) * (boltz H (-1) * boltz H (-(Complex.I * z)))) * a) := by
        rw [show boltz H (-1) * (boltz H (-(Complex.I * z)) * a * boltz H (Complex.I * z)) =
          (boltz H (-1) * (boltz H (-(Complex.I * z)) * a)) * boltz H (Complex.I * z) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = trace (boltz H (-1) * a) := by
        rw [hc, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- **The modular-flow KMS relation in the form of `FiniteKMS.lean`**: the state `Tr (e^{-H} ·)` satisfies
`IsKMS H (e^{-H}) 1`, i.e. `tr(ρ A B) = tr(ρ τ^{-i}(B) A)`; this is `kms` at `s = 0` (Witten (4.47)). -/
theorem isKMS_boltz (H : Matrix (Fin n) (Fin n) ℂ) : IsKMS H (boltz H (-1)) 1 := by
  intro A B
  have hk := kms H A B 0
  have c1 : -(Complex.I * (0 - Complex.I)) = (-1 : ℂ) := by
    have := Complex.I_sq; linear_combination this
  have c2 : Complex.I * (0 - Complex.I) = (1 : ℂ) := by
    have := Complex.I_sq; linear_combination -this
  unfold omega flow at hk
  rw [c1, c2, mul_zero, neg_zero, boltz_zero, Matrix.one_mul, Matrix.mul_one] at hk
  have hE : imagEvol H 1 B = boltz H 1 * B * boltz H (-1) := by
    unfold imagEvol boltz
    simp [neg_smul]
  have hρ : boltz H (-1) * boltz H 1 = 1 := boltz_neg_mul H 1
  have hρ' : boltz H 1 * boltz H (-1) = 1 := by simpa using boltz_mul_neg H 1
  have L : (boltz H (-1) * (B * (boltz H (-1) * A * boltz H 1))).trace = (B * (boltz H (-1) * A)).trace := by
    rw [show boltz H (-1) * (B * (boltz H (-1) * A * boltz H 1)) =
        (boltz H (-1) * (B * (boltz H (-1) * A))) * boltz H 1 by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hρ', Matrix.one_mul]
  have R : (boltz H (-1) * (boltz H 1 * B * boltz H (-1) * A)).trace = (B * (boltz H (-1) * A)).trace := by
    rw [show boltz H (-1) * (boltz H 1 * B * boltz H (-1) * A) =
        (boltz H (-1) * boltz H 1) * (B * (boltz H (-1) * A)) by simp only [Matrix.mul_assoc], hρ, Matrix.one_mul]
  rw [hE, ← hk, L, R]

/-! ### The tensor-product form (Witten, Section 4.1)

`H₁ ⊗ H₂ = ℂⁿ ⊗ ℂⁿ` in coordinates: a vector is `v : Fin n × Fin n → ℂ`, with `v (i, j)` the coefficient of `|i⟩|j⟩'`;
the operator `a ⊗ 1` is the Kronecker matrix `a ⊗ₖ 1`. For `Ψ = Σₖ cₖ |k⟩|k⟩'` with every `cₖ ≠ 0`, the Tomita operator
`S_Ψ ((a ⊗ 1) Ψ) = (a† ⊗ 1) Ψ` (Witten (4.4)) and the modular operator `Δ = S†S` with `Δ |j⟩|i⟩' = (|c_j|²/|c_i|²) |j⟩|i⟩'`
(4.11), that is `Δ = ρ₁ ⊗ ρ₂⁻¹` (4.26). For `ρ = e^{-H}` with diagonal `H`, the coefficient array of `y` identifies the
Hilbert–Schmidt picture above with this one, with `cₖ = e^{-hₖ/2}`, the diagonal of `ρ^{1/2}` (`matVec_tomita_diagonal`). -/

section Tensor

open scoped Kronecker

/-- `Ψ = Σₖ cₖ |k⟩|k⟩'` in coordinates. -/
def schmidtVec (c : Fin n → ℂ) : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then c p.1 else 0

/-- **The Tomita operator of `Ψ`** on `H₁ ⊗ H₂`: `(S v)(i, j) = conj (v (j, i)) c_j / conj c_i`. -/
def tomitaTensor (c : Fin n → ℂ) (v : Fin n × Fin n → ℂ) : Fin n × Fin n → ℂ :=
  fun p => star (v (p.2, p.1)) * c p.2 / star (c p.1)

/-- **The modular operator of `Ψ`**: `(Δ v)(j, i) = (|c_j|²/|c_i|²) v (j, i)`. -/
def modTensor (c : Fin n → ℂ) (v : Fin n × Fin n → ℂ) : Fin n × Fin n → ℂ :=
  fun p => ((Complex.normSq (c p.1) / Complex.normSq (c p.2) : ℝ) : ℂ) * v p

/-- The coefficient array of a matrix, `|i⟩|j⟩' ↦ y i j`. -/
def matVec (y : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => y p.1 p.2

/-- `((a ⊗ 1) Ψ)(i, j) = a i j c_j`. -/
lemma kron_one_mulVec_schmidtVec (a : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (i j : Fin n) :
    ((a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ schmidtVec c) (i, j) = a i j * c j := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (j, j)]
  · simp [schmidtVec]
  · rintro ⟨k, l⟩ - hkl
    simp only [kroneckerMap_apply, one_apply, schmidtVec]
    by_cases hl : j = l
    · subst hl
      have hk : k ≠ j := fun h => hkl (by rw [h])
      simp [hk]
    · simp [hl]
  · simp

/-- **`Ψ` is separating for `A = M_n ⊗ 1`**: `(a ⊗ 1) Ψ` determines `a`. -/
theorem kron_one_mulVec_schmidtVec_injective {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0)
    {a b : Matrix (Fin n) (Fin n) ℂ}
    (h : (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ schmidtVec c = (b ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ schmidtVec c) :
    a = b := by
  ext i j
  have hij := congrFun h (i, j)
  rw [kron_one_mulVec_schmidtVec, kron_one_mulVec_schmidtVec] at hij
  exact mul_right_cancel₀ (hc j) hij

/-- **`Ψ` is cyclic for `A = M_n ⊗ 1`**: every vector of `H₁ ⊗ H₂` is `(a ⊗ 1) Ψ`. -/
theorem exists_kron_one_mulVec_schmidtVec {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0) (v : Fin n × Fin n → ℂ) :
    ∃ a : Matrix (Fin n) (Fin n) ℂ, (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ schmidtVec c = v := by
  refine ⟨Matrix.of fun i j => v (i, j) / c j, ?_⟩
  funext ⟨i, j⟩
  rw [kron_one_mulVec_schmidtVec, of_apply, div_mul_cancel₀ _ (hc j)]

/-- **Witten (4.4)**: `S_Ψ ((a ⊗ 1) Ψ) = (a† ⊗ 1) Ψ`. -/
theorem tomitaTensor_apply {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0) (a : Matrix (Fin n) (Fin n) ℂ) :
    tomitaTensor c ((a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ schmidtVec c) =
      (aᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ schmidtVec c := by
  funext ⟨i, j⟩
  have hi : star (c i) ≠ 0 := star_ne_zero.mpr (hc i)
  simp only [tomitaTensor]
  rw [kron_one_mulVec_schmidtVec, kron_one_mulVec_schmidtVec, conjTranspose_apply, div_eq_iff hi, star_mul']
  ring

/-- **`Δ = S†S`** for the inner product `⟨v, w⟩ = Σ conj (v p) w p` of `H₁ ⊗ H₂`: `⟨S v, S w⟩ = ⟨w, Δ v⟩`. -/
theorem inner_tomitaTensor {c : Fin n → ℂ} (hc : ∀ k, c k ≠ 0) (v w : Fin n × Fin n → ℂ) :
    ∑ p, star (tomitaTensor c v p) * tomitaTensor c w p = ∑ p, star (w p) * modTensor c v p := by
  refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun ⟨i, j⟩ => ?_
  have hi : (starRingEnd ℂ) (c i) ≠ 0 := (map_ne_zero _).mpr (hc i)
  have hi' : c i ≠ 0 := hc i
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, tomitaTensor, modTensor]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def, map_div₀, map_mul, Complex.conj_conj]
  field_simp

/-- **Witten (4.11)**: `Δ |j⟩|i⟩' = (|c_j|²/|c_i|²) |j⟩|i⟩'`. -/
theorem modTensor_single (c : Fin n → ℂ) (j i : Fin n) :
    modTensor c (Pi.single (j, i) 1) =
      ((Complex.normSq (c j) / Complex.normSq (c i) : ℝ) : ℂ) • Pi.single (j, i) 1 := by
  funext p
  by_cases hp : p = (j, i)
  · subst hp; simp [modTensor]
  · simp [modTensor, hp]

/-- **Witten (4.26)**: `Δ = ρ₁ ⊗ ρ₂⁻¹` with `ρ₁ = ρ₂ = diag (|cₖ|²)` the reduced density matrices of `Ψ`. -/
theorem modTensor_eq_kron (c : Fin n → ℂ) (v : Fin n × Fin n → ℂ) :
    modTensor c v = (diagonal (fun k => (Complex.normSq (c k) : ℂ)) ⊗ₖ
      diagonal (fun k => ((Complex.normSq (c k) : ℂ))⁻¹)) *ᵥ v := by
  funext ⟨i, j⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single (i, j)]
  · simp only [modTensor, kroneckerMap_apply, diagonal_apply_eq]
    push_cast
    ring
  · rintro ⟨k, l⟩ - hkl
    simp only [kroneckerMap_apply, diagonal_apply]
    by_cases hk : i = k
    · subst hk
      have hl : j ≠ l := fun h => hkl (by rw [h])
      simp [hl]
    · simp [hk]
  · simp

/-- The Boltzmann factor of a diagonal Hamiltonian is diagonal. -/
lemma boltz_diagonal (h : Fin n → ℂ) (w : ℂ) :
    boltz (diagonal h) w = diagonal fun k => Complex.exp (w * h k) := by
  unfold boltz
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [← Complex.exp_eq_exp_ℂ]

/-- The scalar identity behind `matVec_tomita_diagonal`. -/
lemma tomita_diagonal_entry (hi hj : ℝ) (w : ℂ) :
    Complex.exp (((1 / 2 : ℝ) : ℂ) * (hi : ℂ)) * w * Complex.exp (((-1 / 2 : ℝ) : ℂ) * (hj : ℂ)) =
      w * Complex.exp (-(hj : ℂ) / 2) / star (Complex.exp (-(hi : ℂ) / 2)) := by
  have hs : star (Complex.exp (-(hi : ℂ) / 2)) = Complex.exp (-(hi : ℂ) / 2) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
  rw [hs, eq_div_iff (Complex.exp_ne_zero _)]
  have e1 : ((-1 / 2 : ℝ) : ℂ) * (hj : ℂ) = -(hj : ℂ) / 2 := by push_cast; ring
  have e2 : ((1 / 2 : ℝ) : ℂ) * (hi : ℂ) + -(hi : ℂ) / 2 = 0 := by push_cast; ring
  rw [e1]
  calc Complex.exp (((1 / 2 : ℝ) : ℂ) * (hi : ℂ)) * w * Complex.exp (-(hj : ℂ) / 2) * Complex.exp (-(hi : ℂ) / 2)
      = Complex.exp (((1 / 2 : ℝ) : ℂ) * (hi : ℂ) + -(hi : ℂ) / 2) * w * Complex.exp (-(hj : ℂ) / 2) := by
        rw [Complex.exp_add]; ring
    _ = w * Complex.exp (-(hj : ℂ) / 2) := by rw [e2, Complex.exp_zero, one_mul]

/-- **The identification with the Hilbert–Schmidt picture** in the Schmidt basis: for `ρ = e^{-H}` with `H = diag (hₖ)`
real, the coefficient array of `S y = ρ^{-1/2} y† ρ^{1/2}` is `S_Ψ` of the coefficient array of `y`, for
`Ψ = Σₖ e^{-hₖ/2} |k⟩|k⟩'`, the coefficient array of `ρ^{1/2}`. -/
theorem matVec_tomita_diagonal (h : Fin n → ℝ) (y : Matrix (Fin n) (Fin n) ℂ) :
    matVec (tomita (diagonal fun k => (h k : ℂ)) y) =
      tomitaTensor (fun k => Complex.exp (-(h k : ℂ) / 2)) (matVec y) := by
  funext ⟨i, j⟩
  simp only [matVec, tomita, boltz_diagonal, diagonal_mul, mul_diagonal, conjTranspose_apply, tomitaTensor]
  exact tomita_diagonal_entry (h i) (h j) _

end Tensor

/-- The Hamiltonian of a qubit with energy splitting `E`. -/
def qubitHam (E : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, E]

lemma boltz_qubit (E w : ℂ) : boltz (qubitHam E) w = Matrix.diagonal ![1, Complex.exp (w * E)] := by
  unfold boltz qubitHam
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]

/-- **A non-Gibbs state fails the KMS condition** (of `FiniteKMS.lean`): for the diagonal state `ρ = diag (p, q)` and the
qubit Hamiltonian `diag (0, E)`, `β`-KMS forces `p = q e^{β E}`, the Gibbs weights. -/
theorem not_isKMS_of_ne (E : ℂ) (β : ℝ) (p q : ℂ) (h : p ≠ q * Complex.exp (β * E)) :
    ¬ IsKMS (qubitHam E) (Matrix.diagonal ![p, q]) β := by
  intro hK
  have hk := hK (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  have hb : exp ((β : ℂ) • qubitHam E) = Matrix.diagonal ![1, Complex.exp (β * E)] := boltz_qubit E β
  have hb' : exp (-((β : ℂ) • qubitHam E)) = Matrix.diagonal ![1, Complex.exp (-β * E)] := by
    rw [← neg_smul]; exact boltz_qubit E (-β)
  simp only [imagEvol, hb, hb'] at hk
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.single_apply] at hk
  exact h (by linear_combination hk)

end Lightlike.OperatorAlgebras

end
