import Lightlike.TemperleyLieb.WeightedTrace

/-!
# Band sum of closed networks

Two closed networks that each pass once through the projector `p_c` can be joined along that band:
`tr (p R₁) · tr (p R₂) = Δ_c · tr (p R₁ p R₂)` for `R₁, R₂` in the Temperley–Lieb algebra of `c` strands
(`mtr_band_sum`), since `p R p` is a multiple of `p` (`proj_absorb`). It holds wherever `p_c` is defined, in
particular at the root of unity for `c ≤ r - 2`.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The Markov trace of the projector `p_c` is `Δ_c`. -/
lemma mtr_jwAt (q : kˣ) {c : ℕ} (hd : ∀ j, j < c → chebD (loopVal q) j ≠ 0) :
    mtr q c (jwAt q 0 c) = chebD (loopVal q) c :=
  closedVal_trace_jw q c hd c le_rfl

/-- **Band sum of two closed networks through the projector `p_c`**:
`tr (p R₁) · tr (p R₂) = Δ_c · tr (p R₁ p R₂)` for `R₁, R₂` in the Temperley–Lieb algebra of `c` strands. -/
theorem mtr_band_sum (q : kˣ) {c : ℕ} (hd : ∀ j, j < c → chebD (loopVal q) j ≠ 0)
    {R₁ R₂ : Module.End k (ModelSpace k)} (h₁ : R₁ ∈ CSub q (c - 1)) (h₂ : R₂ ∈ CSub q (c - 1)) :
    mtr q c (jwAt q 0 c * R₁) * mtr q c (jwAt q 0 c * R₂) =
      chebD (loopVal q) c * mtr q c (jwAt q 0 c * R₁ * jwAt q 0 c * R₂) := by
  obtain ⟨ε₁, -, e₁⟩ := proj_absorb q hd h₁
  obtain ⟨ε₂, -, e₂⟩ := proj_absorb q hd h₂
  have hp := (jwProps_of_le (isTL_shift q 0) c hd c le_rfl).idem
  have hp' : (jwAt q 0 c : Module.End k (ModelSpace k)) * jwAt q 0 c = jwAt q 0 c := hp
  rw [e₁, e₂, smul_mul_assoc, smul_mul_assoc, hp', e₂, smul_smul, mtr_smul, mtr_smul, mtr_smul, mtr_jwAt q hd]
  ring

end Lightlike.TemperleyLieb
