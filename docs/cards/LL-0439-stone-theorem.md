# Statement card: Stone's theorem, both directions (LL-0439)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.StoneMomentum.stone_theorem` (LL-0439); the existence half is `generator_stoneGroup` (LL-0438) |
| Files | `Lightlike/OperatorAlgebras/StoneMomentum/MomentumCapstone.lean` |
| Source | V. Moretti, *Mathematical foundations of quantum mechanics: an advanced short course*, arXiv:1508.06951, Theorem 142, p. 83; B. C. Hall, *Quantum Theory for Mathematicians*, GTM 267 (2013), chapter 10 (not read) |
| Card written | 2 Dec 2026, from the arXiv PDF of Moretti (text extracted; Theorem 142 read) and the Lean file (read) |

## 1. The source, word for word

"Theorem 142 (Stone theorem). Let ℝ ∋ t ↦ U_t ∈ B(H) be a strongly continuous one-parameter unitary group in the complex
Hilbert space H. The following facts hold. (a) There exists a unique selfadjoint operator, called the generator of the
group, A : D(A) → H in H, such that U_t = e^{−itA}, t ∈ ℝ. (88)". Parts (b) and (c) give A as the derivative of U_t and
the invariance of D(A); the catalogue note of LL-0439 records them, and that the converse direction is the paragraph
before the theorem.

## 2. The Lean statement on `main`, verbatim

```lean
theorem stone_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (∀ U : UnitaryGroup H, IsSelfAdjoint U.generator) ∧
      ∀ A : H →ₗ.[ℂ] H, IsSelfAdjoint A → ∃! U : UnitaryGroup H, U.generator = A
```

## 3. Dictionary and differences

| Moretti | Lean | Remark |
|---|---|---|
| the generator A with U_t = e^{−itA} | `U.generator`: Aψ = −i d/dt U_t ψ at t = 0 on the differentiability domain, so that formally U_t = e^{itA} (`Lightlike/OperatorAlgebras/UnitaryGroup.lean:71`) | **Convention**: the library's generator is minus Moretti's (U_t = e^{itA} against e^{−itA}). Self-adjointness and the bijection are unaffected by the sign. The generator is defined as the derivative (Moretti's (b)), not through the exponential. |
| (a) existence and uniqueness of A for a given U | first conjunct: every group's generator is self-adjoint | Uniqueness of A is automatic for a derivative. |
| the converse: every self-adjoint A generates a group | second conjunct, with uniqueness of U | Both directions are stated, as the milestone OP1 asks. |

## 4. Conjecture check

Not a conjecture: Moretti, Theorem 142, read; proven here.
