# Statement card: the bosonic and fermionic Shale theorems (LL-0333, LL-0381)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.fockRepOf_implements_iff` (LL-0333); `Lightlike.OperatorAlgebras.CARShale.fermionic_shale_iff` (LL-0381) |
| Files | `Lightlike/OperatorAlgebras/FockShale/Summary.lean`; `Lightlike/OperatorAlgebras/CARShaleNec.lean` |
| Source | J. Dereziński, arXiv:math-ph/0511030, Theorem 24, p. 27 (bosonic) and Theorem 31, p. 32 (fermionic) |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; Theorems 24 and 31 read) and the Lean files (read) |

## 1. The source, word for word

Theorem 24 (Shale Theorem): "1) Let r ∈ Sp(Y). Then the following conditions are equivalent: a) There exists
U ∈ U(Γ_s(Z)) such that U W(y) U* = W(ry), y ∈ Y. (45) b) r ∈ Sp₂(Y). 2) If the above conditions are satisfied, then U is
defined uniquely up to a" phase.

Theorem 31: "1) Let r ∈ O(Y). Then the following conditions are equivalent: a) There exists U ∈ U(Γ_a(Z)) such that
U φ(y) U* = φ(ry), y ∈ Y. (56) b) r ∈ O₂(Y) 2) For r ∈ O₂(Y), the unitary operator U satisfying (56) is defined uniquely up
to a phase factor."

## 2. The Lean statements on `main`, verbatim

```lean
theorem fockRepOf_implements_iff (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (T : Bogoliubov h) :
    Implements (fockRepOf h).toCCRRep T ↔ IsHilbertSchmidt T.betaPart

theorem fermionic_shale_iff :
    (∃ U : Γ ≃ₗᵢ[ℂ] Γ, ∀ w x, U (fockField B b w x) = fockField B b (R w) (U x)) ↔
      Summable fun j : ι => ‖betaPart R (b j)‖ ^ 2
```

## 3. Dictionary and differences

| Dereziński | Lean | Remark |
|---|---|---|
| r ∈ Sp₂(Y) | `IsHilbertSchmidt T.betaPart` | Read as the standard condition that the antilinear part of r is Hilbert–Schmidt. Dereziński's definition of Sp₂(Y) was not reread for this card (PROXY); the catalogue note of LL-0333 refers to the comparison with Theorem 24, p. 27, made (and read) for the earlier Shale entry. |
| r ∈ O₂(Y) | `Summable fun j => ‖betaPart R (b j)‖ ^ 2` over a Hilbert basis b | The Hilbert–Schmidt condition written as a sum over a basis. The catalogue note of LL-0381 records the comparison with Theorem 31 and Proposition 1, p. 32, as read. |
| uniqueness up to a phase (part 2) | separate results (`implementer_unique`, LL-0390, fermionic) | Part 2 is catalogued separately. |

## 4. Conjecture check

Not a conjecture: Dereziński, Theorems 24 and 31, read; proven here.
