# Statement card: the trace class is the product of two Hilbert–Schmidt classes (LL-0236)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.CompactSpectral.schattenSum_one_mul_le`, `isTraceClass_iff`, `abs_apply_of_adjoint_apply_apply` (LL-0236) |
| Files | `Lightlike/OperatorAlgebras/Spectral/SchattenTrace.lean` and the CompactSpectral files |
| Source | G. Teschl, *Mathematical Methods in Quantum Mechanics*, AMS (2009), the author's online edition, Lemma 6.13 and (6.24), pp. 142–143 (with Lemma 6.12, p. 141) |
| Card written | 2 Dec 2026, from the author's PDF (text extracted; Lemmas 6.12 and 6.13 read) and the Lean file (read) |

## 1. The source, word for word

Lemma 6.12: "The spaces J_p(H) together with the norm ‖.‖_p are Banach spaces. Moreover,
‖K‖_p = sup{(Σ_j |⟨ψ_j, Kφ_j⟩|^p)^{1/p} | {ψ_j}, {φ_j} ONS}, (6.23)".

Lemma 6.13: "An operator is trace class if and only if it can be written as the product of two Hilbert–Schmidt operators,
K = K₁K₂, and in this case we have ‖K‖₁ ≤ ‖K₁‖₂ ‖K₂‖₂. (6.24)"

## 2. The Lean statement on `main` (the inequality), verbatim

```lean
theorem schattenSum_one_mul_le {A B : H →L[ℂ] H} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) {w : Set H}
    (b : HilbertBasis w ℂ H) :
    schattenSum 1 (A * B) ≤ ENNReal.ofReal
      (Real.sqrt (∑' i, ‖ContinuousLinearMap.adjoint A (b i)‖ ^ 2) * Real.sqrt (∑' i, ‖B (b i)‖ ^ 2))
```

`isTraceClass_iff` identifies the library's trace class with J₁: `IsTraceClass K ↔ IsCompactOperator K ∧ schattenSum 1 K < ⊤`. The "only if" half of Lemma 6.13, the factorisation K = (U|K|^{1/2})(|K|^{1/2}) into two Hilbert–Schmidt operators, is `isHilbertSchmidt_polarFactor_mul_sqrt_abs_and_sqrt_abs`, which its proof uses; the "if" half is (6.24) with `schattenSum_one_mul_le`.

## 3. Dictionary and differences

| Teschl | Lean | Remark |
|---|---|---|
| ‖K₁‖₂ | (Σᵢ ‖A* bᵢ‖²)^{1/2} over a Hilbert basis b | The Hilbert–Schmidt norm of A, computed as that of A* (equal), in one basis. |
| ‖K‖₁ | `schattenSum 1 (A * B)`, the sum of the singular values (an `ENNReal`) | The trace norm; the `ENNReal` value is finite exactly for trace-class operators. |

## 4. Conjecture check

Not a conjecture: Teschl, Lemma 6.13, read; proven here.
