# Statement card: a state of a finite quantum system is β-KMS iff it is the Gibbs state (LL-0183)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.isKMS_iff_eq_gibbs`, `Lightlike.OperatorAlgebras.isKMS_gibbs` (LL-0183) |
| Files | `Lightlike/OperatorAlgebras/FiniteKMS.lean` |
| Source | V. Jakšić, Y. Ogata, Y. Pautrat, C.-A. Pillet, *Entropic fluctuations in quantum statistical mechanics*, arXiv:1106.3786, Proposition 2.20, p. 53 |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; Proposition 2.20 and its proof read) and the Lean file (read) |

## 1. The source, word for word

"Proposition 2.20 ρ is a β-KMS state iff ρ = ρ_β." The proof sets X = ρe^{βH} and A = e^{βH}C in the KMS condition
"tr(ρe^{βH}Be^{−βH}A) = tr(ρAB)", gets [X, B] = 0 for all B, hence ρ = αe^{−βH}, "The constant α is now determined by the
normalization condition tr(ρ) = 1."

## 2. The Lean statement on `main`, verbatim

```lean
theorem isKMS_iff_eq_gibbs (H ρ : Matrix n n ℂ) (β : ℝ) (hZ : (exp (-((β : ℂ) • H))).trace ≠ 0) (hρ : ρ.trace = 1) :
    IsKMS H ρ β ↔ ρ = gibbs H β
```

## 3. Dictionary and differences

| JOPP | Lean | Remark |
|---|---|---|
| a state ρ (a density matrix) and H self-adjoint | any matrices H, ρ with tr ρ = 1 and tr e^{−βH} ≠ 0 | The Lean statement does not assume H self-adjoint or ρ positive; tr e^{−βH} ≠ 0 replaces the positivity that makes ρ_β well defined. It is more general, not weaker. |
| ρ_β = e^{−βH}/tr e^{−βH} | `gibbs H β` | The same. |

## 4. Conjecture check

Not a conjecture: JOPP, Proposition 2.20, read; proven here.
