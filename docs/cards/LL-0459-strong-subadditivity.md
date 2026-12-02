# Statement card: strong subadditivity of the von Neumann entropy (LL-0459)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.strong_subadditivity` (LL-0459), a wrapper of Physlib's `qConditionalEnt_strong_subadditivity` (QuantumInfo) |
| Files | `Lightlike/OperatorAlgebras/EntropyBell.lean` |
| Source | E. H. Lieb, M. B. Ruskai, J. Math. Phys. 14 (1973) 1938 (the original; not read, no open copy). Read instead: M. A. Nielsen, D. Petz, *A simple proof of the strong subadditivity inequality*, arXiv:quant-ph/0408130, eq. (1) |
| Card written | 2 Dec 2026, from the arXiv PDF of Nielsen–Petz (text extracted; the statement, eq. (1), read) and the Lean file (read). The comparison with Lieb–Ruskai is pending |

## 1. The source, word for word

Nielsen–Petz, §1: "The von Neumann entropy of a density matrix ρ is defined by S(ρ) ≡ −tr(ρ ln ρ). Suppose ρ_ABC is a
density matrix for a system with three components, A, B and C. The strong subadditivity inequality states that
S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC), (1)".

## 2. The Lean statement on `main`, verbatim

```lean
theorem strong_subadditivity (ρ : MState (d₁ × d₂ × d₃)) :
    qConditionalEnt ρ ≤ qConditionalEnt ρ.assoc'.traceRight
```

Its docstring: "Strong subadditivity of the von Neumann entropy (Lieb-Ruskai), in the form S(A|BC) ≤ S(A|B)."

## 3. Dictionary and differences

| Nielsen–Petz (1) | Lean | Remark |
|---|---|---|
| S(ρ_ABC) + S(ρ_B) ≤ S(ρ_AB) + S(ρ_BC) | S(A\|BC) ≤ S(A\|B), with S(A\|X) = S(AX) − S(X) | Equivalent: S(ABC) − S(BC) ≤ S(AB) − S(B) is (1) rearranged. The subsystem order (A = d₁, B = d₂, C = d₃) and the conditioning convention of Physlib's `qConditionalEnt` are taken from the docstring (PROXY: Physlib's definition not reread for this card). |
| finite-dimensional density matrices | `MState` on finite types | The same setting. |

## 4. Conjecture check

Not a conjecture: Lieb–Ruskai (1973); the statement is read in Nielsen–Petz (1). The proof is Physlib's.
