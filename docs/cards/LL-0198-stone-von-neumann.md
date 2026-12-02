# Statement card: the Stone–von Neumann theorem (LL-0198)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.stone_von_neumann`, `Lightlike.OperatorAlgebras.isIrreducible_iff_finrank_vnRange` (LL-0198); `stone_von_neumann_irreducible` (LL-0199) |
| Files | `Lightlike/OperatorAlgebras/StoneVN.lean` |
| Source | J. Dereziński, *Introduction to representations of the canonical commutation and anticommutation relations*, LNP 695 (2006), arXiv:math-ph/0511030, Theorem 4 and Corollary 1, p. 12 |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; Theorem 4 and Corollary 1 read) and the Lean file (read) |

## 1. The source, word for word

Theorem 4 (The Stone–von Neumann theorem): "Suppose that (Y, ω) is a finite dimensional symplectic space and (18) a
regular representation of the CCR. Suppose that we fix an identification of Y with X^# ⊕ X. Then, there exists a Hilbert
space K and a unitary operator U : L²(X) ⊗ K → H such that W^π(η, q)U = U e^{i(ηx+qD)} ⊗ 1_K. The representation of the
CCR (18) is irreducible iff K = ℂ." Corollary 1: "two regular irreducible representations of the CCR … are unitarily
equivalent."

## 2. The Lean statement on `main`, verbatim

```lean
theorem stone_von_neumann (R : CCRRep h K) :
    ∃ (ι : Type uK) (g : ι → K), (∀ i, vnProj R (g i) = g i ∧ ‖g i‖ = 1) ∧
      IsHilbertSum ℂ (fun i => orbitSpan R (g i)) (fun i => (orbitSpan R (g i)).subtypeₗᵢ) ∧
      ∀ i, ∃ S : FockRep h (orbitSpan R (g i)),
        S.toCCRRep = R.restrict (orbitSpan R (g i)) (orbitSpan_invariant R (g i))
```

## 3. Dictionary and differences

| Dereziński | Lean | Remark |
|---|---|---|
| L²(X) ⊗ K with the Schrödinger representation e^{i(ηx+qD)} | the Hilbert sum over an orthonormal basis gᵢ of ran P₀ of cyclic subspaces, each a Fock representation | **Representation**: the Fock and the Schrödinger representations are unitarily equivalent (the Bargmann transform, not formalised); the docstring says so. K ≅ ℓ²(ι). |
| (Y, ω) a finite-dimensional symplectic space | a finite-dimensional complex inner product space h, σ = Im⟨·,·⟩ | A choice of complex structure. |
| "irreducible iff K = ℂ" | `isIrreducible_iff_finrank_vnRange`, for K nontrivial | The zero space is excluded; Dereziński's statement fails there (a degenerate case). |

## 4. Conjecture check

Not a conjecture: Dereziński, Theorem 4, read; proven here.
