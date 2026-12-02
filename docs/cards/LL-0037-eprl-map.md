# Statement card: the EPRL map is equivariant and isometric, and satisfies weak simplicity (LL-0037, SF5c)

| | |
|---|---|
| Result | `Lightlike.Spin4.eprlMap_equivariant`, `eprlMap_isometry`, `eprl_weak_simplicity` (LL-0037); uniqueness `eprlMap_unique` (LL-0431), the action on intertwiners (LL-0433) |
| Files | `Lightlike/Spin4/EPRL.lean` |
| Source | J. Engle, E. Livine, R. Pereira, C. Rovelli, *LQG vertex with finite Immirzi parameter*, arXiv:0711.0146, Section III, eqs. (25)–(27) |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; §III up to the intertwiner construction read) and the Lean file (read) |

## 1. The source, word for word

§III (Euclidean theory): the constraint fixes the ratio of the Casimirs, with solutions "((γ+1)/(γ−1))² (j⁺)² = (j⁻)²" in
the ordering chosen (25); then "k = j⁺ + j⁻ for 0 < γ < 1, k = j⁺ − j⁻ for γ > 1" (27): "for γ < 1, the constraint selects
the highest irreducible in the decomposition of H_(j⁺,j⁻) when viewed as the carrying space of a reducible representation
under the action of the SU(2) subgroup: H_(j⁺,j⁻) = H_|j⁺−j⁻| ⊕ … ⊕ H_{j⁺+j⁻}." The embedding uses "the Clebsch-Gordan
coefficients that gives the embedding of the lowest (resp. highest) SU(2) irreducible … into the representation (j⁺, j⁻)".

## 2. The Lean statements on `main`, verbatim

```lean
theorem eprlMap_equivariant (g : SU2) :
    (spinMat n g ⊗ₖ spinMat m g) * eprlMap n m = eprlMap n m * spinMat (n + m) g

theorem eprlMap_isometry : (eprlMap n m)ᴴ * eprlMap n m = 1

theorem eprl_weak_simplicity (hγ : 0 < γ) (hγ1 : γ < 1) (h : IsEPRLLabel γ (n + m) n m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X 1 1 = -X 0 0) :
    (eprlMap n m)ᴴ * simplicityOp γ n m X * eprlMap n m = 0
```

## 3. Dictionary and differences

| EPRL | Lean | Remark |
|---|---|---|
| (j⁺, j⁻) with k = j⁺ + j⁻, γ < 1 | doubled spins n = 2j⁺, m = 2j⁻, the map V_{n+m} → V_n ⊗ V_m | The highest irreducible, k = j⁺ + j⁻. The labels j± = (1 ± γ)j/2 satisfy (25) and (27). |
| the Clebsch–Gordan embedding of the highest irreducible | `eprlMap n m`, an isometric SU(2)-equivariant map | Isometry and equivariance characterise it up to a phase (LL-0431). |
| the simplicity constraints imposed weakly | `eprl_weak_simplicity`: the compressed simplicity operator vanishes on the image, for EPRL labels and traceless X | Weak (matrix-element) form, for 0 < γ < 1; the γ > 1 branch (k = j⁺ − j⁻) is not in this result. |

## 4. Conjecture check

Not a conjecture: EPRL §III, read; proven here for 0 < γ < 1.
