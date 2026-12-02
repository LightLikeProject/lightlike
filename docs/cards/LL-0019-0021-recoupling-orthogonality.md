# Statement card: orthonormal 4-valent intertwiners, 6j orthogonality and 15j orthogonality (LL-0019, LL-0021)

| | |
|---|---|
| Results | `Lightlike.Recoupling.sum_fourJ_mul_fourJ` and `sixJSym_orth_all` (LL-0019, SF4 item m1); `sum_fifteenJ_mul_fifteenJ` (LL-0021, SF4 item m1) |
| Files | `Lightlike/Recoupling/Intertwiner.lean`, lines 71 and 249; `Lightlike/Recoupling/Orthogonality.lean`, line 913 |
| Source | P. Martin-Dussaud, *A primer of group theory for loop quantum gravity and spin-foams*, arXiv:1902.08439 (v6): §5.4 eq. (49), §5.5 eqs. (50)–(51), §5.6 eqs. (72)–(73) and (79) (the registered locations are §5.4, §5.5 and §5.6) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (§5.4 to the end of §5.6; the Yutsis diagrams are lost in the extraction) and the Lean files (statements read, not the proofs) |

## 1. The source, word for word

- §5.4, after (48): "The 4jm-symbol also satisfy orthogonality relations: Σ_{m1,m2,m3} (j1 j2 j3 j4; m1 m2 m3 m4)^{(j12)}
  (j1 j2 j3 l4; m1 m2 m3 n4)^{(l12)} = δ_{j12 l12} δ_{j4 l4} δ_{m4 n4} / ((2j12 + 1)(2j4 + 1)). (49)"
- §5.5: "In the previous section, we have exhibited an orthonormal basis for Inv_{SU(2)}(⊗_{i=1}^4 Q_{ji}). It is built from
  one possible decomposition of ⊗ Q_{ji} into irreps. Another possible decomposition leads to another basis" (51), and the
  6j symbol is the change-of-basis coefficient between the two.
- §5.6, eq. (79): "We also have the 15j-symbol", defined by a Yutsis diagram, with "there is no consensus about which
  convention should be used to define the 15j-symbol".

## 2. The Lean statements on `main`, verbatim

```lean
theorem sum_fourJ_mul_fourJ (j₁ j₂ j₃ j₄ k k' : ℕ) :
    ∑ m₁ ∈ Icc (-(j₁ : ℤ)) j₁, ∑ m₂ ∈ Icc (-(j₂ : ℤ)) j₂, ∑ m₃ ∈ Icc (-(j₃ : ℤ)) j₃, ∑ m₄ ∈ Icc (-(j₄ : ℤ)) j₄,
      fourJ j₁ j₂ j₃ j₄ k m₁ m₂ m₃ m₄ * fourJ j₁ j₂ j₃ j₄ k' m₁ m₂ m₃ m₄ =
    if k = k' ∧ Tri j₁ j₂ k ∧ Tri k j₃ j₄ then 1 else 0

theorem sixJSym_orth_all (B A E F q r : ℕ) :
    ∑ x ∈ range (B + A + 1), ((x : ℝ) + 1) * ((q : ℝ) + 1) * (sixJSym B A x E F q * sixJSym B A x E F r) =
    if q = r ∧ Tri A E q ∧ Tri B q F then 1 else 0
```

and `sum_fifteenJ_mul_fifteenJ` (Orthogonality.lean, line 913): for fixed `a₀`, `b₀` and rungs `c`, summed over `a₁ … a₄`
with the weights `Π (a_t + 1)`, the product of two 15j symbols of the first kind is δ_{bb′}/Π_{t=1}^4 (b_t + 1) on admissible
vertices, and 0 otherwise (doubled units).

## 3. Dictionary and differences

| Martin-Dussaud | Lean | Remark |
|---|---|---|
| 4jm symbol with intermediate spin j12, normalised as in (49) | `fourJ … k`, with Σ over all four m | **Normalisation.** Lean's `fourJ` is the orthonormal intertwiner, √(2j12+1) times the 4jm symbol. Summing (49) over m4 = n4 and multiplying by 2j12 + 1 gives Lean's δ_{kk′}. Doubled units: Lean's `k` is 2j12. |
| the 6j symbol as the change of basis between two orthonormal bases (§5.5) | `sixJSym_orth_all`, with weights (x+1)(q+1) = (2j+1)(2j′+1) | Orthogonality of a change of basis between orthonormal bases is immediate. **An explicit orthogonality equation for the 6j symbol was not found** in the extracted text of §5.5 (its diagrams are lost), so this part of the comparison is a consequence of (50)–(51), not a quoted equation. |
| the 15j symbol (79) | `fifteenJ` "of the first kind", with its orthogonality | **The registered location §5.6 defines the 15j symbol but states no orthogonality relation.** Martin-Dussaud also says there are "5 topologically distinct 15j-symbols" with no agreed convention. The Lean orthogonality is therefore not compared with this source. The comparison stays pending; a source that states 15j orthogonality is needed. |

Admissibility: Lean's right-hand sides include the triangle conditions explicitly (`Tri`), where the source's δ's are
implicit on admissible labels. The statements agree on admissible labels and are 0 otherwise.

## 4. Conjecture check

Not a conjecture: standard SU(2) recoupling theory. The 4jm orthogonality is read in (49), and the 6j orthogonality follows
from §5.5. For the 15j orthogonality the registered source states nothing (pending).
