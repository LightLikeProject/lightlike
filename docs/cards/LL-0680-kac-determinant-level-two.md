# Statement card: the Kac determinant at levels 1 and 2 (LL-0680)

| | |
|---|---|
| Result | `Lightlike.CFT.gram_level_one`, `Lightlike.CFT.gram_level_two`, `Lightlike.CFT.det_gram_level_two`, `Lightlike.CFT.det_gram_level_two_factor`, entry LL-0680 (area CFT, milestone CF1) |
| File | `Lightlike/CFT/KacDeterminant.lean`, lines 30–37 (definitions), 94, 100, 113 and 124 (theorems); the Verma-module instance is `Lightlike.CFT.verma_det_gram_level_two` in `Lightlike/CFT/Verma.lean`, line 826 |
| Source | P. Ginsparg, *Applied Conformal Field Theory*, arXiv:hep-th/9108028 (1988), §3.3, eq. (3.8a) (printed p. 31) and §4.2, eqs. (4.4a)–(4.4b) (printed p. 50) |
| Card written | 2 Dec 2026, from the rendered pages of the arXiv PDF (pp. 17 and 26 of the file) and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 31) The Virasoro algebra:

> [L_n, L_m] = (n − m)L_{n+m} + (c/12)(n³ − n)δ_{n+m,0} . (3.8a)

(p. 50, §4.2 *Kac determinant*) "At level 2, for example, we work in the 2×2 basis L_{−2}|h⟩, L_{−1}²|h⟩, and calculate

> ( ⟨h|L₂ L₋₂|h⟩ ⟨h|L₁² L₋₂|h⟩ ; ⟨h|L₂ L₋₁²|h⟩ ⟨h|L₁² L₋₁²|h⟩ ) = ( 4h + c/2 6h ; 6h 4h(1 + 2h) ) . (4.4a)

We can write the determinant of this matrix as

> 2(16h³ − 10h² + 2h²c + hc) = 32(h − h_{1,1}(c))(h − h_{1,2}(c))(h − h_{2,1}(c)) , (4.4b)

where h_{1,1}(c) = 0 and h_{1,2}, h_{2,1} = (1/16)(5 − c) ∓ (1/16)√((1 − c)(25 − c))."

The level-1 value is not displayed in §4.2. It is the case n = 1 of (3.19) on p. 37: ⟨h|L_{−n}^† L_{−n}|h⟩ = (2nh + (c/12)(n³ − n))⟨h|h⟩, so 2h⟨h|h⟩.

## 2. The Lean statement, verbatim

```lean
structure IsHighestWeight (v : V) (c h : K) : Prop where
  lie_pos : ∀ n : ℤ, 0 < n → ⁅virL K n, v⁆ = 0
  lie_zero : ⁅virL K 0, v⁆ = h • v
  lie_C : ⁅virC K, v⁆ = c • v

def IsContravariant (B : V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ (n : ℤ) (x y : V), B ⁅virL K n, x⁆ y = B x ⁅virL K (-n), y⁆

theorem gram_level_one (hB : IsContravariant B) {v : V} {c h : K} (hv : IsHighestWeight v c h) :
    B ⁅virL K (-1), v⁆ ⁅virL K (-1), v⁆ = 2 * h * B v v

theorem gram_level_two (hB : IsContravariant B) {v : V} {c h : K} (hv : IsHighestWeight v c h) :
    B ⁅virL K (-2), v⁆ ⁅virL K (-2), v⁆ = (4 * h + c / 2) * B v v ∧
    B ⁅virL K (-2), v⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ = 6 * h * B v v ∧
    B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-2), v⁆ = 6 * h * B v v ∧
    B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ = 4 * h * (1 + 2 * h) * B v v

theorem det_gram_level_two (hB : IsContravariant B) {v : V} {c h : K} (hv : IsHighestWeight v c h) :
    Matrix.det !![B ⁅virL K (-2), v⁆ ⁅virL K (-2), v⁆, B ⁅virL K (-2), v⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆;
      B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-2), v⁆,
      B ⁅virL K (-1), ⁅virL K (-1), v⁆⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆] =
      2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * c + h * c) * B v v ^ 2

theorem det_gram_level_two_factor {c : ℝ} (hc : c ≤ 1) (h : ℝ) :
    2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * c + h * c) =
      32 * h * (h - (5 - c + √((1 - c) * (25 - c))) / 16) * (h - (5 - c - √((1 - c) * (25 - c))) / 16)
```

The section variables: `K` a field of characteristic zero, `V` a Lie module of `virasoro K` over `K`, `B` a bilinear form on `V`. The Virasoro relations in Lean (`lie_virL`, `Lightlike/CFT/Virasoro.lean`, line 258) are `⁅Lₘ, Lₙ⁆ = (m − n) Lₘ₊ₙ + (m³ − m)/12 · δ_{m+n,0} C`.

## 3. Dictionary

| Lean | Meaning | Ginsparg |
|---|---|---|
| `virL K n`, `virC K` | the generators `Lₙ` and the central element `C` of the Virasoro algebra over `K` | `L_n`, and the central charge `c` as a number |
| `lie_virL` | `[Lₘ, Lₙ] = (m − n)Lₘ₊ₙ + (m³ − m)/12 δ_{m+n,0} C` | (3.8a), with `C` acting on the module by `c` |
| `IsHighestWeight v c h` | `Lₙ v = 0` for `n > 0`, `L₀ v = h v`, `C v = c v` | the highest-weight state `|h⟩` of central charge `c` |
| `IsContravariant B` | `B(Lₙ x, y) = B(x, L₋ₙ y)` | the adjoint `L_n^† = L_{−n}`, so `⟨h|L₂ L₋₂|h⟩ = ⟨L₋₂h, L₋₂h⟩` |
| `B ⁅virL K (-2), v⁆ ⁅virL K (-1), ⁅virL K (-1), v⁆⁆` | `B(L₋₂v, L₋₁²v)` | `⟨h|L₂ L₋₁²|h⟩` (entry (2,1) of (4.4a)) or, by symmetry of the values, `⟨h|L₁² L₋₂|h⟩` |
| `B v v` | the norm of the highest-weight vector | `⟨h|h⟩`, set to 1 in (4.4a) |
| `det_gram_level_two` | the determinant of the level-2 Gram matrix | the left side of (4.4b) |
| `(5 - c ∓ √((1 - c)(25 - c)))/16` | the two non-zero roots | `h_{1,2}(c)`, `h_{2,1}(c)` |

## 4. Differences from the source

1. **Any module with a contravariant form** (kind: generalisation). Ginsparg computes in the highest-weight representation with the Hilbert-space inner product. Lean states the values for every highest-weight vector of every Virasoro module carrying a bilinear form for which `Lₙ` is adjoint to `L₋ₙ`, with no positivity. The Verma module with its Shapovalov form is one such module (`verma_det_gram_level_two`, `Lightlike/CFT/Verma.lean`, line 826, where `B(v, v) = 1` by `vermaShap_vac`).
2. **The factor `B(v, v)`** (kind: normalisation). Ginsparg's matrix (4.4a) has `⟨h|h⟩ = 1`; Lean keeps `B(v, v)` as a factor, so the determinant carries `B(v, v)²`. At `B(v, v) = 1` the two agree.
3. **Order of the off-diagonal entries** (no difference). Ginsparg's (4.4a) writes the bra side with `L₂` and `L₁²`, the adjoints of `L₋₂` and `L₋₁²`. Lean's off-diagonal entries are `B(L₋₂v, L₋₁²v)` and `B(L₋₁²v, L₋₂v)`; both are `6h B(v, v)`, as in the source.
4. **The factorisation only for real `c ≤ 1`** (kind: narrower range). (4.4b)'s factorisation is an identity of polynomials in `h` for every `c` once the square root is read in ℂ. Lean proves it over ℝ with `c ≤ 1`, where `(1 − c)(25 − c) ≥ 0`; the range `c ≥ 25`, where the root is also real, is not covered. The determinant formula itself (`det_gram_level_two`) holds for every `c`.
5. **Characteristic zero** (kind: hypothesis). The coefficient `1/12` of the cocycle is Lean's junk value `0` in characteristics 2 and 3 (docstring of `virasoroCocycle`); the field is assumed of characteristic zero. Ginsparg works over ℂ.
6. **Level 1** (kind: not displayed in §4.2). `gram_level_one` is (3.19) at `n = 1` (p. 37), not an equation of §4.2.
7. **A remark out of date for the library.** The module docstring of `KacDeterminant.lean` says that the Verma module and its Shapovalov form are "not constructed here", and gives non-vacuity only at `c = h = 0` (`triv_highestWeight_contravariant`). That is true of the file on its own: `Lightlike/CFT/Verma.lean` (LL-0684) now constructs both and applies `det_gram_level_two` to them for every `c, h`. The note of LL-0680 says so as of this card.

## 5. Why each hypothesis is needed

- **`hB : IsContravariant B`.** Each entry is computed by moving the `Lₙ` from the left argument to the right one as `L₋ₙ` and then commuting it past the lowering operators with (3.8a). Without the adjoint property the entries are not determined by `c` and `h`: the Verma module has `v` and `L₋₂v` in a basis, so a bilinear form with `B(v, v) = 0` and `B(L₋₂v, L₋₂v) = 1` exists, and it violates the first identity.
- **`hv : IsHighestWeight v c h`.** `Lₙ v = 0` for `n > 0` kills the terms left after the commutation, `L₀ v = h v` gives the `h` and `C v = c v` gives the `c/2` from the cocycle at `m = 2`, `(2³ − 2)/12 = 1/2`.
- **`hc : c ≤ 1` (factorisation only).** It makes `(1 − c)(25 − c)` non-negative, so the real square root squares back to it.
- **`CharZero K`.** Keeps the cocycle coefficient `1/12` and the factors `2`, `4`, `6` from collapsing.
