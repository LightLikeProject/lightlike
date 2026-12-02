# Statement card: the heat trace of the unit 2-sphere (LL-0296)

| | |
|---|---|
| Result | `Lightlike.HeatKernel.hasHeatExpansionTo_sphereTrace`, entry LL-0296 (area GR; the S² trust check of milestone GE8) |
| File | `Lightlike/Geometry/HeatKernel/SphereTrace.lean`, line 125 |
| Source | D. V. Vassilevich, *Heat kernel expansion: user's manual*, Phys. Rep. 388 (2003) 279-360, arXiv:hep-th/0306138, eqs. (4.26)-(4.28) (p. 40), with the expansion (2.21) and the curvature sign after (2.6) (pp. 12, 15) |
| Card written | 2 Dec 2026, from the text of the arXiv version (the same passages as the LL-0629 card, plus eq. (4.28)) and the Lean file named above (statement and definitions read, not the proof) |

## 1. The source, word for word

The expansion (2.21) and the coefficients a_0, a_2 (4.26)-(4.27) are quoted in the LL-0629 card. The next coefficient (§4.1, p. 40):

> a_4(f, D) = (4π)^{−n/2} 360^{−1} ∫_M dⁿx √g tr_V{f(60E_{;kk} + 60RE + 180E² + 12R_{;kk} + 5R² − 2R_ij R_ij + 2R_ijkl R_ijkl + 30Ω_ij Ω_ij)}. (4.28)

and "With our sign conventions, R = 2 on the unit sphere S² in the Euclidean space." (p. 12).

## 2. The Lean statement, verbatim

```lean
theorem hasHeatExpansionTo_sphereTrace : HasHeatExpansionTo 2 3 sphereTrace sphereCoeff
```

in `namespace Lightlike.HeatKernel`, with

```lean
def sphereTrace (t : ℝ) : ℝ := ∑' l : ℕ, sphereG t (l : ℝ)      -- sphereG t l = (2l + 1) e^{-t l(l+1)}
def sphereCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 3
  | 2 => 1 / 15
  | _ => 0
def HasHeatExpansionTo (n m : ℕ) (K : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=   -- Expansion.lean, line 43
  (fun t => K t - ∑ k ∈ Finset.range m, a k * t ^ ((k : ℝ) - n / 2)) =O[𝓝[>] (0 : ℝ)]
    fun t => t ^ ((m : ℝ) - n / 2)
```

i.e. `∑_l (2l + 1) e^{−t l(l+1)} = 1/t + 1/3 + t/15 + O(t²)` as `t → 0⁺`.

## 3. Dictionary and the check against the source

| Lean | Vassilevich, for the scalar Laplacian on the unit S² (n = 2, V trivial, E = 0, Ω = 0, f = 1) |
|---|---|
| `sphereCoeff 0 = 1` | a_0 = (4π)^{−1} · vol(S²) = (4π)^{−1} · 4π = 1, (4.26) |
| `sphereCoeff 1 = 1/3` | a_2 = (4π)^{−1} 6^{−1} ∫ R = (4π)^{−1} 6^{−1} · 2 · 4π = 1/3, (4.27) |
| `sphereCoeff 2 = 1/15` | a_4 = (4π)^{−1} 360^{−1} ∫ (5R² − 2R_ij R_ij + 2R_ijkl R_ijkl) = (4π)^{−1} 360^{−1} (20 − 4 + 8) · 4π = 24/360 = 1/15, (4.28) |

The values used on the unit S²: R = 2 (source, p. 12), R_ij = g_ij so R_ij R_ij = 2, R_ijkl = g_ik g_jl − g_il g_jk so R_ijkl R_ijkl = 4; the derivative terms vanish (constant curvature). This arithmetic is the card's, not a Lean theorem: Lean proves the three coefficients from the series by Euler–Maclaurin summation, and does not evaluate (4.28).

## 4. Differences from the source

1. **The trace is defined by its series** (kind: representation, stated in the module docstring). Lean defines `sphereTrace` as `∑ (2l + 1) e^{−t l(l+1)}`, the known Laplace–Beltrami spectrum of the unit S² with multiplicities; that this is the spectrum of the Laplacian of the round metric is not part of this declaration. Vassilevich's coefficients are for the operator; the comparison above uses the curvature of the round sphere.
2. **Indexing** (kind: representation). As in LL-0629: Lean `sphereCoeff k` is Vassilevich a_{2k}.
3. **Finite order** (kind: scope). Lean states the expansion to order 3 (error `O(t²)`); the further coefficients are not stated (`sphereCoeff k = 0` for `k ≥ 3` is a filler, as its docstring says, not a claim).
4. **Catalogue citation** (kind: citation; not fixed here). The entry cites only eq. (4.27); the third coefficient 1/15 is checked against (4.28), which the entry's note also uses.

## 5. Why each hypothesis is needed

The statement has no hypotheses; `t → 0⁺` is the filter `𝓝[>] 0`.
