# Statement card: at γ = 1 the Euclidean EPRL state sum is the Ooguri state sum (LL-0587, LL-0603)

| | |
|---|---|
| Result | `Lightlike.SpinFoam.EPRLStateSum.amplitudeI_one_eq_ooguriSum` (LL-0603), with `linkSign_of_tetPar` (LL-0603) and `amplitudeI_one_eq_signed_ooguri` (LL-0587); milestone SF6b item m1 |
| File | `Lightlike/SpinFoam/EPRLStateSum/LinkSignEven.lean`, lines 79, 92 and 114; `Lightlike/SpinFoam/EPRLStateSum/IntrinsicVertex.lean`, lines 385 and 435; the labels and amplitudes in `Lightlike/Spin4/EPRL.lean` (lines 58–61) and `Lightlike/SpinFoam/EPRL.lean` (lines 95–99) |
| Source | J. Engle, E. Livine, R. Pereira, C. Rovelli, *LQG vertex with finite Immirzi parameter*, arXiv:0711.0146: §III "Euclidean theory", eqs. (25)–(27) (p. 4) and (31)–(34) (p. 5) |
| Card written | 2 Dec 2026, from the arXiv PDF: p. 5 read on the rendered page, p. 4 from a text extraction; the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 4) The diagonal simplicity constraint gives (25), (j⁺)² = ((γ + 1)/(γ − 1))² (j⁻)², and the SU(2) spin k of (26)–(27). Then: "The solutions are substantially different for γ < 1 and for γ > 1 (the value γ = 1 is the natural turning point in the euclidean setting since it corresponds to a pure self-dual connection)".

(p. 5) "the amplitude of a single vertex bounded by ten SU(2) spins j_ab, a, b = 1, …, 5 and five SU(2) intertwiners i_a is given by

> A(j_ab, i_a) = Σ_{i⁺_a i⁻_a} 15j((1+γ)j_ab/2; i⁺_a) 15j(|1−γ|j_ab/2; i⁻_a) ⨂_a f^{i_a}_{i⁺_a i⁻_a}(j_ab) (31)

where the 15j are the standard SU(2) Wigner symbols", with f the fusion coefficients (32). "The partition function for an arbitrary triangulation, is given by gluing these amplitudes together with suitable edge and face amplitudes. It can be written as:

> Z = Σ_{j_f, i_e} ∏_f d_f ∏_v A(j_f, i_e), (33)

where

> d_f := (|1 − γ| j_f + 1)((1 + γ) j_f + 1). (34)"

The paper states nothing about the value γ = 1 beyond the remark on p. 4. In particular it does not state that the state sum there equals the Ooguri (SU(2) BF) state sum.

## 2. The Lean statement, verbatim

```lean
theorem amplitudeI_one_eq_ooguriSum (K : Complex4 V) (hK : K.IsClosed4) (cut : Finset V → ℕ)
    (e : K.tets × Bool ≃ K.simps × Fin 5) (he : ∀ t b, incTet K (e (t, b)) = t) :
    amplitudeI 1 K cut = ((ooguriSum K cut e : ℝ) : ℂ)

theorem linkSign_of_tetPar (K : Complex4 V) (hK : K.IsClosed4) (col : Finset V → ℕ) (hp : TetPar K col) :
    linkSign K col = 1
```

with (`IntrinsicVertex.lean`, `SpinFoam/EPRL.lean`, `Spin4/EPRL.lean`)

```lean
noncomputable def amplitudeI (γ : ℝ) (K : Complex4 V) (cut : Finset V → ℕ) : ℂ :=
  ∑ c ∈ K.tris.pi (fun f => range (cut f + 1)),
    (∏ f ∈ K.tris, (EPRL.faceAmp γ (Lightlike.PR.extS K.tris c f) : ℂ)) *
      (∏ _t ∈ K.tets, (EPRL.edgeAmp : ℂ)) *
      ∑ i ∈ Fintype.piFinset (tetBoxI K (Lightlike.PR.extS K.tris c)),
        ∏ s : K.simps, vertexI γ K (Lightlike.PR.extS K.tris c) i s
noncomputable def jPlus (γ j : ℝ) : ℝ := |1 + γ| * j / 2
noncomputable def jMinus (γ j : ℝ) : ℝ := |1 - γ| * j / 2
noncomputable def faceAmp (γ : ℝ) (J : ℕ) : ℕ := (eprlN γ J + 1) * (eprlM γ J + 1)
def edgeAmp : ℕ := 1
```

Here the colours `c f` are doubled spins `J = 2j` of the triangles, cut off by `cut`. `eprlN γ J = 2j₊` and `eprlM γ J = 2j₋` are the doubled EPRL labels. `vertexI γ` is the vertex of a 4-simplex in the sorted channel of its tetrahedra, with the virtual spins `i`. `ooguriSum K cut e` is the sum over the colourings `col ≤ cut` and the virtual spins `L` of the tetrahedra of the triangle constraints times the Ooguri weight `Lightlike.SpinFoam.weight` of `(col, L)` (`LinkSignEven.lean`, line 92). `amplitudeI_one_eq_signed_ooguri` is the same identity with the sign `linkSign K col` still inside the sum, on any complex. `linkSign_of_tetPar` shows the sign is `1` on a closed complex for colourings with even tetrahedron sums, the only ones with non-zero triangle constraints.

## 3. Dictionary

| Lean | Meaning | EPRL |
|---|---|---|
| `jPlus γ j`, `jMinus γ j` | `j± = \|1 ± γ\| j / 2` | the spins of the two 15j in (31): (1+γ)j/2 and \|1−γ\|j/2 |
| `faceAmp γ J = (n+1)(m+1)` | `(2j₊ + 1)(2j₋ + 1)` | (34): (\|1−γ\|j + 1)((1+γ)j + 1) |
| `edgeAmp = 1` | the edge (tetrahedron) amplitude | (33) has no edge factor ("suitable edge and face amplitudes") |
| `vertexI γ` | the 4-simplex vertex with virtual spins | (31), with the fusion coefficients (32) |
| `amplitudeI γ K cut` | the state sum with a spin cutoff | (33) |
| `amplitudeI 1` | γ = 1 | the "natural turning point" of p. 4 |
| `ooguriSum` | the SU(2) BF (Ooguri) state sum | not in the source |

At γ = 1: `j₋ = 0`, `j₊ = j` and `faceAmp 1 J = 2j + 1`. In (31) the second 15j has all spins 0, and (34) becomes 2j_f + 1, so (33) reduces to an SU(2) 15j state sum with face weight 2j + 1. This is the Ooguri form. PROXY: that reduction is read from (31)–(34); the paper does not state it.

## 4. Differences from the source

1. **The theorem is not in the source** (kind: the library's own statement; recorded in the catalogue notes of LL-0587 and LL-0603). EPRL give the state sum for general γ, (31)–(34), and say of γ = 1 only that it "corresponds to a pure self-dual connection". The equality with the Ooguri state sum is a consequence of (31)–(34) at γ = 1 that the paper does not state. The registered location "Section III" (check "EUCLIDEAN") is the section that defines the state sum, not a statement of this theorem.
2. **Order and sign conventions** (kind: representation). EPRL fix no ordering of vertices or legs and no sign convention for the intertwiners. Lean fixes both: the sorted and positional channels with the transition matrices `nodeT` (sign `nodeEta`), and the sign of the link orientations `linkSign`. `linkSign_of_tetPar` shows that sign is `1` on a closed complex, so the final statement carries no sign.
3. **Closed complex** (kind: scope, added hypothesis). `amplitudeI_one_eq_ooguriSum` needs `K.IsClosed4` (every tetrahedron in exactly two 4-simplices) and a pairing `e` of the tetrahedra with their two 4-simplices. EPRL's (33) is "for an arbitrary triangulation". Without closedness the sign identity of `linkSign_of_tetPar` is not available; `amplitudeI_one_eq_signed_ooguri` keeps the sign and holds on every complex.
4. **Cutoffs** (kind: representation). EPRL's sum (33) runs over all spins. Lean's runs over colourings `≤ cut`, with the virtual spin of each tetrahedron in its own box (bounded by the triangle constraints), so every sum is finite. The Ooguri side uses the same cutoffs, which matches "on the same complex and cutoffs" in the item text.
5. **γ = 1 inside EPRL's range** (kind: none, noted). EPRL restrict to γ > 0, with different selections for γ < 1 and γ > 1, (27). At γ = 1 the two selections k = j⁺ + j⁻ and k = j⁺ − j⁻ coincide because j⁻ = 0. Lean's formulas (`|1 ± γ|`) are defined at γ = 1 directly.
6. **Reading caveat.** p. 4 was read from a text extraction (a two-column page). (25)–(27) are quoted from it; the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`hK : K.IsClosed4`.** Each tetrahedron must lie in exactly two 4-simplices for the parities in `linkSign` to cancel in pairs. On a complex with boundary the sign need not be 1.
- **`e` and `he`.** They pair each tetrahedron with its two 4-simplices and positions, so that the Ooguri weight can be written with one virtual spin per tetrahedron.
- **γ = 1.** Only there is the anti-self-dual label `j₋` zero. For γ ≠ 1 the second factor of (31) is a non-trivial SU(2) 15j, and the state sum is not the Ooguri sum.
