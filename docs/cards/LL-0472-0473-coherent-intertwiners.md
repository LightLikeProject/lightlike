# Statement card: Livine–Speziale coherent intertwiners, overlap and resolution of the identity (LL-0472, LL-0473)

| | |
|---|---|
| Result | `Lightlike.Spin4.inner_cohInt`, `Lightlike.Spin4.resolution_cohInt` (LL-0472); `Lightlike.Spin4.cohInt4_invariant`, `inner_cohInt4`, `resolution_cohInt4` (LL-0473); milestone SF5e item m1 |
| File | `Lightlike/Spin4/CoherentIntertwiner.lean`, lines 208 (`cohInt`), 226, 345, 361 (`cohInt4`), 366, 372 and 381 |
| Source | E. R. Livine, S. Speziale, *A new spinfoam vertex for quantum gravity*, arXiv:0705.0674 (2007): eq. (3) (p. 4), the Spin(4) remark with eq. (8) (p. 5), eq. (14) (p. 7), eq. (15) (p. 8), eq. (20) (p. 9), and the scalar product of coherent states in Appendix A |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF at those pages, and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 4) "Given an irrep R_j, the resolution of the identity in this representation can indeed be written as 1_j = d_j ∫ d²n̂ |j, n̂⟩⟨j, n̂|, where d²n̂ is the normalized measure on S². By group averaging the tensor product of F coherent states, we obtain a vector |j, n̂⟩₀ := ∫_{SU(2)} dh ⊗_{i=1}^F h|j_i, n̂_i⟩ in H₀. … Using this basis the resolution of the identity in H₀ can be written as

> 1_{H₀} = ∫ ∏_{i=1}^F d²n̂_i d_{j_i} |j, n̂⟩₀⟨j, n̂|₀ = ∫ ∏_{i=1}^F d²n̂_i d_{j_i} ∫ dh ∫ dh′ h|j_i, n̂_i⟩⟨j_i, n̂_i|h′. (3)"

(p. 5) "This vertex can be used directly for SU(2) BF theory, and straightforwardly generalized to the Spin(4) case, exploiting the homomorphism Spin(4) = SU(2) × SU(2)", with (8): B_t ↦ j⁺_t n̂⁺_{t,τ} ⊕ j⁻_t n̂⁻_{t,τ}.

(p. 7) "the resulting states written as a linear combination of the conventional basis of intertwiners are

> H₀ ∋ |j, n̂⟩₀ := ∫ dh ⊗_{i=1}^V h|j_i, n̂_i⟩ = Σ c_{i₁…i_{V−3}}(j_i, n̂_i) |j₁ … j_V, i₁ … i_{V−3}⟩. (14)

We call these states coherent intertwiners."

(p. 8) The norm: f(n̂_i) := ₀⟨j, n̂|j, n̂⟩₀ = ∫ dh ∏_i ⟨j_i, n̂_i|h|j_i, n̂_i⟩ ≠ 1. (15)

(p. 9) ⟨j, j|g(n̂)⁻¹ h g(n̂)|j, j⟩ = ⟨½, +|g(n̂)⁻¹ h g(n̂)|½, +⟩^{2j} = (cos γ + i sin γ û · n̂)^{2j}. (20)

(Appendix A) The single coherent states "are normalized but not orthogonal", with ⟨j, n̂₁|j, n̂₂⟩ = ((1 + n̂₁ · n̂₂)/2)^j e^{ijA(z, n̂₁, n̂₂)} (unnumbered).

## 2. The Lean statement, verbatim

```lean
noncomputable def cohInt (g : Fin N → SU2) : LIdx J → ℂ :=
  avgP J *ᵥ prodVec J fun a => cohState (J a) (g a)

theorem inner_cohInt (g h : Fin N → SU2) :
    star (cohInt J g) ⬝ᵥ cohInt J h =
      ∫ k : SU2, ∏ a, ((((g a : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (k * h a)) 0 0) ^ (J a) ∂haarSU2

theorem resolution_cohInt :
    (∏ a, ((J a : ℂ) + 1)) •
      matIntN (fun g : Fin N → SU2 => vecMulVec (cohInt J g) (star (cohInt J g))) = avgP J

noncomputable def cohInt4 (J K : Fin N → ℕ) (g : (Fin N → SU2) × (Fin N → SU2)) :
    LIdx J × LIdx K → ℂ :=
  fun p => cohInt J g.1 p.1 * cohInt K g.2 p.2

theorem cohInt4_invariant (g : (Fin N → SU2) × (Fin N → SU2)) (h : Spin4) :
    (rhoN J h.1 ⊗ₖ rhoN K h.2) *ᵥ cohInt4 J K g = cohInt4 J K g
theorem inner_cohInt4 (g h : (Fin N → SU2) × (Fin N → SU2)) :
    star (cohInt4 J K g) ⬝ᵥ cohInt4 J K h =
      (star (cohInt J g.1) ⬝ᵥ cohInt J h.1) * (star (cohInt K g.2) ⬝ᵥ cohInt K h.2)
theorem resolution_cohInt4 :
    ((∏ a, ((J a : ℂ) + 1)) * ∏ a, ((K a : ℂ) + 1)) •
      (Matrix.of fun p q => ∫ g, vecMulVec (cohInt4 J K g) (star (cohInt4 J K g)) p q
        ∂(haarN N).prod (haarN N)) = avgP J ⊗ₖ avgP K
```

Here `J a` is the doubled spin `2j_a` of leg `a`. `cohState (J a) (g a)` is the SU(2) coherent state `|J_a/2, g_a⟩`, the highest-weight vector rotated by `g_a`. `avgP J = ∫ dh ⊗_a ρ_{J_a}(h)` is the group average, the orthogonal projection onto the invariant subspace. `haarSU2` and `haarN N` are the Haar probability measures on SU(2) and SU(2)^N. `matIntN` integrates a matrix-valued function over SU(2)^N.

## 3. Dictionary

| Lean | Meaning | Livine–Speziale |
|---|---|---|
| `cohState (J a) (g a)` | `g_a |j_a, j_a⟩` | `|j_i, n̂_i⟩ = g(n̂_i)|j_i, j_i⟩`, with `g(n̂)` a rotation taking `z` to `n̂` |
| `avgP J` | `∫ dh ⊗_a ρ(h)`, the projection onto `H₀` | the group averaging `∫ dh ⊗ h` of (14) |
| `cohInt J g` | the coherent intertwiner | `|j, n̂⟩₀` of (14) |
| `J a + 1` | `2j_a + 1` | `d_{j_i}` in (3) |
| `resolution_cohInt` | `∏(J_a + 1) ∫ |ι(g)⟩⟨ι(g)| dg = P` | (3), `1_{H₀}` |
| `inner_cohInt` | the overlap of two coherent intertwiners | the norm (15) in the diagonal case `g = h`, with each factor of the form (20) |
| `cohInt4 = ι⁺ ⊗ ι⁻` | the Spin(4) coherent intertwiner | the Spin(4) generalization by Spin(4) = SU(2) × SU(2) (p. 5, (8)) |

The factor `((g_aᴴ k h_a)₀₀)^{J_a}` is `⟨j, j|g_a⁻¹ k h_a|j, j⟩`, since the highest-weight matrix element of spin `j` is the spin-½ one to the power `2j`. That is the step in (20). PROXY: the identification of `cohState` with Livine–Speziale's `|j, n̂⟩`, read from the docstrings.

## 4. Differences from the source

1. **The general overlap formula is not printed** (kind: the library's own; LL-0472's note says the formulas "were derived here"). Livine–Speziale give the norm (15), its evaluation via (20), and the scalar product of single coherent states (Appendix A), but not `⟨ι(g), ι(h)⟩` for `g ≠ h` as a formula. `inner_cohInt` is that formula. It reduces to (15)–(20) at `g = h`.
2. **Group elements instead of unit vectors** (kind: representation). Livine–Speziale label coherent states by `n̂ ∈ S²` and integrate with the normalized measure `d²n̂`. Lean labels them by `g ∈ SU(2)` and integrates with the Haar probability measure on SU(2). Since `g ↦ g e^{iφσ₃}` changes the state only by a phase, `|ι(g)⟩⟨ι(g)|` depends only on `n̂ = g·z`, and the two integrals agree. PROXY: argued, not proved in Lean as a statement about `S²`.
3. **The identity on `H₀` as a projection** (kind: representation). (3) is `1_{H₀}`, the identity on the invariant subspace. Lean states it on the full tensor product as `avgP J`, the orthogonal projection onto it. On `H₀` the two coincide.
4. **Spin(4)** (kind: representation). Livine–Speziale say only that the construction generalizes "straightforwardly" through Spin(4) = SU(2) × SU(2). Lean's `cohInt4` is the product `ι⁺ ⊗ ι⁻` with independent self-dual and anti-self-dual labels `J`, `K`. Its three theorems are the SU(2) ones applied factorwise. The EPRL relation between `J` and `K` is not imposed here.
5. **Catalogue location** (kind: citation; not fixed here). LL-0472 and LL-0473 record `livine-speziale-2007` at "Abstract" (LL-0472 also cites Perelomov's coherent-state chapter), and their notes say the comparison is "at that level only, not with an equation". The equations above, (3), (14), (15) and (20), are the locations that bear on the statements. No location is changed by this card.
6. **Reading caveat.** Read from a PDF text extraction; the rendered pages were not compared.

## 5. Why each hypothesis is needed

- The theorems have no hypotheses beyond the data (labels `J`, `K` and group elements). `J a : ℕ` is a doubled spin, so every half-integer spin is covered. The Haar measures are probability measures, which fixes the normalization `∏(J_a + 1)` of the resolution of the identity.
