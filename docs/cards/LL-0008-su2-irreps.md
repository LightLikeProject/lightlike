# Statement card: every continuous irreducible finite-dimensional representation of SU(2) is a spin representation (LL-0008)

| | |
|---|---|
| Result | `Lightlike.SU2.spinRep_complete`, entry LL-0008 (area SU2; milestone HA4 item m1 together with LL-0457) |
| File | `Lightlike/SU2/Completeness.lean`, line 287 |
| Source | P. Martin-Dussaud, *A Primer of Group Theory for Loop Quantum Gravity and Spin-foams*, arXiv:1902.08439 (2019), §4.1 "Irreps of SU(2)" (pp. 25-26), the open-access reference among the entry's three; the entry's book references (Hall 2015, Bröcker–tom Dieck 1985) were not read for this card |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §4.1 in full) and the Lean files named below (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§4.1, pp. 25-26.)

> To start with, it is important to notice the following one-to-one correspondence between sets of finite-dimensional representations: 1. Holomorphic representations of SL₂(ℂ), 2. Representations of SU(2), 3. Representations of 𝔰𝔲(2), 4. ℂ-linear representations of 𝔰𝔩₂(ℂ). It is a particular case of the so-called Weyl's unitary trick.

> Importantly, this correspondence preserves invariant subspaces and equivalences of representations. In particular, it means that it is now sufficient to our purpose to find all the ℂ-linear irreps of 𝔰𝔩₂(ℂ).

> **Theorem.** For all n ∈ ℕ, there exists an (n + 1)-dimensional ℂ-linear irrep of 𝔰𝔩₂(ℂ), unique up to equivalence.

> A proof can be found in [7]. […] Their action over a basis (v_i), i ∈ {0, ..., n}, is given by h · v_k = (n − 2k)v_k, e · v_k = k(n − k + 1)v_{k−1}, f · v_k = v_{k+1}. (2)

> Finally, by exponentiating with (43), we find all irreps of SU(2) over complex vector spaces.

## 2. The Lean statement, verbatim

```lean
theorem spinRep_complete (ρ : SU2 →* Matrix (Fin d) (Fin d) ℂ) (hρ : Continuous ρ)
    (hirr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g : SU2, ∀ v ∈ W, ρ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ n : ℕ, ∃ T : (Fin d → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ), ∀ (g : SU2) (v : Fin d → ℂ),
      T (ρ g *ᵥ v) = (spinRep n g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ T v
```

in `namespace Lightlike.SU2`, with `spinRep n : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ` the spin-`n/2` representation (`Lightlike/SU2/SpinRep.lean`, line 296).

## 3. Dictionary

| Lean | Meaning | Martin-Dussaud |
|---|---|---|
| `ρ : SU2 →* Matrix (Fin d) (Fin d) ℂ`, `hρ` | a continuous representation of SU(2) on `ℂ^d` | a (finite-dimensional) representation of SU(2) |
| `hirr` | no invariant subspaces other than `0` and `ℂ^d` | an irrep |
| `spinRep n` | the spin-`n/2` representation on `ℂ^{n+1}` | the (n + 1)-dimensional irrep, exponentiated from (2) |
| `T` | a linear isomorphism intertwining `ρ` and `spinRep n` | "unique up to equivalence" |

## 4. Differences from the source

1. **Group, not Lie algebra** (kind: representation). The source's theorem is the classification of the ℂ-linear irreps of 𝔰𝔩₂(ℂ); the statement for SU(2) is obtained through the correspondence 1-4 (Weyl's unitary trick), which the source asserts ("this correspondence preserves invariant subspaces and equivalences") without proof. Lean states the group-level result directly, for continuous representations, and proves it (through the differential at the identity, `Lightlike/SU2/Completeness.lean`).
2. **Continuity** (kind: hypothesis made explicit). Lean assumes `ρ` continuous; the source's "representations of SU(2)" are differentiable by its equation (62). Continuity suffices for finite-dimensional representations of a Lie group, and Lean needs no more.
3. **Existence half not part of this declaration** (kind: scope). The source's theorem has two halves, existence for every n and uniqueness up to equivalence. `spinRep_complete` is the completeness half (every irrep is some `spinRep n`); existence is the construction of `spinRep n` together with its irreducibility, which is a separate part of the library (`Lightlike/SU2/SpinRep.lean` and LL-0457 for the unitary-matrix form).
4. **The source does not prove the theorem** ("A proof can be found in [7]"); the comparison here is of statements only.
5. **Reading caveat.** The text was read from a PDF text extraction (the fraktur letters of 𝔰𝔲(2), 𝔰𝔩₂(ℂ) come out garbled and are restored here); the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`hρ`.** Without continuity there are discontinuous homomorphisms SU(2) → GL(d, ℂ) built from field automorphisms of ℂ, which are not spin representations.
- **`hirr`.** A reducible representation is a direct sum of several spin representations, not one.
