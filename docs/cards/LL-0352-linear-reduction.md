# Statement card: linear symplectic reduction, the form on I^ω/I (LL-0352)

| | |
|---|---|
| Result | `Lightlike.Gauge.reducedForm_isAlt`, `Lightlike.Gauge.reducedForm_nondegenerate` (LL-0352, area Gauge, part of GC4) |
| Files | `Lightlike/Gauge/ReducedForm.lean`, lines 87 and 65 |
| Source | A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Math. 1764, Lecture 23 "The Marsden–Weinstein–Meyer Theorem", Lemma 23.3 (the cited chapter) |
| Card written | 2 Dec 2026, from a text extraction of the author's PDF edition (Lemma 23.3 with its proof read) and the Lean file (statements and definitions read, not the proofs) |

## 1. The source, word for word

Lemma 23.3: "Let (V, ω) be a symplectic vector space. Suppose that I is an isotropic subspace, that is, ω|_I ≡ 0. Then
ω induces a canonical symplectic form Ω on I^ω/I." The proof defines "Ω([u], [v]) = ω(u, v)" for u, v ∈ I^ω and checks
that it is well defined, skew-symmetric and nondegenerate.

## 2. The Lean statements on `main`, verbatim

```lean
theorem reducedForm_nondegenerate [FiniteDimensional ℝ E] (hσ : σ.Nondegenerate) (hr : σ.IsRefl)
    (hD : IsIsotropicSub σ D) : (reducedForm hr hD).Nondegenerate

theorem reducedForm_isAlt (hσ : σ.IsAlt) (hr : σ.IsRefl) (hD : IsIsotropicSub σ D) :
    (reducedForm hr hD).IsAlt
```

with `{E : Type} [AddCommGroup E] [Module ℝ E] {σ : LinearMap.BilinForm ℝ E} {D : Submodule ℝ E}` and

```lean
abbrev IsIsotropicSub (σ : LinearMap.BilinForm ℝ E) (D : Submodule ℝ E) : Prop := D ≤ σ.orthogonal D
abbrev ReducedSpace (σ : LinearMap.BilinForm ℝ E) (D : Submodule ℝ E) : Type :=
  σ.orthogonal D ⧸ Submodule.comap (σ.orthogonal D).subtype D
```

`reducedForm hr hD` is σ descended to `ReducedSpace σ D`: its value on the classes of u, v ∈ D^⊥ is σ u v.

## 3. Dictionary

| Cannas da Silva | Lean | Remark |
|---|---|---|
| symplectic vector space (V, ω) | `E` with σ alternating (`IsAlt`), reflexive (`IsRefl`), nondegenerate | An alternating form is reflexive, so `hr` is automatic in the source's setting. Finite dimension is part of "symplectic vector space" in the lectures and is `[FiniteDimensional ℝ E]` here. |
| I isotropic, ω\|_I ≡ 0 | `IsIsotropicSub σ D`: D ≤ D^⊥ | The same condition. |
| I^ω | `σ.orthogonal D` | For a reflexive form the left and right orthogonals agree. |
| Ω([u], [v]) = ω(u, v) | `reducedForm hr hD` | The same definition. |
| Ω symplectic | `IsAlt` and `Nondegenerate` of `reducedForm` | The two halves of "symplectic". |

## 4. Differences from the source

- Generality (stronger): nondegeneracy is proved for every nondegenerate reflexive form, so also for a symmetric one,
  and alternation needs no nondegeneracy.
- Not covered, and recorded in the catalogue entry: Theorem 23.1 of the same lecture (reduction of a manifold at a regular
  value of a moment map), which GC4 asks for. LL-0352 is the linear-algebra step of its proof.

## 5. Why each hypothesis is needed

- `hr : σ.IsRefl`: makes σ descend to the quotient (σ(u, d) = 0 for d ∈ D needs the reflexive orthogonal).
- `hD`: D must lie in D^⊥ for the quotient D^⊥/D to make sense as a reduction.
- `hσ` and `FiniteDimensional`: the standard argument for nondegeneracy on the quotient uses (D^⊥)^⊥ = D, which
  needs both (the Lean proof was not read).

## 6. Conjecture check

Not a conjecture: a standard lemma, read with its proof in Cannas da Silva.
