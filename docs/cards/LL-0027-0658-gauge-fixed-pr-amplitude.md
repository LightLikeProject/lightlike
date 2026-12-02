# Statement card: the gauge-fixed Ponzano–Regge amplitude is unchanged along Pachner moves (LL-0027, LL-0658)

| | |
|---|---|
| Result | `Lightlike.PR.amplitudeGF_eqvGen`, `Lightlike.PR.amplitudeGF_eqvGen_tree` (LL-0027), `Lightlike.PR.amplitudeGF_forward_chain` (LL-0658); milestone QU5 item m1 |
| File | `Lightlike/PonzanoRegge/GaugeFixed.lean`, lines 114 (`amplitudeGF`), 309 and 506; `Lightlike/PonzanoRegge/TriangulationIndependence/ForwardChain.lean`, line 99 |
| Source | L. Freidel, D. Louapre, *Ponzano–Regge model revisited I: Gauge fixing, observables and interacting spinning particles*, arXiv:hep-th/0401076: §III.2, eqs. (57)–(60) (PDF p. 16); §IV, eq. (83) (PDF p. 23); the statement after eq. (114) (p. 27, PDF p. 29) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF at those pages, and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§III.2) "The usual method to gauge fix such a symmetry is to choose a maximal tree, i.e. a connected subgraph touching every vertex without forming a loop, then to use the gauge symmetries at the vertices to gauge fix all the variables living on the edges of the tree. … We thus choose a maximal tree T in the 1-skeleton of the triangulation Δ and a maximal tree T* in its dual 1-skeleton. … We use the gauge symmetries to fix

> g_{e*} = 1, ∀e* ∈ T*, (57)
> X_e = 0, ∀e ∈ T. (58)"

and, after showing that the Faddeev–Popov determinant is 1, "After this gauge fixing procedure we have

> Z[Δ∖{T, T*}] = ∏_{e*∉T*} ∫_{SU(2)} dg_{e*} ∏_{e∉T} δ(G_e). (60)"

(§IV.D) "Let Γ be a graph living in Δ we denote

> I_Γ = ∏_{e∈Γ} δ_{j_e,0} δ(G_e). (83)

Such an observable removes (with δ_{j_e,0}) the flatness condition around the edges and insert back this condition (with δ(G_e)). It clearly does not change anything and does not depend on Γ."

(p. 27, after the transition amplitude (114)) "This amplitude does not depend on the triangulation Δ and the choices of trees."

## 2. The Lean statement, verbatim

```lean
noncomputable def amplitudeGF (K : Complex3 V) (T : Finset (Finset V)) (cut : Finset V → ℕ) : ℝ :=
  ∑ σ ∈ (K.edges \ T).pi (fun e => range (cut e + 1)), weight K (extS (K.edges \ T) σ)

theorem amplitudeGF_eqvGen {x y : Complex3 V × Finset (Finset V) × (Finset V → ℕ)}
    (hxy : Relation.EqvGen GFStep x y) :
    amplitudeGF x.1 x.2.1 x.2.2 = amplitudeGF y.1 y.2.1 y.2.2

theorem amplitudeGF_eqvGen_tree {x y : Complex3 V × Finset (Finset V) × (Finset V → ℕ)}
    (hxy : Relation.EqvGen GFTreeStep x y) :
    amplitudeGF x.1 x.2.1 x.2.2 = amplitudeGF y.1 y.2.1 y.2.2

theorem amplitudeGF_forward_chain {K K' : Complex3 V} (hKK' : ForwardMoves K K')
    (T : Finset (Finset V)) (hT : T ⊆ K.edges) (cut : Finset V → ℕ) :
    ∃ T' cut', T ⊆ T' ∧ (∀ e ∈ K.edges \ T, cut' e = cut e) ∧
      amplitudeGF K' T' cut' = amplitudeGF K T cut
```

in `namespace Lightlike.PR`.
- `amplitudeGF K T cut` sums the Ponzano–Regge weight (`weight`, the 6j product with the edge and vertex factors) over the doubled spins of the edges outside the gauge set `T`, with spin `0` on `T` and spin `≤ cut e` on every other edge.
- `GFStep` relates two triples (complex, gauge set, cutoff):
  - by a 2-3 or 1-4 move whose new edges satisfy the cutoff conditions (`move23`, `move14`);
  - or by a change of the cutoffs on edges that are not summed (`recut`).
  - A 1-4 move adds its new edge `DE` to the gauge set. The cutoff conditions are inequalities such as `cut {A, D} + cut {A, E} ≤ cut {D, E}` for a 2-3 move.
- `GFTreeStep` is the version in which the gauge set is a maximal tree.
- `ForwardMoves K K'` is a chain of forward 2-3 and 1-4 moves.

## 3. Dictionary

| Lean | Meaning | Freidel–Louapre |
|---|---|---|
| the gauge set `T` | edges with spin fixed to 0 | the maximal tree T of (58), in its spin form `δ_{j_e,0}` (the insertion of (83)) |
| `amplitudeGF K T cut` | the spin sum with spin 0 on `T`, finite cutoffs elsewhere | the gauge-fixed (60) in the spin-network form, without a cutoff |
| (no dual tree) | | `T*`, `g_{e*} = 1` in (57) |
| `amplitudeGF_eqvGen` | equal along chains of moves meeting the cutoff conditions | "does not depend on the triangulation Δ and the choices of trees" (after (114)) |
| `amplitudeGF_forward_chain` | forward chains, with the new edges' cutoffs chosen | the same claim, forward half |

## 4. Differences from the source

1. **Finite cutoffs** (kind: representation and scope; named in LL-0027's note). Freidel–Louapre's gauge-fixed model (60) is a group integral with δ-functions, no cutoff. Lean's `amplitudeGF` is a finite spin sum with an edge-wise cutoff `cut`. The invariance is an identity at finite cutoff, for the moves whose new edges satisfy the cutoff inequalities. Removing the cutoff is not proved.
2. **Tree independence is not claimed, and fails at finite cutoff** (kind: weaker than the source's claim; named in LL-0027's note and the QU5 checklist). Freidel–Louapre state independence of "the choices of trees". Lean proves invariance along moves and along tree changes by triangle exchanges (QU5 p3), but not for an arbitrary change of tree. At finite cutoff the amplitude does depend on the maximal tree (`Lightlike.PR.Test.Ring.amplitudeGF_tree_dependent`, `Tests/TreeDependence.lean`, line 363, QU5 p6). The source's claim is for the uncut model, so this is not a contradiction.
3. **No dual tree** (kind: scope). Lean gauge-fixes only the translational symmetry (spin 0 on `T`). The Lorentz gauge fixing `g_{e*} = 1` on the dual tree `T*` (57) has no counterpart; in the spin sum it is not needed, since the SU(2) integrals are already evaluated.
4. **Gauge set** (kind: scope, wider). `amplitudeGF_eqvGen` and `amplitudeGF_forward_chain` allow any gauge set `T ⊆ K.edges`, not only a maximal tree. `amplitudeGF_eqvGen_tree` is the maximal-tree version.
5. **Inverse moves** (kind: scope; named in LL-0658's note and the QU5 m1 text). `amplitudeGF_forward_chain` covers forward chains (2-3, 1-4). Inverse moves (3-2, 4-1) are covered by `amplitudeGF_eqvGen` only when the cutoff conditions hold on edges that already exist.
6. **The source's claim is not proved there** (kind: citation). The statement after (114) refers to earlier work ([28] of the paper) and is not derived in the text read. LL-0658's source is `pending`, and LL-0027 cites "Section III" for the gauge fixing. The locations above, (57)–(60), (83) and the sentence after (114), are the ones that bear on the statements. No location is changed by this card.
7. **Reading caveat.** Read from a PDF text extraction; the rendered pages were not compared.

## 5. Why each hypothesis is needed

- **The cutoff conditions in `GFStep`.** A 2-3 or 1-4 move creates new edges. The identity at finite cutoff holds only when their cutoffs are large enough that the moves' sums, the Biedenharn–Elliott and orthogonality identities, are not truncated.
- **`T ⊆ K.edges`** in `amplitudeGF_forward_chain`. The gauge set consists of edges of the complex. The chain enlarges it by the edges the moves force.
