# QU2 m1: can isotopy of glued Temperley–Lieb words be automated?

Design note on three options for piece 4 of QU2 m1 (Pachner invariance of the Crane–Yetter state sum, route A, Blob
lemma): an isotopy tactic as infrastructure, the shadow route, or accepting the size. No Lean was written for this
note. Every claim carries one tag: MEASURED (computed
or read, with the location), PROXY (inferred, with its basis), or ASSUMPTION (not verified).

## The question

Piece 4 needs, for each Pachner move and each ordering of its star, an equality of two glued words in the library's
Temperley–Lieb model. The two words are the same isotopy class of a coloured trivalent graph with crossings, written
differently. Can a normal-form tactic or a decision procedure close these equalities in Lean, and at what cost?

## What the cases look like

- MEASURED (a probe of the band structure of the glued net15j word, outside this repository). For the 3-3 move with σ = 012, each 4-simplex is glued along 2 inner tetrahedra.
  - At those dumbbells, 6 or 5 other bands (before) and 5 or 4 (after) run beside the tetrahedron band and must be bent
    away.
  - There are 2 bundle crossings per simplex, 6 per side.
  - Over the 20 orderings of the 3-3 star, the (inner slot, bands beside) pattern is different for every ordering:
    20 distinct patterns, so the chains are not one template up to relabelling.
- MEASURED (same probe). Per case, 3 band sums, 3 dumbbell cuts, 1 ω-loop, band isolation (about 6 uses of one
  reusable lemma) and about 12 crossing moves are needed to match the two words.
- PROXY (same probe, from the measured pace of 3 parts for 3 crossing moves in one earlier net15j word): 8–15 parts
  for one case, over 20 + 15 + 6 orderings of the three moves with no template.

## Search (one pass, DS-3)

### Mathlib's `coherence`, `pure_coherence` and `monoidal` tactics

MEASURED: read in the Mathlib source of this repository (`Mathlib/Tactic/CategoryTheory/Coherence.lean`,
`Mathlib/Tactic/CategoryTheory/Coherence/Normalize.lean`, `Mathlib/Tactic/CategoryTheory/MonoidalComp.lean`).
- `coherence` proves equations "where the two sides differ by replacing strings of monoidal structural morphisms with
  other such strings". `pure_coherence` proves that two morphisms built from associators and unitors are equal.
- The normal form of `monoidal` is `α₀ ≫ η₀ ≫ α₁ ≫ … ≫ ηₘ ≫ αₘ₊₁`, with the `αᵢ` structural and the `ηᵢ`
  non-structural, whiskered. It does not reorder the non-structural morphisms, so it does not apply the interchange
  law. It treats braidings, cups and caps as opaque. MonoidalComp's example is a braiding, which is inserted with the
  right associators, not simplified.
- Mathlib has no braided or ribbon coherence tactic. A grep of `Mathlib/Tactic` for `braiding` finds only the
  MonoidalComp example.

MEASURED: read in `Lightlike/TemperleyLieb/CupCap.lean`, `Crossing.lean` and `Naturality.lean` on main.
- The library's TL model is not a `MonoidalCategory` instance.
- Words are products in `Module.End k (ModelSpace k)` of operators at explicit positions: `capOp q i`, `cupOp q i`,
  the Kauffman crossing `σᵢ = a + a⁻¹ eᵢ`, the bundle crossing `bundleX(s; m, n)`, vertices `V(a, b; f)`, with positions
  that are ℕ-expressions in the colours.
- The model is strict by construction, so the problem the Mathlib tactics solve (associators and unitors) does not
  arise. The problem that remains is the one they do not solve: interchange with index shifts, naturality of
  crossings, and Reidemeister II and III.
- So these tactics do not apply to the library's words.

### Decision procedures for braided words

- MEASURED (abstract read: Delpeuch, Vicary, *The Word Problem for Braided Monoidal Categories is Unknot-Hard*,
  arXiv:2105.04237, EPTCS 372 (2022) 72–87): "the word problem for braided monoidal categories is at least as hard as
  the unknotting problem". No decision procedure is given. The paper only conjectures decidability, and that
  conjecture is for Gray categories.
- So a complete decision procedure for the isotopy of braided words is not a realistic tool.
- The words here also carry cups, caps and trivalent vertices, which is a ribbon structure, a harder setting.
  ASSUMPTION: it is not easier than the braided case.

### Monoidal-category tooling in proof assistants

- MEASURED (first page read: Pous, *String Diagrams for Monoidal Categories, in Rocq*, ITP 2026, LIPIcs 28): "a Rocq
  library for monoidal categories, including a decision procedure for proving equality of morphisms". This is
  monoidal, not braided, and it is in Rocq.
- Lead, not read: the Lean string-diagram widget "Untangle" (ITP 2024) is described as an interactive interface whose
  clicks generate tactic calls. It is not a decision procedure.

### Kauffman-bracket expansion to the TL diagram basis

PROXY (standard; Kauffman–Lins, *Temperley–Lieb recoupling theory*, Ch. 2, cited by `Crossing.lean`, not re-read here).
- For a fixed number of strands, expanding every crossing as `a + a⁻¹ eᵢ` and reducing loops gives a complete,
  terminating normal form in the diagram basis of TL. It is a decision procedure.
- It does not apply here, for two reasons:
  - The Crane–Yetter words have symbolic colours, since the summation variables appear as symbolic strand counts:
    `bundleX_Vop_crossed` and its siblings take symbolic `x, y, f, n`.
  - The Jones–Wenzl projectors have symbolic size.
- So there is no finite expansion of the uniform statement.

### Alternative found, and choice

The alternative to a decision procedure is a non-reflective rewrite set at the level of bundles.
- The naturality lemmas are oriented to push every bundle crossing to one end of the word: `bundleX_Vop`,
  `bundleX_Vop_crossed`, `bundleX_Wop_crossed`, `bundleX_cup`, `bundleX_nestCup`, `bundleX_cup_crossed`, `bundleX_split`.
- Far commutation is done with index shifts (`nestCap_comm_sh`, `bundleX_comm_sh`).
- The ℕ side conditions are discharged by `omega`.
- It is sound by construction, because each step is a proved lemma. It is not complete.
- The tools above do not apply to this model (Mathlib) or are not in Lean (Pous). By the hardness result, no complete
  method should be expected.

## What one case (3-3, σ = 012) would take

### (a) A normal form

The normal form puts all bundle crossings at the top of the word, as a braid word on bundles, above a planar word.
- The planar word consists of cups, caps, vertices and projectors, ordered by height. Equal heights are ordered by
  position (interchange).
- Two words are equal if their planar parts agree after far commutation and their braid parts agree as braids.
- PROXY: the braid part is a word in bundle crossings `bundleX` and their inverses. Equality of braid words is
  decidable (snippet of the search, lead not read: quadratic time for braids). The six crossings per side
  (MEASURED, the probe above) are few enough to compare by hand if no braid normal form is built.

### (b) The lemmas

MEASURED (grep on main): present.
- crossing past a vertex: `bundleX_Vop`, `bundleX_Vop_crossed`
- crossing past a merged band: `bundleX_Wop_crossed`
- crossing past a cup: `bundleX_cup`, `bundleX_nestCup`, `bundleX_cup_crossed`
- splitting a bundle crossing: `bundleX_split`
- far commutation: `nestCap_comm_sh`, `bundleX_comm_sh`
- zigzag: `cap_cup_succ`
- twist: `twist_Vop_sh`
- strand-level R2 and R3: `cross_mul_crossInv`, `cross_braid`

MEASURED (same grep): missing.
- R2 and R3 for bundle crossings: there is no inverse bundle crossing and no `bundleX` braid relation.
- Naturality of a crossing past a cap, oriented in the direction a rewrite set needs. Some versions exist in
  `CrossingCap.lean`; whether they cover every slot of the 20 patterns is not checked.

### (c) Termination and confluence

- PROXY: pushing crossings to the top terminates. The measure is the number of pairs (crossing, non-crossing
  generator above it), and each naturality rewrite lowers it by one.
- Confluence of the full system is not claimed. ASSUMPTION: critical pairs between far commutation and naturality
  with index shifts exist and need extra lemmas. This is what the hardness result predicts for any complete system.
- Soundness is automatic for a non-reflective `simp` set.

### (d) The interface

The words are already Lean terms in `Module.End`.
- A `simp only [mul_assoc, …]` set with `omega` for the ℕ side conditions acts on them directly.
- ASSUMPTION: the side conditions are linear in the colours, which holds for the positions in the probe, so
  `omega` decides them.

## Size and recommendation

| Option | Size in parts | Basis |
|---|---|---|
| A. Reflective decision procedure (syntax, normaliser, soundness, completeness for the fragment) | ≥ 15–25 | ASSUMPTION; Mathlib's monoidal coherence alone is several files of tactic code for associators and unitors, and completeness for braided words is unknot-hard (MEASURED, abstract) |
| B1. Missing lemmas: bundle R2, R3, cap naturality in all slots | 2–4 | PROXY: the measured pace, about 1 part per crossing lemma |
| B2. Rewrite set and a pilot on one existing net15j crossing chain | 1–2 | ASSUMPTION |
| B, per case after the pilot | 4–8 instead of 8–15 | PROXY: the 12 crossing moves are the largest share of the 8–15 parts; band sums, cuts and the ω-loop stay manual |
| B, all orderings | 20 × (4–8) for 3-3, plus the 2-4 and 1-5 moves | PROXY; no template (MEASURED, 20 distinct patterns) |
| C. Shadow route (Guu, arXiv:2206.04570: Crane–Yetter as a shadow state sum, moves by orthonormality, Racah, Biedenharn–Elliott) | not estimated | lead from an earlier search, not read for this note; it avoids word isotopy altogether |

### Recommendation

- **No-go for a decision procedure (A).** A complete one is not realistic: braided isotopy is unknot-hard (MEASURED,
  abstract). It is also not needed, because the cases are finitely many and each uses only lemmas that exist or are
  small.
- **A conditional go for a pilot of B, at most 3 parts:** the bundle R2 and R3 lemmas plus the rewrite set. Run it on
  one crossing chain that is already proved by hand, and MEASURE the share of crossing moves the set closes
  without help.
  - If the share is at least about 2/3, B lowers the cost of route A by roughly half (PROXY), and route A stays large:
    about 20 × (4–8) parts for 3-3 alone.
  - If the share is lower, B is not worth building.
- In either case, the size of route A argues for estimating the shadow route C before committing to A. C replaces word
  isotopy by algebraic identities of 6j-symbols (orthonormality, Racah, Biedenharn–Elliott). Its size is the open
  number this note cannot give.

## Sources

- Delpeuch, Vicary, *The Word Problem for Braided Monoidal Categories is Unknot-Hard*, arXiv:2105.04237 (abstract
  read).
- Pous, *String Diagrams for Monoidal Categories, in Rocq*, ITP 2026, LIPIcs.ITP.2026.28 (first page read).
- Mathlib, `Mathlib/Tactic/CategoryTheory/Coherence.lean`, `Coherence/Normalize.lean`, `MonoidalComp.lean`
  (read).
- Lightlike, `Lightlike/TemperleyLieb/CupCap.lean`, `Crossing.lean`, `Naturality.lean` (read). The lemma names come from
  a grep on main.
- The band-structure probe of the net15j word and its route probe, outside this repository (read).
- Leads, not read: the Lean string-diagram widget "Untangle" (ITP 2024); Guu, arXiv:2206.04570; Kauffman–Lins,
  Ch. 2 (cited by the library).
