# Conjecture audit of the milestones (2 December 2026)

**One milestone qualifies: PL7c.** Its done-when is a statement of the project's own, and it is
already known to be false as restated. Five more are borderline and wait on a maintainers'
decision (§3). One milestone met the criterion when it was written but is proven on `main` now
(§2). The other 211 formalise results that their cited sources state (§4).

Tags: MEASURED = read in this repository (the file and line are given); PROXY = inferred from the
done-when and the cited source, without reading that source at its location; ASSUMPTION = unverified.

## 1. The criterion

The standing rule says that a milestone whose done-when is not a published theorem is marked
"conjecture" and gets a truth check (numerics on small cases and a literature search) before work
in Lean starts. In practice:

- **(i) Conjecture, marked.** The central mathematical claim of the done-when appears in none of
  the cited sources, neither as a theorem nor as an explicit result (a formula, a computed value, a
  derived equation), and it is not a direct special case of one. A cited source with a different
  statement counts as no source.
- **(ii) Not marked.** Definitions and infrastructure, or the formalisation of a result that its
  cited source states. Physics results count as published when the source states them explicitly
  (for example the Myrheim–Meyer count or the Harer–Zagier recursion), even if the source's own
  argument is not rigorous. Making such an argument rigorous is the work the milestone does; it is
  not a doubt about whether the claim is true.
- **(iii) Borderline, for the maintainers.** The done-when goes beyond its source in a way that may
  change whether it is true: a hypothesis of the source is left out, the claim is heuristic in the
  source, or the done-when says itself that its source has not been checked.

Why the existing fields do not decide this (MEASURED): all 219 entries of `docs/tasks/sources.yaml`
carry `class: sourced`, and many locations are only `Abstract` or `Chapter`. A cited source is not
proof that the done-when is a theorem of that source. PL7c shows this: it cites Adiprasito–Pak
Theorems 1.1 and 1.3, and its done-when is false.

Method: the 218 milestone rows were extracted with the repository's own parser
(`scripts/tasks.py` `parse_roadmap`, 218 rows: 7 S, 88 M, 75 L, 48 R; MEASURED). Every done-when
was read against the titles, locations and snippets of its cited sources. For PL7c, CS6 and CO27
the evidence was looked up as cited below. Classifying a row (ii) means that its claim matches a
result the source is known for. That source was not read at its location (PROXY), and the
review items of each milestone still do that comparison.

## 2. Conjectures

| ID | Status on `main` | Reason | Truth check |
|---|---|---|---|
| PL7c | open, parked (no stream) | The done-when asks for `PachnerForwardHyp`: two triangulations of one closed combinatorial 3-manifold have a common descendant under forward 2-3 and 1-4 moves, over an infinite vertex type or with the common complex over `V ⊕ ℕ`. No cited source states this. Adiprasito–Pak (arXiv:2404.05930), Theorems 1.1 and 1.3, give common **stellar subdivisions**, and a stellar subdivision is not a chain of forward Pachner moves. | Done, with a negative result. `docs/notes/pl7c-bridge.md`: forward confluence fails for two 2-3 moves on the suspended octahedron, and renaming fails for `C₃ ⋆ C₃` with the transposition `(0 3)`. Both are proven on paper with a linking-number obstruction and agree with the numerics (MEASURED in that note). PL7c is therefore false as restated, for every vertex type. |
| CO27 | open, not scheduled | "The generic loop has one [cusp]". Hindmarsh–Kibble (hep-ph/9411342), after (3.17), call cusps generic only "in a loose sense" and say that the two curves need not meet, "rather like seams on a tennis ball" (read at that location). | Done, with a negative result: false as worded in the open-dense sense. A loop has a cusp exactly where `a′(u) = −b′(v)` (Kibble–Turok), so it is cuspless when the closed curves `a′` and `−b′` on `S²` are disjoint. Pushing a tennis-ball seam by a geodesic offset `δ = 0.15` to either side gives two such curves, both admitting zero-mean speeds (a linear programme on 200 points), whose minimum distance is 0.30 (MEASURED; `δ = 0` gives 0, a cusp, as control). Every loop whose `a′` and `b′` are uniformly within about 0.15 of these is cuspless too, so the cuspless loops contain a non-empty open set and the cusped loops are not dense. Random closed trigonometric curves of degree ≤ 3 met in 180 of 180 pairs, so cusps are typical in that ensemble (MEASURED). Marked by the maintainers on 2 Dec 2026. |
| PL7d | open, not scheduled | For every cutoff `L`, the set of gauge-fixed Ponzano–Regge values at cuts `≤ L` is unchanged by all four 3D Pachner moves. No cited source states it: Freidel–Louapre (2003, §IV) give the gauge-fixed amplitude, and the forward inclusions are on `main`; the backward inclusion (the bigger complex has no value at cuts `≤ L` outside the smaller one's) had numerical support only. | Done on 2 Dec 2026, PASS, accepted by the maintainers as the truth check (numerics, not proof). Exhaustive over all spanning trees of the rank-3 ambients (the enumeration equals Kirchhoff's count), for the 2-3 and 1-4 moves and their inverses: the value sets at cuts `≤ L` are equal for `L = 3, 4` (84 and 165 values for 2-3, 168 and 345 for 1-4, also with the new edge cut up to `2L`), with no value outside, while the truncation binds (MEASURED). `L = 5` was checked only on sampled ambients of cycle rank 1 and 2, not exhaustively in rank 3. |
| PL7e | open, not scheduled | Two triangulations of one closed combinatorial 3-manifold have isomorphic descendants under forward 2-3 and 1-4 moves (forward confluence up to relabelling). No cited or found source states it: Adiprasito–Pak (arXiv:2404.05930), Theorem 1.3, give common stellar subdivisions up to isomorphism, which delete edges, and the labelled form is false (PL7c). | Done, PASS (numerics, not proof; `docs/notes/pl7c-bridge.md`, §6, MEASURED). Every pair of non-isomorphic combinatorial 3-spheres with the same number of vertices, at most 8 (752 pairs), has isomorphic forward descendants within finite bounds, each search pre-registered with a labelled control that fails (521 of the 741 pairs with 8 vertices). On `S² × S¹`, ten 10-vertex triangulations found by bistellar reduction, one size and not a census: all 45 pairs joined at depth `≤ 3`, the labelled control failing on 33. Pairs with different numbers of vertices, and other manifolds, were not tested. |

PL7c, CO27 and PL7d (added on 2 Dec 2026, in the section "Conjectures" of milestones.md) are marked the same way. PL7c is marked in three places. In `docs/tasks/milestones.md`, the section "Conjectures". In
`docs/tasks/sources.yaml`, `class: conjecture` with a `reason`; it keeps its refs. In
`docs/tasks/checklists.yaml`, a comment in its block. The sources field is the machine-readable
mark: `scripts/sources.py check` now accepts `conjecture` and requires a reason with it, and
`scripts/tasks.py` carries it into `source_class` of the generated `docs/tasks/tasks.yaml`, the task
board and the `Source:` line of proof-task headers. The maintainers regenerate those files after
merging. In checklists.yaml the mark is only a comment, because `scripts/milestone_status.py`
allows no new key in an entry (MEASURED: `schema_problems` allows `issue`, `ranking` and `items`
there, and only `v1.0` and `milestones` at the top level).

**Qualified when written, proven since (not marked).** SF5d (done on `main`, MEASURED from the
computed status). Its done-when defines a gauge fixing of the Ooguri state sum by a combinatorial
rule on triangles, the 4D analogue of Freidel–Louapre's maximal tree, and states invariance under
the five 4D moves and independence of the gauge choice. Its only source, Freidel–Louapre (2003)
§IV, treats the 3D Ponzano–Regge model, so the 4D statement was the project's own (PROXY). Its
Lean proof is now the truth check. SF4b and SF5b use SF5d's gauge fixing for their gauge-fixed,
finite-cutoff versions of Ooguri's invariance; both are done too. Marking proven milestones as
conjectures would mislead, so none of the three is marked.

## 3. Borderline (for the maintainers)

| ID | Status on `main` | What goes beyond the source | Suggested truth check |
|---|---|---|---|
| CS6 | open, not scheduled; **restated on 2 Dec 2026** with the hypothesis that every transition probability is non-zero (Rideout–Sorkin, footnote 7, read at that location) | "The general solution of Bell causality and discrete general covariance is generalized percolation": Rideout–Sorkin (gr-qc/9904062) found the general solution under the assumption that no transition probability vanishes. Varadarajan–Rideout (gr-qc/0504066, *Phys. Rev. D* 73 (2006)) drop that assumption and get a larger family (PROXY: the search snippet of their abstract, not read in full). Without the hypothesis, the done-when may be false. | Read both papers at their statements; state the non-vanishing hypothesis, or take the Varadarajan–Rideout solution as the target. |
| CO27 | open, not scheduled | Moved to §2: marked a conjecture by the maintainers on 2 Dec 2026. | Done (§2). |
| CO7 | open, not scheduled; **not marked** (2 Dec 2026): an ODE integration for λ = 10² to 10¹⁰ met the elementary bounds in every case | The source (Kolb–Turner 1990, the chapter on thermodynamics) gives the freeze-out equation and an approximate `Y_∞`. Its existence, uniqueness, finite limit and "two-sided bounds" are not stated there (PROXY: chapter-level citation only). The claim is elementary and very probably true. | An ODE integration over a grid of `λ`, checking the bounds the statement will name; a few lines of SymPy or SciPy. |
| CO9 | open, not scheduled; **restated on 2 Dec 2026** as Rendall's Theorem 3 with his hypotheses (gr-qc/0501072, read at that location); the e-fold formula left the done-when | The done-when said itself that only the abstract of Rendall (2005) was read, that the paper is about intermediate inflation, and that the attractor statement "may need another source". | The source check the done-when already asks for: find a source that states the slow-roll attractor as a theorem, or mark it a conjecture. |
| CO22 | open, not scheduled; **restated on 2 Dec 2026** as the algebraic lemma of Padilla §3.2, (3.5)–(3.11) (read at that location), with the fine tuning as two equations for one unknown | Weinberg's no-go argument (1989) is a physics argument, and its conclusion ("cannot vanish without tuning") is not yet a mathematical statement. | Fix the hypotheses and the conclusion against Weinberg 1989 §6 before locking; then decide whether the result is a theorem of the source. |

None of the five is held by a stream, and none is in v1.0. On 2 Dec 2026 the maintainers decided: CO27 marked a conjecture (§2); CS6, CO9 and CO22 restated in docs/tasks/milestones.md; CO7 not marked.

## 4. Not marked (211)

Definitions and infrastructure, or formalisations of results their cited sources state (PROXY,
as said in §1). Remarks: QU2 (open, worked by a stream now) is Crane–Kauffman–Yetter (1997),
Theorem 3.2, so it is not a conjecture, although its form as a sum of products of `qFifteenJ` with
the library's normalisation still has to be compared with that source. DT5 does not claim the
general case; its done-when says that the case stays open. CO23 and CO28 state conjectures or
theorems of others as named hypotheses and prove only what follows from them.

- **geometry** (16): GE1, GE2, GE3, GE4, GE5, GE6, GE7, GE8, GE9, GE10, GE11, GE12, GE13, GE14, GE15, GE16
- **cosmology** (25): CO1, CO2, CO3, CO4, CO5, CO6, CO8, CO10, CO11, CO12, CO13, CO14, CO15, CO16, CO17, CO18, CO19, CO20, CO21, CO23, CO24, CO25, CO26, CO28, CO29
- **semiclassical** (9): SC1, SC2, SC3, SC4, SC5, SC6, SC7, SC8, SC9
- **cft** (5): CF1, CF2, CF3, CF4, CF5
- **dynamics** (3): DS1, DS2, DS3
- **gauge-constrained** (5): GC1, GC2, GC3, GC4, GC5
- **harmonic-analysis** (6): HA1, HA2, HA3, HA4, HA5, HA6
- **operator-algebras** (6): OP1, OP2, OP3, OP4, OP5, OP6
- **asymptotics** (4): SP1, SP2, SP3, SP4
- **qft-rg** (6): FT1, FT2, FT3, FT4, FT5, FT6
- **pl-topology** (8): PL1, PL2, PL3, PL4, PL5, PL6, PL7a, PL7b
- **quantum-groups** (5): QU1, QU2, QU3, QU4, QU5
- **random-geometry** (5): RN1, RN2, RN3, RN4, RN5
- **asymptotic-safety** (4): AS1, AS2, AS3, AS4
- **canonical-qg** (9): CA1, CA2, CA3, CA4, CA5, CA6, CA7, CA8, CA9
- **causal-sets** (7): CS1, CS2, CS3, CS4, CS5, CS7, CS8
- **dynamical-triangulations** (5): DT1, DT2, DT3, DT4, DT5
- **gft-tensor** (7): GF1, GF2, GF3, GF4, GF5, GF6, GF7
- **holography** (8): HO1, HO2, HO3, HO4, HO5, HO6, HO7, HO8
- **low-dim-gravity** (7): LD1, LD2, LD3, LD4, LD5, LD6, LD7
- **matrix-models** (5): MM1, MM2, MM3, MM4, MM5
- **ncg** (6): NC1, NC2, NC3, NC4, NC5, NC6
- **perturbative-qg** (8): PG1, PG2, PG3, PG4, PG5, PG6, PG7, PG8
- **regge** (6): RC1, RC2, RC3, RC4, RC5, RC6
- **spin-foams** (15): SF1, SF2, SF3, SF4, SF4b, SF5a, SF5b, SF5c, SF5e, SF6, SF6b, SF7, SF8, SF9, SF10
- **string-theory** (11): ST1, ST2, ST3, ST4, ST5, ST6, ST7, ST8, ST9, ST10, ST11
- **twistors** (6): TW1, TW2, TW3, TW4, TW5, TW6
- **other** (4): OA1, OA2, OA3, OA4

## Limitations

- §4 rests on the claims the sources are known for, not on reading each source at its location.
  A statement that differs from its source in a quantifier or a hypothesis can still be hiding in
  §4. The review items are where that is caught.
- The check covers the done-when only, not the trust checks or the bullets below the tables.
- The CS6 and CO27 evidence comes from search results, not from reading the papers.
