# Statement card: value sets of the gauge-fixed Ponzano–Regge amplitude under the four 3D Pachner moves (PL7d)

| | |
|---|---|
| Result | not proven; a conjecture (docs/tasks/milestones.md, "Conjectures"). On `main`, over all cut-offs together: `Lightlike.PR.ampValues`, `ampValues_mono_forward`, `ampValues_move32_subset`, `ampValues_move41_subset` (`Lightlike/PonzanoRegge/TriangulationIndependence/Values.lean`) |
| Source | none states it. The gauge-fixed amplitude is that of L. Freidel and D. Louapre, *Diffeomorphisms and spin foam models*, Nucl. Phys. B 662 (2003), §IV |
| Card written | 2 Dec 2026, when the milestone was added (maintainers' decision). The truth check is pending |

## 1. The statement

For a finite 3-complex `K` (`Complex3`), a maximal tree `T` of its gauge fixing and a cut-off `cut`, the
gauge-fixed amplitude is `amplitudeGF K T cut`. For a bound `L`, let `Val_L(K)` be the set of its values over all
maximal trees `T` and all cut-offs `cut ≤ L`. The milestone claims, for every `L`:

- `Val_L(K) = Val_L(K′)` whenever `K′` is obtained from `K` by a 2-3, 3-2, 1-4 or 4-1 move.

## 2. What is known

- **Proven, over all cut-offs together:** forward chains of 2-3 and 1-4 moves only enlarge the set of
  regularised values (`ampValues_mono_forward`), and the smaller complex of a 3-2 or 4-1 move has a subset of the
  values of the bigger one (`ampValues_move32_subset`, `ampValues_move41_subset`). The module docstring says why
  the converse is not claimed: a backward move needs cut-off inequalities on the new edges.
- **Not known at a fixed `L`:** whether the forward construction keeps every cut-off `≤ L` on the new edges, and
  the backward inclusion (the bigger complex has no value at cuts `≤ L` outside the smaller one's).
- **Numerical evidence (sampled, not exhaustive):** in every case run (2-3 and 1-4 moves, ambients of cycle
  rank up to 3, cut-offs up to 5) the two value sets at the same cut-off were equal. States truncated on the new
  edge occur in large numbers in those runs, so the test is not vacuous. Trees of the larger ambients were
  sampled, so this is evidence, not proof.

## 3. Truth check before any Lean work

Exhaustive enumeration of the maximal trees in rank-3 ambients at cut-offs up to 5, for all four moves, written up
in `docs/notes/`. No Lean work starts before it passes; if it fails, the counterexample is recorded and the
milestone is restated or dropped.

## 4. Draft checklist (for when the milestone is scheduled)

PL7d is not scheduled, and the schema allows checklist items only for v1.0 and v2.0 milestones, so the items are
kept here:

- m1 (main): for every `L`, `Val_L` is unchanged by each of the four moves.
- p1: `Val_L` is defined, and the forward moves 2-3 and 1-4 do not shrink it at a fixed `L`.
- p2: the backward inclusion at a fixed `L`, for the 2-3 and the 1-4 move.
- t1: a small case in which states are truncated on the new edge, with the two value sets computed and equal.
- t2: a deliberately wrong comparison (the cut-offs `L` and `L + 1`) shown to differ in a small case.
- r1: the truth check of §3.
- c1: the catalogue entries and API-map citations.

## 5. Conjecture check

A conjecture: no source states it, and the backward half has numerical support only.
