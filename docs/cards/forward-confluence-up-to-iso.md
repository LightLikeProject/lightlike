# Statement card: forward confluence up to relabelling (PL7e)

| | |
|---|---|
| Result | not proven; an open problem and a conjecture (docs/tasks/milestones.md, "Conjectures"). The pieces on `main`: `Lightlike.PR.ForwardMoves`, `Lightlike.PR.ForwardMoves.map`, `Lightlike.PL.mapComplex3`, and PL7a's p4 (forward chains for stellar subdivisions) |
| Source | none states it. The nearest results: K. Adiprasito and I. Pak, *All triangulations have a common stellar subdivision* (arXiv:2404.05930), Theorem 1.3 (common stellar subdivisions up to isomorphism); B. Burton and A. He, arXiv:2012.02398, §3, Conjecture 8 (a different, open statement on 2-3 and 3-2 moves) |
| Truth check | passed, numerics, not proof: docs/notes/pl7c-bridge.md, §6 |

## 1. The statement

For a vertex type `V`, a *forward move* on `Complex3 V` is a 2-3 move or a 1-4 move, and `ForwardMoves` is the
reflexive-transitive closure. The milestone claims, for an infinite type `V`:

- `forwardConfluent_upToIso`: if `K₁`, `K₂ : Complex3 V` are closed combinatorial 3-manifolds (`IsCombManifold`)
  with PL-homeomorphic realisations (`PLHomeomorphic (ofComplex3 K₁) (ofComplex3 K₂)`), then there are `Z₁`, `Z₂`
  and a bijection `e : V ≃ V` with `ForwardMoves K₁ Z₁`, `ForwardMoves K₂ Z₂` and `mapComplex3 Z₁ e.toEmbedding = Z₂`.

The milestone is also done by a proven counterexample, recorded in docs/notes/pl7c-bridge.md.

## 2. What is known

- **The labelled form is false** (PL7c): two triangulations need not have a common forward descendant with the
  labels kept; `C₃ ⋆ C₃` and its relabelling by `(0 3)` are a counterexample, proven on paper with a linking-number
  obstruction (docs/notes/pl7c-bridge.md, §§2–3).
- **Stellar subdivisions are forward up to one step:** starring a tetrahedron or a triangle is a forward chain, and
  an edge starring differs from a forward chain by one final 3-2 move whose inverse is a forward move (PL7a's p4,
  on `main`). With Adiprasito–Pak's common stellar subdivisions this reduces the statement to its core: any two
  forward descendants of one complex have isomorphic forward descendants (docs/notes/pl7c-bridge.md, §6).
- **No proof route is known for the core.**

## 3. Truth check (passed; numerics, not proof)

From docs/notes/pl7c-bridge.md, §6 (MEASURED), each search pre-registered in
docs/notes/pl7c-bridge/followup-plan.md before it ran, with a labelled control that had to fail in at least 5
cases:

- **3-spheres:** every pair of non-isomorphic combinatorial 3-spheres with the same number of vertices, at most 8
  (752 pairs), has isomorphic forward descendants within finite bounds. The bound for a pair differing by `Δ`
  tetrahedra is depth `d` on the side with more tetrahedra and `d + Δ` on the other (equal vertex counts force
  equal numbers of 1-4 moves), with `d ≤ 4`. The labelled join at depth 3 fails on 521 of the 741 pairs with 8
  vertices.
- **`S² × S¹`:** ten triangulations with 10 vertices and 30 tetrahedra, found by randomised bistellar reduction
  from a 12-vertex triangulation (one size, not a census), each checked to be a closed combinatorial 3-manifold
  with integral homology `ℤ, ℤ, ℤ, ℤ`: all 45 pairs joined up to isomorphism at depth `≤ 3`; the labelled join
  fails on 33.
- **Not tested:** pairs with different numbers of vertices, and manifolds other than these two.
- **Literature:** no source found that states the claim (docs/notes/pl7c-bridge.md, §6).

## 4. Draft checklist (for when the milestone is scheduled)

PL7e is not scheduled, and the schema allows checklist items only for v1.0 and v2.0 milestones, so the items are
kept here:

- m1 (main): `forwardConfluent_upToIso`, or a proven counterexample.
- p1 (S, on `main`): forward chains for the stellar subdivisions of a tetrahedron, a triangle and an edge (PL7a's
  p4).
- p2 (M, on `main` for injective relabellings): forward chains transported along a relabelling
  (`ForwardMoves.map`).
- p3 (R, open): any two forward descendants of one complex have isomorphic forward descendants.
- p4 (M–L): the reduction of m1 to p3 through common stellar subdivisions (Adiprasito–Pak, Theorem 1.3, and PL4).
- t1: two non-isomorphic triangulations of S³ with isomorphic forward descendants, decided in Lean.
- t2: the labelled form fails (PL7c's counterexample).
- c1: the catalogue entries and API-map citations.

## 5. Conjecture check

A conjecture: no source states it, and its core has no known proof route; the evidence is numerical, on small
3-spheres and on one size of `S² × S¹`.
