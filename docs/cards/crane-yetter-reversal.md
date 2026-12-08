# Statement card: the Crane–Yetter state sum is unchanged when the vertex order is reversed

| | |
|---|---|
| Result | planned: `Lightlike.TV.craneYetter_relabel_of_strictAntiOn` (and the per-simplex form `craneYetter_relabel_of_strictAntiOn_simps`, the weights `craneYetterWeight_relabel_of_strictAntiOn(_simps)`) |
| Files | planned: `Lightlike/TuraevViro/CraneYetterReversal.lean` |
| Source | none needed beyond the library: the vertex `cyVertexLoc_rev` (`CraneYetterVertexReversal.lean`), the order-preserving case `craneYetter_relabel_of_strictMonoOn(_simps)` and `craneYetter_relabel_eq_sum` (`CraneYetterRelabel.lean`) |
| Card written | 8 Dec 2026, from the Lean statements on main; checked against the reversal `R` of the note `notes/qu2-p3/reversal_orbits.md` (item 1: relabel `K` by an order-reversing injection `π`, the move at `P` becomes the move at `5 - P`) |

## 1. The statement

For a 4-complex `K` on a linear order `V`, an injection `f : V → W` into a linear order that reverses the order on the
vertices of `K`, and an orientation `o` of the 4-simplices:

```lean
theorem craneYetter_relabel_of_strictAntiOn (r : ℕ) (hr : 2 ≤ r) {K : Complex4 V} {f : V → W}
    (hf : Set.InjOn f K.verts) (ha : StrictAntiOn f K.verts) (o : Finset V → ℤ) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o
```

and the per-simplex form with `ha : ∀ s ∈ K.simps, StrictAntiOn f (s : Set V)`.

## 2. Why it holds

- A 4-simplex: the sorted vertices of `s.image f` are those of `s` reversed, so its local colouring is
  `(revJ J, revI I)` and `cyVertexLoc_rev` gives the same vertex. The reversal of five points is the even permutation
  `(04)(13)`, so `tSign f s = 1` and the transported orientation is `o s`: the conjugation is unchanged.
- A tetrahedron `{v₀ < v₁ < v₂ < v₃}`: reversing swaps the two thetas of `cyTetWeight` (faces opposite `v₀, v₂` with those
  opposite `v₃, v₁`), up to the order of their last two arguments (`tlTheta_swap23`), so the weight is unchanged.
- Triangles: the loop value does not depend on the order.
- The sum: `craneYetter_relabel_eq_sum` turns the relabelled sum into a sum over the colourings of `K`, as in the
  order-preserving case.

## 3. Use

With the 3-3, 2-4 and 1-5 moves stated for one placement `P` of the move among the six (or fewer) ordered vertices of
its star, the reversal gives the placement `5 - P` (the orbits of `reversal_orbits.md`). It is needed by every route of
QU2 m1 (option (I) and per-placement routes).

## 4. Differences from the source

None: a statement about the library's own definitions.
