# Statement card: the 3-3 move of the Crane–Yetter state sum (local identity on the star of `∂Δ⁵`)

| | |
|---|---|
| Result | planned: `Lightlike.TV.star33_move` (the local identity), `Lightlike.TV.star33After_join` (its after half), `Lightlike.TV.star33JoinBefore_eq_after` (the two joined words agree); proved: `Lightlike.TV.star33Before_join` (the before half) |
| Files | proved: `Lightlike/TuraevViro/Star33BeforeJoinFinal.lean`; planned: `Lightlike/TuraevViro/Star33AfterJoin.lean`, `Lightlike/TuraevViro/Star33Move.lean` |
| Source | L. Crane, L. H. Kauffman and D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramif. 6 (1997) 177-234, arXiv:hep-th/9409167, Lemma 3.5 (p. 23), Figure 25 (p. 25) and the proof of Theorem 3.6 |
| Card written | 7 Dec 2026, from the Lean statements on the branch of `star33Before_join` (`Star33BeforeCY.lean`, `Star33AfterCY.lean`, `GlobalJoin.lean`, `CraneYetterMoves.lean`) and the card `crane-yetter-join-two-tetrahedra.md`; the planned statements are not yet proved |

## 1. The source

The proof of Theorem 3.6 reduces each Pachner move to Lemma 3.5: the sum over the inner labels of a 4-blob is the
evaluation of the network of the boundary of the blob. The two stars of a 3-3 move are the two halves of `∂Δ⁵` with the
same boundary, so both local sums are the evaluation of the same boundary network.

## 2. The Lean statements

On the six ordered vertices `Fin 6`, the star before the move has core `012` (the triangle `012`, the tetrahedra `0123`,
`0124`, `0125`, the 4-simplices `01234`, `01235`, `01245`), the star after it core `345`. `star33Sum r S ε c` is the
local sum of the star with core `S` in the orientation `o33 ε` (`GlobalJoin.lean`).

The local identity (planned), for every colouring within the level:

```lean
theorem star33_move (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    star33Sum r {3, 4, 5} 1 c = star33Sum r {0, 1, 2} (-1) c
```

It gives the move on a complex through `cyLocal_eq_star33Sum` and `craneYetter_move33_of_local`, for a complex on
`Fin 6` with core `{0, 1, 2}`, orientation `o33 (-1)` on the star before and `o33 1` on the star after
(hypotheses on the complex: `IsMove K {0, 1, 2} {3, 4, 5}` and the orientation agreeing away from the star). Other cores
and other vertex orders are the vertex-order independence of QU2 p3, not this card.

The pieces:

1. Before (proved, `star33Sum_before` and `star33Before_join`):
   `star33Sum r {0, 1, 2} (-1) c = star33JoinBefore r c` for `hc`.
2. After (planned), the mirror of 1 on the host `01345` (cut `net15jCut34`, guests `02345` inverted and `12345` flipped):

   ```lean
   theorem star33After_join (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
       ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
           (tlDelta r w : ℂ) * (cyTetWeight r (star33Col1 c x w) {2, 3, 4, 5} : ℂ) * star33GAfter r (star33Col1 c x w) =
         star33JoinAfter r c
   ```

   with `star33JoinAfter r c` the gated closed value of the glued host `01345` with the two dumbbells of `2345` and the
   band of `345` removed and their legs joined (to be defined with the proof, gated like `star33JoinBefore`).
   With `star33Sum_after` this is `star33Sum r {3, 4, 5} 1 c = star33JoinAfter r c`.
3. The two joined words (planned): `star33JoinBefore r c = star33JoinAfter r c` for `hc`, where both gates hold.
   Both are closed words of one trivalent network (18 vertices, 27 edges, the same cyclic order at every vertex), drawn
   with different crossings: the before word crosses the strands of `123` and `124` over others, the after word those of
   `234` and `134`. Planar moves (bends, rotations, snakes) do not change which strands cross, so the equality is a chain
   of crossing moves: one Reidemeister II move (`bundleX_inv_mul`) and ten slides of a strand across a vertex
   (`bundleX_Vop`, `bundleX_Vop_crossed`, `bundleX_Wop_crossed`, and the slide across `Wop` on the left band, planned as
   the generic lemma `bundleX_Wop_inv`), with bends that bring each vertex into position. The after word on the Lean
   host carries a band wrap; it is related to the crossing-free word by `closedVal_mid_band_eq_mtr_rect_gen`, one stated
   lemma per slot.
3a. The gates (planned): when the before gate `star33JoinAdm r c` holds and the after gate does not, `star33JoinBefore r c
   = 0`. Numerically this case occurs (about 1.6% of random colourings at r = 4, 5), with both local sums zero there.
4. Assembly: 1, 2, 3 and 3a give `star33_move`.

## 3. Risk

Piece 3 is not a planar isotopy, so the recorded dead end for word isotopy inside the glued-slot presentation
(`docs/methods.md`, B3, 3 Dec) does not apply to it as it stands; its risk is the positioning bends before the slides,
which were checked numerically by re-drawing each map, not as enumerated moves. Numbers (pre-registered,
`~/lightlike-ops/state/notes/qu2-m1/move33/rule.md`): the two joined words agree with the two local sums (r = 4, 5);
every one of the eleven steps of the chain agrees (relative 4e-14 or less); a slide with the wrong crossing sense and a
Reidemeister II move with one crossing flipped change the value.

## 4. Differences from the source

1. CKY prove the lemma for a blob in a manifold with their own boundary network; here only the 3-3 star of `∂Δ⁵` with core
   `012`, on the Lean glued words.
2. The orientations: CKY's state sum is for an oriented manifold; here the star before carries `o33 (-1)` and the star
   after `o33 1`, the induced signs of `∂Δ⁵` up to the global sign.
