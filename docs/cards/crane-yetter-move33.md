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
3. The two joined words (planned): `star33JoinBefore r c = star33JoinAfter r c` for `hc`. Both are closed words of the
   network of the common boundary; the equality is an isotopy of closed words (sphere moves, bends and the orientation
   conjugation between `q = e^{-iπ/r}` on both sides), with the gates matched.
4. Assembly: 1, 2 and 3 give `star33_move`.

## 3. Risk

Piece 3 is the risky one: a dead end is recorded for word isotopy inside the glued-slot presentation
(`docs/methods.md`, B3, 3 Dec), and piece 3 is an isotopy between two different hosts. Before any Lean on it, a numbers
check (pre-registered, `~/lightlike-ops/state/notes/qu2-m1/move33/rule.md`) evaluates both joined words.

## 4. Differences from the source

1. CKY prove the lemma for a blob in a manifold with their own boundary network; here only the 3-3 star of `∂Δ⁵` with core
   `012`, on the Lean glued words.
2. The orientations: CKY's state sum is for an oriented manifold; here the star before carries `o33 (-1)` and the star
   after `o33 1`, the induced signs of `∂Δ⁵` up to the global sign.
