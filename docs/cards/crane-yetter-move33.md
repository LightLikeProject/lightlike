# Statement card: the 3-3 move of the Crane–Yetter state sum (local identity on the star of `∂Δ⁵`)

| | |
|---|---|
| Result | planned: `Lightlike.TV.star33_move` (the local identity), `Lightlike.TV.star33JoinBefore_mirror` (the mirror symmetry of the joined word); proved: `Lightlike.TV.star33Before_join` (the before half), `Lightlike.TV.star33After_join` (the after half), `Lightlike.TV.star33JoinWord_eq_zero` (the word off its gate) |
| Files | proved: `Lightlike/TuraevViro/Star33BeforeJoinFinal.lean`, `Lightlike/TuraevViro/Star33AfterMirror.lean`, `Lightlike/TuraevViro/Star33BeforeGateVanish.lean` (queued); planned: `Lightlike/TuraevViro/Star33Move.lean` |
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
2. After (proved, `Star33AfterMirror.lean`): `star33After_join` with the statement above for `hc`, where
   `star33JoinAfter r c := star33JoinBefore r (star33Mirror c)` and `star33Mirror c F = c (F.image Fin.rev)`, from
   `star33Sum_345_eq_mirror` (`star33Sum r {3, 4, 5} 1 c = star33Sum r {0, 1, 2} (-1) (star33Mirror c)`, by
   `cyVertexLoc_rev`).
3. The mirror symmetry (planned): for `hc`,

   ```lean
   theorem star33JoinBefore_mirror (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
       star33JoinBefore r (star33Mirror c) = star33JoinBefore r c
   ```

   Write `JW r c` for the ungated word inside `star33JoinBefore` (`closedVal (star33DumbTW r c * sh _ (Qab _ _ _) *
   star33DumbBW r c)`). Written up to one identity (`Star33JoinBand.lean`, `Star33JoinMirrorMap.lean`):
   - the word as a band word over the faces: `star33JoinWord_eq_eval` (`hr`, `hc`, `star33BeforeBdry r c`) gives
     `JW`'s operator as `BWord.eval (aHalf (-(π/r))) c star33JBWord`, and `star33JoinWord_mirror_eq_eval` the operator at
     `star33Mirror c` as the evaluation of `star33JBWordMirror`, the same word relabelled by `Fin.rev` (`BWord.eval_relabel`);
     both words are closed. No crossing move enters this bridge;
   - `star33JoinBefore_mirror_of_map`: `star33JoinBefore r (star33Mirror c) = star33JoinBefore r c` from
     `star33BeforeBdry r c → Star33JBWordsAgree r c`, where `Star33JBWordsAgree r c` says the two band words have equal
     closed values. By the gates, three cases: both gates hold (the hypothesis, with `star33BeforeBdry_of_joinAdm`);
     exactly one holds (3a at the one side, the mirror being an involution); neither (both sides `0`).
3a. The vanishing off the gate (proved, `Star33BeforeGateVanish.lean`): `star33JoinWord_eq_zero`: `hc`,
   `star33BeforeBdry r c` and `¬ star33JoinAdm r c` give `JW r c = 0`; with `star33BeforeBdry_of_joinAdm` and
   `star33BeforeBdry_mirror`. It is an instance of the general `eq_zero_of_fusion_colours` (`ChannelVanish.lean`).
3b. The band words agree (planned): `Star33JBWordsAgree r c` for `hc` and `star33BeforeBdry r c`. Both words draw one
   trivalent network (18 vertices, 27 edges). Route: rewrite `star33JBWordMirror` by general band-word rewrites into a
   word `w₂'`, then compare `star33JBWord` with `w₂'` by drawing independence:

   ```lean
   theorem closedVal_eq_of_mapIso {k} [Field k] {L} [Inhabited L] (a : kˣ) (ν : L → ℕ) (code : L → ℕ)
       (hcode : Function.Injective code) {w₁ w₂ : BWord L} (h₁ : BWord.bands w₁ = some [])
       (h₂ : BWord.bands w₂ = some []) (hadm₁ : BWord.WidthAdm ν w₁) (hadm₂ : BWord.WidthAdm ν w₂) (pi : List ℕ)
       (hiso : isoCheck (BWord.map code w₁) (BWord.map code w₂) pi = true)
       (hloops : BWord.freeLoopLabels code w₁ = BWord.freeLoopLabels code w₂) :
       closedVal (BWord.eval a ν w₁) = closedVal (BWord.eval a ν w₂)
   ```

   The map labels every box dart by its band, and `freeLoopLabels` lists the sorted label codes of the free loops. The
   map records the kind and the port order of every box (vertices, projectors, crossings), so the theorem relates only
   drawings whose boxes face the same way and that have the same crossings. `WidthAdm` (equal widths at every cap,
   parity and triangle inequalities at every vertex) comes from `BWord.widthAdm_of_triads`: the caps close equal labels
   (`capsMatch`, by `decide`) and the vertex triples are the boundary triads, admissible by `star33BeforeBdry` and its
   mirror. The certificates `pi` are found outside Lean and checked by `decide +kernel`.

   As the two words stand there is no dart bijection (MEASURED). The rewrites from `star33JBWordMirror` to `w₂'` are:
   four block passes, each a band passing under a whole sub-word (`c014`, `c015`, `c045`, `c145`;
   `BWord.bundleX_evalFrom_right`/`_left`), two Reidemeister II moves, vertex turns for 10 of the 18 vertices (a `V`
   into a `W` and back: `BWord.eval_boxV1`, `_V2`, `_W1`, `_W2`), crossing quarter turns (`BWord.eval_crossCupRot`,
   `_crossCapRot`), and the absorption of the 18 projectors into the vertices next to them (the band form of
   `sh_jwAt_mul_Vop`, `jwAt_mul_Wop`; planned). The sequence is a checked chain of turns (`BWord.turnChain`), not a
   hand-written chain of crossing steps.
4. Assembly: 1, 2 and 3 give `star33_move`; the move on a complex by `craneYetter_move33_of_local`.

## 3. Risk

The recorded dead ends: planar isotopy inside the glued-slot presentation (`docs/methods.md`, B3, 3 Dec), the crossing
chain on the Lean word with hand-made positioning (the start, end and meeting gaps need a planar normal form), and a
rewrite certificate in a free ribbon category longer than its bound. Piece 3b uses general band-word rewrites and drawing
independence for exactly those gaps; the earlier ten-step crossing chain is three block passes in the generated drawings
and is not written by hand. The junk vertices of the Lean words off the
boundary triads are nonzero (`move33/gate_vanish_result.md`), so 3b carries `star33BeforeBdry`.

## 4. Differences from the source

1. CKY prove the lemma for a blob in a manifold with their own boundary network; here only the 3-3 star of `∂Δ⁵` with core
   `012`, on the Lean glued words.
2. The orientations: CKY's state sum is for an oriented manifold; here the star before carries `o33 (-1)` and the star
   after `o33 1`, the induced signs of `∂Δ⁵` up to the global sign.
