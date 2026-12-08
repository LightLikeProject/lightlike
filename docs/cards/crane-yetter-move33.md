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
   star33DumbBW r c)`). By the gates, three cases:
   - both gates hold: `JW r c = JW r (star33Mirror c)` from piece 3b below, with the hypothesis `star33BeforeBdry r c`
     discharged by `star33BeforeBdry_of_joinAdm`;
   - exactly one gate holds, say at `c` (the other case is the same with `star33Mirror c`, an involution): the gated
     value at the mirror is `0`, and `JW r c = JW r (star33Mirror c) = 0` by 3b and 3a;
   - neither: both sides are `0`.
3a. The vanishing off the gate (proved, `Star33BeforeGateVanish.lean`): `star33JoinWord_eq_zero`: `hc`,
   `star33BeforeBdry r c` and `¬ star33JoinAdm r c` give `JW r c = 0`; with `star33BeforeBdry_of_joinAdm` and
   `star33BeforeBdry_mirror`.
3b. The ungated words agree (planned): for `hc` and `star33BeforeBdry r c`, `JW r c = JW r (star33Mirror c)`. Both are
   drawings of one trivalent network (18 vertices, 27 edges) with different crossings. Route: the generated band words
   (`BWord`) of both sides, the per-word bridge `w.eval a ν = <the Lean word>`, and a chain of ten crossing moves (two
   Reidemeister II and eight slides of a band across a vertex, through the general crossing lemmas), each step positioned
   by drawing independence (`TemperleyLieb.closedVal_eq_of_mapIso`, planned by regge on `regge/optionI-p1`, card
   `qu2-p3/drawing_independence_card.md`), in the form

   ```lean
   theorem closedVal_eq_of_mapIso {k} [Field k] {L} [Inhabited L] (a : kˣ) (ν : L → ℕ) (code : L → ℕ)
       (hcode : Function.Injective code) {w₁ w₂ : BWord L} (h₁ : BWord.bands w₁ = some [])
       (h₂ : BWord.bands w₂ = some []) (hadm₁ : BWord.Admissible ν w₁) (hadm₂ : BWord.Admissible ν w₂) (pi : List ℕ)
       (hiso : isoCheck (BWord.map code w₁) (BWord.map code w₂) pi = true)
       (hloops : BWord.freeLoops w₁ = BWord.freeLoops w₂) :
       closedVal (BWord.eval a ν w₁) = closedVal (BWord.eval a ν w₂)
   ```

   It relates drawings with the same crossings (the crossings are vertices of the map), so the ten crossing steps are
   applied between its uses, at band level. `BWord.Admissible ν w` (parity and triangle inequalities at every `V`
   and `W`, no level bound) is implied by `qAdm r`, so `hadm₁`, `hadm₂` are discharged from `star33BeforeBdry r c` and
   `star33BeforeBdry r (star33Mirror c)` (`star33BeforeBdry_mirror`): the 18 vertices of the word are the 18 boundary
   triads. The certificates `pi` are found outside Lean and checked by `decide +kernel`.
4. Assembly: 1, 2 and 3 give `star33_move`; the move on a complex by `craneYetter_move33_of_local`.

## 3. Risk

The recorded dead ends: planar isotopy inside the glued-slot presentation (`docs/methods.md`, B3, 3 Dec), the crossing
chain on the Lean word with hand-made positioning (the start, end and meeting gaps need a planar normal form), and a
rewrite certificate in a free ribbon category longer than its bound. Piece 3b uses drawing independence for exactly those
gaps; the interior crossing moves pass numerically (every step of the chain, relative 7.6e-13 or less at r = 4, 5; a
slide with the wrong crossing sense changes the value at every step). The junk vertices of the Lean words off the
boundary triads are nonzero (`move33/gate_vanish_result.md`), so 3b carries `star33BeforeBdry`.

## 4. Differences from the source

1. CKY prove the lemma for a blob in a manifold with their own boundary network; here only the 3-3 star of `∂Δ⁵` with core
   `012`, on the Lean glued words.
2. The orientations: CKY's state sum is for an oriented manifold; here the star before carries `o33 (-1)` and the star
   after `o33 1`, the induced signs of `∂Δ⁵` up to the global sign.
