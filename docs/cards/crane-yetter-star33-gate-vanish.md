# Statement card: the ungated joined word before the 3-3 move off its gate (piece 3a)

| | |
|---|---|
| Result | planned: `Lightlike.TV.star33JoinWord_eq_zero` (the ungated joined word vanishes off the gate when the boundary triads are admissible; the statement with the hypothesis `star33BeforeBdry r c`, approved), `Lightlike.TV.star33BeforeBdry_of_joinAdm` (the gate gives the boundary triads), `Lightlike.TV.star33BeforeBdry_mirror` (the boundary triads are mirror invariant); the statement without the boundary hypothesis is **false**, numerically (section 3) |
| Files | planned: `Lightlike/TuraevViro/Star33BeforeGateVanish.lean` |
| Source | none of its own: an internal step of the 3-3 move of `crane-yetter-move33.md` (L. Crane, L. H. Kauffman and D. N. Yetter, *State-sum invariants of 4-manifolds*, J. Knot Theory Ramif. 6 (1997) 177-234, arXiv:hep-th/9409167, Lemma 3.5) |
| Card written | from the Lean statements of `Star33BeforeCY.lean`, `Star33BeforeCYLabels.lean`, `Star33BeforeJoinSum.lean`, `Star33BeforeJoinVanish.lean`, `Star33BeforeJoinFinal.lean`, `OutOfLevelCut.lean` on main at 9b08d25; nothing is proved yet |

## 1. What is asked

`star33JoinBefore r c` (`Star33BeforeJoinSum.lean`) is the joined word before the move, gated by `star33JoinAdm r c`
(some colour `e` of `0123` and `w` of `012` admits the glued host). The mirror step of piece 3 compares the joined word
at `c` with the one at `star33Mirror c`; it needs the gate to be removable, i.e. the ungated word to vanish where the gate
fails. The statement first asked for:

```lean
theorem star33JoinWord_eq_zero_of_not_adm (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hJA : ¬ star33JoinAdm r c) :
    closedVal (star33DumbTW r c *
      sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3}) (Qab (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3})) *
      star33DumbBW r c) = 0
```

## 2. The gate, split

`star33BeforeAdm r (star33ColB1 c e w)` is 22 triad conditions and two slot conditions. Split by what they read:

- **Boundary triads (18), reading neither `e` nor `w`**: the six triads of `Net15jQAdmOff34` at each of the three
  4-simplices `01245`, `01235`, `01234` (for the guests, the first six of `Net15jQAdmOff3` are exactly those of
  `Net15jQAdmOff34`). In the faces of `Fin 6`: `(125, 245; 1245)`, `(245, 025; 0245)`, `(124, 145; 1245)`,
  `(045, 024; 0245)`, `(015, 145; 0145)`, `(014, 045; 0145)`; `(125, 235; 1235)`, `(235, 025; 0235)`, `(123, 135; 1235)`,
  `(035, 023; 0235)`, `(015, 135; 0135)`, `(013, 035; 0135)`; `(124, 234; 1234)`, `(234, 024; 0234)`, `(123, 134; 1234)`,
  `(034, 023; 0234)`, `(014, 134; 0134)`, `(013, 034; 0134)`.
- **Reading `e` or `w`**: `(013, 123; e)` (a channel of `Q(x, y)`), `(w, 023; e)` (a channel of `Q(g, e)`), both the
  same in the two guests; the slot `0125`, some `z` with `(w, 025; z)` and `(015, 125; z)`; the slot `0124`, some `y`
  with `(024, w; y)` and `(124, 014; y)`.

Within the level, `(x, y)` and `(g, e)` always have a channel, so the gate is: the 18 boundary triads, and some channel
`e` of `(x, y)` with some channel `w` of `(g, e)` that has a colour at both slots. Gate-failing colourings fall into:

- **class A**: some boundary triad is not admissible (A-lvl: only the level bound fails; A-tri: parity or a triangle
  inequality fails);
- **class B**: every boundary triad is admissible and every channel pair `(e, w)` lacks a slot colour.

## 3. Numbers

Numerical evidence, not proof, from a Python transcription of the Lean word (the transcription the 3-3 numbers of
`crane-yetter-move33.md` used), with a rule fixed before the data. Values below `1e-9` count as zero; the gated values at
gate-true colourings are of order `0.1-1`.

| | r = 4 | r = 5 |
|---|---|---|
| colourings within the level (27 boundary faces) | 3^27 | 4^27 |
| boundary triads admissible | 524 800 (exhaustive) | 3000 sampled |
| of which gate true | 514 432 | 2890 |
| class B | 10 368 (exhaustive) | 110 of the sample |
| class A | 3^27 - 524 800 (exhaustive) | the rest |
| class B evaluated, nonzero | 57, none | 33, none |
| A-lvl evaluated, nonzero | 27, none | 10, none |
| A-tri evaluated, nonzero | 27, none; 29 with a single failing triad, **3** | 14, **1**; 14 with a single failing triad, **1** |
| gate-true controls, nonzero | 10 of 13 | 10 of 11 |

- The gate decomposition above agrees with `star33JoinAdm` at every enumerated and sampled colouring.
- Class B at r = 4, by what the channel pairs `(e, w)` lack: every pair only a `0125` colour (3456), every pair only a
  `0124` colour (3456), both kinds of pair (3072), every pair both colours (384).
- **Class A-tri has nonzero values.** At r = 4, three colourings with a single failing boundary triad, each of the form
  `(0, 2; 0)` (the triangle inequality fails): `(014, 045; 0145)`, `(013, 034; 0134)`, `(035, 023; 0235)`; the word
  values are `0.462 - 0.191 i`, `-0.354`, `0.500`. The word contains the vertex `V(2, 0; 1)` or `W(2, 0; 1)` (arm count
  `(2 + 0 - 0)/2 = 1` larger than the leg `0`): its cup straddles the two projectors of `Q(2, 0)` and is not killed.
  This vertex involves no truncated subtraction, so the Lean value is the same as the transcription's.
- At r = 5, a colouring failing `(124, 234; 1234) = (1, 3; 1)` (triangle) and `(123, 134; 1234) = (1, 1; 1)` (parity):
  both vertices of the tetrahedron `1234` put out two strands instead of one, consistently, so the word closes as the word
  of a recoloured network, with value `0.045 + 0.139 i`.
  With a single failing triad, `(035, 023; 0235)` (triangle), the vertex `V(3, 0; 1)` gives `-0.146`.
- A first run gave one more nonzero A-tri value, at a vertex `V(0, 2; 1)`; there the transcription used a signed
  `a - i = -1` where Lean has `0`. With Lean's truncated subtraction (and `x / 0 = 0` in the Jones–Wenzl coefficients)
  that value is `0`; all the other values of the table are unchanged by this correction.

So the statement of section 1 is false as stated (PROXY: the evaluation is of the transcription, checked against the Lean
definitions of `Vop` and `Wop` for this vertex, not a Lean computation).

## 4. Coverage by the existing lemmas

- **Class A-tri**: no lemma applies, and none can: the word does not vanish.
- **Class A-lvl**: the candidate is `closedVal_word_cut_not_qAdm_root` (`OutOfLevelCut.lean`), but its hypotheses
  (`IsTLWord` of the cut pieces) are not available for the word under a failing triad. Not covered as stated.
- **Class B**: `closedVal_star33Dumb_slotless_off` kills every channel `(e, w)` (it needs only
  `star33BeforeAdmOff`, which the boundary triads give at every channel pair), but the two lemmas that bring the word to
  those channels need the gate: `closedVal_star33DumbW_channel_eq_zero` takes `star33JoinAdm r c`, and the fusion of
  `Q(x, y)`, `closedVal_star33DumbW_Qab`, takes `star33BeforeAdm` (it uses the slot colours to build the full
  `Net15jQAdm` for `isTLWord_cut1RState0W`). Not covered as stated.

Verdict: class B is non-empty and class A is not covered (A-tri is a counterexample). The vanishing lemma therefore carries the boundary triads as a hypothesis (section 5), and only class B is proved.

## 5. The statement, with the boundary hypothesis (approved)

```lean
/-- The boundary triads of the star before the move: the six triads of each 4-simplex away from `3̂` and `4̂`. -/
def star33BeforeBdry (r : ℕ) (c : Finset (Fin 6) → ℕ) : Prop :=
  Net15jQAdmOff34 r (locCol v01245 c) (locTet v01245 c) ∧ Net15jQAdmOff34 r (locCol v01235 c) (locTet v01235 c) ∧
    Net15jQAdmOff34 r (locCol v01234 c) (locTet v01234 c)

theorem star33JoinWord_eq_zero (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) (hJA : ¬ star33JoinAdm r c) :
    closedVal (star33DumbTW r c *
      sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3}) (Qab (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3})) *
      star33DumbBW r c) = 0

theorem star33BeforeBdry_of_joinAdm {r : ℕ} {c : Finset (Fin 6) → ℕ} (h : star33JoinAdm r c) :
    star33BeforeBdry r c

theorem star33BeforeBdry_mirror (r : ℕ) (c : Finset (Fin 6) → ℕ) :
    star33BeforeBdry r (star33Mirror c) ↔ star33BeforeBdry r c
```

- `star33BeforeBdry_of_joinAdm` is a projection: from `⟨e, _, w, _, oA, oB, oC, _, _⟩ := h`, the host part is `oA` and
  each guest part is the first six components of `oB`, `oC`, after `simp` with `locCol`, `locTet`, `star33ColB1` and
  `Function.update_apply` (none of the 18 triads reads `012` or `0123`). Checked: this proof compiles against the
  library at 9b08d25, axioms `propext`, `Classical.choice`, `Quot.sound`.
- `star33BeforeBdry_mirror`: `star33Mirror c = c ∘ rev` permutes the 18 boundary triads (checked on the list of
  section 2: the set of pairs of triangles with their tetrahedron is invariant under `v ↦ 5 - v`).

## 6. The route to 3a

Write `G c` for `2 ≤ r ∧ star33JoinAdm r c` (the gate of `star33JoinBefore`) and `m c` for `star33Mirror c`; the
mirror step needs `star33JoinBefore r c = star33JoinBefore r (m c)`, from the identity of the two ungated words. The
hypothesis `star33BeforeBdry` is discharged inside piece 3, in three cases:

1. `G c` and not `G (m c)`: `G c` gives `star33BeforeBdry r c` (`star33BeforeBdry_of_joinAdm`), hence
   `star33BeforeBdry r (m c)` (`star33BeforeBdry_mirror`); `2 ≤ r` holds, so `star33JoinAdm r (m c)` fails and `m c`
   is in class B. `star33JoinWord_eq_zero` at `m c` makes the ungated word at `m c` zero; by the word identity so is the
   ungated word at `c`, which is `star33JoinBefore r c`; and `star33JoinBefore r (m c) = 0` by its gate.
2. Not `G c` and `G (m c)`: case 1 with `c := m c`, since `m (m c) = c` (`star33Mirror_mirror`).
3. Neither gate: both sides are `0`.

When both gates hold, both sides are the ungated words.

The proof of `star33JoinWord_eq_zero` (class B):

1. `closedVal_star33DumbW_Qab_off`: the fusion of `Q(x, y)` between `star33DumbTW` and `star33DumbBW` under
   `star33BeforeBdry`. This needs the `_off` versions of four word lemmas, the hypothesis `Net15jAdmissible` replaced
   by `Net15jAdmOff1` (guests) and `Net15jAdmOff01` (host), as in `Star33BeforeJoinFinal.lean`:
   `isTLWord_cut1RState0W_off`, `entryCont_cut1RState0W_off`, `isTLWord_cut01DumbTW_off`, `entryCont_cut01DumbTW_off`.
2. Each channel `e`: the argument of `closedVal_star33DumbW_channel_eq_zero` with its base colouring replaced by
   `star33BeforeBdry` (giving `star33BeforeAdmOff r (star33ColB1 c e w)` at every channel pair), then
   `star33Dumb_I0_vertex_off`, `closedVal_star33Dumb_Qab_off`, `closedVal_star33Dumb_slotless_off`. The slot failure
   at every channel pair is `hJA` with the boundary triads.

## 7. Risk

The proof restates existing proofs with weaker hypotheses; step 1 is the larger part. The counterexample of section 3
rests on the transcription of the Lean word; a Lean check of one counterexample colouring is not planned.
