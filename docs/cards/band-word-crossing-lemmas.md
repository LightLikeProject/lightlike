# Card: general crossing lemmas for band words (block pass, left slide of a dual vertex, reflection, band twist)

Tags: MEASURED = computed (script named), PROXY = inferred or estimated, ASSUMPTION = unverified.

## 1. Why these four

The generated before/after networks of the 4D Pachner moves (`Lightlike/Diagram/PachnerWords.lean`) are, placement by
placement, two drawings of one labelled trivalent network: the same graph, the same or mirrored vertex rotations. MEASURED
(`scripts/diagram/block_pass.py`): in 15 of the 16 placements with both words, the after drawing is the before drawing
(seen from behind in 8 of them) with 2 to 6 bands rerouted, each band over everything it crosses or under everything,
consistently in both drawings, plus at most two Reidemeister II and two Reidemeister I moves. A rerouted band passes
whole sub-diagrams in one step. Local slides past one node at a time made the move paths too long for a search
(`docs/methods.md`, dead end "Move-path search between generated Pachner before/after networks").

So the crossing facts needed are: (B) a band passes a whole sub-word, (W) the one node slide missing on main, (R) the
drawing seen from behind, (T) a curl on a band. Each is stated once, for any band word.

## 2. Statements (planned; names and forms PROXY until built)

All in `namespace Lightlike.TemperleyLieb`, over `{k} [Field k] (a : kˣ)`, the model crossing
`bundleX (a : k) (eA a) s m n` (direct) and `bundleX ((a : k)⁻¹) (eA a) s m n` (inverse), the frozen `BWord` interface of
`BandWord.lean` (no new constructor).

### (W) A band crosses the legs of a dual vertex from the left, direct crossing  (`Lightlike/Diagram/WopSlideLeft.lean`)

```lean
/-- **A band of `c` strands crosses the legs of a dual vertex from the left as it crosses its channel** (direct
crossing): `X(0; c, e) · sh_c W(x, y; f) = W(x, y; f) · X(0; c, x + y)`, `e = x + y - 2f`. The left form of
`bundleX_Wop_crossed`; with `bundleX_Wop_inv` (inverse crossing) it completes the four slides of a band past a dual
vertex. For: any network move that pushes a strand bundle past a fusion vertex from its left. -/
theorem bundleX_Wop (a : kˣ) {x y f c : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) :
    bundleX (a : k) (eA a) 0 c (x + y - 2 * f) * sh c (Wop (a ^ 2) x y f) =
      Wop (a ^ 2) x y f * bundleX (a : k) (eA a) 0 c (x + y)
```
Route: `bundleX_Wop_inv` derives the inverse left form from the direct crossed form by cancelling crossings
(`bundleX_inv_mul`, `bundleX_mul_inv`); the direct left form needs the inverse crossed form
`X⁻(0; e, n) · W = sh_n W · X⁻(0; x + y, n)`, i.e. the chain behind `bundleX_Wop_crossed` (`bundleX_jwAt_crossed`,
`bundleX_nestCap_crossed`) for the inverse crossing. The model `modelE q` is not symmetric under `q ↦ q⁻¹` (`eBasis`
has the coefficients `q` and `q⁻¹`), so the inverse forms are not instances of the direct ones (PROXY: mirrored proofs).
The same gap is checked for the V forms (`bundleX_Vop` with the inverse crossing) and closed in the same file if open.

### (B) A band passes a whole sub-word  (`Lightlike/Diagram/BlockPass.lean`)

```lean
/-- The bands after a band word that starts on the bands `bs` (the head acts last); `BWord.bands w = bandsFrom [] w`. -/
def BWord.bandsFrom [Inhabited L] (bs : List L) : BWord L → Option (List L)

/-- The operator of a band word that starts on the bands `bs`; `BWord.eval a ν w = evalFrom a ν [] w`, and
`evalFrom a ν bs (w ++ u) = evalFrom a ν (bandsFrom bs u) w * evalFrom a ν bs u` when `u` is defined on `bs`. -/
noncomputable def BWord.evalFrom [Inhabited L] (a : kˣ) (ν : L → ℕ) (bs : List L) (w : BWord L) :
    Module.End k (ModelSpace k)

/-- **Naturality of the bundle crossing over any band word** (a band passes a whole sub-diagram): a band of `n`
strands on the right of a sub-word `w` from the bands `bs` to `bs'`, crossing all of it, with either crossing sense,
can be moved from below the sub-word to above it: `X_d(0; |bs'|, n) · evalFrom bs w = sh_n (evalFrom bs w) ·
X_d(0; |bs|, n)`, `|bs| = ∑ ν`. Hypotheses: the triangle conditions at every vertex of `w` (`BWord.Admissible`). The
mirrored statement moves a band on the left. For: every isotopy that passes a strand bundle over or under a part of a
network: reduces each such move to one rewrite, whatever the part contains (cups, caps, projectors, vertices,
crossings). -/
theorem BWord.bundleX_evalFrom_right (a : kˣ) (d : Bool) (ν : L → ℕ) {bs bs' : List L} {w : BWord L}
    (h : BWord.bandsFrom bs w = some bs') (hadm : BWord.AdmFrom ν bs w) (s : ℕ) :
    bundleX (crossCoef a d) (eA a) 0 (bandStrands ν bs') s * BWord.evalFrom a ν bs w =
      sh s (BWord.evalFrom a ν bs w) * bundleX (crossCoef a d) (eA a) 0 (bandStrands ν bs) s
```
(and `BWord.bundleX_evalFrom_left`, the band on the left). Route taken: a band word satisfying its conditions is a
Temperley–Lieb word (`BWord.isTLWord_evalFrom`, one case per generator from the `isTLWord_*` lemmas of
`WordMembership`); the left pass with the direct crossing over any such word is `bundleX_mul_sh_of_word` on main; the
right pass with the direct crossing is one new induction over the word (`bundleX_mul_word_crossed`); the two inverse
senses follow by cancelling crossings. A crossing inside the block lies in the subalgebra, so no bundle Yang–Baxter
relation is needed. The route first sized was: induction on `w`; one case per generator, each the shifted form of a lemma on main, pushed past the other
bands of the block (`push_far_left`, `push_far_right_*`, `sh_bundleX_add`): cup `bundleX_cup_crossed`, cap
`bundleX_cap_crossed` / `bundleX_nestCap_crossed`, projector `bundleX_jwAt_crossed`, `V` `bundleX_Vop_crossed`, `W`
`bundleX_Wop_crossed`, crossing in the block: the bundle Yang–Baxter relation (`cross_braid` lifted to bundles;
PROXY: not on main as a bundle statement, so part of this item). Both crossing senses: the inverse forms of (W) and
of each generator case.

### (R) The drawing seen from behind  (`Lightlike/TemperleyLieb/BandReflect.lean`)

```lean
/-- The band word seen from behind: positions reflected left to right within its width, the two legs of every
vertex exchanged, every crossing kept in sense (a rotation of the picture about the vertical axis). -/
def BWord.behind [Inhabited L] (w : BWord L) : BWord L

/-- **A closed band word and its view from behind have the same closed value.** For: comparing two drawings of a
network whose vertex rotations are mirror images; any statement made for one drawing transfers to the other. -/
theorem BWord.closedVal_behind (a : kˣ) (ν : L → ℕ) (w : BWord L) (hw : BWord.bands w = some [])
    (hfit : BWord.Fits a ν w) :
    closedVal (BWord.eval a ν (BWord.behind w)) = closedVal (BWord.eval a ν w)
```
The hypothesis `BWord.Fits a ν w`: caps close bands of equal width, parity and triangle conditions at every `V` and
`W`, and the quantum integers nonzero below the projector widths; it holds within the level. The stronger
`BWord.eval_behind` (the same operator, not only the closed value) is proved with it.

Route (PROXY): the strand reversal `ρ_N` of the first `N` positions of the model (fixes the vacuum) conjugates
`modelE q i` to `modelE q⁻¹ (N - 2 - i)`; with `q ↦ q⁻¹` turning each crossing into the other sense, the reflected word
with kept crossing senses evaluates at `a` as the word at `a`. Each generator needs its conjugation lemma (cups and caps
`nestCup`/`nestCap`, `jwAt`, `Vop`/`Wop` at `q⁻¹`). MEASURED (`netmap.isomorphic` over the 120 frames and both senses of
`net15j_word`): no frame and no crossing sense of the 15j word gives its drawing from behind, so the 8 mirrored placements cannot avoid (R) by a
choice of frames.

### (T) A curl on a band  (`Lightlike/Diagram/BandTwist.lean`)

```lean
/-- **A curl on a band is its twist factor**: a band of colour `m` with a crossing of its two strands next to a cup,
`X_d(s; m, m) · nestCup s m = θ_d(m) • nestCup s m`, `θ_true(m) = (-1)^m a^{-m(m+2)}`, `θ_false = θ_true⁻¹`. For: framing
corrections in any band-word isotopy. -/
theorem bundleX_nestCup_self (a : kˣ) (d : Bool) (s m : ℕ) {N : ℕ}
    (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : 2 * m + 2 ≤ N) :
    bundleX (crossCoef a d) (eA a) s m m * (jwAt (a ^ 2) s m * nestCup (a ^ 2) s m) =
      twistCoef a d m • (jwAt (a ^ 2) s m * nestCup (a ^ 2) s m)
```
Route: `twist_Vop` at `i = m`, `n = 0` (the channel `0` vertex is the projected cup), `crossA_cup_self` at the strand
level; the inverse sense by `bundleX_inv_mul`.

## 3. Sizes (PROXY, parts)

| item | size | range | risk |
|---|---|---|---|
| (W) left slide of a dual vertex, direct; inverse V forms if missing | 0.6 | 0.4 – 1.0 | the inverse crossed chain is a mirrored proof, not an instance |
| (B) block pass: `bandsFrom`, `evalFrom`, split lemma, induction over the 6 generators, both senses, bundle Yang–Baxter | 1.8 | 1.2 – 2.5 | shift bookkeeping (`strandsBelow`, `sh`) in every case; bundle YBE not on main |
| (R) reflection of a closed word | 1.5 | 1.0 – 2.5 | conjugation by strand reversal of every generator at `q⁻¹`; least known route |
| (T) curl on a band | 0.3 | 0.2 – 0.5 | the identification of the channel-0 vertex with the projected cup |
| total | 4.2 | 2.8 – 6.5 | |

Uses per group (MEASURED groups, `block_pass.py`): every group needs (B) with both senses; the 7 mirrored placements
among the 15 (013, 014, 015, 0123, 0134, 0135, 01245) need (R); 013 needs (T); (W) enters (B) at every dual vertex a band
passes from the left. The placement 0145 is not covered: in its after drawing two bands of one layer are clasped
(MEASURED), which no rerouting in layers removes.

## 4. A second method for the two sides that are not generated (sizing only, no runs)

The after sides of 0235 and 01235 stop because a free face loop (the face loop that is left when its tetrahedra are
fused) crosses other bands both over and under, so it cannot be lifted off by itself. Method: keep the loop as a closed
band component of the after word (a cup, the crossings, a cap, with a projector), crossing the other bands, instead of
removing it in the generator. The word is then a closed network with one more component, and its value is compared
with the reference sum including the loop's sum over colours with the factor `N` (the sum of `Δ_f²`). In Lean the loop
is freed by block passes of the bands it links (MEASURED: 0235 links c015 and c045, 01235 at least five bands; no single
band frees either) and then removed by the free-loop sum. Size (PROXY): generator 0.3, a numbers check 0.1, the Lean
loop removal after (B) 0.3; risk: the block passes that free the loop are not known to exist.
