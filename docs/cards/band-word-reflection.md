# Statement card: a closed band word seen from behind

| | |
|---|---|
| Result | `BWord.behind`, `BWord.eval_behind`, `BWord.closedVal_behind`, and the discharge of their hypothesis `BWord.fits_of_admissible`, `BWord.fits_of_qAdm`, `BWord.closedVal_behind_of_qAdm` (namespace `Lightlike.TemperleyLieb`), proved; no catalogue entry |
| Files | `Lightlike/TemperleyLieb/BandReflect.lean` |
| Source | L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics Studies 134, Princeton (1994), Chap. 4 (the value of a network depends only on its isotopy class in 3-space; a rotation by `π` about a vertical axis in the plane of the drawing is such an isotopy) |
| Card written | before the proofs; the statements below are proved as written |

## 1. The statement

A band word (`BWord`, `Lightlike/TemperleyLieb/BandWord.lean`) is a drawing of a network in the plane, read from the
bottom up. Seen from behind (the paper turned over about the vertical axis), every position is reflected left to right
within the width of its row, the two legs of every vertex change sides, and every crossing keeps its sense: the strand
that was over is still over, now coming from the other side. The value does not change.

```lean
/-- The generator `g` on `n` bands, seen from behind. -/
def BGenB.behind (n : ℕ) : BGenB L → BGenB L

/-- The band word seen from behind: positions reflected left to right within its width, the two legs of every
vertex exchanged, every crossing kept in sense (a rotation of the picture about the vertical axis). -/
def BWord.behind [Inhabited L] : BWord L → BWord L
  | [] => []
  | g :: w => g.behind ((BWord.bands w).getD []).length :: BWord.behind w

/-- **A closed band word and its view from behind have the same closed value.** -/
theorem BWord.closedVal_behind [Inhabited L] (a : kˣ) (ν : L → ℕ) (w : BWord L) (hw : BWord.bands w = some [])
    (hfit : BWord.Fits a ν w) :
    closedVal (BWord.eval a ν (BWord.behind w)) = closedVal (BWord.eval a ν w)
```

It follows from the stronger `BWord.eval_behind` (same hypotheses): `BWord.eval a ν (BWord.behind w) = BWord.eval a ν w`
as operators.

## 2. The view from behind of each generator

On `n` bands (the bands below the generator, `bs`, of length `n`), with the bands below the reflected generator
`bs.reverse`:

| generator | from behind | operator at the offset `s = strandsBelow ν bs i` | from behind, offset |
|---|---|---|---|
| `cup i ℓ` | `cup (n - i) ℓ` | `nestCup q s (ν ℓ)` | `N - s` |
| `cap i` | `cap (n - 2 - i)` | `nestCap q s c` | `N - s - 2c` |
| `jw i` | `jw (n - 1 - i)` | `jwAt q s c` | `N - s - c` |
| `V i x y` | `V (n - 1 - i) y x` | `sh s (Vop q x y f)` | `N - s - c`, legs `y, x` |
| `W i e` | `W (n - 2 - i) e` | `sh s (Wop q x y f)` | `N - s - x - y`, legs `y, x` |
| `X i d` | `X (n - 2 - i) d` | `bundleX c_d (eA a) s x y` | `N - s - x - y`, blocks `y, x` |

Here `q = a²`, `N = (bs.map ν).sum` is the number of strands below, `c` the width of the band `i`, `x, y` the widths
of the bands `i, i + 1` (for `V`, the legs), `f` the vertex argument of `BGenB.op`, and `c_true = a`, `c_false = a⁻¹`.
The bands after the reflected generator are the reversed bands after the generator (the first half of `BGenB.reflectOp_op`).

## 3. The conjugation lemmas

The mirror `reflectOp k N` (`Lightlike/TemperleyLieb/Mirror.lean`) reverses the first `N` bits of a basis sequence
and flips each of them. It fixes the matrices of the cup, the cap and `e_i` at the same `q`
(`modelE_reflect`, `reflect_cupOp`, `reflect_capOp`), so no `q ↦ q⁻¹` enters and the crossings `c + c⁻¹ e_i` keep
their coefficient. One lemma per generator, `R_N` for `reflectOp k N`:

```lean
-- cup (on main, MirrorTree.lean)
theorem reflect_nestCup (q : kˣ) {l n : ℕ} (hl : l ≤ n) : ∀ i,
    reflectOp k (n + 2 * i) * nestCup q l i = nestCup q (n - l) i * reflectOp k n
-- cap
theorem reflectOp_nestCap (q : kˣ) {l n : ℕ} (hl : l ≤ n) : ∀ i,
    reflectOp k n * nestCap q l i = nestCap q (n - l) i * reflectOp k (n + 2 * i)
-- projector (on main, MirrorTree.lean)
theorem reflect_jwAt (q : kˣ) (s s' m : ℕ) (hd : ∀ j, j < m → chebD (loopVal q) j ≠ 0) :
    reflectOp k (s + s' + m) * jwAt q s m = jwAt q s' m * reflectOp k (s + s' + m)
-- vertex: m strands in, the band c = x + y - 2f at s opened into the legs x, y
theorem reflectOp_sh_Vop (q : kˣ) {m s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y - 2 * f) ≤ m)
    (hdx : JWOk q x) (hdy : JWOk q y) (hdc : JWOk q (x + y - 2 * f)) :
    reflectOp k (m + 2 * f) * sh s (Vop q x y f) = sh (m - s - (x + y - 2 * f)) (Vop q y x f) * reflectOp k m
-- dual vertex: n + 2f strands in, the legs x, y at s fused
theorem reflectOp_sh_Wop (q : kˣ) {n s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y) ≤ n + 2 * f)
    (hdx : JWOk q x) (hdy : JWOk q y) (hdc : JWOk q (x + y - 2 * f)) :
    reflectOp k n * sh s (Wop q x y f) = sh (n + 2 * f - s - (x + y)) (Wop q y x f) * reflectOp k (n + 2 * f)
-- crossing, any coefficient of a Temperley–Lieb family (a and a⁻¹)
theorem reflectOp_bundleX (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) {N s m : ℕ} :
    ∀ n, s + m + n ≤ N → reflectOp k N * bundleX c (eA a) s m n = bundleX c (eA a) (N - s - m - n) n m * reflectOp k N
```

`JWOk q n` stands for `∀ j, j < n → chebD (loopVal q) j ≠ 0` (written out in the operator lemmas). The band form of all six, `BGenB.reflectOp_op`:
`R_{N'} * g.op a ν bs = (g.behind bs.length).op a ν bs.reverse * R_N` for `g` fitting `bs` (`N'` the strands after).
By induction over the word, `R_N * BWord.eval a ν w = BWord.eval a ν (BWord.behind w)` when `w` ends on bands of
`N` strands; a closed word ends on no band and `R_0 = 1`.

The direct-crossing forms of the cup, cap, vertex and crossing lemmas exist for `List Gen` words
(`Lightlike/TuraevViro/HorizontalReflection.lean`, with `chebD ≠ 0` below `x + y` at the vertices); this file
restates them in the Temperley–Lieb folder, for both crossing senses and with the projector hypotheses per band.

## 4. Hypotheses (a deviation from the planned statement)

`BWord.Fits a ν w`: every generator of `w` fits the bands below it (`BGenB.Fits`):

* `cap i`: the two capped bands have one width, `ν bs[i] = ν bs[i+1]`;
* `jw i`: `JWOk (a²) (ν bs[i])`;
* `V i x y` on the band `c = ν bs[i]`: the parity and triangle conditions of `(ν x, ν y, c)` and `JWOk` for the three
  widths;
* `W i e` on the bands `x = ν bs[i]`, `y = ν bs[i+1]`: the same for `(x, y, ν e)`;
* `cup`, `X`: nothing.

The planned statement had no hypothesis. Without the cap and triangle conditions the operator of a generator does not
change the number of strands as its bands do, and the reflection is taken at the wrong width; without `JWOk` the
projector is the junk value of its recursion (a division by zero read as `0`), which is not mirror symmetric. At a
root of unity `q = e^{iπ/r}` the conditions hold for every network within the level (widths `≤ r - 2`).

Numbers before the proofs (not the proof). Model: the model space truncated to the strands in use, at a generic `q`
and at `q = e^{iπ/r}`, `r = 5, 6` (widths `≤ r - 2`). The pass rule was written before any data.

* Run 1 (the pre-registered run) **FAILED** its non-triviality guard. The identities held: the six band generators
  (30 placements each) and the operator lemmas of section 3 (20 instances each) agree to `1e-15`, and 24 random fitting
  closed words per parameter, with crossings of both senses, vertices with unequal legs and projectors, have the closed
  value of their view from behind to `2e-14`. But only 4, 11 and 10 of the 24 words (generic, `r = 5`, `r = 6`) had a
  nonzero value, where the rule asked for 12; most random words fuse the two bands of a fresh cup into a nonzero
  channel, which is `0`. At the generic `q` the controls could be counted on 4 words, fewer than the 5 the rule asked for.
* Run 2 changed the word sampler after the data (post hoc): a word of value `0` is kept only while there are fewer of
  them than of nonzero ones. The thresholds were not changed. The identities held as in run 1, 12, 15 and 13 of the 24
  words were nonzero, and the controls differ by at least 10% on most of the counted words, as they must: the view from
  behind with every crossing sense flipped (11 of 12, 13 of 15, 8 of 13) and with the vertex legs not exchanged (11 of
  12, 14 of 15, 12 of 13).

The pass of run 2 is post hoc and is supporting evidence only. The Lean proof is the proof.

## 5. Differences from the source

1. Kauffman–Lins state isotopy invariance for whole networks; here it is the single rotation about the vertical axis,
   for every band word, as an identity of operators.
2. The hypothesis `BWord.Fits` (section 4).

## 6. Discharging the hypothesis

`BWord.Fits a ν w` is split into two conditions on the widths, which do not involve `q`, and the level bound:

```lean
/-- equal widths at a cap; at a vertex a vertex argument f with c + 2f = x + y, f ≤ x, f ≤ y -/
def BGenB.Admissible (ν : L → ℕ) (bs : List L) : BGenB L → Prop
def BWord.Admissible (ν : L → ℕ) : BWord L → Prop

theorem BWord.fits_of_admissible (a : kˣ) (ν : L → ℕ) : ∀ w : BWord L,
    BWord.Admissible ν w → (∀ ℓ, JWOk (a ^ 2) (ν ℓ)) → BWord.Fits a ν w

theorem BWord.fits_of_qAdm [DecidableEq L] {r : ℕ} {θ₀ : ℝ} (hθ : TV.IsRootAngle r θ₀) (hr : 2 ≤ r) (a : ℂˣ)
    (ha : a ^ 2 = TV.qE θ₀) (ν : L → ℕ) (w : BWord L) (hc : BWord.capsMatch w = true)
    (hq : ∀ t ∈ BWord.triads w, TV.qAdm r (ν t.1) (ν t.2.1) (ν t.2.2)) (hν : ∀ ℓ, ν ℓ ≤ r - 2) :
    BWord.Fits a ν w
```

`BWord.capsMatch w` (every cap closes two bands with the same label) is a property of the word alone and is closed by
`decide`; `BWord.triads w` lists the label triples (two legs and the band they meet in) at the vertices. With both,
`BWord.admissible_of_triads` gives `BWord.Admissible ν w` for every colouring with the triangle conditions on the
triples. Within the level, `TV.qAdm r` at a triple gives the triangle conditions and each width `≤ r - 2`, and the
projectors on at most `r - 1` strands are defined at `q = e^{± iπ/r}` (`jwOk_root`).
