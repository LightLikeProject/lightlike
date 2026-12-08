# Statement card: the boxes of a band word rotated by band cups and caps

| | |
|---|---|
| Result | the operator identities `nestCap_jwAt_nestCup_bend_right`, `nestCap_jwAt_nestCup_bend_left`, `nestCap_sh_Vop_rot_left`, `nestCap_sh_Vop_rot_right`, `sh_Wop_nestCup_rot_left`, `sh_Wop_nestCup_rot_right`, `nestCap_Qab_nestCup_bend` (namespace `Lightlike.TemperleyLieb`), proved; no catalogue entry |
| Files | `Lightlike/TemperleyLieb/BandBoxSymm.lean` |
| Source | L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics Studies 134, Princeton (1994), Chap. 4 (the projector and the trivalent vertex are invariant under planar isotopy) |
| Card written | 8 Dec 2026, before the proofs; the statements below are proved as written |

## 1. The source

In the diagram calculus of Kauffman–Lins the value of a network does not depend on how it is drawn in the plane: a
Jones–Wenzl projector turned upside down is the same projector, and a trivalent vertex with one leg bent from the top
to the bottom is the same vertex. In a band word (`BWord`, `Lightlike/TemperleyLieb/BandWord.lean`) a drawing is a
list of generators, so such a turn is a local rewrite: a box with the band cups and caps that bend it (`p`) against the
turned box (`p'`), inside arbitrary words `A`, `B`:

`BWord.eval a ν (A ++ p ++ B) = BWord.eval a ν (A ++ p' ++ B)`.

This card gives, for each box, the patterns `p`, `p'` and the identity of operators they reduce to at the offset
`s = strandsBelow ν bs i`, where `bs` are the bands below the box (`BWord.bands B = some bs`). The operators are the
ones `BGenB.op` uses (at `q = a²`): `nestCup q l n`, `nestCap q l n`, `jwAt q s n`, `sh s (Vop …)`, `sh s (Wop …)`
and `Qab`. The lift from the operator identity to the band words is a separate append lemma for `BWord.eval`.

## 2. The patterns and the Lean statements

Lists are band words, the head acting last. Widths: `n = ν ℓ`, `x = ν x`, `y = ν y`, `e = ν e` (the same letter for a
label and its width).

**J1, the projector turned by a cup on its right.** Bands below: `bs[i] = ℓ`.
`p = [cap i, jw (i+1), cup (i+1) ℓ]`, `p' = [jw i]`.

```lean
theorem nestCap_jwAt_nestCup_bend_right (q : kˣ) (s n : ℕ) (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    nestCap q s n * jwAt q (s + n) n * nestCup q (s + n) n = jwAt q s n
```

**J2, the projector turned by a cup on its left.** Bands below: `bs[i] = ℓ`.
`p = [cap (i+1), jw (i+1), cup i ℓ]`, `p' = [jw i]`.

```lean
theorem nestCap_jwAt_nestCup_bend_left (q : kˣ) (s n : ℕ) (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    nestCap q (s + n) n * jwAt q (s + n) n * nestCup q s n = jwAt q s n
```

In both, the box in `p` is traversed from its top to its bottom, so it is the projector turned by 180°.

**V1, the left leg `x` of a vertex bent down.** Bands below: `bs[i] = x`, `bs[i+1] = e`.
`p = [cap i, V (i+1) x y]`, `p' = [W i y]`.

```lean
theorem nestCap_sh_Vop_rot_left (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < x → chebD (loopVal q) j ≠ 0) :
    nestCap q s x * sh (s + x) (Vop q x y ((x + y - e) / 2)) = sh s (Wop q x e ((x + e - y) / 2))
```

**V2, the right leg `y` of a vertex bent down.** Bands below: `bs[i] = e`, `bs[i+1] = y`.
`p = [cap (i+1), V i x y]`, `p' = [W i x]`.

```lean
theorem nestCap_sh_Vop_rot_right (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < y → chebD (loopVal q) j ≠ 0) :
    nestCap q (s + x) y * sh s (Vop q x y ((x + y - e) / 2)) = sh s (Wop q e y ((e + y - x) / 2))
```

**W1, the left input leg `x` of a dual vertex bent up.** Bands below: `bs[i] = y`.
`p = [W (i+1) e, cup i x]`, `p' = [V i x e]`.

```lean
theorem sh_Wop_nestCup_rot_left (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < x → chebD (loopVal q) j ≠ 0) :
    sh (s + x) (Wop q x y ((x + y - e) / 2)) * nestCup q s x = sh s (Vop q x e ((x + e - y) / 2))
```

**W2, the right input leg `y` of a dual vertex bent up.** Bands below: `bs[i] = x`.
`p = [W i e, cup (i+1) y]`, `p' = [V i e y]`.

```lean
theorem sh_Wop_nestCup_rot_right (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < y → chebD (loopVal q) j ≠ 0) :
    sh s (Wop q x y ((x + y - e) / 2)) * nestCup q (s + x) y = sh s (Vop q e y ((e + y - x) / 2))
```

The vertex arguments `(x + y - e) / 2` are the ones `BGenB.op` writes for `V i x y` on a band `e` and for `W i e` on
bands `x, y`, so each side is literally the operator of its pattern.

**Q, the projector pair turned by 180°.** Bands below: `bs[i] = x`, `bs[i+1] = y`.
`p = [cap i, cap (i+1), jw (i+2), jw (i+3), cup (i+3) x, cup (i+2) y]` (the box is `Q(y, x)` on the bands `y, x`),
`p' = [jw i, jw (i+1)]` (the box `Q(x, y)`).

```lean
theorem nestCap_Qab_nestCup_bend (q : kˣ) (s x y : ℕ) (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0) :
    nestCap q s x * nestCap q (s + x) y * (jwAt q (s + x + y) y * jwAt q (s + x + 2 * y) x) *
        nestCup q (s + x + 2 * y) x * nestCup q (s + x + y) y = sh s (Qab q x y)
```

The other one-leg turns of a vertex (an input of `V` bent up, the output of `W` bent down) give a box with three legs
on one side, which is not a generator of `BGenB`; they are not on this card.

## 3. Scalars and hypotheses

No scalar in any of the seven: both snakes of a rainbow are the identity in the model
(`nestCap_mul_nestCup_shift`, `nestCap_shift_mul_nestCup`), and the one-leg turns of the vertex are exact
(`nestCap_Vop_left`, `nestCap_Vop_right`, `Wop_nestCup_left`, `Wop_nestCup_right`).

The hypotheses are the parity and triangle conditions at the vertex, and `chebD (loopVal q) j ≠ 0` for `j` below the
width of the bent band (for `Q`, both bands). The latter is not a level hypothesis on the network: it says the
projector on the bent band is the Jones–Wenzl projector and not the junk value of its recursion (a division by zero
read as `0`). It cannot be dropped (numerical evidence, not proof): on the model space at `q = e^{iπ/r}`, the two
projector turns fail for `n ≥ r` (`r = 5, 6`), and `V1`, `W1` fail at `(x, y, e) = (5, 1, 4)` for `r = 5`, while `V2`,
`W2` hold there (their bent band has one strand). On every width where the hypothesis holds, all seven identities agree
to `1.1e-15` at a generic `q` and at `r = 5, 6`, and controls (the sub-projector left unturned, the vertex legs
exchanged, the pair left unturned) differ by at least 10% on at least five widths each.
The numbers were a pre-check, not the proof: the extra widths for the controls of `V2` and `W2` (where the exchanged
vertex is the same operator at `f = 0`) were added after the first run, so that control is recorded as post hoc; the
Lean proofs do not depend on it.

## 4. Differences from the source

1. Kauffman–Lins state planar isotopy invariance for whole networks; here it is the local rewrite for the generators of
   `BGenB`, one identity per box and leg, and the band-word form follows by the append lemma.
2. The hypothesis on `chebD` (section 3).
