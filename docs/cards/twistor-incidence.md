# Statement card: the incidence relation; null separation iff the twistor lines meet (TW1)

| | |
|---|---|
| Result | on `main`: `Lightlike.twistorLine_inf_ne_bot_iff` (LL-0242), with `kleinEquiv`; the milestone TW1 (v2.0), whose checklist is to be written |
| Files | `Lightlike/GR/ComplexMinkowski.lean` |
| Source | T. Adamo, *Lectures on twistor theory*, arXiv:1712.02196, eq. (1.23) (cited), with (1.26)–(1.28) (cited by the Lean docstring) |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; §1.2 around (1.22)–(1.23) read) and the Lean file (read) |

## 1. The source, word for word

"On PT it is useful to divide the four homogeneous coordinates Z^A into two Weyl spinors of opposite chirality:
Z^A = (µ^α̇, λ_α)" (1.22), and "the twistor correspondence is captured by an algebraic relation between the coordinates
Z^A on twistor space and the coordinates x^{αα̇} on M_C: µ^α̇ = x^{αα̇} λ_α . (1.23) These equations are known as the
incidence relations".

## 2. The Lean statement on `main`, verbatim

```lean
theorem twistorLine_inf_ne_bot_iff (x y : Fin 4 → ℂ) :
    twistorLine x ⊓ twistorLine y ≠ ⊥ ↔ qC (x - y) = 0
```

`twistorLine x` is the 2-dimensional subspace of ℂ⁴ (a projective line in ℙ³) of the solutions of (1.23) at x, and `qC`
is the complexified Minkowski quadratic form.

## 3. Dictionary and differences

| Source | Lean | Remark |
|---|---|---|
| a point x ∈ M_C as the line {[µ, λ] : µ^α̇ = x^{αα̇}λ_α} ⊂ ℙ³ | `twistorLine x`, a 2-dimensional subspace of ℂ⁴ | Projective lines as 2-planes. |
| null separation iff the lines meet | `twistorLine x ⊓ twistorLine y ≠ ⊥ ↔ qC (x − y) = 0` | The same. The trust check "timelike separated points give skew lines" is not a separate lemma; it follows from the iff, since a timelike vector has qC ≠ 0. |

## 4. Conjecture check

Not a conjecture: Adamo (1.23) and (1.26)–(1.28), proven here.
