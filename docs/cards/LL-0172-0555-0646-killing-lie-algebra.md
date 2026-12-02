# Statement card: the Killing fields of a metric form a Lie algebra (LL-0172, LL-0555, LL-0646)

| | |
|---|---|
| Result | `Lightlike.IsKillingNear.lieBracket`, `Lightlike.lieDerivMetric_lieBracket` (LL-0172), `Lightlike.IsKillingNear.add`, `Lightlike.IsKillingNear.smul` (LL-0646), `Lightlike.killingSubmodule`, `Lightlike.instLieRingKilling`, `Lightlike.instLieAlgebraKilling` (LL-0555); milestone GE12 item m2 |
| File | `Lightlike/Spacetime/KillingAlgebra.lean`, lines 33 (`IsKillingNear`), 67, 125, 155 and 165; `Lightlike/Spacetime/KillingLieAlgebra.lean`, lines 48, 69 and 90 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019 (1997), §5, p. 141, the paragraph after eq. (5.46) |
| Card written | 2 Dec 2026, from the rendered p. 141 of the arXiv PDF and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 141, after (5.46)) "It is trivial to show (so you should do it yourself) that a linear combination of Killing vectors
with *constant* coefficients is still a Killing vector (in which case the linear combination does not count as an
independent Killing vector), but this is not necessarily true with coefficients which vary over the manifold. You will
also show that the commutator of two Killing vector fields is a Killing vector field; this is very useful to know, but
it may be the case that the commutator gives you a vector field which is not linearly independent (or it may simply
vanish)."

A Killing vector is defined on p. 140 by £_V g_μν = 0, (5.41) (see the card of LL-0171).

## 2. The Lean statements, verbatim

```lean
def IsKillingNear (X : Π y : M, TangentSpace 𝓘(ℝ, E) y) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ V W : Π y : M, TangentSpace 𝓘(ℝ, E) y, SmoothNear V y → SmoothNear W y →
    lieDerivMetric g X V W y = 0

theorem lieDerivMetric_lieBracket {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hXs : SmoothNear X x) (hYs : SmoothNear Y x) (hX : IsKillingNear g X x) (hY : IsKillingNear g Y x)
    {V W : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hV : SmoothNear V x) (hW : SmoothNear W x) :
    lieDerivMetric g (mlieBracket 𝓘(ℝ, E) X Y) V W x = 0

theorem IsKillingNear.lieBracket {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hXs : SmoothNear X x) (hYs : SmoothNear Y x) (hX : IsKillingNear g X x) (hY : IsKillingNear g Y x) :
    IsKillingNear g (mlieBracket 𝓘(ℝ, E) X Y) x

theorem IsKillingNear.add {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hXs : SmoothNear X x) (hYs : SmoothNear Y x) (hX : IsKillingNear g X x) (hY : IsKillingNear g Y x) :
    IsKillingNear g (X + Y) x
theorem IsKillingNear.smul {X : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M} (c : ℝ)
    (hXs : SmoothNear X x) (hX : IsKillingNear g X x) : IsKillingNear g (c • X) x

def killingSubmodule : Submodule ℝ (Π y : M, TangentSpace 𝓘(ℝ, E) y) where
  carrier := {X | (∀ x, SmoothNear X x) ∧ ∀ x, IsKillingNear g X x}
  …
instance instLieRingKilling : LieRing (killingSubmodule g)
instance instLieAlgebraKilling : LieAlgebra ℝ (killingSubmodule g)
```

`g : NondegMetric 𝓘(ℝ, E) M` is a smooth nondegenerate metric of any signature on a finite-dimensional manifold
without boundary; `lieDerivMetric g X V W y` is `(£_X g)(V, W)` at `y`; the bracket of `killingSubmodule` is
`mlieBracket`, the Lie bracket of vector fields (`killing_bracket_val`).

## 3. Dictionary and differences

| Lean | Carroll | Difference |
|---|---|---|
| `IsKillingNear g X x` | V is a Killing vector, £_V g = 0, (5.41) | **local**: £_X g = 0 on a neighbourhood of `x`, tested on fields smooth there; Carroll's Killing vectors are global fields |
| `IsKillingNear.add`, `.smul` | "a linear combination of Killing vectors with constant coefficients is still a Killing vector" | none; Lean's coefficients are real constants, as Carroll's |
| `lieDerivMetric_lieBracket`, `IsKillingNear.lieBracket` | "the commutator of two Killing vector fields is a Killing vector field" | none in content; Lean proves it near a point, for fields smooth near it, from the Jacobi identity, with no connection |
| `killingSubmodule`, `instLieRingKilling`, `instLieAlgebraKilling` | — | Carroll does not state the Lie algebra structure (the Jacobi identity is that of the vector-field bracket, Mathlib's `mlieBracket_jacobi`); the carrier is the **global** fields, smooth and Killing near every point |
| `NondegMetric` | a metric | any signature |

**Two notes out of date.** (1) The note of LL-0555 says that the carrier of `killingSubmodule` is the fields Killing
near the given point, "not a statement about global Killing fields". The definition (line 48) asks for `SmoothNear X x`
and `IsKillingNear g X x` for every `x`: it is the global smooth Killing fields, as its docstring says. (2) The notes
of LL-0555 and LL-0646 say that a source for the linear structure is pending, and that of LL-0555 that Carroll states
only the commutator. Carroll states the linear combination with constant coefficients in the same paragraph (p. 141).

## 4. Why each hypothesis is needed

- **`SmoothNear X x`, `SmoothNear Y x`.** The bracket `[X, Y]` and `£_{[X,Y]} g` take second derivatives of the fields
  near `x`; the additivity of `£_X g` in `X` is used for fields differentiable there.
- **`IsKillingNear` on a neighbourhood, not at the point.** `£_{[X,Y]} g = £_X £_Y g − £_Y £_X g` needs `£_Y g = 0` on a
  neighbourhood to differentiate it; Killing at the single point `x` is not enough.
