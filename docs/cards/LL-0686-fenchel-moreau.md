# Statement card: the Fenchel–Moreau theorem (LL-0686)

| | |
|---|---|
| Result | `Lightlike.FieldTheory.fenchelMoreau_euclidean`, `Lightlike.FieldTheory.fenchelBiconj_eq_iff`, `Lightlike.FieldTheory.fenchelBiconj_eq`, entry LL-0686 (area FieldTheory, milestone FT6 item m1) |
| File | `Lightlike/FieldTheory/Legendre/FenchelMoreau.lean`, lines 48–54 (`epi`, `EConvex`, `EProper`), 121–125 (`fenchelConj`, `fenchelBiconj`), 308, 320 and 332 (theorems) |
| Source | C. Clason, *Nonsmooth Analysis and Optimization*, arXiv:1708.04180v3 (16 March 2022), chapter 5, the definition of the Fenchel conjugate and Theorem 5.1 (printed p. 44); convexity, eq. (3.1) (p. 25); proper functionals (§2.1, the definition of `dom F`, before Theorem 2.1) |
| Card written | 2 Dec 2026, from the rendered p. 44 and a text extraction of §2.1 and pp. 25 and 44 of the arXiv PDF, and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 44) "Let X be a normed vector space and F : X → ℝ̄ be proper but not necessarily convex. We then define the *Fenchel conjugate* of F as

> F* : X* → ℝ̄, F*(x*) = sup_{x∈X} ⟨x*, x⟩_X − F(x).

(Since dom F ≠ ∅ is excluded, we have that F*(x*) > −∞ for all x* ∈ X*, and hence the definition is meaningful.) Lemma 3.4 (v) and Lemma 2.2 (v) immediately imply that F* is always convex and lower semicontinuous (as long as F is indeed proper). […] Similarly, we define the Fenchel conjugate of F : X* → ℝ̄ […] as F* : X → ℝ̄, F*(x) = sup_{x*∈X*} ⟨x*, x⟩_X − F(x*). The point of this convention is that even in nonreflexive spaces, the *biconjugate* F** := (F*)* is again defined on X (rather than X** ⊃ X)."

> **Theorem 5.1 (Fenchel–Moreau–Rockafellar).** Let F : X → ℝ̄ be proper. Then,
> (i) F** ≤ F;
> (ii) F** = F^Γ;
> (iii) F** = F if and only if F is convex and lower semicontinuous.

Here ℝ̄ := ℝ ∪ {∞}, and "F(x) = −∞ is not allowed"; F is *proper* if dom F := {x ∈ X : F(x) < ∞} ≠ ∅ (§2.1). (p. 25) "A proper functional F : X → ℝ̄ is called convex if

> F(λx + (1 − λ)y) ≤ λF(x) + (1 − λ)F(y) for all x, y ∈ X and λ ∈ [0, 1] (3.1)

(where the function value ∞ is allowed on both sides)."

## 2. The Lean statement, verbatim

```lean
def epi (f : Y → EReal) : Set (Y × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
def EConvex (f : Y → EReal) : Prop := Convex ℝ (epi f)
def EProper (f : Y → EReal) : Prop := (∀ y, f y ≠ ⊥) ∧ ∃ y, f y ≠ ⊤

noncomputable def fenchelConj (f : X → EReal) (φ : X →L[ℝ] ℝ) : EReal := ⨆ x, ((φ x : ℝ) : EReal) - f x
noncomputable def fenchelBiconj (f : X → EReal) (x : X) : EReal :=
  ⨆ φ : X →L[ℝ] ℝ, ((φ x : ℝ) : EReal) - fenchelConj f φ

theorem fenchelBiconj_eq {f : X → EReal} (hp : EProper f) (hc : EConvex f) (hl : LowerSemicontinuous f) :
    fenchelBiconj f = f

theorem fenchelBiconj_eq_iff {f : X → EReal} (hp : EProper f) :
    fenchelBiconj f = f ↔ EConvex f ∧ LowerSemicontinuous f

theorem fenchelMoreau_euclidean (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EReal) :
    EConvex (fenchelConj f) ∧ LowerSemicontinuous (fenchelConj f) ∧
      (EProper f → (fenchelBiconj f = f ↔ EConvex f ∧ LowerSemicontinuous f))
```

`X` is a real normed space (`[NormedAddCommGroup X] [NormedSpace ℝ X]`); the dual `X →L[ℝ] ℝ` carries its operator-norm topology. Part (i) is `fenchelBiconj_le` (line 175).

## 3. Dictionary

| Lean | Meaning | Clason |
|---|---|---|
| `EReal` | `[−∞, ∞]` | ℝ̄ = ℝ ∪ {∞}; the value −∞ is excluded by hypothesis (difference 1) |
| `X →L[ℝ] ℝ`, `φ x` | the continuous dual, the pairing | X*, ⟨x*, x⟩_X |
| `fenchelConj f φ` | `sup_x (φ x − f x)` | F*(x*) |
| `fenchelBiconj f x` | `sup_φ (φ x − f*(φ))` | F**(x), the conjugate of F* taken back on X |
| `EProper f` | never `−∞`, not identically `+∞` | F : X → ℝ̄ with dom F ≠ ∅ |
| `EConvex f` | the epigraph `{(x, s) : f x ≤ s}` is convex | (3.1) (difference 2) |
| `LowerSemicontinuous f` | lower semicontinuity for the norm topology | lower semicontinuity (Lemma 2.2) |
| `fenchelBiconj_le` | `f** ≤ f` | Theorem 5.1 (i) |
| `fenchelBiconj_eq_iff` | `f** = f` ⟺ convex and l.s.c., for proper `f` | Theorem 5.1 (iii) |
| `fenchelConj_econvex'`, `fenchelConj_lowerSemicontinuous'` | the conjugate is convex and l.s.c. | the remark before (5.1) |

## 4. Differences from the source

1. **Extended reals with `−∞`** (kind: representation). Clason's functionals take values in ℝ ∪ {∞} and never −∞. Lean uses `EReal`, which contains `⊥ = −∞`, and `EProper` excludes it explicitly; on proper functions the two settings coincide. In `EReal`, `a − ⊤ = ⊥`, so points where `f = ⊤` drop out of the supremum, as in Clason's arithmetic.
2. **Convexity through the epigraph** (kind: representation). Clason defines convexity by the inequality (3.1), with ∞ allowed on both sides. Lean's `EConvex` is convexity of the epigraph in `X × ℝ`. For functions that never take −∞ the two are equivalent (a standard fact); the file does not prove the equivalence as a separate lemma.
3. **The conjugate of every function** (kind: generalisation). Clason defines F* for proper F and notes that it is convex and lower semicontinuous then. Lean defines `fenchelConj` for every `f : X → EReal` and proves convexity and lower semicontinuity for every `f` (`fenchelConj_econvex'`, `fenchelConj_lowerSemicontinuous'`); if `f` takes the value `⊥`, the conjugate is identically `⊤` (`fenchelConj_eq_top_of_bot`).
4. **Part (ii) not formalized** (kind: not stated). Theorem 5.1 (ii), `F** = F^Γ` (the supremum of the affine minorants), is not a Lean statement. The proof uses affine minorants (`le_fenchelBiconj_of_minorant`, `exists_minorant`) but does not state (ii).
5. **ℝⁿ and normed spaces** (no difference with the milestone). The milestone item says ℝⁿ. Lean proves the theorem on every real normed space, as Clason states it, and `fenchelMoreau_euclidean` is the instance `X = EuclideanSpace ℝ (Fin n)`.
6. **The location `§5.1`** (kind: citation). The module docstring and the note of LL-0686 cite "§5.1, Theorem 5.1". In v3 chapter 5 has no numbered sections (the table of contents lists "5 fenchel duality 44" with no subsections), and Theorem 5.1 stands at the opening of chapter 5, on p. 44. "Chapter 5, Theorem 5.1 (p. 44)" is the exact place in this version.

## 5. Why each hypothesis is needed

- **`hp : EProper f`.** For the identically `+∞` function, `f* ≡ −∞` and `f** ≡ +∞ = f`, so (iii)'s "if" holds trivially; but for a function with the value `−∞` somewhere, `f* ≡ +∞` and `f** ≡ −∞`, which differs from a convex lower-semicontinuous `f` such as the one equal to `−∞` on a closed convex set and `+∞` elsewhere. Properness rules this out, as Clason's "F(x) = −∞ is not allowed" does.
- **`EConvex f` and `LowerSemicontinuous f`.** `f**` is a supremum of continuous affine functions, hence always convex and l.s.c. Without either property `f** ≠ f`: the file's trust checks give a lower-semicontinuous non-convex function (`fenchelBiconj_ne_of_not_convex`) and the convex, not lower-semicontinuous indicator of (0, 1) (`fenchelBiconj_ne_of_not_lsc`).
