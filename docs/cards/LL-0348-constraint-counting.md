# Statement card: constraint counting, the Dirac bracket and the particle on a circle (LL-0348)

| | |
|---|---|
| Result | `Lightlike.Gauge.even_of_isSecondClass`, `Lightlike.Gauge.diracBracket_constraint`, `Lightlike.Gauge.finrank_reducedTangent` (LL-0348, area Gauge, part of GC4); the circle checks `circle_isSecondClass`, `circle_reducedDim`, `circle_wrong_count` |
| Files | `Lightlike/Gauge/ConstraintsAPI.lean`, lines 80, 29 and 129; definitions in `Lightlike/Gauge/Constraints.lean`; checks in `Lightlike/Tests/Constraints.lean` |
| Source | Registered: Henneaux–Teitelboim, *Quantization of Gauge Systems*, chapter 1 (book; not read, comparison pending). Read instead, as an open-copy statement: A. Wipf, *Hamilton's formalism for systems with constraints*, arXiv:hep-th/9312078, §3.4 (p. 19), §5 (opening) and §5.1, eqs. (5.1)–(5.4) (p. 24), and the gauge fixing after (5.28) (p. 30) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (the passages named above read) and the Lean files (statements and definitions read, not the proofs) |

## 1. The source, word for word (Wipf)

- Evenness, §3.4: "For counting degrees of freedom it is important to note that the number of SCC must be even.
  Otherwise the antisymmetric ∆ would be singular."
- Dirac bracket, §5.1: "{F, G}* ≡ {F, G} − {F, χ_α}∆^{αβ}{χ_β, G}, (5.1)", with "{F, χ_α}* = 0" among (5.3), proved in
  (5.4).
- Reduced phase spaces, §5: for second-class systems "This surface [Γ_c] will be the reduced phase space"; for
  first-class systems, after fixing the gauge with M conditions F_a = 0, "the reduced phase space Γ_r consists of the
  points fulfilling the constraints and gauge fixings".

## 2. The Lean statements on `main`, verbatim

```lean
theorem even_of_isSecondClass (φ : Fin m → X → X → ℝ) (h : IsSecondClass φ)
    (hne : (constraintSet φ).Nonempty) : Even m

theorem diracBracket_constraint (φ : Fin m → X → X → ℝ) (f : X → X → ℝ) (c : Fin m) (p q : X)
    (hC : (bracketMatrix φ p q).det ≠ 0) :
    diracBracket φ f (φ c) p q = 0

theorem finrank_reducedTangent [FiniteDimensional ℝ E]
    (hσ : IsSymplecticForm σ) (ρ : AffineSymplecticAction σ g)
    (hb : ρ.b = 0) (x : E) (hx : ∀ Z, ρ.moment x Z = 0) :
    Module.finrank ℝ (reducedTangent ρ x) =
      Module.finrank ℝ E - 2 * Module.finrank ℝ (orbitDirections ρ x)
```

with

```lean
def IsSecondClass (φ : Fin m → X → X → ℝ) : Prop :=
  ∀ x ∈ constraintSet φ, (bracketMatrix φ x.1 x.2).det ≠ 0
noncomputable def diracBracket (φ : Fin m → X → X → ℝ) (f g : X → X → ℝ) (p q : X) : ℝ :=
  poissonBracket f g p q -
    ∑ a, ∑ b, poissonBracket f (φ a) p q * (bracketMatrix φ p q)⁻¹ a b * poissonBracket (φ b) g p q
def reducedDim (n m r : ℕ) : ℕ := 2 * n - 2 * m + r
def reducedDimAllFirstClass (n m : ℕ) : ℕ := 2 * n - 2 * m
```

and the checks `circle_isSecondClass : IsSecondClass circleConstraints`, `circle_reducedDim : reducedDim 2 2 2 = 2` and
`circle_wrong_count : reducedDimAllFirstClass 2 2 = 0 ∧ reducedDimAllFirstClass 2 2 ≠ reducedDim 2 2 2`.

## 3. Dictionary

| Wipf | Lean | Remark |
|---|---|---|
| second-class constraints χ_α, ∆_{αβ} = {χ_α, χ_β} invertible | `IsSecondClass φ`: `bracketMatrix` nonsingular at every point of the surface | Wipf asks for invertibility on Γ_c, the same condition. |
| the number of SCC is even | `even_of_isSecondClass`, given a point of the surface | The same argument: an antisymmetric matrix of odd size is singular. |
| Dirac bracket (5.1), {F, χ_α}* = 0 | `diracBracket`, `diracBracket_constraint` at a point where C is invertible | Pointwise; (5.4) is the same computation. |
| reduced phase space and its dimension | `finrank_reducedTangent`, for a linear symplectic action at a zero of its moment map: dim = dim E − 2 dim(orbit) | The first-class count 2N − 2M at the tangent level, in the linear case. |

## 4. Differences from the source

- **The general count is a definition, not a theorem.** The catalogue title says that "the number of degrees of
  freedom of the reduced phase space is 2n − 2m + r". In the library that number is `reducedDim n m r`, defined as
  `2 * n - 2 * m + r`; no theorem relates it to the dimension of a reduced phase space. `circle_reducedDim` and
  `circle_wrong_count` are arithmetic on these definitions (`decide`). The only dimension theorem is
  `finrank_reducedTangent`: the first-class case, for a linear action, at the tangent level. A theorem identifying
  2n − 2m + r with the dimension of the constraint surface modulo the gauge orbits, for regular constraints whose
  bracket matrix has constant rank r, is missing. This is reported for the catalogue entry; nothing was changed.
- Junk value: `2 * n - 2 * m` is natural-number subtraction, so it is 0 whenever m > n.
- Form: the Dirac bracket statement is pointwise, at a point where C is invertible; Wipf states it on Γ_c. Applying it
  at each point of Γ_c gives his statement.
- Setting: flat phase space X × X instead of T*Q.
- The comparison with the registered Henneaux–Teitelboim, chapter 1, stays pending; this card does not replace it.

## 5. Why each hypothesis is needed

- `hne` in `even_of_isSecondClass`: on an empty surface `IsSecondClass` holds vacuously for every m, including odd m.
- `hC`: the Dirac bracket uses C⁻¹; at a singular point Lean's inverse is the junk value 0 and the bracket reduces to the
  Poisson bracket, which need not vanish.
- `hb` and `hx` in `finrank_reducedTangent`: a linear action (no affine part) at a zero of the moment map, where the orbit
  directions lie in the tangent space of the level set.

## 6. Conjecture check

Not a conjecture: standard Dirac theory (Dirac 1950; Henneaux–Teitelboim ch. 1), read in Wipf.
