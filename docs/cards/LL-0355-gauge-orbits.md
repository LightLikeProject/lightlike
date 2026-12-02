# Statement card: first-class constraints generate gauge orbits (LL-0355)

| | |
|---|---|
| Result | `Lightlike.Gauge.exists_gauge_orbit` (LL-0355, area Gauge, part of GC4) |
| Files | `Lightlike/Gauge/Orbits/GaugeOrbits.lean`, line 261; `IsFirstClassWith` at line 152; `hamSpan` in `Lightlike/Gauge/KernelSpan.lean`; `constraintSet` in `Lightlike/Gauge/Constraints.lean` |
| Source | A. Wipf, *Hamilton's formalism for systems with constraints*, arXiv:hep-th/9312078, Theorem 5 (p. 29) with eq. (5.22) (the docstring's citation; not a registered source, the catalogue records Henneaux–Teitelboim ch. 1, which was not read) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (§3.4 on first-class functions with (3.34), Lemma 1, and §5 from (5.22) to the gauge fixing (5.28), with Theorem 5 and its proof, read) and the Lean file (statement and definitions read, not the proof). The comparison note `docs/notes/gauge-orbits-wipf5.md` was also read; this card agrees with it |

## 1. The source, word for word

Before (5.22): "if the structure constants in {γ_a, γ_b} = t_ab^c γ_c (5.22)". Then, after showing that the Hamiltonian
vector fields X_a of the first-class constraints are null vectors of the induced two-form: "That these null-vector fields
generate gauge orbits follows from Theorem 5. On Γ_c the vectors X_a generate M-dimensional manifolds."

## 2. The Lean statement on `main`, verbatim

```lean
theorem exists_gauge_orbit [FiniteDimensional ℝ X]
    (hγ : ∀ a, ContDiff ℝ 2 (fun z : X × X => γ a z.1 z.2))
    {s : Fin m → Fin m → Fin m → X × X → ℝ} (hs : IsFirstClassWith γ s)
    {x₀ : X × X}
    (hreg : LinearIndependent ℝ fun a => phaseGrad (γ a) x₀.1 x₀.2) :
    ∃ (ε : ℝ) (f : (Fin m → ℝ) × (X × X) → X × X)
      (f' : (Fin m → ℝ) × (X × X) → ((Fin m → ℝ) × (X × X) →L[ℝ] X × X)), 0 < ε ∧
      (∀ x ∈ ball x₀ ε, f (0, x) = x) ∧
      ∀ t ∈ ball (0 : Fin m → ℝ) ε, ∀ x ∈ ball x₀ ε, x ∈ constraintSet γ →
        f (t, x) ∈ constraintSet γ ∧ HasFDerivAt f (f' (t, x)) (t, x) ∧
        Function.Injective (fun τ : Fin m → ℝ => f' (t, x) (τ, 0)) ∧
        range (fun τ : Fin m → ℝ => f' (t, x) (τ, 0)) =
          (hamSpan γ (f (t, x)).1 (f (t, x)).2 : Set (X × X))
```

with `{X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]`, `γ : Fin m → X → X → ℝ`, and

```lean
def IsFirstClassWith (s : Fin m → Fin m → Fin m → X × X → ℝ) : Prop :=
  (∀ a b c, ContDiff ℝ 1 (s a b c)) ∧
    ∀ a b (z : X × X), poissonBracket (γ a) (γ b) z.1 z.2 = ∑ c, s a b c z * γ c z.1 z.2
```

`hamSpan γ p q` is the span of the Hamiltonian fields of the γ_a at (p, q); `constraintSet γ` is their common zero set.

## 3. Dictionary

| Wipf | Lean | Remark |
|---|---|---|
| phase space with symplectic form ω, dimension 2N | `X × X`, X a finite-dimensional real inner product space, with Physlib's Poisson bracket | Flat phase space with the canonical bracket. |
| M first-class constraints γ_a | `γ : Fin m → X → X → ℝ`, of class C² | Wipf takes smooth constraints. |
| {γ_a, γ_b} = t_ab^c γ_c (5.22) | `IsFirstClassWith γ s`, with C¹ functions `s a b c` | The identity holds everywhere on phase space, with point-dependent coefficients. |
| regular constraints | `hreg`: independent gradients at x₀ | Wipf assumes regularity on all of Γ_c; here it is needed at one point and holds near it. |
| X_a | the Hamiltonian fields spanning `hamSpan` | |
| "generate M-dimensional manifolds" on Γ_c | through each x ∈ Γ_c near x₀, a map t ↦ f(t, x) of the ε-ball of ℝ^m into Γ_c, with injective derivative in t and range the span of the X_a | A local integral surface of the X_a through each point. |

## 4. Differences from the source

- Form: local. The statement is near one regular point x₀; applying it at each point of Γ_c gives Wipf's statement.
  His proof reads the theorem locally ("through each point in Γ_c there is a surface, the gauge orbit, to which the X_a
  are tangent"), so "M-dimensional manifold" is taken as a local integral surface, not as a maximal leaf or a global
  immersed submanifold (as recorded in `docs/notes/gauge-orbits-wipf5.md`).
- Smoothness: C² constraints and C¹ structure functions instead of smooth ones (weaker hypotheses).
- Hypothesis form: (5.22) must hold everywhere on phase space with C¹ coefficients. Wipf defines first class by a weak
  equality ({F, φ_j} ≈ 0 on the surface, (3.34)), and his Lemma 1 ("F ≈ 0 ⟹ F − f^m φ_m ≃ 0 for some functions f^m")
  turns it into (5.22) for regular constraints. His proof of Theorem 5 uses (5.22) directly, so the hypothesis is the
  one his proof uses. Lemma 1 is not a library theorem, and its differentiability class was not checked.
- Setting: flat phase space X × X instead of a symplectic manifold.

## 5. Why each hypothesis is needed

- `hγ` (C²): the Hamiltonian fields are then C¹, which the flows and the Frobenius argument need.
- `hs`: involutivity of the X_a on Γ_c, through (5.27). For the particle on a circle the bracket of the two constraints is
  2 on the surface (`circle_not_firstClass`), so the field of one constraint changes the other and is not tangent to
  the surface.
- `hreg`: the derivative in t is injective (the orbit has dimension m) only when the X_a are independent.

## 6. Conjecture check

Not a conjecture: Frobenius' theorem applied to the constraint fields; read in Wipf, Theorem 5. A non-vacuity example is
`exists_gauge_orbit_momentum` (`Lightlike/Gauge/Orbits/Tests.lean`, γ = p on ℝ × ℝ).
