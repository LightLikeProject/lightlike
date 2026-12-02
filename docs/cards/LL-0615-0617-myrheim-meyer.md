# Statement card: the Myrheim–Meyer relation probability (LL-0615, LL-0616, LL-0617)

| | |
|---|---|
| Result | `Lightlike.CausalSets.myrheimMeyer_eq` (LL-0615), `Lightlike.CausalSets.relProb_three_eq` (LL-0616), `Lightlike.CausalSets.rectangle_relProb_eq` (LL-0617, the wrong-model check); area CausalSets |
| Files | `Lightlike/CausalSets/MyrheimGen.lean`, line 726; `Lightlike/CausalSets/Myrheim4D.lean`, line 29; `Lightlike/CausalSets/Rectangle.lean`, line 250; definitions in `Lightlike/CausalSets/Sprinkling.lean` and `ConeOrder.lean` |
| Source | S. Surya, *The causal set approach to quantum gravity*, Living Rev. Relativ. 22 (2019) 5, arXiv:1903.11544, §4.1 "Spacetime dimension estimators", eqs. (16)–(18) (p. 28) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (§4.1 from its first paragraph to the paragraph after (18) read) and the Lean files (statements and definitions read, not the proofs) |

## 1. The source, word for word

Surya §4.1: "Consider an Alexandrov interval A_d[p, q] ⊂ M^d of volume V ≫ ρ_c⁻¹. We are interested in calculating
the expectation value of the random variable R associated with R for the ensemble C(A_d, ρ_c). This is the probability
that a pair of elements e₁, e₂ ∈ A_d[p, q] are related." After (16): "Evaluating the integral, one finds
⟨R⟩ = ρ_c² V² Γ(d + 1)Γ(d/2) / (4Γ(3d/2)). (17) Using ⟨n⟩ = ρ_c V, Meyer (1988) obtained a dimension estimator from
⟨R⟩ by noting that the ratio ⟨R⟩/⟨n⟩² = Γ(d + 1)Γ(d/2) / (4Γ(3d/2)) ≡ f₀(d) (18) is a function only of d."

Here d is the spacetime dimension of Minkowski space M^d.

## 2. The Lean statements on `main`, verbatim

```lean
theorem myrheimMeyer_eq (d : ℕ) :
    relProb d = Real.Gamma ((d : ℝ) + 2) * Real.Gamma (((d : ℝ) + 1) / 2) /
      (4 * Real.Gamma (3 * ((d : ℝ) + 1) / 2))

theorem relProb_three_eq : relProb 3 = 1 / 20

theorem rectangle_relProb_eq :
    regionRelProb {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2} = 7 / 48 ∧
      regionRelProb {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 2} ≠ relProb 1
```

with

```lean
def coneLE (x y : Fin (d + 1) → ℝ) : Prop :=
  0 ≤ (y - x) 0 ∧ minkowskiForm (d + 1) (y - x) (y - x) ≤ 0
def coneLT (x y : Fin (d + 1) → ℝ) : Prop := coneLE x y ∧ x ≠ y
def diamond (d : ℕ) : Set (Fin (d + 1) → ℝ) := {x | coneLE 0 x ∧ coneLE x (diamondTop d)}
noncomputable def regionMeasure (A : Set (Fin (d + 1) → ℝ)) : Measure (Fin (d + 1) → ℝ) :=
  ProbabilityTheory.cond volume A
noncomputable def regionRelProb (A : Set (Fin (d + 1) → ℝ)) : ℝ :=
  ((regionMeasure A).prod (regionMeasure A) {p | coneLT p.1 p.2}).toReal
noncomputable def relProb (d : ℕ) : ℝ := regionRelProb (diamond d)
```

where `diamondTop d = Pi.single 0 1`.

## 3. Dictionary

| Surya | Lean | Remark |
|---|---|---|
| spacetime dimension d | `d + 1` (the Lean `d` is the number of space dimensions) | Substituting d ↦ d + 1 in (18) gives exactly the right side of `myrheimMeyer_eq`. |
| Alexandrov interval A_d[p, q] | `diamond d`, between 0 and (1, 0, …, 0) | f₀ does not depend on the size or position of the interval, so a unit diamond is no loss. |
| ⟨R⟩/⟨n⟩², the probability that two points of the interval are related | `relProb d`: two independent uniform points x, y of the diamond with x ≺ y | ⟨R⟩ = ρ_c² ∫∫ over x₁ and x₂ in the future of x₁, (16), so the ratio counts ordered pairs with the second point in the future of the first, as `coneLT p.1 p.2` does. |
| four dimensions | `relProb 3 = 1/20` | f₀(4) = Γ(5)Γ(2)/(4Γ(6)) = 24/480 = 1/20. |

## 4. Differences from the source

None found. Surya gives (17)–(18) without the evaluation of the integral; the Lean theorem proves the formula for every
dimension, including the trivial case d = 0 (one time dimension, probability 1/2). The size condition V ≫ ρ_c⁻¹ in
Surya concerns the sprinkling, not the ratio f₀, which is the exact probability for two uniform points.

LL-0617 has no counterpart in the source. It is the library's wrong-model check: in a 1+1 rectangle of time extent 1
and space extent 2 the probability is 7/48, not the diamond's 1/4. The value 7/48 was also recomputed by hand: with
s = t₂ − t₁ (density 1 − s on [0, 1]) and P(|Δx| ≤ s) = s − s²/4, the integral ∫₀¹(1 − s)(s − s²/4) ds = 7/48.

Numerical evidence, not proof (Monte Carlo, 2·10⁶ pairs for d + 1 = 4, 4·10⁵ for 2 and 3): 0.2502 (formula 0.2500),
0.1147 (0.1143) and 0.0498 (0.0500). The rectangle gives 0.1464 against 7/48 = 0.1458. Control: the d + 1 = 3 value,
0.114, is far from the four-dimensional sample.

## 5. Why each hypothesis is needed

There are no hypotheses. `regionMeasure` is the junk zero measure on a region of measure 0 or ∞; the diamond and the
rectangle have finite positive volume, so neither theorem uses a junk value.

## 6. Conjecture check

Not a conjecture: Myrheim (1978) and Meyer (1988); the formula is read in Surya (17)–(18).
