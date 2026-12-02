# Statement card: the energy conditions of a perfect fluid (LL-0357, LL-0448)

| | |
|---|---|
| Result | `Lightlike.LorentzianMetric.fluidField_nullEC_iff`, `_weakEC_iff`, `_strongEC_iff`, `_dominantEC_iff`, `fluidField_dust` (LL-0357); `Lightlike.fluid_nullEC_iff`, `Lightlike.fluid_strongEC_iff` (LL-0448); milestone GE14 item m2 |
| File | `Lightlike/Spacetime/EnergyConditionsField.lean`, lines 100–117 (definitions) and 140–160 (theorems); `Lightlike/Spacetime/EnergyConditions.lean`, lines 194–209 (`NullEC` … `DominantEC`), 399 (`fluidT`), 447 and 483 |
| Source | E. Curiel, *A Primer on Energy Conditions*, arXiv:1405.0403 (2014), §2.1 "Pointilliste Energy Conditions", p. 6 |
| Card written | 2 Dec 2026, from the rendered p. 6 of the arXiv PDF and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 6, §2.1) For each condition Curiel gives a geometric, a physical and an *effective* form; the effective forms are
in terms of the energy density ρ and the principal pressures p_μ̂ of a stress-energy tensor of type I:

> **NEC** … physical: for any null vector kᵃ, T_mn kᵐkⁿ ≥ 0; effective: for each μ̂, ρ + p_μ̂ ≥ 0.
> **WEC** … physical: for any timelike vector ξᵃ, T_mn ξᵐξⁿ ≥ 0; effective: ρ ≥ 0, and for each μ̂, ρ + p_μ̂ ≥ 0.
> **SEC** … physical: for any timelike vector ξᵃ, (T_mn − ½T g_mn)ξᵐξⁿ ≥ 0; effective: ρ + Σ_μ̂ p_μ̂ ≥ 0, and for each μ̂,
> ρ + p_μ̂ ≥ 0.
> **DEC** … physical: 1. for any timelike vector ξᵃ, T_mn ξᵐξⁿ ≥ 0, and Tᵃ_n ξⁿ is causal; 2. for any two co-oriented
> timelike vectors ξᵃ and ηᵃ, T_mn ξᵐηⁿ ≥ 0; effective: ρ ≥ 0, and for each μ̂, |p_μ̂| ≤ ρ.

## 2. The Lean statements, verbatim

```lean
def fluidT (g : V →L[ℝ] V →L[ℝ] ℝ) (u : V) (ρ p : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  dustT g u (ρ + p) + p • g                                      -- (ρ + p) u ⊗ u + p g

theorem fluid_nullEC_iff (hg : IsLorentzianForm 4 g) (hu : g u u = -1) :
    NullEC g (fluidT g u ρ p) ↔ 0 ≤ ρ + p
theorem fluid_strongEC_iff (hg : IsLorentzianForm 4 g) (hu : g u u = -1) :
    StrongEC g (fluidT g u ρ p) hg ↔ 0 ≤ ρ + p ∧ 0 ≤ ρ + 3 * p

def fluidField (u : Π x : M, TangentSpace I x) (ρ p : M → ℝ) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  fun x => fluidT (g.g x) (u x) (ρ x) (p x)

theorem fluidField_nullEC_iff (hu : ∀ x, g.g x (u x) (u x) = -1) :
    g.NullECField (g.fluidField u ρ p) ↔ ∀ x, 0 ≤ ρ x + p x
theorem fluidField_weakEC_iff (hu : ∀ x, g.g x (u x) (u x) = -1) :
    g.WeakECField (g.fluidField u ρ p) ↔ ∀ x, 0 ≤ ρ x ∧ 0 ≤ ρ x + p x
theorem fluidField_strongEC_iff (hu : ∀ x, g.g x (u x) (u x) = -1) :
    g.StrongECField (g.fluidField u ρ p) ↔ ∀ x, 0 ≤ ρ x + p x ∧ 0 ≤ ρ x + 3 * p x
theorem fluidField_dominantEC_iff (hu : ∀ x, g.g x (u x) (u x) = -1) :
    g.DominantECField (g.fluidField u ρ p) ↔ ∀ x, |p x| ≤ ρ x
theorem fluidField_dust (hu : ∀ x, g.g x (u x) (u x) = -1) (hρ : ∀ x, 0 ≤ ρ x) :
    g.NullECField (g.fluidField u ρ 0) ∧ g.WeakECField (g.fluidField u ρ 0) ∧
      g.StrongECField (g.fluidField u ρ 0) ∧ g.DominantECField (g.fluidField u ρ 0)
```

`g : LorentzianMetric I M 4`, signature (−,+,+,+); `NullECField` … `DominantECField` are the pointwise conditions
`NullEC` … `DominantEC` of `EnergyConditions.lean` at every point, the physical forms of Curiel (the DEC as the
conjunction of his two physical forms; see the card of LL-0306).

## 3. Dictionary and differences

| Lean | Curiel | Difference |
|---|---|---|
| `fluidT g u ρ p`, `g u u = −1` | a type-I tensor with ρ and principal pressures p_μ̂ | **the isotropic case** p_μ̂ = p for the three spatial μ̂ (a perfect fluid); Curiel's effective forms are stated for general principal pressures |
| `fluid_nullEC_iff`, `fluidField_nullEC_iff` | NEC: physical ⟺ effective ρ + p ≥ 0 | none, with p_μ̂ = p |
| `fluidField_weakEC_iff` | WEC: ρ ≥ 0 and ρ + p ≥ 0 | none |
| `fluid_strongEC_iff`, `fluidField_strongEC_iff` | SEC: ρ + Σ p_μ̂ ≥ 0 and ρ + p_μ̂ ≥ 0 | none: Σ over three spatial μ̂ gives ρ + 3p ≥ 0; dimension 4 is a hypothesis (`IsLorentzianForm 4 g`) |
| `fluidField_dominantEC_iff` | DEC: ρ ≥ 0 and \|p_μ̂\| ≤ ρ | none: \|p\| ≤ ρ implies ρ ≥ 0, so the single condition is Curiel's pair |
| `fluidField_dust` | — | the trust check p = 0 |
| fields on a manifold | conditions at every point of a spacetime | LL-0357 is the field form of the pointwise LL-0448 and LL-0180 |

Curiel states the equivalence of the physical and effective forms as a list, not as a theorem with proof; Lean proves
it for the perfect fluid. **A note out of date:** the note of LL-0448 says Curiel is not a registered source; it is
registered as `curiel-2014` and cited at "§2.1" by LL-0357.

## 4. Why each hypothesis is needed

- **`g u u = −1`.** ρ and p are the energy density and pressure measured by the observer u only when u is a unit
  timelike vector; for another normalisation the eigenvalues of T are rescaled.
- **Dimension 4.** The SEC's trace term ½T g with T = −ρ + (n − 1)p gives ρ + (n − 1)p ≥ 0 in dimension n; the stated
  ρ + 3p ≥ 0 is n = 4.
