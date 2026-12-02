# Statement card: the one-particle representations of the Poincaré group and Wigner's classification (LL-0278, LL-0279, LL-0313)

| | |
|---|---|
| Results | `Lightlike.Lorentz.Poincare.wigner_massive` (LL-0278, HA6 item m1), `Lightlike.Lorentz.Poincare.wigner_massless` (LL-0279, HA6 item m2), `Lightlike.Lorentz.Poincare.WignerClassification` with `trivialRep_classified` and `trivialRep_admissible` (LL-0313, HA6 item m3, status `stated`) |
| Files | `Lightlike/Lorentz/PoincareIrreps/Classification.lean`; `Lightlike/Lorentz/PoincareIrreps/ClassificationStatement.lean`, lines 125, 143, 160; `PauliLubanski.lean`, line 126; `MasslessPL.lean`, lines 117, 121 |
| Source | Registered: S. Weinberg, *The Quantum Theory of Fields I*, chapter 2 (book; not read, the comparison with it stays pending). Read instead, as an open-copy statement: X. Bekaert and N. Boulanger, *The unitary representations of the Poincaré group in any spacetime dimension*, arXiv:hep-th/0611263, eq. (6), §3.2 "Orbits and stability subgroups", the remarks after the table of little groups, and the example after (27) in §5.2 "Massive representations" |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (the passages named above) and the Lean files (statements and definitions read, not the proofs) |

## 1. The source, word for word (Bekaert–Boulanger)

- Eq. (6): the quartic Casimir operator "for D = 4, is the square of the Pauli-Lubanski vector W^µ, W^µ := ½ ε^{µνρσ} M_{νρ} P_σ".
- §3.2: the orbit "p² = −m² is a two-sheeted hyperboloid, each sheet of which is called a mass-shell. The corresponding
  UIR is said to be massive. • p² = 0 is a cone … massless (m = 0). • p² = +m² is a one-sheeted hyperboloid … tachyonic."
  Their signature is mostly plus.
- After the table of little groups: the UIRs "may alternatively be divided into two distinct classes: the finite-component ones
  (the massive and the helicity reps) for which the (short) little group is compact, and the infinite-component ones
  (the infinite-spin, the tachyonic and the zero-momentum reps) for which the little group is non-compact."
- After (27): "In four spacetime dimensions, the square of the Pauli-Lubanski vector acting on a massive field of
  spin-s is indeed equal to m² s(s + 1)."

## 2. The Lean statements on `main`, verbatim (abridged where marked)

```lean
theorem wigner_massive (n : ℕ) :
    (∀ (A : SL2C) (ψ : massShell m → Fin (n + 1) → ℂ), …  -- the L²(shellMeasure) norm is preserved
    (∀ (A : SL2C) (a : Herm2), inducedRep hm n A ∘ₗ translateOp n a =
        translateOp n (A • a) ∘ₗ inducedRep hm n A) ∧
    (∀ P : massShell m, P.1.1.det = ((m ^ 2 : ℝ) : ℂ)) ∧
    (∀ A : SL2C,
      pauliLubanski m n A 0 * pauliLubanski m n A 0 - pauliLubanski m n A 1 * pauliLubanski m n A 1 -
        pauliLubanski m n A 2 * pauliLubanski m n A 2 -
        pauliLubanski m n A 3 * pauliLubanski m n A 3 =
      (-((m : ℂ) ^ 2 * ((n : ℂ) * (n + 2) / 4))) •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) ∧
    (∀ P : massShell m, Module.finrank ℂ (atMomentum m n P) = n + 1)

theorem wigner_massless (h : ℤ) :
    (∀ (A : SL2C) (ψ : lightCone → ℂ), …  -- the L²(coneMeasure) norm is preserved
    (∀ P : lightCone, P.1.1.det = 0) ∧
    (∀ (A : SL2C) (μ : Fin 4),
      lightPL h A μ = (lightHelicity h : ℂ) * (coord (A • lightMom 1) μ : ℝ)) ∧
    (∀ A : SL2C, lightPL h A 0 * lightPL h A 0 - lightPL h A 1 * lightPL h A 1 -
      lightPL h A 2 * lightPL h A 2 - lightPL h A 3 * lightPL h A 3 = 0)

def WignerClassification : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : ISL2C →* (H ≃ₗᵢ[ℂ] H)),
    IsStronglyContinuous ρ → HasPositiveEnergy ρ → IsIrreducible ρ →
      (∀ a : Herm2, ρ (transl a) = 1) ∨
      (∃ (m : ℝ) (hm : 0 < m) (n : ℕ), EquivMassive ρ hm n) ∨
      (∃ h : ℤ, EquivMassless ρ h) ∨
      MasslessNotHelicity ρ
```

The two Pauli–Lubanski vectors are definitions:

```lean
noncomputable def pauliLubanski (m : ℝ) (n : ℕ) (A : SL2C) (μ : Fin 4) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (m : ℂ) • ∑ k : Fin 3, ((coord (A • unitVec k.succ) μ : ℝ) : ℂ) • spinJ n k
noncomputable def lightPL (h : ℤ) (A : SL2C) (μ : Fin 4) : ℂ :=
  ∑ ν : Fin 4, stdLightPL h ν * (coord (A • unitVec ν) μ : ℝ)
```

with `stdLightPL h` the vector (h/2)·(½, 0, 0, ½).

## 3. Dictionary

| Bekaert–Boulanger | Lean | Remark |
|---|---|---|
| D = 4, the Poincaré group ISO(3,1)↑ | `ISL2C`: SL(2,ℂ) ⋉ Hermitian 2×2 matrices | The double cover, so half-integer spins appear (spin n/2). |
| mass shell p² = −m² (mostly plus) | `massShell m`, det P = m² | Signature (+,−,−,−) here: det of the Hermitian matrix is P². |
| W² = m² s(s+1) on a massive spin-s field | W² = −m² · n(n+2)/4 = −m² s(s+1), s = n/2 | The sign comes from the signature. |
| helicity reps (short little group SO(2)) | `lightPoincareRep h`, induced from the character of the little group | Helicity h/2. |
| the five classes | the four disjuncts of `WignerClassification` | Tachyonic reps are excluded by positive energy. Zero-momentum reps are the first disjunct, trivial on the translations. Infinite spin is `MasslessNotHelicity`. |

## 4. Differences from the source

- **LL-0313 is a statement, not a theorem.** `WignerClassification` is a `Prop` with status `stated`. Its proof needs Mackey's
  imprimitivity theorem, which the library does not have. The non-vacuity checks are `trivialRep_admissible` (the trivial
  representation is strongly continuous, of positive energy and irreducible) and `trivialRep_classified` (`rfl`).
- **The Pauli–Lubanski vectors are defined by their little-group form** (title audit, 2 Dec 2026). `pauliLubanski` is the
  rest-frame expression m L(A) J written down, and `lightPL` is (h/2) times the light-like momentum written down. So
  "W² = −m² s(s+1)" is proved for that defined vector (Lorentz invariance plus the spin Casimir), and "W = (h/2) P" holds by
  definition. Neither is derived from ε^{µνρσ} M_{νρ} P_σ of the representation.
  - The generator-level massive square is `Lightlike.Poincare.pauliLubanski_sq_generators`
    (`Lightlike/Poincare/PauliLubanskiGenerators.lean`, cross-referenced from LL-0278 and LL-0280).
  - No generator-level massless statement exists yet. The owner table of the audit lists it.
- **Irreducibility** of the massive and massless representations is in separate entries (LL-0310, LL-0311).
- The comparison with Weinberg (registered) is pending. Bekaert–Boulanger is an open copy of the classification and of the
  massive Pauli–Lubanski value, not a replacement source.

## 5. Conjecture check

Not a conjecture: Wigner (1939). LL-0313 is formalized as a statement only, and the card records that it is unproven.
