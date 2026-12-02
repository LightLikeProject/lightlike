# Statement card: the first variation of the Einstein–Hilbert action and its critical points (LL-0176, LL-0177)

| | |
|---|---|
| Results | `Lightlike.eh_first_variation` with `contDiffAt_lagDensity` (LL-0176); `Lightlike.isEHCritical_iff` (LL-0177); milestone GE15 item m1 (with the manifold form `eh_variation_region_manifold`); `isEHCritical_iff` is the ℝⁿ case named in the hint of item m2, whose declaration is the manifold form `isEHStationary_iff` |
| Files | `Lightlike/Spacetime/VariationIntegral.lean`, line 287; `Lightlike/Spacetime/VariationCritical.lean`, lines 70, 85 |
| Source | S. M. Carroll, *Lecture Notes on General Relativity* (1997), arXiv:gr-qc/9712019, §4, eqs. (4.55)-(4.56) (p. 114), (4.61) (p. 115) and (4.66)-(4.67) (p. 116) |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §4 from eq. (4.55) to the paragraph after (4.67)) and the Lean files named above (statements read, not the proofs) |

## 1. The source, word for word

(§4, p. 114.) "Hilbert figured that this was therefore the simplest possible choice for a Lagrangian, and proposed L_H = √−g R. (4.55) The equations of motion should come from varying the action with respect to the metric. In fact let us consider variations with respect to the inverse metric g^µν, which are slightly easier but give an equivalent set of equations."

(p. 115, about the term containing δR_µν.) "But now we have the integral with respect to the natural volume element of the covariant divergence of a vector; by Stokes's theorem, this is equal to a boundary contribution at infinity which we can set to zero by making the variation vanish at infinity. […] Therefore this term contributes nothing to the total variation."

(p. 116.)

> δS = ∫ dⁿx √−g (R_µν − ½ R g_µν) δg^µν. (4.66) This should vanish for arbitrary variations, so we are led to Einstein's equations in vacuum: (1/√−g) δS/δg^µν = R_µν − ½ R g_µν = 0. (4.67)

## 2. The Lean statements, verbatim

```lean
theorem eh_first_variation (Λ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x in T, lagDensity g h Λ t x)
      (-∫ x in T, √|(g x).det| * ∑ α, ∑ β, h x α β *
          (ricciUp g x α β - (1 / 2) * scalarCurvature g x * (g x)⁻¹ α β + Λ * (g x)⁻¹ α β)) 0

def IsEHCritical (Λ : ℝ) : Prop :=
  ∀ (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ), (∀ a b, ContDiff ℝ ∞ (fun y => h y a b)) →
    (∀ y a b, h y a b = h y b a) → ∀ {T : Set (Fin n → ℝ)}, IsCompact T → (∀ a b, tsupport (fun y => h y a b) ⊆ T) →
      HasDerivAt (fun t : ℝ => ∫ x in T, lagDensity g h Λ t x) 0 0

theorem isEHCritical_iff (Λ : ℝ) :
    IsEHCritical g Λ ↔ ∀ x α β, einsteinUp g Λ x α β + einsteinUp g Λ x β α = 0
```

in `namespace Lightlike`; `lagDensity g h Λ t x = √|det g_t(x)| (R(g_t)(x) − 2Λ)` with `g_t = g + t h`, for a smooth metric `g` on `ℝⁿ` with nonzero determinant everywhere and a smooth symmetric perturbation `h` supported in the compact set `T`; `ricciUp` is the Ricci tensor with both indices raised and `einsteinUp g Λ = R^{ab} − ½ R g^{ab} + Λ g^{ab}`.

## 3. Dictionary

| Lean | Carroll |
|---|---|
| `√|(g x).det|` | √−g (Lorentzian signature) |
| `lagDensity … Λ` | L_H = √−g R (4.55), with the cosmological term −2Λ added |
| `h`, `g_t = g + t h` | a variation δg_µν of the metric |
| the derivative at `t = 0` | δS |
| `−∫ √|g| (R^{ab} − ½ R g^{ab} + Λ g^{ab}) h_ab` | (4.66) with δg^µν = −g^{µα} g^{νβ} δg_αβ, so (R_µν − ½ R g_µν) δg^µν = −(R^{αβ} − ½ R g^{αβ}) δg_αβ |
| `tsupport h ⊆ T`, `T` compact | "making the variation vanish at infinity" (the boundary term of (4.61) is zero) |
| `IsEHCritical g Λ ↔ einsteinUp + transpose = 0` | (4.67): δS = 0 for all variations iff G_µν = 0 |

## 4. Differences from the source

1. **Varying g_ab instead of g^ab** (kind: convention). Carroll varies the inverse metric; Lean varies the metric, `g_t = g + t h`. The two first variations differ by the sign and the index placement shown in the dictionary; the critical points are the same.
2. **Cosmological constant** (kind: stronger). Lean includes `Λ` (action `∫ √|g| (R − 2Λ)`), giving `G^{ab} + Λ g^{ab}`; Carroll's (4.66)-(4.67) is the case Λ = 0.
3. **Any signature** (kind: stronger). Lean uses `√|det g|` and holds for any non-degenerate signature; Carroll writes √−g for Lorentzian metrics.
4. **Compact support instead of "vanishing at infinity"** (kind: representation). Lean takes perturbations supported in a compact set and integrates over a compact `T` containing the support, so the boundary term is absent by construction; Carroll drops the boundary term of (4.61) by assuming the variation vanishes at infinity.
5. **Coordinates on ℝⁿ** (kind: scope). Both statements are for a metric on all of `ℝⁿ` in coordinates; the manifold form is LL-0481/LL-0482.
6. **Symmetric part** (kind: representation). `isEHCritical_iff` concludes that `einsteinUp` is antisymmetric; it is symmetric, so this is `G^{ab} + Λ g^{ab} = 0` (the entry's note says so), Carroll's (4.67).
7. **Reading caveat.** The text was read from a PDF text extraction; the rendered pages were not compared.

## 5. Why each hypothesis is needed

- **`g` smooth with nonzero determinant.** The Lagrangian density involves the inverse metric and its second derivatives, and `√|det g|` is smooth only where `det g ≠ 0`.
- **`h` smooth, symmetric, supported in a compact `T`.** Smoothness for differentiating under the integral; symmetry because metric perturbations are symmetric; compact support so that the integrals are finite and the boundary term vanishes.
