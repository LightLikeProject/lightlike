# Statement card: the heat trace expansion with the ordered spectrum and the smooth heat kernel (LL-0627)

| | |
|---|---|
| Result | `Lightlike.Riemannian.heatTrace_hasHeatExpansion`, entry LL-0627 (area GR, milestone GE8) |
| File | `Lightlike/Geometry/Riemannian/HeatTrace.lean`, line 68 |
| Source | D. V. Vassilevich, *Heat kernel expansion: user's manual*, Phys. Rep. 388 (2003) 279-360, arXiv:hep-th/0306138, §2.1 (p. 11), §2.2 eqs. (2.18)-(2.22) (pp. 14-15), §4.1 eqs. (4.26)-(4.27) (p. 40) |
| Card written | 2 Dec 2026, from the text of the arXiv version (the passages quoted in the LL-0629 card, plus (2.19)-(2.20)) and the Lean file named above (statement read, not the proof) |

This card complements the LL-0629 card (`heatTrace_hasHeatExpansion_general`, every n ≥ 0 and M possibly empty), which quotes the setting and the coefficients; only what LL-0627 adds is treated here.

## 1. The source, word for word

(§2.2, p. 14.)

> K(t, f, D) = ∫_M dⁿx √g tr_V K(t; x, x; D) f(x), (2.19) where K(t; x, x; D) is an y → x limit of the fundamental solution K(t; x, y; D) of the heat equation (1.10) with the initial condition (1.11).

> Let D be self-adjoint. […] Let {φ_λ} be a complete basis of orthonormal eigenfunctions of the operator D corresponding to the eigenvalues {λ}. Then K(t; x, y; D) = Σ_λ φ_λ†(x) φ_λ(y) e^{−tλ}. (2.20)

(p. 15.) "The coefficients a_k and the coefficients b_k introduced in the previous section (cf. (1.13)) are related by the equation (m = 0 for the simplicity): a_k(f, D) = (4π)^{−n/2} ∫_M dⁿx √g b_k(x, x) f(x). (2.22) Note, that the definition (1.13) is valid on flat manifolds without boundary only (although generalisations to other cases are possible)."

The expansion (2.21) and the coefficients (4.26)-(4.27): see the LL-0629 card.

## 2. The Lean statement

```lean
theorem heatTrace_hasHeatExpansion {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [Nonempty M] (hn : 0 < n)
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) :
    ∃ (ev : ℕ → ℝ) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure))
      (φ : ℕ → C(M, ℂ)),
      ev 0 = 0 ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧
      (∀ k, (b k : M → ℂ) =ᵐ[…] φ k ∧ ContMDiff … (fun x => (φ k x).re) ∧ ContMDiff … (fun x => (φ k x).im) ∧
        ∀ x, laplaceBeltrami (fun x => (φ k x).re) x = ev k * (φ k x).re ∧
          laplaceBeltrami (fun x => (φ k x).im) x = ev k * (φ k x).im) ∧
      (∀ t > 0, Summable fun k => Real.exp (-t * ev k)) ∧
      (∃ K : ℝ → M → M → ℝ,
        ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
          (fun P : ℝ × M × M => K P.1 P.2.1 P.2.2) (Ioi 0 ×ˢ univ) ∧
        (∀ t > 0, ∀ x y, HasSum (fun k => Real.exp (-t * ev k) *
          ((φ k x).re * (φ k y).re + (φ k x).im * (φ k y).im)) (K t x y)) ∧
        ∀ (N : ℕ) (A : ParametrixAtlas hR N), (n : ℝ) / 2 + 2 ≤ N →
          ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, K t x y = A.leviKernel t x y) ∧
      ∃ a : ℕ → ℝ,
        a 0 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (NondegMetric.ofRiemannian hR).volumeMeasure.real univ ∧
        a 1 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, (leviCivita …).scalarCurvatureAt … x / 6 ∂… ∧
        (∀ (N : ℕ) (A : ParametrixAtlas hR N), (n : ℝ) / 2 + 2 ≤ N → ∀ k ≤ N,
          a k = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, A.diagCoeff k x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) ∧
        ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) n a K
```

(`…` abbreviates `(NondegMetric.ofRiemannian hR)` and the model-with-corners arguments, written out in the file.)

## 3. Dictionary (in addition to the LL-0629 card)

| Lean | Meaning | Vassilevich |
|---|---|---|
| `ev : ℕ → ℝ`, `ev 0 = 0`, `Monotone ev`, `Tendsto ev atTop atTop` | the eigenvalues counted with multiplicity, in increasing order, from 0 to ∞ | the eigenvalues {λ} of (2.20), no ordering stated |
| `K t x y`, the `HasSum` | `Σ_k e^{−tλ_k} (Re φ_k(x) Re φ_k(y) + Im φ_k(x) Im φ_k(y))` | K(t; x, y; D) = Σ_λ φ_λ†(x) φ_λ(y) e^{−tλ}, (2.20), for real eigenfunctions |
| `ContMDiffOn … (Ioi 0 ×ˢ univ)` | the heat kernel is smooth on `(0, ∞) × M × M` | not stated |
| `ParametrixAtlas hR N`, `A.leviKernel` | a parametrix (Levi construction) of order `N`; `K` equals its Levi kernel for `0 < t < 1` | the fundamental solution of (1.10)-(1.11) |
| `A.diagCoeff k x` | the Minakshisundaram–Pleijel coefficient `u_k(x, x)` of the parametrix | b_{2k}(x, x) of (2.22) (index shift as in LL-0629) |

## 4. Differences from the source (in addition to those of the LL-0629 card)

1. **Ordered spectrum** (kind: stronger; nothing to approve). Lean adds `0 = λ₀ ≤ λ₁ ≤ … → ∞`; the source assumes a complete eigenbasis without ordering. This needs `[Nonempty M]` and `0 < n` (see 5).
2. **The heat kernel** (kind: stronger). Lean proves the eigenfunction expansion (2.20) of the kernel, its smoothness on `(0, ∞) × M × M`, and its equality with the Levi kernel of every parametrix atlas for `0 < t < 1`; the source takes the fundamental solution and (2.20) as given.
3. **Local formula for every coefficient** (kind: representation). Lean: `a_k = (4π)^{−n/2} ∫ u_k(x, x) dvol` for the coefficients `u_k` of any parametrix atlas of order at least `k`, which is (2.22) with f = 1 and the source's b_k (defined there on flat manifolds by (1.13), "generalisations to other cases are possible"). Lean's `u_k` are defined on the manifold through the parametrix, not by (1.13).
4. **Real form of (2.20)** (kind: representation). The eigenfunctions are complex in Lean; the kernel is written with real and imaginary parts, which is (2.20) for the real operator.

## 5. Why each hypothesis is needed

- **`[Nonempty M]` and `0 < n`.** For `M = ∅` there are no eigenvalues, and for `n = 0` the manifold is finite with finitely many eigenvalues; in both cases a sequence `ev : ℕ → ℝ` with `ev → ∞` does not exist. LL-0629 covers both cases with a countable index type instead.
- **The rest** as in the LL-0629 card.
