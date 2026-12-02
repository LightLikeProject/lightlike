# Statement card: the heat trace expansion of a compact Riemannian manifold (LL-0629)

| | |
|---|---|
| Result | `Lightlike.Riemannian.heatTrace_hasHeatExpansion_general`, entry LL-0629 (area GR, milestone GE8 item m1) |
| File | `Lightlike/Geometry/Riemannian/HeatTraceGeneral.lean`, line 48 |
| Source | D. V. Vassilevich, *Heat kernel expansion: user's manual*, Phys. Rep. 388 (2003) 279-360, arXiv:hep-th/0306138, eq. (4.27) (p. 40), with the setting of §2.1 and §2.2, eqs. (2.1), (2.2), (2.6), (2.18)-(2.22) (pp. 11-15) |
| Card written | 2 Dec 2026, from the text of the arXiv version (read: §2.1 to eq. (2.10), §2.2 eqs. (2.18)-(2.22), §4.1 eqs. (4.24)-(4.28)) and the Lean files named below (the statements and definitions read, not the proofs) |

## 1. The source, word for word

The setting (§2.1, p. 11):

> Let M be a smooth compact Riemannian manifold of dimension n with smooth boundary ∂M. We shall also consider the case when the boundary ∂M is empty. Let V be a vector bundle over M.

> We study differential operators on V. We restrict ourselves to second order operators of the Laplace type. Locally such operators can be represented as: D = −(g^{µν} ∂_µ ∂_ν + a^σ ∂_σ + b) (2.1)

> There is a unique connection on V and a unique endomorphism E of V (another matrix valued function) so that D = −(g^{µν} ∇_µ ∇_ν + E), (2.2)

The curvature sign (p. 12, after eq. (2.6)): "With our sign conventions, R = 2 on the unit sphere S² in the Euclidean space."

The heat trace and its expansion (§2.2, pp. 14-15):

> For the boundary conditions considered in this section as well as on manifolds without a boundary the operator exp(−tD) with positive t is trace class on the space of square integrable functions L²(V). This means that for an auxiliary smooth function f on M K(t, f, D) = Tr_{L²}(f exp(−tD)) (2.18) is well defined.

> Let {φ_λ} be a complete basis of orthonormal eigenfunctions of the operator D corresponding to the eigenvalues {λ}. Then K(t; x, y; D) = Σ_λ φ_λ†(x) φ_λ(y) e^{−tλ}. (2.20)

> In all these cases there is an asymptotic expansion as t ↓ 0: Tr_{L²}(f exp(−tD)) ≅ Σ_{k≥0} t^{(k−n)/2} a_k(f, D). (2.21)

The coefficients (§4.1, p. 40; the text before them: "The results for the leading heat kernel coefficients are summarised in the following equations"):

> a_0(f, D) = (4π)^{−n/2} ∫_M dⁿx √g tr_V{f}. (4.26)

> a_2(f, D) = (4π)^{−n/2} 6^{−1} ∫_M dⁿx √g tr_V{f(6E + R)}. (4.27)

The section title is "Heat kernel expansion on manifolds without boundary" (§4); on such manifolds the coefficients with odd k vanish, and the expansion (2.21) runs over t^{−n/2}, t^{1−n/2}, t^{2−n/2}, … with a_0, a_2, a_4, ….

## 2. The Lean statement, verbatim

```lean
theorem heatTrace_hasHeatExpansion_general {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) :
    ∃ (ι : Type) (_ : Countable ι) (ev : ι → ℝ)
      (b : HilbertBasis ι ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure)) (φ : ι → C(M, ℂ)),
      (∀ k, (b k : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ k ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).re) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ k x).re) x = ev k * (φ k x).re ∧
          (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ k x).im) x = ev k * (φ k x).im) ∧
      (∀ t > 0, Summable fun k => Real.exp (-t * ev k)) ∧
      ∃ a : ℕ → ℝ,
        a 0 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (NondegMetric.ofRiemannian hR).volumeMeasure.real univ ∧
        a 1 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, (leviCivita (NondegMetric.ofRiemannian hR)).scalarCurvatureAt
          (NondegMetric.ofRiemannian hR) x / 6 ∂(NondegMetric.ofRiemannian hR).volumeMeasure ∧
        ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) n a K
```

in `namespace Lightlike.Riemannian`. The two definitions it uses, from `Lightlike/Geometry/HeatTraceExpansion/Defs.lean` (lines 26 and 31):

```lean
noncomputable def heatTrace {ι : Type*} (ev : ι → ℝ) (mult : ι → ℕ) (t : ℝ) : ℝ :=
  ∑' i, (mult i : ℝ) * Real.exp (-t * ev i)

def HasHeatExpansion (Z : ℝ → ℝ) (d : ℕ) (a : ℕ → ℝ) (K : ℕ) : Prop :=
  (fun t => Z t - ∑ k ∈ Finset.range K, a k * t ^ ((k : ℝ) - d / 2)) =O[𝓝[>] 0]
    fun t => t ^ ((K : ℝ) - d / 2)
```

## 3. Dictionary

| Lean | Meaning | Vassilevich |
|---|---|---|
| `M`, the instances | a compact, Hausdorff, second-countable smooth manifold modelled on `Fin n → ℝ`, without boundary, possibly empty | M compact Riemannian of dimension n, boundary empty (§2.1, §4) |
| `hR` | a smooth Riemannian metric on the tangent bundle | the metric g_µν, positive definite (footnote 5) |
| `(NondegMetric.ofRiemannian hR).volumeMeasure` | the Riemannian volume measure | dⁿx √g |
| `laplaceBeltrami f x` | `−ρ⁻¹ ∂ᵢ(ρ gⁱʲ ∂ⱼ f)` in the chart at `x`, `ρ` the volume density (`Lightlike/Spacetime/LaplaceBeltrami/Coord.lean`, lines 46-52): the non-negative Laplacian | D = −g^{µν}∇_µ∇_ν on functions: (2.2) with V the trivial line bundle and E = 0 |
| `ev`, `b`, `φ` | eigenvalues, an orthonormal basis of `L²(M, vol_g)` (complex valued), continuous representatives with smooth real and imaginary parts, `Δ_g φ_k = λ_k φ_k` | {λ}, {φ_λ} of (2.20) |
| `heatTrace ev fun _ => 1` | `t ↦ ∑_k e^{−t λ_k}` | Tr_{L²}(exp(−tD)) = K(t, 1, D), (2.18) with f = 1 |
| `HasHeatExpansion Z n a K` | `Z(t) − ∑_{k<K} a_k t^{k − n/2} = O(t^{K − n/2})` as `t → 0⁺` | the asymptotic expansion (2.21), truncated at order K |
| `a k` | the coefficient of `t^{k − n/2}` | a_{2k}(1, D) of (2.21): Lean index k is Vassilevich index 2k |
| `a 0` | `(4π)^{−n/2} vol_g(M)` | a_0(1, D) of (4.26) |
| `a 1` | `(4π)^{−n/2} ∫_M R/6 dvol_g` | a_2(1, D) of (4.27) with E = 0 |
| `scalarCurvatureAt` of `leviCivita` | the scalar curvature of the Levi-Civita connection, positive on round spheres | R, with R = 2 on the unit S² (p. 12) |

## 4. Differences from the source

1. **Only the scalar Laplacian** (kind: weaker in scope, the case the milestone fixes; see the note). Vassilevich treats every Laplace-type operator D = −(g^{µν}∇_µ∇_ν + E) on a vector bundle V. The Lean theorem is about the Laplace–Beltrami operator on functions: V is the trivial line bundle, the connection is the trivial one and E = 0. With E = 0, (4.27) reads a_2 = (4π)^{−n/2} 6^{−1} ∫ R, which is the Lean `a 1`. The coefficient of E in (4.27) (the `check: "6E"` of the entry's source) is therefore not tested by this theorem. The GE8 done-when (`docs/tasks/milestones.md`, row GE8) reads "for the scalar Laplacian on a compact Riemannian n-manifold, `Tr e^{−tΔ} ~ Σ a_k t^{k−n/2}` as `t → 0`, with `a₀ = (4π)^{−n/2} vol` and `a₁ = (4π)^{−n/2}∫R/6`", so the scalar Laplacian is the milestone's own case; the milestone title's "Laplace-type operators" and `a₂` are wider than the done-when, and neither the general E nor `a₂` (Vassilevich's a_4, (4.28)) is stated in Lean.
2. **Smearing function** (kind: weaker in scope). Vassilevich's K(t, f, D) carries an auxiliary smooth function f; Lean has f = 1 (the heat trace itself). The local form of the coefficients (integrals of f times local invariants) is not stated in Lean.
3. **Indexing** (kind: representation). Lean's `a k` is the coefficient of t^{k − n/2}; Vassilevich's a_k is the coefficient of t^{(k−n)/2}. So Lean `a 0`, `a 1` are Vassilevich a_0, a_2. Vassilevich's odd coefficients vanish on manifolds without boundary and do not appear in Lean's indexing.
4. **The asymptotic expansion** (kind: representation, same content). Vassilevich writes the expansion as an asymptotic series (2.21); Lean states, for every K, that the remainder after K terms is `O(t^{K − n/2})` as `t → 0⁺`, which is the meaning of an asymptotic series. Lean names only `a 0` and `a 1`; the other `a k` exist (they are given by the proof) but have no formula in the statement. Vassilevich gives a_4 (4.28) and a_6; those are not stated in Lean.
5. **The spectral side is part of the conclusion** (kind: stronger; nothing to approve). Vassilevich assumes the eigenbasis (2.20) and the trace-class property (2.18). Lean proves them: an orthonormal basis of eigenfunctions with smooth representatives, and the convergence of `∑ e^{−tλ_k}` for t > 0. The ordering and multiplicities of the eigenvalues are not part of this statement (for M non-empty and n > 0, LL-0627 gives `0 = λ₀ ≤ λ₁ ≤ … → ∞` with `ι = ℕ`).
6. **Degenerate cases included** (kind: stronger). Lean allows `n = 0` and `M = ∅`: for `M = ∅` the basis is empty and every `a_k = 0`; for `n = 0`, `M` is finite, `vol_g` is the counting measure, `Δ_g = 0`, `Θ(t) = #M`, `a 0 = #M`, `a 1 = 0`. Vassilevich does not single these out; (4.26)-(4.27) give the same values there (vol(M) = #M, R = 0).
7. **Curvature sign** (kind: convention, same sign). Vassilevich: R = 2 on the unit S². Lean: `scalarCurvatureAt` of the Levi-Civita connection equals the coordinate scalar curvature in every chart (`scalarCurvatureAt_coord`, `Lightlike/Spacetime/ChartAgreement.lean`, line 402), and the coordinate scalar curvature of the round sphere in stereographic coordinates is `n(n − 1)` (`Lightlike/Geometry/HeatKernel/StereoCurvature.lean`, line 116), which is 2 for n = 2. The signs agree; the chain was read as statements, not re-proved for this card.
8. **Complex-valued L²** (kind: representation). Lean's basis is of complex `L²(M, vol_g)`, with eigenfunctions whose real and imaginary parts are eigenfunctions of the real operator; Vassilevich's L²(V) for V the trivial line bundle is the same space.

## 5. Why each hypothesis is needed

- **Compact, Hausdorff, second countable, no boundary.** Compactness gives the discrete spectrum and the trace-class heat operator; Hausdorff and second countability are the standing assumptions for the partitions of unity and the volume measure; the boundary terms of Vassilevich §4.2 onward (the half-integer powers) are excluded because the model space is `Fin n → ℝ` without corners.
- **`hR` smooth.** The coefficients are integrals of local invariants of the metric (R), and the parametrix construction of the proof needs a smooth metric.
- **No hypothesis on n or on non-emptiness.** The theorem covers every n ≥ 0 and the empty manifold (difference 6).
