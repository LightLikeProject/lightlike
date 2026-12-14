import Lightlike.Gauge.BRST.BRSTU1

/-!
# The degree-0 BRST cohomology of a Hamiltonian action

`M` is a smooth manifold, `A = C^∞(M)` with a Poisson bracket `{·,·}` (bilinear, Leibniz in the second slot, Jacobi),
`𝔤` a Lie algebra with basis `b_1, …, b_n` acting by the moment map `μ : 𝔤 → C^∞(M)`, `{μ x, μ y} = μ [x, y]`, and `0` a
regular value of `Φ = (μ b_1, …, μ b_n) : M → ℝⁿ`. `K = Λ𝔤* ⊗ Λ𝔤 ⊗ A` with the BRST differential `D`
(`Lightlike/Gauge/BRST/BRSTComplex.lean`).

* `shuffleSign T₁ T₂ = (-1)^{#{(a, b) ∈ T₁ × T₂ | b < a}}`, the sign of `c^{T₁} c^{T₂} = ± c^{T₁ ∪ T₂}`.
* `brstMul` is the product of `K`, `(c^{T₁} e_{S₁} f)(c^{T₂} e_{S₂} g) = (-1)^{#S₁ #T₂} c^{T₁} c^{T₂} e_{S₁} e_{S₂} f g`
  (ghosts `c` and antighosts `e` anticommute among each other and with each other).
* `brstOne` is its unit `1 ∈ K^{0,0}`.

`brst_degree_zero`: with `M₀ = Φ⁻¹(0)` and `f` *invariant* if `{μ b_i, f}` vanishes on `M₀` for every `i` (the functions
on `M₀` annihilated by the Hamiltonian vector fields of the constraints, which for a connected group are the functions
constant on the orbits of the identity component), the map `ω ↦ ω_{∅∅}|_{M₀}` sends the degree-`0` cocycles of `D` onto
the invariant functions, its kernel is the coboundaries `D η` of degree `-1`, on which it vanishes, and it is
multiplicative for the product of `K` with `1 ↦ 1`. So `H⁰_BRST` is isomorphic, as an algebra, to the invariant
functions on `M₀`.

Source: J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to symplectic reduction* (1991), Theorem 3.18,
p. 17 ("`H^0_D ≅ C^∞(M̃)`", with (3.4) `H^0_V(M₀) ≅ C^∞(M̃)`), and §4 for the product.
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset
open scoped Manifold

/-- The smooth functions `C^∞(M)`. -/
abbrev SmoothFn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] : Type _ :=
  ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, ℝ) M ℝ (⊤ : ℕ∞)

/-- `c^{T₁} c^{T₂} = shuffleSign T₁ T₂ c^{T₁ ∪ T₂}` for disjoint `T₁`, `T₂`. -/
def shuffleSign {n : ℕ} (T₁ T₂ : Finset (Fin n)) : ℤ := (-1) ^ ((T₁ ×ˢ T₂).filter fun p => p.2 < p.1).card

/-- **The product of `K = Λ𝔤* ⊗ Λ𝔤 ⊗ A`**: `(ω ω')_{T,S} = Σ_{T₁ ⊆ T, S₁ ⊆ S} (-1)^{#S₁ #(T∖T₁)}
ε(T₁, T∖T₁) ε(S₁, S∖S₁) ω_{T₁,S₁} ω'_{T∖T₁, S∖S₁}`. -/
def brstMul {n : ℕ} {A : Type*} [CommRing A] (ω ω' : Finset (Fin n) → Finset (Fin n) → A)
    (T S : Finset (Fin n)) : A :=
  ∑ T₁ ∈ T.powerset, ∑ S₁ ∈ S.powerset,
    ((-1 : ℤ) ^ (S₁.card * (T \ T₁).card) * shuffleSign T₁ (T \ T₁) * shuffleSign S₁ (S \ S₁)) •
      (ω T₁ S₁ * ω' (T \ T₁) (S \ S₁))

/-- The unit `1 ∈ K^{0,0}`. -/
def brstOne {n : ℕ} {A : Type*} [CommRing A] (T S : Finset (Fin n)) : A := if T = ∅ ∧ S = ∅ then 1 else 0

/-- **`H⁰_BRST` of a Hamiltonian action** (Figueroa-O'Farrill–Kimura, Theorem 3.18): if `0` is a regular value of
`Φ = (μ b_i)_i`, then `ω ↦ ω_{∅∅}|_{Φ⁻¹(0)}` maps the degree-`0` cocycles of `D` onto the functions `f` with
`{μ b_i, f} = 0` on `Φ⁻¹(0)`, its kernel is the coboundaries of degree `-1`, it vanishes on these, and it is
multiplicative with `1 ↦ 1`. -/
theorem brst_degree_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M]
    [SecondCountableTopology M] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin n) ℝ L)
    (br : SmoothFn E M →ₗ[ℝ] SmoothFn E M →ₗ[ℝ] SmoothFn E M)
    (hleib : ∀ f g h, br f (g * h) = br f g * h + g * br f h)
    (hjac : ∀ f g h, br f (br g h) = br (br f g) h + br g (br f h))
    (μ : L →ₗ[ℝ] SmoothFn E M) (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)
    (hreg : ∀ x : M, (∀ i, μ (b i) x = 0) →
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) (fun y i => μ (b i) y) x)) :
    (∀ ω : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree 0 ω → brstD b br μ ω = 0 →
      ∀ i, ∀ x : M, (∀ j, μ (b j) x = 0) → br (μ (b i)) (ω ∅ ∅) x = 0) ∧
    (∀ f : SmoothFn E M, (∀ i, ∀ x : M, (∀ j, μ (b j) x = 0) → br (μ (b i)) f x = 0) →
      ∃ ω, brstDegree 0 ω ∧ brstD b br μ ω = 0 ∧ ω ∅ ∅ = f) ∧
    (∀ ω : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree 0 ω → brstD b br μ ω = 0 →
      (∀ x : M, (∀ j, μ (b j) x = 0) → ω ∅ ∅ x = 0) →
        ∃ η, brstDegree (-1) η ∧ brstD b br μ η = ω) ∧
    (∀ η : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree (-1) η →
      ∀ x : M, (∀ j, μ (b j) x = 0) → brstD b br μ η ∅ ∅ x = 0) ∧
    (∀ ω ω' : Finset (Fin n) → Finset (Fin n) → SmoothFn E M,
      brstDegree 0 ω → brstD b br μ ω = 0 → brstDegree 0 ω' → brstD b br μ ω' = 0 →
        brstDegree 0 (brstMul ω ω') ∧ brstD b br μ (brstMul ω ω') = 0 ∧
          brstMul ω ω' ∅ ∅ = ω ∅ ∅ * ω' ∅ ∅) ∧
    (brstDegree 0 (brstOne (n := n) (A := SmoothFn E M)) ∧ brstD b br μ (brstOne (A := SmoothFn E M)) = 0 ∧
      (brstOne (n := n) ∅ ∅ : SmoothFn E M) = 1) := by
  sorry

end Lightlike.Gauge.BRST

end
