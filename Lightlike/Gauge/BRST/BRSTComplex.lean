import Lightlike.Gauge.BRST.ChevalleyEilenberg

/-!
# The BRST complex of a Hamiltonian Lie algebra action

`A` is a Poisson algebra over `R`: a commutative `R`-algebra with an `R`-bilinear bracket `{·,·}` that satisfies the
Leibniz rule `{f, gh} = {f, g} h + g {f, h}` and the Jacobi identity `{f, {g, h}} = {{f, g}, h} + {g, {f, h}}`. For
`A = C^∞(M)` of a symplectic manifold `M`, `{·,·}` is the Poisson bracket. `μ : L → A` is linear with
`{μ x, μ y} = μ [x, y]` (the components of an equivariant moment map `M → 𝔤*`, `φ_X = ⟨Φ, X⟩`); in the basis,
`φ_i = μ e_i`.

The BRST complex is `K = ⊕ K^{c,b}`, `K^{c,b} = Λ^c 𝔤* ⊗ Λ^b 𝔤 ⊗ A`. A cochain is `ω T S`, the coefficient of
`c^T ⊗ e_S`: ghosts `c^T ∈ Λ𝔤*` and antighosts `e_S ∈ Λ𝔤`, both in increasing order, `c^T ⊗ e_S` with no
sign between the two factors.
* The Koszul differential `δ_K : K^{c,b} → K^{c,b-1}` (`brstKoszul`) is the contraction with `(φ_1, …, φ_n)` in the antighosts:
  `δ_K e_i = φ_i`, `(δ_K ω)_{T,S} = Σ_{i ∉ S} ε(S, i) φ_i ω_{T, S ∪ {i}}`, as in `koszulD`.
* `𝔤` acts on `Λ𝔤 ⊗ A` (`brstAction`) by the adjoint action on `Λ𝔤` (the derivation with `e_i · e_j = [e_i, e_j]
  = Σ_k f_{ij}^k e_k`) and by `X · f = {φ_X, f}` on `A`. `δ_1 = δ_CE` is the Chevalley–Eilenberg differential of
  this module (`ceD`): `δ_1 f = Σ_i {φ_i, f} c^i`, `δ_1 c^i = -½ f_{jk}^i c^j c^k`, `δ_1 e_i = Σ_{j,k} f_{ji}^k c^j e_k`.
* `D = (-1)^c δ_K + δ_1` (`brstD`).

Source: J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to symplectic reduction* (1991), §3, (3.5)–(3.9),
pp. 14–15: "the total differential `D = (−1)^c δ_K + δ_1` would obey `D² = 0` acting on `K` … This is possible only in
the case of a group action".
-/

noncomputable section

namespace Lightlike.Gauge.BRST

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  {A : Type*} [CommRing A] [Algebra R A]

/-- The antighost wedge `e_k ∧ (·)` on `Λ𝔤 ⊗ A`. -/
def antiWedge (k : Fin n) (ν : Finset (Fin n) → A) : Finset (Fin n) → A := ghostWedge k ν

/-- The antighost contraction `ι^j` with the dual basis vector `c^j` on `Λ𝔤 ⊗ A`. -/
def antiIota (j : Fin n) (ν : Finset (Fin n) → A) : Finset (Fin n) → A := ghostIota j ν

/-- **The action of `𝔤` on `Λ𝔤 ⊗ A`**: `e_i · (e_S ⊗ f) = ad(e_i)(e_S) ⊗ f + e_S ⊗ {φ_i, f}`, with
`ad(e_i) = Σ_{j,k} f_{ij}^k e_k ∧ ι^j` the derivation extending `e_j ↦ [e_i, e_j]`. -/
def brstAction (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A) (i : Fin n)
    (ν : Finset (Fin n) → A) (S : Finset (Fin n)) : A :=
  ∑ j, ∑ k, structConst b i j k • antiWedge k (antiIota j ν) S + br (μ (b i)) (ν S)

/-- **The Koszul differential** in the antighosts: `(δ_K ω)_{T,S} = Σ_{i ∉ S} ε(S, i) φ_i ω_{T, S ∪ {i}}`. -/
def brstKoszul (b : Module.Basis (Fin n) R L) (μ : L →ₗ[R] A) (ω : Finset (Fin n) → Finset (Fin n) → A)
    (T S : Finset (Fin n)) : A :=
  ∑ i ∈ Sᶜ, ghostSign S i • (μ (b i) * ω T (insert i S))

/-- **The BRST differential** `D = (-1)^c δ_K + δ_CE` on `K^{c,b} = Λ^c 𝔤* ⊗ Λ^b 𝔤 ⊗ A`, `c = #T`. -/
def brstD (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A)
    (ω : Finset (Fin n) → Finset (Fin n) → A) (T : Finset (Fin n)) : Finset (Fin n) → A :=
  (-1 : ℤ) ^ T.card • brstKoszul b μ ω T + ceD b (brstAction b br μ) ω T

/-- **`D² = 0`** for the BRST differential of a Hamiltonian action with equivariant moment map, on a Poisson algebra. -/
theorem brstD_brstD (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A)
    (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h)
    (hjac : ∀ f g h : A, br f (br g h) = br (br f g) h + br g (br f h))
    (μ : L →ₗ[R] A) (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)
    (ω : Finset (Fin n) → Finset (Fin n) → A) :
    brstD b br μ (brstD b br μ ω) = 0 := by
  sorry

end Lightlike.Gauge.BRST

end
