import Mathlib

/-!
# The Chevalley–Eilenberg complex in a basis

A Lie algebra `L` over a commutative ring `R` with a basis `e_1, …, e_n`, structure constants `[e_i, e_j] = Σ_k f_{ij}^k e_k`
(`structConst`), and an `L`-module `N`. A cochain `ω ∈ Λ𝔤* ⊗ N` is written in the dual basis `c^1, …, c^n` (the ghosts)
as `ω = Σ_T c^T ⊗ ω_T`, `c^T = c^{t_1} ∧ ⋯ ∧ c^{t_m}` for `T = {t_1 < ⋯ < t_m}`; here it is the function `T ↦ ω_T`.
`c^i ∧ (·)` (`ghostWedge`) and the contraction `ι_i` with `e_i` (`ghostIota`) carry the sign
`ε(S, i) = (-1)^{#{s ∈ S | s < i}}` (`ghostSign`), so that `c^i ∧ c^S = ε(S, i) c^{S ∪ {i}}`.

The Chevalley–Eilenberg differential (`ceD`) is the derivation with `d m = Σ_i c^i ⊗ e_i · m` and
`d c^i = -½ Σ_{j,k} f_{jk}^i c^j ∧ c^k`:
`d = Σ_i c^i ∧ ρ(e_i) - Σ_i Σ_{j < k} f_{jk}^i c^j ∧ c^k ∧ ι_i`.
On a cochain of degree `p` it is the usual `(dω)(x_0, …, x_p) = Σ_a (-1)^a x_a · ω(…x̂_a…)
+ Σ_{a<b} (-1)^{a+b} ω([x_a, x_b], …x̂_a…x̂_b…)`.
`ceD` takes the action `ρ_i = e_i · (·)` as a family of maps, so that it applies to modules given by explicit formulas;
`ceD_ceD` is `d² = 0` for every `L`-module.

Source: J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to symplectic reduction* (1991), §3, (3.7), (3.8),
p. 15, and footnote 1 there (in the group case the differential is the Lie algebra coboundary operator).
-/

noncomputable section

namespace Lightlike.Gauge.BRST

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sign `ε(S, i) = (-1)^{#{s ∈ S | s < i}}`: `c^i ∧ c^S = ε(S, i) c^{S ∪ {i}}` for `i ∉ S`. -/
def ghostSign (S : Finset (Fin n)) (i : Fin n) : ℤ := (-1) ^ (S.filter (· < i)).card

variable {N : Type*} [AddCommGroup N]

/-- `c^i ∧ ω`. -/
def ghostWedge (i : Fin n) (ω : Finset (Fin n) → N) (T : Finset (Fin n)) : N :=
  if i ∈ T then ghostSign (T.erase i) i • ω (T.erase i) else 0

/-- The contraction `ι_i ω` with the basis vector `e_i`. -/
def ghostIota (i : Fin n) (ω : Finset (Fin n) → N) (T : Finset (Fin n)) : N :=
  if i ∈ T then 0 else ghostSign T i • ω (insert i T)

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The structure constants `[e_i, e_j] = Σ_k f_{ij}^k e_k`. -/
def structConst (b : Module.Basis (Fin n) R L) (i j k : Fin n) : R := b.repr ⁅b i, b j⁆ k

variable [Module R N]

/-- **The Chevalley–Eilenberg differential** for the action `ρ_i = e_i · (·)` on `N`:
`d = Σ_i c^i ∧ ρ_i - Σ_i Σ_{j < k} f_{jk}^i c^j ∧ c^k ∧ ι_i`. -/
def ceD (b : Module.Basis (Fin n) R L) (ρ : Fin n → N → N) (ω : Finset (Fin n) → N) (T : Finset (Fin n)) : N :=
  ∑ i, ghostWedge i (fun S => ρ i (ω S)) T -
    ∑ i, ∑ j, ∑ k ∈ Finset.Ioi j, structConst b j k i • ghostWedge j (ghostWedge k (ghostIota i ω)) T

/-- **`d² = 0`** for the Chevalley–Eilenberg complex `Λ𝔤* ⊗ N` of every `L`-module `N`. -/
theorem ceD_ceD (b : Module.Basis (Fin n) R L) [LieRingModule L N] [LieModule R L N]
    (ω : Finset (Fin n) → N) :
    ceD b (fun i m => ⁅b i, m⁆) (ceD b (fun i m => ⁅b i, m⁆) ω) = 0 := by
  sorry

end Lightlike.Gauge.BRST

end
