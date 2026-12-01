import Mathlib
import Lightlike.Geometry.HeatKernel.FourthJetContract

/-!
# The contracted second jet of the Laplacian of the world function, in the jet invariants

Pure algebra over a jet `(H, D, E)` of a coordinate metric at a point: `H = g(p)⁻¹`, `D_{abc} = ∂_a g_{bc}(p)`,
`E_{abcd} = ∂_a ∂_b g_{cd}(p)`, with the third derivatives `T_{xyz} = D_{xyz} + D_{yzx} + D_{zxy}` of the world function
(`thirdJet`) and its fourth derivatives `S4`.
- `Lightlike.xjetY H D E T S4 a b` is the explicit form of `-∂_a ∂_b Δs(p)`: the Christoffel form of the Laplacian
  differentiated twice and evaluated with `∂s(p) = 0` and `∂²s(p) = 2 g(p)`.
- `Lightlike.sum_xjetY` gives its contraction with `H^{ab}` in the jet invariants `A₁, A₂, Q₁, …, Q₅`
  (`Lightlike.jetQ1` …), given the full contraction `T4 = H^{ab} H^{cd} S4_{abcd}` (`Lightlike.sum_T4_alg`).

The result is `Σ H^{ab} ∂_a ∂_b Δs(p) = -4/3 A₁ + 4/3 A₂ + Q₁ - 1/3 Q₂ + 4/3 Q₃ - 4/3 Q₄ - 2/3 Q₅ = 4/3 R(p)`
(`Lightlike.scalarCurvature_eq_jetInv`). This is the L-h2b layer of `u₁(x, x) = R(x)/6`.

Each atom of `xjetY`, contracted with `H^{ab}`, is identified with its invariants by reindexing (`xcontr_*`, generated
by the same method as `Lightlike.sum_T4_alg`).

Numerical evidence (not proof): the identity, checked in floating point for random jets in dimensions 2, 3 and 4.

## References

* I. G. Avramidi, *Lectures in Quantum Gravity* (arXiv:2412.08690v3), §4.2.5, (4.79)–(4.98): the coincidence limit
  `[A₁] = R/6` of the first heat-kernel coefficient.
-/

open Finset

noncomputable section

namespace Lightlike

variable {n : ℕ}

-- The generated per-monomial proofs end with a uniform `first | done | ring`; some monomials close earlier.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option hygiene false in
/-- Evaluate a reindexed monomial and normalize the symmetric arrays `H`, `D`. -/
local macro "xjet_normD" : tactic => `(tactic| (
  simp only [Function.comp_apply, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  all_goals rw [hHs, hDs]
  all_goals simp only [min_comm, max_comm]
  all_goals ring))

set_option hygiene false in
/-- Evaluate a reindexed monomial and normalize the symmetric arrays `H`, `E`. -/
local macro "xjet_normE" : tactic => `(tactic| (
  simp only [Function.comp_apply, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  all_goals rw [hHs, hEs]
  all_goals simp only [min_comm, max_comm]
  all_goals ring))

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_tr (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, H i j * D a j k * H k l * D b l i

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_trs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, H i j * D b j k * H k l * D a l i

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_trE (H : Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ i, ∑ j, H i j * E a b j i

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_dT (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x k * D a k l * H l y * T b x y

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_dTs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x k * D b k l * H l y * T a x y

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_dG (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x k * D a k l * H l y * (D x b y + D y b x - D b x y)

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_dGs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x k * D b k l * H l y * (D x a y + D y a x - D a x y)

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_dE (H : Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, H x y * (E a x b y + E a y b x - E a b x y)

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_dEs (H : Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, H x y * (E b x a y + E b y a x - E b a x y)

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_gD (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x y * H k l * (D x l y + D y l x - D l x y) * D a b k

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_gDs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x y * H k l * (D x l y + D y l x - D l x y) * D b a k

/-- An atom of `∂_a ∂_b Δs(p)` in the jet arrays. -/
def xatom_gT (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, ∑ k, ∑ l, H x y * H k l * (D x l y + D y l x - D l x y) * T a b k

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_tr (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) :
    ∑ a, ∑ b, H a b * xatom_tr H D a b = (1 : ℝ) * jetQ1 H D := by
  unfold xatom_tr
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ i, ∑ j, ∑ k, ∑ l, H i j * D a j k * H k l * D b l i) =
      ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H i j * D a j k * H k l * D b l i)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, sum_nest6 (fun a b i j k l => (1 : ℝ) * (H a b * H i j * D a j k * H k l * D b l i))]
  simp only [← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * D (y 0) (y 3) (y 4) * H (y 4) (y 5) * D (y 1) (y 5) (y 2) = jetQ1 H D := by
    refine sum_reindex _ _ ⟨![0, 1, 4, 3, 2, 5], ![0, 1, 4, 3, 2, 5], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_trs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) :
    ∑ a, ∑ b, H a b * xatom_trs H D a b = (1 : ℝ) * jetQ1 H D := by
  unfold xatom_trs
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ i, ∑ j, ∑ k, ∑ l, H i j * D b j k * H k l * D a l i) =
      ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H i j * D b j k * H k l * D a l i)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, sum_nest6 (fun a b i j k l => (1 : ℝ) * (H a b * H i j * D b j k * H k l * D a l i))]
  simp only [← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * D (y 1) (y 3) (y 4) * H (y 4) (y 5) * D (y 0) (y 5) (y 2) = jetQ1 H D := by
    refine sum_reindex _ _ ⟨![0, 1, 2, 5, 4, 3], ![0, 1, 2, 5, 4, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_trE (H : Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (hE1 : ∀ a b c d, E a b c d = E b a c d) (hE2 : ∀ a b c d, E a b c d = E a b d c) :
    ∑ a, ∑ b, H a b * xatom_trE H E a b = (1 : ℝ) * jetA1 H E := by
  unfold xatom_trE
  have hHs := symm_fun2 hH
  have hEs := symm_fun4 hE1 hE2
  have e1 : ∑ a, ∑ b, H a b * (∑ i, ∑ j, H i j * E a b j i) =
      ∑ a, ∑ b, ∑ i, ∑ j, ((1 : ℝ) * (H a b * H i j * E a b j i)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, sum_nest4 (fun a b i j => (1 : ℝ) * (H a b * H i j * E a b j i))]
  simp only [← Finset.mul_sum]
  have h0 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 0) (y 1) (y 3) (y 2) = jetA1 H E := by
    refine sum_reindex _ _ ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normE
  rw [h0]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_dT (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) (hT : ∀ x y z, T x y z = D x y z + D y z x + D z x y) :
    ∑ a, ∑ b, H a b * xatom_dT H D T a b = (1 : ℝ) * jetQ1 H D + (2 : ℝ) * jetQ5 H D := by
  unfold xatom_dT
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x k * D a k l * H l y * T b x y) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x k * D a k l * H l y * D b x y) + (1 : ℝ) * (H a b * H x k * D a k l * H l y * D x y b) + (1 : ℝ) * (H a b * H x k * D a k l * H l y * D y b x)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hT]; ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x k * D a k l * H l y * D b x y) + (1 : ℝ) * (H a b * H x k * D a k l * H l y * D x y b) + (1 : ℝ) * (H a b * H x k * D a k l * H l y * D y b x))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 0) (y 4) (y 5) * H (y 5) (y 3) * D (y 1) (y 2) (y 3) = jetQ1 H D := by
    refine sum_reindex _ _ ⟨![0, 1, 4, 5, 3, 2], ![0, 1, 5, 4, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 0) (y 4) (y 5) * H (y 5) (y 3) * D (y 2) (y 3) (y 1) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![0, 4, 3, 5, 1, 2], ![0, 4, 5, 2, 1, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 0) (y 4) (y 5) * H (y 5) (y 3) * D (y 3) (y 1) (y 2) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![0, 4, 5, 3, 2, 1], ![0, 5, 4, 3, 1, 2], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_dTs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) (hT : ∀ x y z, T x y z = D x y z + D y z x + D z x y) :
    ∑ a, ∑ b, H a b * xatom_dTs H D T a b = (1 : ℝ) * jetQ1 H D + (2 : ℝ) * jetQ5 H D := by
  unfold xatom_dTs
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x k * D b k l * H l y * T a x y) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x k * D b k l * H l y * D a x y) + (1 : ℝ) * (H a b * H x k * D b k l * H l y * D x y a) + (1 : ℝ) * (H a b * H x k * D b k l * H l y * D y a x)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hT]; ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x k * D b k l * H l y * D a x y) + (1 : ℝ) * (H a b * H x k * D b k l * H l y * D x y a) + (1 : ℝ) * (H a b * H x k * D b k l * H l y * D y a x))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 1) (y 4) (y 5) * H (y 5) (y 3) * D (y 0) (y 2) (y 3) = jetQ1 H D := by
    refine sum_reindex _ _ ⟨![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 1) (y 4) (y 5) * H (y 5) (y 3) * D (y 2) (y 3) (y 0) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![1, 3, 0, 2, 4, 5], ![2, 0, 3, 1, 4, 5], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 1) (y 4) (y 5) * H (y 5) (y 3) * D (y 3) (y 0) (y 2) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![1, 3, 2, 0, 5, 4], ![3, 0, 2, 1, 5, 4], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_dG (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) :
    ∑ a, ∑ b, H a b * xatom_dG H D a b = (2 : ℝ) * jetQ5 H D + (-1 : ℝ) * jetQ1 H D := by
  unfold xatom_dG
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x k * D a k l * H l y * (D x b y + D y b x - D b x y)) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x k * D a k l * H l y * D x b y) + (1 : ℝ) * (H a b * H x k * D a k l * H l y * D y b x) + (-1 : ℝ) * (H a b * H x k * D a k l * H l y * D b x y)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x k * D a k l * H l y * D x b y) + (1 : ℝ) * (H a b * H x k * D a k l * H l y * D y b x) + (-1 : ℝ) * (H a b * H x k * D a k l * H l y * D b x y))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 0) (y 4) (y 5) * H (y 5) (y 3) * D (y 2) (y 1) (y 3) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![0, 4, 3, 5, 1, 2], ![0, 4, 5, 2, 1, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 0) (y 4) (y 5) * H (y 5) (y 3) * D (y 3) (y 1) (y 2) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![0, 4, 5, 3, 2, 1], ![0, 5, 4, 3, 1, 2], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 0) (y 4) (y 5) * H (y 5) (y 3) * D (y 1) (y 2) (y 3) = jetQ1 H D := by
    refine sum_reindex _ _ ⟨![0, 1, 4, 5, 3, 2], ![0, 1, 5, 4, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_dGs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) :
    ∑ a, ∑ b, H a b * xatom_dGs H D a b = (2 : ℝ) * jetQ5 H D + (-1 : ℝ) * jetQ1 H D := by
  unfold xatom_dGs
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x k * D b k l * H l y * (D x a y + D y a x - D a x y)) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x k * D b k l * H l y * D x a y) + (1 : ℝ) * (H a b * H x k * D b k l * H l y * D y a x) + (-1 : ℝ) * (H a b * H x k * D b k l * H l y * D a x y)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x k * D b k l * H l y * D x a y) + (1 : ℝ) * (H a b * H x k * D b k l * H l y * D y a x) + (-1 : ℝ) * (H a b * H x k * D b k l * H l y * D a x y))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 1) (y 4) (y 5) * H (y 5) (y 3) * D (y 2) (y 0) (y 3) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![1, 3, 0, 2, 4, 5], ![2, 0, 3, 1, 4, 5], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 1) (y 4) (y 5) * H (y 5) (y 3) * D (y 3) (y 0) (y 2) = jetQ5 H D := by
    refine sum_reindex _ _ ⟨![1, 3, 2, 0, 5, 4], ![3, 0, 2, 1, 5, 4], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 4) * D (y 1) (y 4) (y 5) * H (y 5) (y 3) * D (y 0) (y 2) (y 3) = jetQ1 H D := by
    refine sum_reindex _ _ ⟨![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_dE (H : Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (hE1 : ∀ a b c d, E a b c d = E b a c d) (hE2 : ∀ a b c d, E a b c d = E a b d c) :
    ∑ a, ∑ b, H a b * xatom_dE H E a b = (2 : ℝ) * jetA2 H E + (-1 : ℝ) * jetA1 H E := by
  unfold xatom_dE
  have hHs := symm_fun2 hH
  have hEs := symm_fun4 hE1 hE2
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, H x y * (E a x b y + E a y b x - E a b x y)) =
      ∑ a, ∑ b, ∑ x, ∑ y, ((1 : ℝ) * (H a b * H x y * E a x b y) + (1 : ℝ) * (H a b * H x y * E a y b x) + (-1 : ℝ) * (H a b * H x y * E a b x y)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e1, sum_nest4 (fun a b x y => (1 : ℝ) * (H a b * H x y * E a x b y) + (1 : ℝ) * (H a b * H x y * E a y b x) + (-1 : ℝ) * (H a b * H x y * E a b x y))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 0) (y 2) (y 1) (y 3) = jetA2 H E := by
    refine sum_reindex _ _ ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ fun y => ?_
    xjet_normE
  have h1 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 0) (y 3) (y 1) (y 2) = jetA2 H E := by
    refine sum_reindex _ _ ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩ fun y => ?_
    xjet_normE
  have h2 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 0) (y 1) (y 2) (y 3) = jetA1 H E := rfl
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_dEs (H : Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (hE1 : ∀ a b c d, E a b c d = E b a c d) (hE2 : ∀ a b c d, E a b c d = E a b d c) :
    ∑ a, ∑ b, H a b * xatom_dEs H E a b = (2 : ℝ) * jetA2 H E + (-1 : ℝ) * jetA1 H E := by
  unfold xatom_dEs
  have hHs := symm_fun2 hH
  have hEs := symm_fun4 hE1 hE2
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, H x y * (E b x a y + E b y a x - E b a x y)) =
      ∑ a, ∑ b, ∑ x, ∑ y, ((1 : ℝ) * (H a b * H x y * E b x a y) + (1 : ℝ) * (H a b * H x y * E b y a x) + (-1 : ℝ) * (H a b * H x y * E b a x y)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e1, sum_nest4 (fun a b x y => (1 : ℝ) * (H a b * H x y * E b x a y) + (1 : ℝ) * (H a b * H x y * E b y a x) + (-1 : ℝ) * (H a b * H x y * E b a x y))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 1) (y 2) (y 0) (y 3) = jetA2 H E := by
    refine sum_reindex _ _ ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ fun y => ?_
    xjet_normE
  have h1 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 1) (y 3) (y 0) (y 2) = jetA2 H E := by
    refine sum_reindex _ _ ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩ fun y => ?_
    xjet_normE
  have h2 : ∑ y : Fin 4 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * E (y 1) (y 0) (y 2) (y 3) = jetA1 H E := by
    refine sum_reindex _ _ ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normE
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_gD (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) :
    ∑ a, ∑ b, H a b * xatom_gD H D a b = (2 : ℝ) * jetQ4 H D + (-1 : ℝ) * jetQ3 H D := by
  unfold xatom_gD
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x y * H k l * (D x l y + D y l x - D l x y) * D a b k) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x y * H k l * D x l y * D a b k) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D a b k) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D a b k)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x y * H k l * D x l y * D a b k) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D a b k) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D a b k))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 2) (y 5) (y 3) * D (y 0) (y 1) (y 4) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 3) (y 5) (y 2) * D (y 0) (y 1) (y 4) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 5, 4, 0, 1], ![4, 5, 0, 1, 3, 2], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 5) (y 2) (y 3) * D (y 0) (y 1) (y 4) = jetQ3 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_gDs (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) :
    ∑ a, ∑ b, H a b * xatom_gDs H D a b = (2 : ℝ) * jetQ4 H D + (-1 : ℝ) * jetQ3 H D := by
  unfold xatom_gDs
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x y * H k l * (D x l y + D y l x - D l x y) * D b a k) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x y * H k l * D x l y * D b a k) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D b a k) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D b a k)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x y * H k l * D x l y * D b a k) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D b a k) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D b a k))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 2) (y 5) (y 3) * D (y 1) (y 0) (y 4) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![3, 2, 4, 5, 0, 1], ![4, 5, 1, 0, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 3) (y 5) (y 2) * D (y 1) (y 0) (y 4) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![3, 2, 5, 4, 0, 1], ![4, 5, 1, 0, 3, 2], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 5) (y 2) (y 3) * D (y 1) (y 0) (y 4) = jetQ3 H D := by
    refine sum_reindex _ _ ⟨![3, 2, 4, 5, 0, 1], ![4, 5, 1, 0, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2]
  first | done | ring

/-- A term of `Σ H^{ab} ∂_a ∂_b Δs(p)` in the jet invariants. -/
lemma xcontr_gT (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ)
    (hH : ∀ i j, H i j = H j i) (hD : ∀ a b c, D a b c = D a c b) (hT : ∀ x y z, T x y z = D x y z + D y z x + D z x y) :
    ∑ a, ∑ b, H a b * xatom_gT H D T a b = (4 : ℝ) * jetQ4 H D + (-1 : ℝ) * jetQ2 H D := by
  unfold xatom_gT
  have hHs := symm_fun2 hH
  have hDs := symm_fun3 hD
  have e1 : ∑ a, ∑ b, H a b * (∑ x, ∑ y, ∑ k, ∑ l, H x y * H k l * (D x l y + D y l x - D l x y) * T a b k) =
      ∑ a, ∑ b, ∑ x, ∑ y, ∑ k, ∑ l, ((1 : ℝ) * (H a b * H x y * H k l * D x l y * D a b k) + (1 : ℝ) * (H a b * H x y * H k l * D x l y * D b k a) + (1 : ℝ) * (H a b * H x y * H k l * D x l y * D k a b) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D a b k) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D b k a) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D k a b) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D a b k) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D b k a) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D k a b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hT]; ring
  rw [e1, sum_nest6 (fun a b x y k l => (1 : ℝ) * (H a b * H x y * H k l * D x l y * D a b k) + (1 : ℝ) * (H a b * H x y * H k l * D x l y * D b k a) + (1 : ℝ) * (H a b * H x y * H k l * D x l y * D k a b) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D a b k) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D b k a) + (1 : ℝ) * (H a b * H x y * H k l * D y l x * D k a b) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D a b k) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D b k a) + (-1 : ℝ) * (H a b * H x y * H k l * D l x y * D k a b))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 2) (y 5) (y 3) * D (y 0) (y 1) (y 4) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h1 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 2) (y 5) (y 3) * D (y 1) (y 4) (y 0) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![3, 2, 4, 5, 0, 1], ![4, 5, 1, 0, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h2 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 2) (y 5) (y 3) * D (y 4) (y 0) (y 1) = jetQ3 H D := by
    refine sum_reindex _ _ ⟨![4, 5, 2, 3, 1, 0], ![5, 4, 2, 3, 0, 1], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h3 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 3) (y 5) (y 2) * D (y 0) (y 1) (y 4) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 5, 4, 0, 1], ![4, 5, 0, 1, 3, 2], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h4 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 3) (y 5) (y 2) * D (y 1) (y 4) (y 0) = jetQ4 H D := by
    refine sum_reindex _ _ ⟨![3, 2, 5, 4, 0, 1], ![4, 5, 1, 0, 3, 2], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h5 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 3) (y 5) (y 2) * D (y 4) (y 0) (y 1) = jetQ3 H D := by
    refine sum_reindex _ _ ⟨![4, 5, 3, 2, 1, 0], ![5, 4, 3, 2, 0, 1], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h6 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 5) (y 2) (y 3) * D (y 0) (y 1) (y 4) = jetQ3 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h7 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 5) (y 2) (y 3) * D (y 1) (y 4) (y 0) = jetQ3 H D := by
    refine sum_reindex _ _ ⟨![3, 2, 4, 5, 0, 1], ![4, 5, 1, 0, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  have h8 : ∑ y : Fin 6 → Fin n, H (y 0) (y 1) * H (y 2) (y 3) * H (y 4) (y 5) * D (y 5) (y 2) (y 3) * D (y 4) (y 0) (y 1) = jetQ2 H D := by
    refine sum_reindex _ _ ⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ fun y => ?_
    xjet_normD
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  first | done | ring

/-- The fourth-jet atom of `∂_a ∂_b Δs(p)`. -/
def xatom_S4 (H : Fin n → Fin n → ℝ) (S4 : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ x, ∑ y, H x y * S4 a b x y

lemma xcontr_S4 (H : Fin n → Fin n → ℝ) (S4 : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, H a b * xatom_S4 H S4 a b = ∑ a, ∑ b, ∑ c, ∑ d, H a b * H c d * S4 a b c d := by
  unfold xatom_S4
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- **`-∂_a ∂_b Δs(p)` in the jet arrays.** -/
def xjetY (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (S4 : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  2 * xatom_tr H D a b + 2 * xatom_trs H D a b - 2 * xatom_trE H E a b - xatom_dT H D T a b - xatom_dTs H D T a b +
    xatom_S4 H S4 a b + xatom_dG H D a b + xatom_dGs H D a b - xatom_dE H E a b - xatom_dEs H E a b +
    xatom_gD H D a b + xatom_gDs H D a b - 1 / 2 * xatom_gT H D T a b

lemma sum2_smul (H X : Fin n → Fin n → ℝ) (c : ℝ) :
    ∑ a, ∑ b, H a b * (c * X a b) = c * ∑ a, ∑ b, H a b * X a b := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The contracted second jet of `Δs` at `p` in the jet invariants**:
`Σ H^{ab} (-∂_a ∂_b Δs(p)) = 4/3 A₁ - 4/3 A₂ - Q₁ + 1/3 Q₂ - 4/3 Q₃ + 4/3 Q₄ + 2/3 Q₅`, given the value of
`T4 = H^{ab} H^{cd} S4_{abcd}` from the order-four eikonal identity. -/
theorem sum_xjetY (H : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ) (E : Fin n → Fin n → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (S4 : Fin n → Fin n → Fin n → Fin n → ℝ) (hH : ∀ i j, H i j = H j i)
    (hD : ∀ a b c, D a b c = D a c b) (hE1 : ∀ a b c d, E a b c d = E b a c d)
    (hE2 : ∀ a b c d, E a b c d = E a b d c) (hT : ∀ x y z, T x y z = D x y z + D y z x + D z x y)
    (hT4 : ∑ a, ∑ b, ∑ c, ∑ d, H a b * H c d * S4 a b c d =
      4 / 3 * jetA1 H E + 8 / 3 * jetA2 H E - jetQ1 H D - 1 / 6 * jetQ2 H D + 2 / 3 * jetQ3 H D -
        2 / 3 * jetQ4 H D + 2 / 3 * jetQ5 H D) :
    ∑ a, ∑ b, H a b * xjetY H D E T S4 a b =
      4 / 3 * jetA1 H E - 4 / 3 * jetA2 H E - jetQ1 H D + 1 / 3 * jetQ2 H D - 4 / 3 * jetQ3 H D +
        4 / 3 * jetQ4 H D + 2 / 3 * jetQ5 H D := by
  simp only [xjetY, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum2_smul]
  rw [xcontr_tr H D hH hD, xcontr_trs H D hH hD, xcontr_trE H E hH hE1 hE2, xcontr_dT H D T hH hD hT,
    xcontr_dTs H D T hH hD hT, xcontr_S4, hT4, xcontr_dG H D hH hD, xcontr_dGs H D hH hD, xcontr_dE H E hH hE1 hE2,
    xcontr_dEs H E hH hE1 hE2, xcontr_gD H D hH hD, xcontr_gDs H D hH hD, xcontr_gT H D T hH hD hT]
  ring

end Lightlike
