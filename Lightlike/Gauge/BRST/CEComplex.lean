import Lightlike.Gauge.BRST.GhostOperators

/-!
# The Chevalley–Eilenberg differential squares to zero

In the ring of `R`-linear endomorphisms of `Λ𝔤* ⊗ N`, `d = Σ_i c^i ρ_i - Σ_i Σ_{j<k} f_{jk}^i c^j c^k ι_i` (`ceOp`).
With the Lie derivatives `L_m = ρ_m + θ_m`, `θ_m = -Σ_{k,i} f_{mk}^i c^k ι_i` (`lieDer`):
* Cartan's formula `ι_m d + d ι_m = L_m` (`iotaL_ceOp_add`);
* `[L_m, ι_p] = Σ_q f_{mp}^q ι_q` (`lieDer_lie_iotaL`);
* `[L_m, L_l] = Σ_q f_{ml}^q L_q` (`lieDer_lie_lieDer`), from the Jacobi identity, as both sides vanish in degree `0`
  modulo the representation property and have the same brackets with every `ι_p`;
* `[L_m, d] = 0` (`lieDer_lie_ceOp`) and `d² = 0` (`ceOp_mul_self`), each because it raises the degree and
  (anti)commutes with every `ι_p` (`eq_zero_of_iotaL_mul`).
This is the proof of `d² = 0` by Cartan's formula (as in Tau Ceti's `ChevalleyEilenberg.lean` for alternating maps).
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset

section Body

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  (b : Module.Basis (Fin n) R L)

theorem lie_basis (i j : Fin n) : ⁅b i, b j⁆ = ∑ k, structConst b i j k • b k := (b.sum_repr _).symm

theorem structConst_self (i k : Fin n) : structConst b i i k = 0 := by simp [structConst]

theorem structConst_swap (i j k : Fin n) : structConst b j i k = -structConst b i j k := by
  simp only [structConst, ← lie_skew (b j) (b i), map_neg, Finsupp.neg_apply]

theorem structConst_jacobi (i j k r : Fin n) :
    ∑ l, structConst b j k l * structConst b i l r =
      ∑ l, structConst b i j l * structConst b l k r + ∑ l, structConst b i k l * structConst b j l r := by
  have h := congrArg (fun x => b.repr x r) (leibniz_lie (b i) (b j) (b k))
  rw [lie_basis b j k, lie_basis b i j, lie_basis b i k] at h
  simp only [lie_sum, sum_lie, lie_smul, smul_lie, map_add, map_sum, map_smul, Finsupp.add_apply,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [structConst] using h

theorem sum_Ioi_eq {M : Type*} [AddCommMonoid M] (j : Fin n) (g : Fin n → M) :
    ∑ k ∈ Ioi j, g k = ∑ k, if j < k then g k else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext k; simp

theorem sum_lt_eq_left {M : Type*} [AddCommMonoid M] (m : Fin n) (G : Fin n → Fin n → M) :
    ∑ j, ∑ k, (if j < k then (if j = m then G j k else 0) else 0) = ∑ k, if m < k then G m k else 0 := by
  rw [Finset.sum_eq_single m (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [hj]) (by simp)]
  simp

theorem sum_lt_eq_right {M : Type*} [AddCommMonoid M] (m : Fin n) (G : Fin n → Fin n → M) :
    ∑ j, ∑ k, (if j < k then (if k = m then G j k else 0) else 0) = ∑ j, if j < m then G j m else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single m (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem sum_split_at {M : Type*} [AddCommGroup M] (m : Fin n) (g : Fin n → M) (hg : g m = 0) :
    ∑ k, g k = (∑ k, if m < k then g k else 0) + ∑ k, if k < m then g k else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy m k with h | rfl | h
  · simp [h, h.not_gt]
  · simp [hg]
  · simp [h, h.not_gt]

variable {N : Type*} [AddCommGroup N] [Module R N]

local notation "𝔼" => Module.End R (Finset (Fin n) → N)

theorem negSmul (r : R) (X : 𝔼) : (-r) • X = -(r • X) := neg_smul r X

theorem subSmul (r s : R) (X : 𝔼) : (r - s) • X = r • X - s • X := sub_smul r s X

theorem smulSub (r : R) (X Y : 𝔼) : r • (X - Y) = r • X - r • Y := smul_sub r X Y

theorem smulAdd (r : R) (X Y : 𝔼) : r • (X + Y) = r • X + r • Y := smul_add r X Y

/-- The coadjoint part `θ_m = -Σ_{k,i} f_{mk}^i c^k ι_i` of the Lie derivative. -/
def thetaL (m : Fin n) : 𝔼 := ∑ k, ∑ i, (-structConst b m k i) • (wedgeL k * iotaL i)

/-- The Chevalley–Eilenberg differential as an endomorphism. -/
def ceOp (ρ : Fin n → N →ₗ[R] N) : 𝔼 :=
  ∑ i, wedgeL i * pointL (ρ i) - ∑ i, ∑ j, ∑ k ∈ Ioi j, structConst b j k i • (wedgeL j * (wedgeL k * iotaL i))

/-- The Lie derivative `L_m = ρ_m + θ_m`. -/
def lieDer (ρ : Fin n → N →ₗ[R] N) (m : Fin n) : 𝔼 := pointL (ρ m) + thetaL b m

theorem ceD_eq (ρ : Fin n → N →ₗ[R] N) (ω : Finset (Fin n) → N) :
    ceD b (fun i m => ρ i m) ω = ceOp b ρ ω := by
  funext T
  simp only [ceD, ceOp, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, wedgeL_apply, iotaL_apply]
  rfl

theorem iotaL_wedge_iota_sub (k i p : Fin n) :
    iotaL p * (wedgeL k * iotaL i) - wedgeL k * iotaL i * iotaL p = (if k = p then iotaL i else 0 : 𝔼) := by
  have h1 := wedgeL_mul_iotaL_add (R := R) (N := N) k p
  have h2 : (iotaL i * iotaL p + iotaL p * iotaL i : 𝔼) = 0 := by rw [iotaL_mul_iotaL i p]; abel
  have : (iotaL p * (wedgeL k * iotaL i) - wedgeL k * iotaL i * iotaL p : 𝔼) =
      (wedgeL k * iotaL p + iotaL p * wedgeL k) * iotaL i - wedgeL k * (iotaL i * iotaL p + iotaL p * iotaL i) := by
    noncomm_ring
  rw [this, h1, h2]; split_ifs <;> simp

theorem thetaL_lie_iotaL (m p : Fin n) :
    (thetaL b m * iotaL p - iotaL p * thetaL b m : 𝔼) = ∑ q, structConst b m p q • (iotaL q : 𝔼) := by
  have : (thetaL b m * iotaL p - iotaL p * thetaL b m : 𝔼) =
      ∑ k, ∑ i, structConst b m k i • (iotaL p * (wedgeL k * iotaL i) - wedgeL k * iotaL i * iotaL p : 𝔼) := by
    rw [thetaL, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, negSmul, negSmul, smul_sub]; abel
  rw [this]
  simp only [iotaL_wedge_iota_sub, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  simp

theorem lieDer_lie_iotaL (ρ : Fin n → N →ₗ[R] N) (m p : Fin n) :
    (lieDer b ρ m * iotaL p - iotaL p * lieDer b ρ m : 𝔼) = ∑ q, structConst b m p q • (iotaL q : 𝔼) := by
  rw [← thetaL_lie_iotaL, lieDer, add_mul, mul_add, pointL_mul_iotaL]; abel

theorem iotaL_wedge_point_add (m i : Fin n) (P : N →ₗ[R] N) :
    iotaL m * (wedgeL i * pointL P) + wedgeL i * pointL P * iotaL m = (if i = m then pointL P else 0 : 𝔼) := by
  have h1 := wedgeL_mul_iotaL_add (R := R) (N := N) i m
  have h2 := pointL_mul_iotaL (n := n) P m
  rw [mul_assoc (wedgeL i) (pointL P) (iotaL m), h2, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm, h1]
  split_ifs <;> simp

theorem iotaL_wedge_wedge_iota_add (m j k i : Fin n) :
    iotaL m * (wedgeL j * (wedgeL k * iotaL i)) + wedgeL j * (wedgeL k * iotaL i) * iotaL m =
      ((if j = m then wedgeL k * iotaL i else 0) - (if k = m then wedgeL j * iotaL i else 0) : 𝔼) := by
  have h1 := wedgeL_mul_iotaL_add (R := R) (N := N) j m
  have h2 := wedgeL_mul_iotaL_add (R := R) (N := N) k m
  have h3 : (iotaL m * iotaL i + iotaL i * iotaL m : 𝔼) = 0 := by rw [iotaL_mul_iotaL m i]; abel
  have : (iotaL m * (wedgeL j * (wedgeL k * iotaL i)) + wedgeL j * (wedgeL k * iotaL i) * iotaL m : 𝔼) =
      (wedgeL j * iotaL m + iotaL m * wedgeL j) * (wedgeL k * iotaL i) -
        wedgeL j * (wedgeL k * iotaL m + iotaL m * wedgeL k) * iotaL i +
        wedgeL j * wedgeL k * (iotaL m * iotaL i + iotaL i * iotaL m) := by
    noncomm_ring
  rw [this, h1, h2, h3, mul_zero, add_zero]
  split_ifs <;> simp

/-- **Cartan's formula** `ι_m d + d ι_m = L_m`. -/
theorem iotaL_ceOp_add (ρ : Fin n → N →ₗ[R] N) (m : Fin n) :
    iotaL m * ceOp b ρ + ceOp b ρ * iotaL m = lieDer b ρ m := by
  have hA : ∑ i, (iotaL m * (wedgeL i * pointL (ρ i)) + wedgeL i * pointL (ρ i) * iotaL m : 𝔼) = pointL (ρ m) := by
    simp only [iotaL_wedge_point_add]; simp
  have hB : ∑ i, ∑ j, ∑ k ∈ Ioi j, structConst b j k i •
      (iotaL m * (wedgeL j * (wedgeL k * iotaL i)) + wedgeL j * (wedgeL k * iotaL i) * iotaL m : 𝔼) =
      ∑ k, ∑ i, structConst b m k i • (wedgeL k * iotaL i : 𝔼) := by
    have key : ∀ i, ∑ j, ∑ k, (if j < k then structConst b j k i •
        ((if j = m then wedgeL k * iotaL i else 0) - (if k = m then wedgeL j * iotaL i else 0) : 𝔼) else 0) =
        ∑ k, structConst b m k i • (wedgeL k * iotaL i : 𝔼) := by
      intro i
      have e : ∀ j k, (if j < k then structConst b j k i •
          ((if j = m then wedgeL k * iotaL i else 0) - (if k = m then wedgeL j * iotaL i else 0) : 𝔼) else 0) =
          (if j < k then (if j = m then structConst b j k i • (wedgeL k * iotaL i : 𝔼) else 0) else 0) -
            (if j < k then (if k = m then structConst b j k i • (wedgeL j * iotaL i : 𝔼) else 0) else 0) := by
        intro j k
        split_ifs <;> simp [smul_sub]
      simp only [e, Finset.sum_sub_distrib, sum_lt_eq_left, sum_lt_eq_right]
      have hs := sum_split_at m (fun k => structConst b m k i • (wedgeL k * iotaL i : 𝔼))
        (by simp [structConst_self])
      rw [hs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [structConst_swap b m j i, negSmul, neg_neg]
      · simp
    simp only [iotaL_wedge_wedge_iota_add, sum_Ioi_eq, key]
    exact Finset.sum_comm
  have : iotaL m * ceOp b ρ + ceOp b ρ * iotaL m =
      ∑ i, (iotaL m * (wedgeL i * pointL (ρ i)) + wedgeL i * pointL (ρ i) * iotaL m : 𝔼) -
        ∑ i, ∑ j, ∑ k ∈ Ioi j, structConst b j k i •
          (iotaL m * (wedgeL j * (wedgeL k * iotaL i)) + wedgeL j * (wedgeL k * iotaL i) * iotaL m : 𝔼) := by
    simp only [ceOp, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      Finset.sum_add_distrib]
    abel
  rw [this, hA, hB, lieDer, thetaL, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [← Finset.sum_neg_distrib, negSmul]

theorem wedgeL_mul_apply_empty (i : Fin n) (X : 𝔼) (ω : Finset (Fin n) → N) : ((wedgeL i * X : 𝔼) ω) ∅ = 0 := by
  simp [ghostWedge]

theorem thetaL_apply_empty (m : Fin n) (ω : Finset (Fin n) → N) : thetaL b m ω ∅ = 0 := by
  simp only [thetaL, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    wedgeL_mul_apply_empty, smul_zero, Finset.sum_const_zero]

theorem ceOp_apply_empty (ρ : Fin n → N →ₗ[R] N) (ω : Finset (Fin n) → N) : ceOp b ρ ω ∅ = 0 := by
  simp only [ceOp, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, wedgeL_mul_apply_empty, smul_zero, Finset.sum_const_zero, sub_zero]

theorem lieDer_apply_empty (ρ : Fin n → N →ₗ[R] N) (m : Fin n) (ω : Finset (Fin n) → N) :
    lieDer b ρ m ω ∅ = ρ m (ω ∅) := by
  simp [lieDer, thetaL_apply_empty]

theorem sum_smul_sum_smul (a : Fin n → R) (B : Fin n → Fin n → R) (X : Fin n → 𝔼) :
    ∑ q, a q • ∑ r, B q r • X r = ∑ r, (∑ q, a q * B q r) • X r := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

theorem mul_sum_smul_sub (A : 𝔼) (a : Fin n → R) (X : Fin n → 𝔼) :
    A * (∑ q, a q • X q) - (∑ q, a q • X q) * A = ∑ q, a q • (A * X q - X q * A) := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]

section Rep

variable {ρ : Fin n → N →ₗ[R] N} (hρ : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, structConst b i j k • ρ k)
include hρ

/-- **`[L_m, L_l] = Σ_q f_{ml}^q L_q`.** -/
theorem lieDer_lie_lieDer (m l : Fin n) :
    lieDer b ρ m * lieDer b ρ l - lieDer b ρ l * lieDer b ρ m = ∑ q, structConst b m l q • lieDer b ρ q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_iotaL_mul _ 1 (fun ω => ?_) (fun p => ?_)
  · have h := LinearMap.congr_fun (hρ m l) (ω ∅)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, lieDer_apply_empty, h, sub_self]
  · rw [one_smul]; symm; rw [← sub_eq_zero]
    have hL := lieDer_lie_iotaL b ρ
    have e : ∀ A B I : 𝔼, (A * B - B * A) * I - I * (A * B - B * A) =
        A * (B * I - I * B) - (B * I - I * B) * A - (B * (A * I - I * A) - (A * I - I * A) * B) := by
      intro A B I; simp only [mul_sub, sub_mul, mul_assoc]; abel
    have e2 : ∀ (X Y I : 𝔼), (X - Y) * I - I * (X - Y) = (X * I - I * X) - (Y * I - I * Y) := by
      intro X Y I; simp only [mul_sub, sub_mul]; abel
    have hs : (∑ q, structConst b m l q • lieDer b ρ q) * iotaL p - iotaL p * ∑ q, structConst b m l q • lieDer b ρ q
        = ∑ q, structConst b m l q • ∑ r, structConst b q p r • (iotaL r : 𝔼) := by
      simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib,
        ← smulSub, hL]
    rw [e2, e, hL m p, hL l p, mul_sum_smul_sub, mul_sum_smul_sub, hs]
    simp only [hL, sum_smul_sum_smul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← subSmul, ← subSmul, structConst_jacobi b m l p r,
      show ∀ a c : R, a + c - c - a = 0 from fun a c => by ring, zero_smul]

/-- **`[L_m, d] = 0`.** -/
theorem lieDer_lie_ceOp (m : Fin n) : lieDer b ρ m * ceOp b ρ - ceOp b ρ * lieDer b ρ m = 0 := by
  refine eq_zero_of_iotaL_mul _ (-1) (fun ω => ?_) (fun l => ?_)
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, lieDer_apply_empty, ceOp_apply_empty,
      map_zero, sub_zero]
  · rw [negSmul, one_smul, ← sub_eq_zero, sub_neg_eq_add]
    have f1 : ∀ L I d : 𝔼, I * (L * d - d * L) + (L * d - d * L) * I =
        (L * (I * d + d * I) - (I * d + d * I) * L) - ((L * I - I * L) * d + d * (L * I - I * L)) := by
      intro L I d; simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]; abel
    rw [f1, iotaL_ceOp_add, lieDer_lie_lieDer b hρ, lieDer_lie_iotaL]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib,
      ← smulAdd, iotaL_ceOp_add, sub_self]

/-- **`d² = 0`** for a representation `ρ`. -/
theorem ceOp_mul_self : ceOp b ρ * ceOp b ρ = 0 := by
  refine eq_zero_of_iotaL_mul _ 1 (fun ω => ?_) (fun m => ?_)
  · simp only [Module.End.mul_apply, ceOp_apply_empty]
  · rw [one_smul, ← sub_eq_zero]
    have f2 : ∀ I d : 𝔼, I * (d * d) - d * d * I = (I * d + d * I) * d - d * (I * d + d * I) := by
      intro I d; simp only [mul_add, add_mul, mul_assoc]; abel
    rw [f2, iotaL_ceOp_add, lieDer_lie_ceOp b hρ]

end Rep

end Body

section Final

variable {R : Type*} [CommRing R] {n : ℕ}

variable {N : Type*} [AddCommGroup N]

variable {L : Type*} [LieRing L] [LieAlgebra R L]

variable [Module R N]

/-- **`d² = 0`** for the Chevalley–Eilenberg complex `Λ𝔤* ⊗ N` of every `L`-module `N`. -/
theorem ceD_ceD (b : Module.Basis (Fin n) R L) [LieRingModule L N] [LieModule R L N]
    (ω : Finset (Fin n) → N) :
    ceD b (fun i m => ⁅b i, m⁆) (ceD b (fun i m => ⁅b i, m⁆) ω) = 0 := by
  set ρ : Fin n → N →ₗ[R] N := fun i => LieModule.toEnd R L N (b i) with hρdef
  have hρ : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, structConst b i j k • ρ k := by
    intro i j
    refine LinearMap.ext fun m => ?_
    simp only [hρdef, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply]
    rw [← lie_lie, lie_basis, sum_lie]
    simp only [smul_lie]
  have e : ∀ ω, ceD b (fun i m => ⁅b i, m⁆) ω = ceOp b ρ ω := fun ω => ceD_eq b ρ ω
  rw [e, e, ← Module.End.mul_apply, ceOp_mul_self b hρ]
  rfl

end Final

end Lightlike.Gauge.BRST

end
