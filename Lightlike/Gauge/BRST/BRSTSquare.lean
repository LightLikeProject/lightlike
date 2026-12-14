import Lightlike.Gauge.BRST.CEComplex
import Lightlike.Gauge.BRST.BRSTComplex

/-!
# The BRST differential squares to zero

`D = σ K + d'`, with `σ = (-1)^c` (`parityL`), `K` the Koszul differential `κ = Σ_l φ_l ι^l` in the antighosts acting
on the coefficients (`koszulOp`), and `d'` the Chevalley–Eilenberg differential of the module `Λ𝔤 ⊗ A` with the
action `ρ'_i = ad(e_i) + {φ_i, ·}` (`brstRho`).
* `ρ'` is a representation (`brstRho_rep`): the brackets with every `ι^p` agree by the Jacobi identity of `𝔤`, and the
  terms in degree `0` agree by the Jacobi identity of `{·,·}` and `{φ_i, φ_j} = φ_{[e_i, e_j]}`; so `d'² = 0`.
* `κ` commutes with every `ρ'_i` (`brstRho_koszulOp`), by the Leibniz rule and the equivariance, and `κ² = 0`.
* `σ` anticommutes with `d'` and commutes with `K`, and `K` commutes with `d'`.
Then `D² = σ²K² + σ(Kd' - d'K) + (d'σ + σd')K + d'² = 0`.
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset

section Ghost

variable {R : Type*} [CommRing R] {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]

local notation "𝔼" => Module.End R (Finset (Fin n) → N)

theorem iotaL_mul_self (i : Fin n) : (iotaL i * iotaL i : 𝔼) = 0 := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, iotaL_apply, LinearMap.zero_apply, Pi.zero_apply]
  unfold ghostIota; by_cases h : i ∈ T <;> simp [h]

/-- The parity `(-1)^c` on `Λ^c 𝔤* ⊗ N`. -/
def parityL : 𝔼 where
  toFun ω T := ((-1 : ℤ) ^ T.card) • ω T
  map_add' ω ω' := by funext T; simp [smul_add]
  map_smul' r ω := by funext T; simp only [Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]

@[simp] theorem parityL_apply (ω : Finset (Fin n) → N) (T : Finset (Fin n)) :
    (parityL : 𝔼) ω T = ((-1 : ℤ) ^ T.card) • ω T := rfl

theorem parityL_mul_self : (parityL * parityL : 𝔼) = 1 := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp [smul_smul, ← mul_pow]

theorem wedgeL_mul_parityL (i : Fin n) : (wedgeL i * parityL : 𝔼) = -(parityL * wedgeL i) := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, wedgeL_apply, parityL_apply]
  unfold ghostWedge
  by_cases h : i ∈ T
  · simp only [h, ↓reduceIte, parityL_apply]
    rw [← card_erase_add_one h, pow_succ, mul_neg_one, neg_smul, neg_neg, smul_smul, smul_smul, mul_comm]
  · simp [h]

theorem iotaL_mul_parityL (i : Fin n) : (iotaL i * parityL : 𝔼) = -(parityL * iotaL i) := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, iotaL_apply, parityL_apply]
  unfold ghostIota
  by_cases h : i ∈ T
  · simp [h]
  · simp only [h, ↓reduceIte, parityL_apply]
    rw [card_insert_of_notMem h, pow_succ, mul_neg_one, neg_smul, smul_neg, smul_smul, smul_smul, mul_comm]

theorem pointL_mul_parityL (P : N →ₗ[R] N) : (pointL P * parityL : 𝔼) = parityL * pointL P := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp

variable {L : Type*} [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L)

theorem pointL_mul_thetaL (P : N →ₗ[R] N) (m : Fin n) : (pointL P * thetaL b m : 𝔼) = thetaL b m * pointL P := by
  simp only [thetaL, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, pointL_mul_wedgeL, mul_assoc, pointL_mul_iotaL, mul_assoc]

theorem wedge_iota_mul_parityL (k i : Fin n) :
    (wedgeL k * iotaL i * parityL : 𝔼) = parityL * (wedgeL k * iotaL i) := by
  refine LinearMap.ext fun ω => ?_
  have h1 := LinearMap.congr_fun (iotaL_mul_parityL (R := R) (N := N) i) ω
  have h2 := LinearMap.congr_fun (wedgeL_mul_parityL (R := R) (N := N) k) ((iotaL i : Module.End R (Finset (Fin n) → N)) ω)
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at h1 h2 ⊢
  rw [h1, map_neg, h2, neg_neg]

theorem parityL_mul_thetaL (m : Fin n) : (parityL * thetaL b m : 𝔼) = thetaL b m * parityL := by
  simp only [thetaL, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [wedge_iota_mul_parityL]

end Ghost

section Anti

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  (b : Module.Basis (Fin n) R L) {A : Type*} [CommRing A] [Algebra R A]
  (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A)

local notation "𝔸" => Module.End R (Finset (Fin n) → A)

/-- The action `ρ'_i = ad(e_i) + {φ_i, ·}` on `Λ𝔤 ⊗ A`. -/
def brstRho (i : Fin n) : 𝔸 :=
  ∑ j, ∑ k, structConst b i j k • (wedgeL k * iotaL j) + pointL (br (μ (b i)))

/-- The Koszul differential `κ = Σ_l φ_l ι^l` on `Λ𝔤 ⊗ A`. -/
def koszulOp : 𝔸 := ∑ l, pointL (LinearMap.mulLeft R (μ (b l))) * iotaL l

theorem brstAction_eq (i : Fin n) (ν : Finset (Fin n) → A) : brstAction b br μ i ν = brstRho b br μ i ν := by
  funext S
  simp only [brstAction, brstRho, antiWedge, antiIota, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, Module.End.mul_apply, wedgeL_apply, iotaL_apply,
    pointL_apply]

theorem brstKoszul_eq (ω : Finset (Fin n) → Finset (Fin n) → A) (T S : Finset (Fin n)) :
    brstKoszul b μ ω T S = koszulOp b μ (ω T) S := by
  simp only [brstKoszul, koszulOp, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, iotaL_apply,
    pointL_apply, LinearMap.mulLeft_apply]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
  have h1 : ∑ l ∈ univ.filter (· ∈ S), μ (b l) * ghostIota l (ω T) S = 0 :=
    Finset.sum_eq_zero fun l hl => by simp [ghostIota, (mem_filter.1 hl).2]
  rw [h1, zero_add]
  have h2 : univ.filter (fun l => l ∉ S) = Sᶜ := by ext; simp
  rw [h2]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp [ghostIota, mem_compl.1 hl]; ring

theorem brstRho_apply_empty (i : Fin n) (ν : Finset (Fin n) → A) : brstRho b br μ i ν ∅ = br (μ (b i)) (ν ∅) := by
  simp only [brstRho, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, wedgeL_mul_apply_empty, smul_zero, Finset.sum_const_zero, zero_add, pointL_apply]

theorem brstRho_lie_iotaL (i p : Fin n) :
    brstRho b br μ i * iotaL p - iotaL p * brstRho b br μ i = ∑ q, (-structConst b i q p) • (iotaL q : 𝔸) := by
  have : brstRho b br μ i * iotaL p - iotaL p * brstRho b br μ i =
      ∑ j, ∑ k, structConst b i j k • (wedgeL k * iotaL j * iotaL p - iotaL p * (wedgeL k * iotaL j) : 𝔸) := by
    rw [brstRho, add_mul, mul_add, pointL_mul_iotaL, add_sub_add_right_eq_sub, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smulSub]
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ k, structConst b i j k • (wedgeL k * iotaL j * iotaL p - iotaL p * (wedgeL k * iotaL j) : 𝔸) =
      if k = p then -(structConst b i j k • (iotaL j : 𝔸)) else 0 := by
    intro k
    rw [← neg_sub, iotaL_wedge_iota_sub, smul_neg]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', mem_univ, ↓reduceIte, negSmul]

variable (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h)
  (hjac : ∀ f g h : A, br f (br g h) = br (br f g) h + br g (br f h))
  (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)

include hjac hμ in
/-- **`ρ'` is a representation.** -/
theorem brstRho_rep (i j : Fin n) :
    brstRho b br μ i * brstRho b br μ j - brstRho b br μ j * brstRho b br μ i =
      ∑ k, structConst b i j k • brstRho b br μ k := by
  rw [← sub_eq_zero]
  refine eq_zero_of_iotaL_mul _ 1 (fun ν => ?_) (fun p => ?_)
  · have h1 := hjac (μ (b i)) (μ (b j)) (ν ∅)
    rw [hμ, lie_basis, map_sum] at h1
    simp only [map_smul] at h1
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, brstRho_apply_empty, h1, map_sum, map_smul]
    abel
  · rw [one_smul]; symm; rw [← sub_eq_zero]
    have hL := brstRho_lie_iotaL b br μ
    have e : ∀ X Y I : 𝔸, (X * Y - Y * X) * I - I * (X * Y - Y * X) =
        X * (Y * I - I * Y) - (Y * I - I * Y) * X - (Y * (X * I - I * X) - (X * I - I * X) * Y) := by
      intro X Y I; simp only [mul_sub, sub_mul, mul_assoc]; abel
    have e2 : ∀ (X Y I : 𝔸), (X - Y) * I - I * (X - Y) = (X * I - I * X) - (Y * I - I * Y) := by
      intro X Y I; simp only [mul_sub, sub_mul]; abel
    have hs : (∑ k, structConst b i j k • brstRho b br μ k) * iotaL p -
        iotaL p * ∑ k, structConst b i j k • brstRho b br μ k =
        ∑ k, structConst b i j k • ∑ r, (-structConst b k r p) • (iotaL r : 𝔸) := by
      simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib,
        ← smulSub, hL]
    rw [e2, e, hL i p, hL j p, mul_sum_smul_sub, mul_sum_smul_sub, hs]
    simp only [hL, sum_smul_sum_smul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← subSmul, ← subSmul]
    convert zero_smul R (iotaL r : 𝔸)
    have hj := structConst_jacobi b i j r p
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
    have hj2 : ∑ l, structConst b i r l * structConst b j l p = ∑ x, structConst b j x p * structConst b i r x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hj3 : ∑ l, structConst b j r l * structConst b i l p = ∑ x, structConst b i x p * structConst b j r x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linear_combination -hj - hj2 + hj3


theorem mulNeg (X Y : 𝔸) : X * -Y = -(X * Y) := mul_neg X Y

theorem pointL_mulLeft_comm (a c : A) :
    (pointL (LinearMap.mulLeft R a) * pointL (LinearMap.mulLeft R c) : 𝔸) =
      pointL (LinearMap.mulLeft R c) * pointL (LinearMap.mulLeft R a) := by
  refine LinearMap.ext fun ν => funext fun S => ?_
  simp [mul_left_comm]

theorem wedge_iota_mul_pointL (P : A →ₗ[R] A) (k j : Fin n) :
    (wedgeL k * iotaL j * pointL P : 𝔸) = pointL P * (wedgeL k * iotaL j) := by
  rw [mul_assoc, ← pointL_mul_iotaL, ← mul_assoc, ← pointL_mul_wedgeL, mul_assoc]

include hleib hμ in
theorem brstRho_mulLeft (i l : Fin n) :
    brstRho b br μ i * pointL (LinearMap.mulLeft R (μ (b l))) - pointL (LinearMap.mulLeft R (μ (b l))) * brstRho b br μ i =
      ∑ k, structConst b i l k • (pointL (LinearMap.mulLeft R (μ (b k))) : 𝔸) := by
  have h1 : (∑ j, ∑ k, structConst b i j k • (wedgeL k * iotaL j : 𝔸)) * pointL (LinearMap.mulLeft R (μ (b l))) =
      pointL (LinearMap.mulLeft R (μ (b l))) * ∑ j, ∑ k, structConst b i j k • (wedgeL k * iotaL j : 𝔸) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, wedge_iota_mul_pointL]
  rw [brstRho, add_mul, mul_add, h1, add_sub_add_left_eq_sub]
  refine LinearMap.ext fun ν => funext fun S => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, pointL_apply, LinearMap.mulLeft_apply,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  rw [hleib, add_sub_cancel_right, hμ, lie_basis, map_sum, Finset.sum_mul]
  simp only [map_smul, smul_mul_assoc]

include hleib hμ in
/-- **The Koszul differential is equivariant**: `κ ρ'_i = ρ'_i κ`. -/
theorem brstRho_koszulOp (i : Fin n) : brstRho b br μ i * koszulOp b μ - koszulOp b μ * brstRho b br μ i = 0 := by
  have e : ∀ X M I : 𝔸, X * (M * I) - M * I * X = (X * M - M * X) * I + M * (X * I - I * X) := by
    intro X M I; simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [koszulOp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [e, brstRho_mulLeft b br μ hleib hμ, brstRho_lie_iotaL, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm (f := fun l q => (-structConst b i q l) • (pointL (LinearMap.mulLeft R (μ (b l))) * iotaL q : 𝔸))]
  simp only [negSmul, Finset.sum_neg_distrib, add_neg_cancel]

/-- **`κ² = 0`.** -/
theorem koszulOp_mul_self : koszulOp b μ * koszulOp b μ = 0 := by
  set M : Fin n → 𝔸 := fun l => pointL (LinearMap.mulLeft R (μ (b l))) with hM
  set t : Fin n × Fin n → 𝔸 := fun q => M q.1 * M q.2 * (iotaL q.1 * iotaL q.2) with ht
  have e : koszulOp b μ * koszulOp b μ = ∑ q ∈ univ ×ˢ univ, t q := by
    rw [Finset.sum_product, koszulOp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [ht, hM]
    rw [mul_assoc, ← mul_assoc (iotaL l), ← pointL_mul_iotaL, mul_assoc, ← mul_assoc, ← mul_assoc]
  rw [e]
  refine Finset.sum_involution (fun q _ => (q.2, q.1)) (fun q _ => ?_) (fun q _ hq => ?_) (fun q _ => by simp)
    (fun q _ => rfl)
  · simp only [ht]
    rw [show M q.2 * M q.1 = M q.1 * M q.2 from pointL_mulLeft_comm _ _, iotaL_mul_iotaL q.2 q.1, mulNeg,
      add_neg_cancel]
  · intro h
    apply hq
    have h1 : q.1 = q.2 := (Prod.ext_iff.1 h).1.symm
    simp only [ht, h1, iotaL_mul_self, mul_zero]

end Anti

section Total

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  (b : Module.Basis (Fin n) R L) {A : Type*} [CommRing A] [Algebra R A]
  (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A)
  (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h)
  (hjac : ∀ f g h : A, br f (br g h) = br (br f g) h + br g (br f h))
  (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)

local notation "𝕂" => Module.End R (Finset (Fin n) → Finset (Fin n) → A)

include hleib hμ in
theorem koszul_lieDer (l : Fin n) :
    (pointL (koszulOp b μ) * lieDer b (brstRho b br μ) l - lieDer b (brstRho b br μ) l * pointL (koszulOp b μ) : 𝕂)
      = 0 := by
  have h := brstRho_koszulOp b br μ hleib hμ l
  rw [sub_eq_zero] at h
  rw [lieDer, mul_add, add_mul, pointL_mul_thetaL, ← pointL_mul, ← pointL_mul, h]
  abel

include hleib hμ in
theorem koszul_ceOp :
    (pointL (koszulOp b μ) * ceOp b (brstRho b br μ) - ceOp b (brstRho b br μ) * pointL (koszulOp b μ) : 𝕂) = 0 := by
  refine eq_zero_of_iotaL_mul _ (-1) (fun ω => ?_) (fun l => ?_)
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, pointL_apply, ceOp_apply_empty, map_zero,
      sub_zero]
  · rw [negSmul, one_smul, ← sub_eq_zero, sub_neg_eq_add]
    have f : ∀ K I d : 𝕂, I * (K * d - d * K) + (K * d - d * K) * I =
        (K * (I * d + d * I) - (I * d + d * I) * K) + ((I * K - K * I) * d + d * (I * K - K * I)) := by
      intro K I d; simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]; abel
    rw [f, iotaL_ceOp_add, koszul_lieDer b br μ hleib hμ, pointL_mul_iotaL, sub_self, zero_mul, mul_zero]
    simp

theorem parityL_ceOp (ρ : Fin n → (Finset (Fin n) → A) →ₗ[R] (Finset (Fin n) → A)) :
    (ceOp b ρ * parityL + parityL * ceOp b ρ : 𝕂) = 0 := by
  refine eq_zero_of_iotaL_mul _ 1 (fun ω => ?_) (fun m => ?_)
  · simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, parityL_apply, ceOp_apply_empty,
      smul_zero, add_zero]
  · rw [one_smul, ← sub_eq_zero]
    have f : ∀ I d s : 𝕂, I * (d * s + s * d) - (d * s + s * d) * I =
        ((I * d + d * I) * s - s * (I * d + d * I)) - d * (I * s + s * I) + (I * s + s * I) * d := by
      intro I d s; simp only [mul_add, add_mul, mul_assoc]; abel
    have hIs : (iotaL m * parityL + parityL * iotaL m : 𝕂) = 0 := by rw [iotaL_mul_parityL, neg_add_cancel]
    rw [f, iotaL_ceOp_add, hIs, mul_zero, zero_mul, sub_zero, add_zero, lieDer, add_mul, mul_add,
      pointL_mul_parityL, parityL_mul_thetaL]
    abel

end Total

section Final

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  {A : Type*} [CommRing A] [Algebra R A]

local notation "𝕂" => Module.End R (Finset (Fin n) → Finset (Fin n) → A)

/-- **`D² = 0`** for the BRST differential of a Hamiltonian action with equivariant moment map, on a Poisson algebra. -/
theorem brstD_brstD (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A)
    (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h)
    (hjac : ∀ f g h : A, br f (br g h) = br (br f g) h + br g (br f h))
    (μ : L →ₗ[R] A) (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)
    (ω : Finset (Fin n) → Finset (Fin n) → A) :
    brstD b br μ (brstD b br μ ω) = 0 := by
  set K : 𝕂 := pointL (koszulOp b μ)
  set d : 𝕂 := ceOp b (brstRho b br μ)
  set s : 𝕂 := parityL
  have hρ := brstRho_rep b br μ hjac hμ
  have hD : ∀ ω, brstD b br μ ω = (s * K + d) ω := by
    intro ω
    have hact : brstAction b br μ = fun i m => brstRho b br μ i m := funext fun i => funext fun ν =>
      brstAction_eq b br μ i ν
    funext T
    simp only [brstD, hact, ceD_eq, LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, s, K, d,
      parityL_apply, pointL_apply]
    congr 2
    funext S
    exact brstKoszul_eq b μ ω T S
  have hKs : K * s = s * K := pointL_mul_parityL _
  have hsq : (s * K + d) * (s * K + d) = 0 := by
    have e : (s * K + d) * (s * K + d) = s * s * (K * K) + s * (K * d - d * K) + (d * s + s * d) * K + d * d +
        s * (K * s - s * K) * K := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; abel
    rw [e, hKs, sub_self, mul_zero, zero_mul, add_zero, koszul_ceOp b br μ hleib hμ, mul_zero, add_zero,
      parityL_ceOp b _, zero_mul, add_zero, ceOp_mul_self b hρ, add_zero]
    show s * s * pointL (koszulOp b μ * koszulOp b μ) = 0
    rw [koszulOp_mul_self, show pointL (0 : (Finset (Fin n) → A) →ₗ[R] (Finset (Fin n) → A)) = (0 : 𝕂) from rfl,
      mul_zero]
  rw [hD, hD, ← Module.End.mul_apply, hsq]
  rfl

end Final

end Lightlike.Gauge.BRST

end
