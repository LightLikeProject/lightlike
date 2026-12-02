import Mathlib

/-!
# The Witt algebra and the Virasoro algebra

The Witt algebra over a commutative ring `R` is the free `R`-module on `Lₙ`, `n ∈ ℤ`, with `⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ`
(`witt`, `lie_wittL`): the Lie algebra of polynomial vector fields `Lₙ = -t^{n+1} d/dt` on the circle. The Virasoro
cocycle `ω(Lₘ, Lₙ) = (m³ - m)/12 · δ_{m+n,0}` with values in the trivial module `R` is a 2-cocycle (`virasoroCocycle`),
and the Virasoro algebra is the central extension it defines (`virasoro`, Mathlib's `LieAlgebra.ofTwoCocycle`):
`⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ + (m³ - m)/12 · δ_{m+n,0} C` with `C` central (`lie_virL`, `lie_virC`).

Trust checks: the cocycle `m · δ_{m+n,0}` is the coboundary of `L₀ ↦ -1/2` (`shiftCochain_eq_d₁₂`), while the Virasoro
cocycle is not a coboundary (`virasoroCocycle_not_coboundary`, from its values at `(L₁, L₋₁)` and `(L₂, L₋₂)`), and
`m⁵ · δ_{m+n,0}` is not a cocycle (`quintic_not_cocycle`, at `(L₂, L₁, L₋₃)`). The cochains `φ(m) δ_{m+n,0}` with `φ`
odd are built by `deltaCochain`; they are cocycles exactly when `φ` satisfies `DeltaCocycleCond`
(`deltaCochain_mem_twoCocycle` gives the direction used here).

The Witt algebra is defined on `ℤ →₀ R` with the bracket given by its structure constants, not as the derivations of the
Laurent polynomials: the basis `Lₙ` is what the classification of central extensions and the Verma modules use.
-/

namespace Lightlike.CFT

open LieAlgebra LieModule.Cohomology

variable (R : Type*) [CommRing R]

/-- The structure constants of the Witt algebra as a bilinear map on `ℤ →₀ R`: `(Lₘ, Lₙ) ↦ (m - n) Lₘ₊ₙ`. -/
noncomputable def wittBracket : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R) →ₗ[R] (ℤ →₀ R) :=
  Finsupp.lsum R fun m => LinearMap.toSpanSingleton R _
    (Finsupp.lsum R fun n => ((m - n : ℤ) : R) • Finsupp.lsingle (m + n))

variable {R}

@[simp] lemma wittBracket_single (m n : ℤ) (a b : R) :
    wittBracket R (Finsupp.single m a) (Finsupp.single n b) = Finsupp.single (m + n) (((m - n : ℤ) : R) * a * b) := by
  simp only [wittBracket, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1; ring

lemma wittBracket_skew (x y : ℤ →₀ R) : wittBracket R x y = -wittBracket R y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx', add_comm]
  | single m a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy', add_comm]
    | single n b =>
      simp only [wittBracket_single, ← Finsupp.single_neg, add_comm n m]
      congr 1; push_cast; ring

lemma wittBracket_self (x : ℤ →₀ R) : wittBracket R x x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, wittBracket_skew y x]
  | single m a => simp

lemma wittBracket_jacobi (x y z : ℤ →₀ R) :
    wittBracket R x (wittBracket R y z) =
      wittBracket R (wittBracket R x y) z + wittBracket R y (wittBracket R x z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']; abel
  | single m a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']; abel
    | single n b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']; abel
      | single p c =>
        simp only [wittBracket_single]
        rw [show m + (n + p) = m + n + p by ring, show n + (m + p) = m + n + p by ring, ← Finsupp.single_add]
        congr 1; push_cast; ring

variable (R)

/-- **The Witt algebra** over `R`: the free module on `Lₙ`, `n ∈ ℤ`, with `⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ`. -/
def witt : Type _ := ℤ →₀ R

namespace witt

noncomputable instance : AddCommGroup (witt R) := inferInstanceAs (AddCommGroup (ℤ →₀ R))
noncomputable instance : Module R (witt R) := inferInstanceAs (Module R (ℤ →₀ R))

/-- The identification of the Witt algebra with `ℤ →₀ R` (the coefficients in the basis `Lₙ`). -/
noncomputable def toFinsupp : witt R ≃ₗ[R] (ℤ →₀ R) := LinearEquiv.refl R _

noncomputable instance : LieRing (witt R) where
  bracket x y := wittBracket R x y
  add_lie x y z := (wittBracket R).map_add₂ x y z
  lie_add x y z := (wittBracket R x).map_add y z
  lie_self x := wittBracket_self x
  leibniz_lie x y z := wittBracket_jacobi x y z

noncomputable instance : LieAlgebra R (witt R) where
  lie_smul r x y := (wittBracket R x).map_smul r y

end witt

/-- The basis element `Lₙ` of the Witt algebra. -/
noncomputable def wittL (n : ℤ) : witt R := Finsupp.single n 1

/-- **The Witt relations** `⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ`. -/
theorem lie_wittL (m n : ℤ) : ⁅wittL R m, wittL R n⁆ = ((m - n : ℤ) : R) • wittL R (m + n) := by
  change wittBracket R (Finsupp.single m 1) (Finsupp.single n 1) = _
  rw [wittBracket_single]
  change _ = ((m - n : ℤ) : R) • (Finsupp.single (m + n) 1 : ℤ →₀ R)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The Witt algebra is spanned by the `Lₙ`: every element is a finite combination `Σ aₙ Lₙ`. -/
lemma witt_induction {P : witt R → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hL : ∀ n (a : R), P (a • wittL R n)) (x : witt R) : P x := by
  change ℤ →₀ R at x
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single n a =>
    have h := hL n a
    rwa [show a • wittL R n = (Finsupp.single n a : ℤ →₀ R) from Finsupp.smul_single_one n a] at h

/-! ### The Virasoro cocycle -/

section virasoro

variable {K : Type*} [Field K]

/-- The trivial module `K` of the Witt algebra, in which the central charge takes its values. -/
abbrev wittTriv (K : Type*) [Field K] := TrivialLieModule K (witt K) K

/-- The bilinear form `(Lₘ, Lₙ) ↦ φ(m) δ_{m+n,0}` on the coefficients. -/
noncomputable def deltaForm₀ (φ : ℤ → K) : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) →ₗ[K] K :=
  Finsupp.lsum K fun m => LinearMap.toSpanSingleton K _
    (Finsupp.lsum K fun n => (if m + n = 0 then φ m else 0) • LinearMap.id)

@[simp] lemma deltaForm₀_single (φ : ℤ → K) (m n : ℤ) (a b : K) :
    deltaForm₀ φ (Finsupp.single m a) (Finsupp.single n b) = (if m + n = 0 then φ m else 0) * a * b := by
  simp only [deltaForm₀, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

lemma deltaForm₀_self {φ : ℤ → K} (hφ : ∀ m, φ (-m) = -φ m) (h0 : φ 0 = 0) (x : ℤ →₀ K) :
    deltaForm₀ φ x x = 0 := by
  have skew : ∀ x y : ℤ →₀ K, deltaForm₀ φ x y = -deltaForm₀ φ y x := by
    intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp [hx, hx', add_comm]
    | single m a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp [hy, hy', add_comm]
      | single n b =>
        simp only [deltaForm₀_single, add_comm n m]
        split_ifs with h
        · rw [show n = -m by omega, hφ]; ring
        · simp
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, skew y x]
  | single m a =>
    simp only [deltaForm₀_single]
    split_ifs with h
    · rw [show m = 0 by omega, h0]; ring
    · simp

/-- **The 2-cochain `(Lₘ, Lₙ) ↦ φ(m) δ_{m+n,0}`** of the Witt algebra with values in the trivial module, for odd `φ`. -/
noncomputable def deltaCochain (φ : ℤ → K) (hφ : ∀ m, φ (-m) = -φ m) (h0 : φ 0 = 0) :
    twoCochain K (witt K) (wittTriv K) where
  val := ((deltaForm₀ φ).compr₂ (TrivialLieModule.equiv K (witt K) K).symm.toLinearMap).compl₁₂
    (witt.toFinsupp K).toLinearMap (witt.toFinsupp K).toLinearMap
  property := mem_twoCochain_iff.mpr fun x => by
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe]
    rw [deltaForm₀_self hφ h0, map_zero]

lemma deltaCochain_apply (φ : ℤ → K) (hφ : ∀ m, φ (-m) = -φ m) (h0 : φ 0 = 0) (x y : witt K) :
    deltaCochain φ hφ h0 x y =
      (TrivialLieModule.equiv K (witt K) K).symm (deltaForm₀ φ (witt.toFinsupp K x) (witt.toFinsupp K y)) := rfl

lemma deltaCochain_wittL (φ : ℤ → K) (hφ : ∀ m, φ (-m) = -φ m) (h0 : φ 0 = 0) (m n : ℤ) :
    deltaCochain φ hφ h0 (wittL K m) (wittL K n) =
      (TrivialLieModule.equiv K (witt K) K).symm (if m + n = 0 then φ m else 0) := by
  rw [deltaCochain_apply]
  change _ = (TrivialLieModule.equiv K (witt K) K).symm _
  congr 1
  change deltaForm₀ φ (Finsupp.single m 1) (Finsupp.single n 1) = _
  rw [deltaForm₀_single, mul_one, mul_one]

/-- The cocycle condition for `φ(m) δ_{m+n,0}` on basis elements: for `m + n + p = 0`,
`(n - p) φ(m) = (m - n) φ(m + n) + (m - p) φ(n)`. -/
def DeltaCocycleCond (φ : ℤ → K) : Prop :=
  ∀ m n : ℤ, ((n - (-m - n) : ℤ) : K) * φ m = ((m - n : ℤ) : K) * φ (m + n) + ((m - (-m - n) : ℤ) : K) * φ n

/-- The bracket of the Witt algebra on the coefficients. -/
lemma witt_lie_toFinsupp (x y : witt K) :
    witt.toFinsupp K ⁅x, y⁆ = wittBracket K (witt.toFinsupp K x) (witt.toFinsupp K y) := rfl

/-- **The cochain `φ(m) δ_{m+n,0}` is a 2-cocycle** when `φ` satisfies the basis condition `DeltaCocycleCond`. -/
theorem deltaCochain_mem_twoCocycle (φ : ℤ → K) (hφ : ∀ m, φ (-m) = -φ m) (h0 : φ 0 = 0)
    (hc : DeltaCocycleCond φ) : deltaCochain φ hφ h0 ∈ twoCocycle K (witt K) (wittTriv K) := by
  rw [mem_twoCocycle_iff_of_trivial]
  intro x y z
  simp only [deltaCochain_apply, witt_lie_toFinsupp, ← map_add]
  congr 1
  generalize witt.toFinsupp K x = x; generalize witt.toFinsupp K y = y; generalize witt.toFinsupp K z = z
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']; ring
  | single m a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']; ring
    | single n b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']; ring
      | single p c =>
        simp only [wittBracket_single, deltaForm₀_single]
        by_cases h : m + n + p = 0
        · have hp : p = -m - n := by omega
          subst hp
          simp only [show m + (n + (-m - n)) = 0 by ring, show m + n + (-m - n) = 0 by ring,
            show n + (m + (-m - n)) = 0 by ring, ite_true]
          linear_combination (a * b * c) * hc m n
        · have h1 : ¬ m + (n + p) = 0 := by omega
          have h2 : ¬ n + (m + p) = 0 := by omega
          simp [h, h1, h2]

lemma virPhi_odd (m : ℤ) : (((-m : ℤ) : K) ^ 3 - ((-m : ℤ) : K)) / 12 = -(((m : K) ^ 3 - m) / 12) := by
  push_cast; ring

lemma virPhi_zero : (((0 : ℤ) : K) ^ 3 - ((0 : ℤ) : K)) / 12 = 0 := by simp

/-- **The Virasoro cocycle** `ω(Lₘ, Lₙ) = (m³ - m)/12 · δ_{m+n,0}` (in characteristic 2 or 3 the factor `1/12` is
Lean's junk value `0`; the statements about it assume characteristic zero). -/
noncomputable def virasoroCocycle (K : Type*) [Field K] : twoCocycle K (witt K) (wittTriv K) :=
  ⟨deltaCochain (fun m => ((m : K) ^ 3 - m) / 12) virPhi_odd virPhi_zero,
    deltaCochain_mem_twoCocycle _ virPhi_odd virPhi_zero fun m n => by push_cast; ring⟩

lemma virasoroCocycle_wittL (m n : ℤ) :
    (virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) (wittL K m) (wittL K n) =
      (TrivialLieModule.equiv K (witt K) K).symm (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) :=
  deltaCochain_wittL _ virPhi_odd virPhi_zero m n

/-- **The Virasoro algebra**: the central extension of the Witt algebra by the Virasoro cocycle. -/
abbrev virasoro (K : Type*) [Field K] := LieAlgebra.ofTwoCocycle (virasoroCocycle K)

/-- The generator `Lₙ` of the Virasoro algebra. -/
noncomputable def virL (K : Type*) [Field K] (n : ℤ) : virasoro K := LieAlgebra.ofProd (virasoroCocycle K) (wittL K n, 0)

/-- The central element `C` of the Virasoro algebra. -/
noncomputable def virC (K : Type*) [Field K] : virasoro K :=
  LieAlgebra.ofProd (virasoroCocycle K) (0, (TrivialLieModule.equiv K (witt K) K).symm 1)

/-- **The Virasoro relations** `⁅Lₘ, Lₙ⁆ = (m - n) Lₘ₊ₙ + (m³ - m)/12 · δ_{m+n,0} C`. -/
theorem lie_virL (m n : ℤ) :
    ⁅virL K m, virL K n⁆ =
      ((m - n : ℤ) : K) • virL K (m + n) + (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) • virC K := by
  rw [LieAlgebra.bracket_ofTwoCocycle]
  simp only [virL, virC, Equiv.symm_apply_apply, lie_zero, sub_zero, add_zero, lie_wittL, virasoroCocycle_wittL,
    ← LieAlgebra.of_smul, ← LieAlgebra.of_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add]
  congr 2
  rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one]

/-- **`C` is central.** -/
theorem lie_virC (x : virasoro K) : ⁅virC K, x⁆ = 0 := by
  rw [LieAlgebra.bracket_ofTwoCocycle]
  simp [virC, LieModule.IsTrivial.trivial, Prod.mk_zero_zero]

/-! ### Trust checks -/

/-- The cocycle `m · δ_{m+n,0}` is the coboundary of the 1-cochain `L₀ ↦ -1/2` (`Lₙ ↦ 0` for `n ≠ 0`). -/
theorem shiftCochain_eq_d₁₂ [CharZero K] :
    deltaCochain (fun m => (m : K)) (fun m => by push_cast; ring) (by simp) =
      d₁₂ K (witt K) (wittTriv K)
        ((TrivialLieModule.equiv K (witt K) K).symm.toLinearMap ∘ₗ ((-1 / 2 : K) • Finsupp.lapply 0) ∘ₗ
          (witt.toFinsupp K).toLinearMap) := by
  apply Subtype.ext
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  change ((deltaCochain (fun m => (m : K)) _ _ : twoCochain K (witt K) (wittTriv K)) :
    witt K →ₗ[K] witt K →ₗ[K] wittTriv K) x y = (d₁₂ K (witt K) (wittTriv K) _) x y
  rw [d₁₂_apply_apply_ofTrivial]
  change (TrivialLieModule.equiv K (witt K) K).symm (deltaForm₀ (fun m => (m : K)) (witt.toFinsupp K x)
    (witt.toFinsupp K y)) = _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, witt_lie_toFinsupp]
  rw [← map_neg]
  congr 1
  generalize witt.toFinsupp K x = x; generalize witt.toFinsupp K y = y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, smul_add, neg_add, hx, hx']
  | single m a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, smul_add, neg_add, hy, hy']
    | single n b =>
      simp only [deltaForm₀_single, wittBracket_single, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases h : m + n = 0
      · have : n = -m := by omega
        subst this; simp; ring
      · simp [h]

/-- **The Virasoro cocycle is not a coboundary**: no 1-cochain `f` has `ω = d f`. -/
theorem virasoroCocycle_not_coboundary [CharZero K] (f : witt K →ₗ[K] wittTriv K) :
    (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) ≠ d₁₂ K (witt K) (wittTriv K) f := by
  intro h
  set e := TrivialLieModule.equiv K (witt K) K
  have key : ∀ m n : ℤ, e ((virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) (wittL K m) (wittL K n)) =
      -e (f ⁅wittL K m, wittL K n⁆) := fun m n => by
    have := congrArg (fun c : twoCochain K (witt K) (wittTriv K) =>
      e ((c : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) (wittL K m) (wittL K n))) h
    rw [this]
    change e ((d₁₂ K (witt K) (wittTriv K) f) (wittL K m) (wittL K n)) = _
    rw [d₁₂_apply_apply_ofTrivial, map_neg]
  have h1 := key 1 (-1)
  have h2 := key 2 (-2)
  rw [virasoroCocycle_wittL, lie_wittL, map_smul, map_smul, LinearEquiv.apply_symm_apply] at h1 h2
  norm_num at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- **A wrong model**: `m⁵ · δ_{m+n,0}` is not a 2-cocycle (it fails at `(L₂, L₁, L₋₃)`). -/
theorem quintic_not_cocycle [CharZero K] :
    deltaCochain (fun m => (m : K) ^ 5) (fun m => by push_cast; ring) (by simp) ∉ twoCocycle K (witt K) (wittTriv K) := by
  rw [mem_twoCocycle_iff_of_trivial]
  intro h
  have h' := h (wittL K 2) (wittL K 1) (wittL K (-3))
  simp only [lie_wittL, map_smul, LinearMap.smul_apply, deltaCochain_wittL] at h'
  apply_fun (TrivialLieModule.equiv K (witt K) K) at h'
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply] at h'
  norm_num at h'

end virasoro

end Lightlike.CFT

