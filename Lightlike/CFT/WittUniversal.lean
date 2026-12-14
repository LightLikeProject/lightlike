import Lightlike.CFT.WittCohomology

/-!
# The Virasoro algebra is the universal central extension of the Witt algebra

Over a field of characteristic zero:

* the Witt algebra and the Virasoro algebra are perfect (`witt_perfect`, `virasoro_perfect`);
* every 2-cocycle of the Witt algebra with values in a trivial module `V` (any vector space) is
  `vir ⊗ a` plus a coboundary, with `a ∈ V` unique (`witt_twoCocycle_eq_vec`, `witt_twoCocycle_unique_vec`);
* the Virasoro algebra, with its projection to the Witt algebra, is a universal central extension: for every
  central extension `p : E → witt` (surjective, with central kernel) there is exactly one Lie algebra
  homomorphism `virasoro → E` over `witt` (`virasoro_universal`).

This is Rosellen, *A Course in Vertex Algebra*, §2.1.5: the Lemma for any trivial Witt-module `h`, the Remark
(at most one morphism over a perfect Lie algebra) and the Proposition ("The universal central extension of Witt is
given by the 2-cocycle `ℓₙ ∧ ℓₘ ↦ n³ δ_{n+m}`"). The cocycle `n³ δ_{n+m,0}`
differs from the Virasoro cocycle `(m³ - m)/12 · δ_{m+n,0}` by the factor `12` and the coboundary
`m δ_{m+n,0}` (`shiftCochain_eq_d₁₂`).
-/

namespace Lightlike.CFT

open LieAlgebra LieModule.Cohomology

variable {K : Type*} [Field K] [CharZero K]

/-- The projection of the Virasoro algebra onto the Witt algebra: `(x, c) ↦ x`. -/
noncomputable def virProj (K : Type*) [Field K] : virasoro K →ₗ⁅K⁆ witt K where
  toFun x := ((LieAlgebra.ofProd (virasoroCocycle K)).symm x).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := by simp [LieAlgebra.bracket_ofTwoCocycle]

omit [CharZero K] in
/-- `virProj` forgets the central coordinate. -/
lemma virProj_ofProd (y : witt K) (r : wittTriv K) :
    virProj K (LieAlgebra.ofProd (virasoroCocycle K) (y, r)) = y := rfl

/-! ### Perfectness -/

omit [CharZero K] in
/-- Every bracket lies in `⁅⊤, ⊤⁆`. -/
lemma lie_mem_top_lie {L : Type*} [LieRing L] [LieAlgebra K L] (x y : L) :
    ⁅x, y⁆ ∈ (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L) :=
  LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

omit [CharZero K] in
/-- Two linear maps out of a perfect Lie algebra that agree on all brackets are equal. -/
lemma eq_of_bracket_eq {L M : Type*} [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    (hperf : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤) {g h : L →ₗ[K] M}
    (hb : ∀ x y : L, g ⁅x, y⁆ = h ⁅x, y⁆) : g = h := by
  apply LinearMap.ext
  intro u
  have hu : u ∈ (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L) := by
    rw [hperf]; exact LieSubmodule.mem_top u
  have hspan := LieSubmodule.lieIdeal_oper_eq_linear_span' (R := K) (L := L) (M := L)
    (I := (⊤ : LieIdeal K L)) (N := (⊤ : LieIdeal K L))
  have hu' := (SetLike.ext_iff.mp hspan u).mp hu
  refine LinearMap.eqOn_span ?_ hu'
  intro m hm
  obtain ⟨x, -, y, -, rfl⟩ := hm
  exact hb x y

/-- Every element of the Witt algebra lies in a subspace `I` containing all brackets. -/
lemma witt_span (I : LieIdeal K (witt K)) (hb : ∀ x y : witt K, ⁅x, y⁆ ∈ I) (x : witt K) : x ∈ I := by
  induction x using witt_induction with
  | h0 => exact zero_mem _
  | hadd x y hx hy => exact add_mem hx hy
  | hL n a =>
    refine SMulMemClass.smul_mem a ?_
    by_cases hn : n = 0
    · subst hn
      have h : wittL K 0 = (2⁻¹ : K) • ⁅wittL K 1, wittL K (-1)⁆ := by
        rw [lie_wittL, smul_smul]; norm_num
      rw [h]; exact SMulMemClass.smul_mem _ (hb _ _)
    · have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
      have h : wittL K n = ((n : K)⁻¹) • ⁅wittL K n, wittL K 0⁆ := by
        rw [lie_wittL, smul_smul]; simp [hn']
      rw [h]; exact SMulMemClass.smul_mem _ (hb _ _)

/-- **The Witt algebra is perfect**: it is spanned by its brackets. -/
theorem witt_perfect : ⁅(⊤ : LieIdeal K (witt K)), (⊤ : LieIdeal K (witt K))⁆ = ⊤ :=
  eq_top_iff.mpr fun x _ => witt_span _ (fun x y => lie_mem_top_lie x y) x

/-- `⁅L₁, L₋₁⁆ = 2 L₀` in the Virasoro algebra. -/
lemma lie_virL_one_neg : ⁅virL K 1, virL K (-1)⁆ = (2 : K) • virL K 0 := by
  rw [lie_virL]; norm_num

/-- `⁅L₂, L₋₂⁆ = 4 L₀ + C / 2` in the Virasoro algebra. -/
lemma lie_virL_two_neg : ⁅virL K 2, virL K (-2)⁆ = (4 : K) • virL K 0 + (2⁻¹ : K) • virC K := by
  rw [lie_virL]; norm_num

omit [CharZero K] in
/-- `⁅Lₙ, L₀⁆ = n Lₙ` in the Virasoro algebra, for `n ≠ 0`. -/
lemma lie_virL_zero (n : ℤ) (hn : n ≠ 0) : ⁅virL K n, virL K 0⁆ = (n : K) • virL K n := by
  rw [lie_virL]; simp [hn]

/-- Every element of the Virasoro algebra lies in a subspace `I` containing all brackets. -/
lemma virasoro_span (I : LieIdeal K (virasoro K)) (hb : ∀ x y : virasoro K, ⁅x, y⁆ ∈ I)
    (x : virasoro K) : x ∈ I := by
  have h0 : virL K 0 ∈ I := by
    have h : virL K 0 = (2⁻¹ : K) • ⁅virL K 1, virL K (-1)⁆ := by
      rw [lie_virL_one_neg, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
    rw [h]; exact SMulMemClass.smul_mem _ (hb _ _)
  have hL : ∀ n : ℤ, virL K n ∈ I := by
    intro n
    by_cases hn : n = 0
    · subst hn; exact h0
    · have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
      have h : virL K n = ((n : K)⁻¹) • ⁅virL K n, virL K 0⁆ := by
        rw [lie_virL_zero n hn, smul_smul, inv_mul_cancel₀ hn', one_smul]
      rw [h]; exact SMulMemClass.smul_mem _ (hb _ _)
  have hC : virC K ∈ I := by
    have h : virC K = (2 : K) • (⁅virL K 2, virL K (-2)⁆ - (4 : K) • virL K 0) := by
      rw [lie_virL_two_neg]; module
    rw [h]
    exact SMulMemClass.smul_mem _ (sub_mem (hb _ _) (SMulMemClass.smul_mem _ h0))
  have hwitt : ∀ y : witt K, LieAlgebra.ofProd (virasoroCocycle K) (y, 0) ∈ I := by
    intro y
    induction y using witt_induction with
    | h0 =>
      have e0 : LieAlgebra.ofProd (virasoroCocycle K) ((0 : witt K), (0 : wittTriv K)) = 0 := rfl
      rw [e0]; exact zero_mem _
    | hadd y z hy hz =>
      have e : LieAlgebra.ofProd (virasoroCocycle K) (y + z, 0) =
          LieAlgebra.ofProd (virasoroCocycle K) (y, 0) + LieAlgebra.ofProd (virasoroCocycle K) (z, 0) := by
        rw [← LieAlgebra.of_add]; simp
      rw [e]; exact add_mem hy hz
    | hL n a =>
      have e : LieAlgebra.ofProd (virasoroCocycle K) (a • wittL K n, 0) = a • virL K n := by
        rw [virL, ← LieAlgebra.of_smul]; simp
      rw [e]; exact SMulMemClass.smul_mem a (hL n)
  obtain ⟨⟨y, r⟩, rfl⟩ := (LieAlgebra.ofProd (virasoroCocycle K)).surjective x
  have hsplit : LieAlgebra.ofProd (virasoroCocycle K) (y, r) =
      LieAlgebra.ofProd (virasoroCocycle K) (y, 0) + (TrivialLieModule.equiv K (witt K) K r) • virC K := by
    rw [virC, ← LieAlgebra.of_smul, ← LieAlgebra.of_add]
    congr 1
    refine Prod.ext (by simp) ?_
    apply (TrivialLieModule.equiv K (witt K) K).injective
    simp
  rw [hsplit]
  exact add_mem (hwitt y) (SMulMemClass.smul_mem _ hC)

/-- **The Virasoro algebra is perfect.** -/
theorem virasoro_perfect : ⁅(⊤ : LieIdeal K (virasoro K)), (⊤ : LieIdeal K (virasoro K))⁆ = ⊤ :=
  eq_top_iff.mpr fun x _ => virasoro_span _ (fun x y => lie_mem_top_lie x y) x

/-! ### Cocycles with values in a trivial module -/

/-- The Virasoro cocycle with values `a` in a trivial module `V`: `(Lₘ, Lₙ) ↦ (m³ - m)/12 δ_{m+n,0} • a`. -/
noncomputable def virasoroCocycleVec (V : Type*) [AddCommGroup V] [Module K V] (a : V) :
    twoCochain K (witt K) (TrivialLieModule K (witt K) V) where
  val := (virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K).compr₂
    ((TrivialLieModule.equiv K (witt K) V).symm.toLinearMap ∘ₗ LinearMap.toSpanSingleton K V a ∘ₗ
      (TrivialLieModule.equiv K (witt K) K).toLinearMap)
  property := mem_twoCochain_iff.mpr fun x => by
    have h0 : (virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) x x = 0 :=
      twoCochain_alt (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) x
    simp only [LinearMap.compr₂_apply, h0, map_zero]

section vec

variable {V : Type*} [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- The value of `virasoroCocycleVec V a` is the scalar value of the Virasoro cocycle times `a`. -/
lemma virasoroCocycleVec_apply (a : V) (x y : witt K) :
    TrivialLieModule.equiv K (witt K) V (virasoroCocycleVec V a x y) =
      TrivialLieModule.equiv K (witt K) K
        ((virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) x y) • a := by
  rfl

omit [CharZero K] in
/-- The values of `virasoroCocycleVec V a` on the basis. -/
lemma virasoroCocycleVec_wittL (a : V) (m n : ℤ) :
    TrivialLieModule.equiv K (witt K) V (virasoroCocycleVec V a (wittL K m) (wittL K n)) =
      (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) • a := by
  rw [virasoroCocycleVec_apply]
  exact congrArg (fun r : K => r • a) (cv_virasoro (K := K) m n)

omit [CharZero K] in
/-- Addition of 2-cochains, read through the identification with `V`. -/
lemma eV_add_apply (c c' : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (x y : witt K) :
    TrivialLieModule.equiv K (witt K) V ((c + c') x y) =
      TrivialLieModule.equiv K (witt K) V (c x y) + TrivialLieModule.equiv K (witt K) V (c' x y) := by
  rw [add_apply_apply, map_add]

omit [CharZero K] in
/-- A coboundary with values in a trivial module. -/
lemma eV_d₁₂_apply (f : witt K →ₗ[K] TrivialLieModule K (witt K) V) (x y : witt K) :
    TrivialLieModule.equiv K (witt K) V (d₁₂ K (witt K) (TrivialLieModule K (witt K) V) f x y) =
      -(TrivialLieModule.equiv K (witt K) V (f ⁅x, y⁆)) := by
  rw [d₁₂_apply_apply_ofTrivial, map_neg]

omit [CharZero K] in
/-- A coboundary with values in a trivial module, on the basis. -/
lemma eV_d₁₂_wittL (f : witt K →ₗ[K] TrivialLieModule K (witt K) V) (m n : ℤ) :
    TrivialLieModule.equiv K (witt K) V (d₁₂ K (witt K) (TrivialLieModule K (witt K) V) f (wittL K m) (wittL K n)) =
      -(((m - n : ℤ) : K) • TrivialLieModule.equiv K (witt K) V (f (wittL K (m + n)))) := by
  rw [eV_d₁₂_apply, lie_wittL, map_smul, map_smul]

omit [CharZero K] in
/-- The values of `virasoroCocycleVec V b + d f` on the basis. -/
lemma vec_eval (b : V) (g : witt K →ₗ[K] TrivialLieModule K (witt K) V) (m n : ℤ) :
    TrivialLieModule.equiv K (witt K) V
        ((virasoroCocycleVec V b + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) g :
          twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (wittL K m) (wittL K n)) =
      (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) • b -
        ((m - n : ℤ) : K) • TrivialLieModule.equiv K (witt K) V (g (wittL K (m + n))) := by
  rw [eV_add_apply, virasoroCocycleVec_wittL, eV_d₁₂_wittL, ← sub_eq_add_neg]

/-- The value of `virasoroCocycleVec V b + d g` at `(L₁, L₋₁)`. -/
lemma vec_eval_11 (b : V) (g : witt K →ₗ[K] TrivialLieModule K (witt K) V) :
    TrivialLieModule.equiv K (witt K) V
        ((virasoroCocycleVec V b + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) g :
          twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (wittL K 1) (wittL K (-1))) =
      -((2 : K) • TrivialLieModule.equiv K (witt K) V (g (wittL K 0))) := by
  rw [vec_eval]; norm_num

/-- The value of `virasoroCocycleVec V b + d g` at `(L₂, L₋₂)`. -/
lemma vec_eval_22 (b : V) (g : witt K →ₗ[K] TrivialLieModule K (witt K) V) :
    TrivialLieModule.equiv K (witt K) V
        ((virasoroCocycleVec V b + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) g :
          twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (wittL K 2) (wittL K (-2))) =
      (2⁻¹ : K) • b - (4 : K) • TrivialLieModule.equiv K (witt K) V (g (wittL K 0)) := by
  rw [vec_eval]; norm_num

end vec

/-! ### The scalar cocycles in explicit form -/

/-- The multiple of the Virasoro cocycle in a scalar 2-cochain, read off from its values at `(L₁, L₋₁)` and
`(L₂, L₋₂)`. -/
noncomputable def coefA (ω : twoCochain K (witt K) (wittTriv K)) : K :=
  2 * (cv ω 2 (-2) - 2 * cv ω 1 (-1))

/-- The values on the basis of the 1-cochain with `ω = coefA ω • vir + d₁₂ F`, read off from the values of `ω`. -/
noncomputable def coefG (ω : twoCochain K (witt K) (wittTriv K)) (k : ℤ) : K :=
  if k = 0 then -cv ω 1 (-1) / 2 else cv ω 0 k / (k : K)

/-- **Explicit form of a scalar 2-cocycle of the Witt algebra**: on the basis,
`ω(Lₘ, Lₙ) = A (m³ - m)/12 δ_{m+n,0} - (m - n) G(m + n)` with `A` and `G` given by values of `ω`. -/
lemma scalar_formula {ω : twoCochain K (witt K) (wittTriv K)} (hω : ω ∈ twoCocycle K (witt K) (wittTriv K))
    (m n : ℤ) :
    cv ω m n = coefA ω * (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) -
      ((m - n : ℤ) : K) * coefG ω (m + n) := by
  obtain ⟨A', f, hf⟩ := witt_twoCocycle_eq hω
  obtain ⟨g, hH⟩ : ∃ g : ℤ → K, ∀ m n : ℤ, cv ω m n =
      A' * (if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0) - ((m - n : ℤ) : K) * g (m + n) := by
    refine ⟨fun k => TrivialLieModule.equiv K (witt K) K (f (wittL K k)), fun m n => ?_⟩
    have := congrArg (fun c : twoCochain K (witt K) (wittTriv K) => cv c m n) hf
    simp only [cv_add, cv_smul, cv_virasoro, cv_d₁₂] at this
    rw [this]; ring
  have h1 : cv ω 1 (-1) = -(2 * g 0) := by
    have := hH 1 (-1)
    norm_num at this
    linear_combination this
  have h2 : cv ω 2 (-2) = A' / 2 - 4 * g 0 := by
    have := hH 2 (-2)
    norm_num at this
    linear_combination this
  have hA : coefA ω = A' := by
    unfold coefA; rw [h1, h2]; ring
  have hG : ∀ k : ℤ, g k = coefG ω k := by
    intro k
    unfold coefG
    by_cases hk : k = 0
    · subst hk; rw [ite_eq_left rfl, h1]; ring
    · rw [ite_eq_right hk]
      have hk' : (k : K) ≠ 0 := by exact_mod_cast hk
      have e : cv ω 0 k = (k : K) * g k := by
        have := hH 0 k
        simp only [zero_add] at this
        rw [ite_eq_right hk] at this
        push_cast at this
        linear_combination this
      rw [e, eq_div_iff hk']; ring
  rw [hH m n, hA, hG]

/-! ### Cocycles with values in a vector space -/

section vec2

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The values of a 2-cochain with values in a trivial module `V` on the basis. -/
noncomputable def cvV (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (m n : ℤ) : V :=
  TrivialLieModule.equiv K (witt K) V (ω (wittL K m) (wittL K n))

/-- A linear functional on `V`, as a linear map from the trivial module on `V` to the trivial module on `K`. -/
noncomputable def dualMap (ℓ : Module.Dual K V) : TrivialLieModule K (witt K) V →ₗ[K] wittTriv K :=
  (TrivialLieModule.equiv K (witt K) K).symm.toLinearMap ∘ₗ ℓ ∘ₗ (TrivialLieModule.equiv K (witt K) V).toLinearMap

/-- Composing a 2-cochain with a linear functional on its values. -/
noncomputable def postDual (ℓ : Module.Dual K V) (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) :
    twoCochain K (witt K) (wittTriv K) where
  val := ω.1.compr₂ (dualMap ℓ)
  property := mem_twoCochain_iff.mpr fun x => by
    have h0 : ω.1 x x = 0 := twoCochain_alt ω x
    simp only [LinearMap.compr₂_apply, h0, map_zero]

omit [CharZero K] in
/-- The basis values of `postDual ℓ ω` are `ℓ` applied to those of `ω`. -/
lemma cv_postDual (ℓ : Module.Dual K V) (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (m n : ℤ) :
    cv (postDual ℓ ω) m n = ℓ (cvV ω m n) := by
  rfl

omit [CharZero K] in
/-- Composing a cocycle with a linear functional gives a scalar cocycle. -/
lemma postDual_mem (ℓ : Module.Dual K V) {ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)}
    (hω : ω ∈ twoCocycle K (witt K) (TrivialLieModule K (witt K) V)) :
    postDual ℓ ω ∈ twoCocycle K (witt K) (wittTriv K) := by
  rw [mem_twoCocycle_iff_of_trivial] at hω ⊢
  intro x y z
  change dualMap ℓ (ω x ⁅y, z⁆) = dualMap ℓ (ω ⁅x, y⁆ z) + dualMap ℓ (ω y ⁅x, z⁆)
  rw [← map_add, hω x y z]

/-- The vector `a` with `ω = vir ⊗ a + d F`. -/
noncomputable def AV (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) : V :=
  (2 : K) • (cvV ω 2 (-2) - (2 : K) • cvV ω 1 (-1))

/-- The values on the basis of the 1-cochain `F` with `ω = vir ⊗ a + d F`. -/
noncomputable def GV (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (k : ℤ) : V :=
  if k = 0 then (-(1 / 2 : K)) • cvV ω 1 (-1) else ((k : K)⁻¹) • cvV ω 0 k

/-- The 1-cochain `F` with `ω = vir ⊗ a + d F`. -/
noncomputable def FV (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) :
    witt K →ₗ[K] TrivialLieModule K (witt K) V :=
  (TrivialLieModule.equiv K (witt K) V).symm.toLinearMap ∘ₗ Finsupp.linearCombination K (GV ω) ∘ₗ
    (witt.toFinsupp K).toLinearMap

omit [CharZero K] in
/-- The basis values of `FV ω`. -/
lemma eV_FV (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (k : ℤ) :
    TrivialLieModule.equiv K (witt K) V (FV ω (wittL K k)) = GV ω k := by
  change TrivialLieModule.equiv K (witt K) V ((TrivialLieModule.equiv K (witt K) V).symm
    (Finsupp.linearCombination K (GV ω) (Finsupp.single k 1))) = _
  simp

omit [CharZero K] in
/-- `ℓ` applied to `AV ω` is `coefA` of the composite cochain. -/
lemma dual_AV (ℓ : Module.Dual K V) (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) :
    ℓ (AV ω) = coefA (postDual ℓ ω) := by
  unfold AV coefA
  simp only [map_smul, map_sub, cv_postDual, smul_eq_mul]

/-- `ℓ` applied to `GV ω k` is `coefG` of the composite cochain. -/
lemma dual_GV (ℓ : Module.Dual K V) (ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (k : ℤ) :
    ℓ (GV ω k) = coefG (postDual ℓ ω) k := by
  unfold GV coefG
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk, map_smul, cv_postDual, smul_eq_mul]; ring
  · rw [ite_eq_right hk, ite_eq_right hk, map_smul, cv_postDual, smul_eq_mul]; ring

end vec2

/-- **Every 2-cocycle of the Witt algebra with values in a trivial module `V` is `vir ⊗ a` plus a coboundary.** -/
theorem witt_twoCocycle_eq_vec {V : Type*} [AddCommGroup V] [Module K V]
    {ω : twoCochain K (witt K) (TrivialLieModule K (witt K) V)}
    (hω : ω ∈ twoCocycle K (witt K) (TrivialLieModule K (witt K) V)) :
    ∃ (a : V) (f : witt K →ₗ[K] TrivialLieModule K (witt K) V),
      ω = virasoroCocycleVec V a + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) f := by
  refine ⟨AV ω, FV ω, ?_⟩
  refine Subtype.ext (witt_bilin_ext fun m n => ?_)
  apply (TrivialLieModule.equiv K (witt K) V).injective
  change TrivialLieModule.equiv K (witt K) V (ω (wittL K m) (wittL K n)) =
    TrivialLieModule.equiv K (witt K) V
      ((virasoroCocycleVec V (AV ω) + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) (FV ω) :
        twoCochain K (witt K) (TrivialLieModule K (witt K) V)) (wittL K m) (wittL K n))
  rw [vec_eval, eV_FV]
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun ℓ => ?_)
  rw [map_sub, sub_eq_zero]
  have e1 : ℓ (TrivialLieModule.equiv K (witt K) V (ω (wittL K m) (wittL K n))) = cv (postDual ℓ ω) m n :=
    (cv_postDual ℓ ω m n).symm
  rw [e1, map_sub, map_smul, map_smul, dual_AV, dual_GV, scalar_formula (postDual_mem ℓ hω) m n]
  simp only [smul_eq_mul]
  ring

/-- **The vector `a` is unique.** -/
theorem witt_twoCocycle_unique_vec {V : Type*} [AddCommGroup V] [Module K V] {a a' : V}
    {f f' : witt K →ₗ[K] TrivialLieModule K (witt K) V}
    (h : virasoroCocycleVec V a + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) f =
      virasoroCocycleVec V a' + d₁₂ K (witt K) (TrivialLieModule K (witt K) V) f') : a = a' := by
  have h11 := congrArg (fun c : twoCochain K (witt K) (TrivialLieModule K (witt K) V) =>
    TrivialLieModule.equiv K (witt K) V (c (wittL K 1) (wittL K (-1)))) h
  have h22 := congrArg (fun c : twoCochain K (witt K) (TrivialLieModule K (witt K) V) =>
    TrivialLieModule.equiv K (witt K) V (c (wittL K 2) (wittL K (-2)))) h
  simp only [vec_eval_11, vec_eval_22] at h11 h22
  have hu : TrivialLieModule.equiv K (witt K) V (f (wittL K 0)) =
      TrivialLieModule.equiv K (witt K) V (f' (wittL K 0)) :=
    smul_right_injective V (two_ne_zero : (2 : K) ≠ 0) (neg_inj.mp h11)
  rw [hu] at h22
  exact smul_right_injective V (inv_ne_zero (two_ne_zero : (2 : K) ≠ 0)) (sub_left_inj.mp h22)

/-! ### The Virasoro algebra as a central extension -/

/-- The Virasoro algebra as a vector space: the product of the Witt algebra and the centre. -/
noncomputable def virEquiv (K : Type*) [Field K] : virasoro K ≃ₗ[K] witt K × wittTriv K where
  toFun x := (LieAlgebra.ofProd (virasoroCocycle K)).symm x
  invFun x := LieAlgebra.ofProd (virasoroCocycle K) x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := (LieAlgebra.ofProd (virasoroCocycle K)).apply_symm_apply x
  right_inv x := (LieAlgebra.ofProd (virasoroCocycle K)).symm_apply_apply x

omit [CharZero K] in
/-- `virEquiv` on a pair. -/
lemma virEquiv_ofProd (y : witt K) (r : wittTriv K) :
    virEquiv K (LieAlgebra.ofProd (virasoroCocycle K) (y, r)) = (y, r) := rfl

omit [CharZero K] in
/-- The bracket of the Virasoro algebra on pairs: `⁅(x, c), (y, d)⁆ = (⁅x, y⁆, ω(x, y))`. -/
lemma lie_ofProd (y1 y2 : witt K) (r1 r2 : wittTriv K) :
    ⁅LieAlgebra.ofProd (virasoroCocycle K) (y1, r1), LieAlgebra.ofProd (virasoroCocycle K) (y2, r2)⁆ =
      LieAlgebra.ofProd (virasoroCocycle K)
        (⁅y1, y2⁆, (virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) y1 y2) := by
  rw [LieAlgebra.bracket_ofTwoCocycle]
  simp [trivial_lie_zero]

set_option linter.unusedSectionVars false in
/-- The Virasoro algebra is itself a central extension of the Witt algebra: `virProj` is surjective and its kernel
is central. -/
theorem virasoro_isCentralExtension :
    Function.Surjective (virProj K) ∧ ∀ x ∈ (virProj K).ker, ∀ y : virasoro K, ⁅x, y⁆ = 0 := by
  constructor
  · intro x
    exact ⟨LieAlgebra.ofProd (virasoroCocycle K) (x, 0), rfl⟩
  · intro x hx y
    obtain ⟨⟨x1, x2⟩, rfl⟩ := (LieAlgebra.ofProd (virasoroCocycle K)).surjective x
    have hx1 : x1 = 0 := LieHom.mem_ker.mp hx
    subst hx1
    obtain ⟨⟨y1, y2⟩, rfl⟩ := (LieAlgebra.ofProd (virasoroCocycle K)).surjective y
    rw [lie_ofProd]
    simp
    rfl

/-- **The Virasoro algebra is the universal central extension of the Witt algebra**: for every central extension
`p : E → witt K` (surjective, with central kernel) there is exactly one Lie algebra homomorphism
`φ : virasoro K → E` with `p ∘ φ = virProj K`. -/
theorem virasoro_universal {E : Type*} [LieRing E] [LieAlgebra K E] (p : E →ₗ⁅K⁆ witt K)
    (hp : Function.Surjective p) (hc : ∀ x ∈ p.ker, ∀ y : E, ⁅x, y⁆ = 0) :
    ∃! φ : virasoro K →ₗ⁅K⁆ E, p.comp φ = virProj K := by
  -- the bracket of two elements depends only on their images in the Witt algebra
  have hker : ∀ e e' : E, p e = p e' → e - e' ∈ p.ker := fun e e' h => by
    rw [LieHom.mem_ker, map_sub, h, sub_self]
  have hbr : ∀ e1 e1' e2 e2' : E, p e1 = p e1' → p e2 = p e2' → ⁅e1, e2⁆ = ⁅e1', e2'⁆ := by
    intro e1 e1' e2 e2' h1 h2
    have k1 : ⁅e1 - e1', e2⁆ = 0 := hc _ (hker _ _ h1) _
    have k2 : ⁅e1', e2 - e2'⁆ = 0 := by
      rw [← lie_skew, hc (e2 - e2') (hker _ _ h2) e1', neg_zero]
    rw [sub_lie, sub_eq_zero] at k1
    rw [lie_sub, sub_eq_zero] at k2
    exact k1.trans k2
  -- a linear section of `p`
  obtain ⟨s, hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs' : ∀ x, p (s x) = x := fun x => LinearMap.congr_fun hs x
  have hpk : ∀ k : ↥p.ker, p (k : E) = 0 := fun k => LieHom.mem_ker.mp k.2
  have hmem : ∀ x y : witt K, ⁅s x, s y⁆ - s ⁅x, y⁆ ∈ p.ker := fun x y => by
    rw [LieHom.mem_ker]; simp [hs']
  -- the 2-cocycle of the extension with values in the kernel
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : witt K →ₗ[K] witt K →ₗ[K] ↥p.ker, ∀ x y : witt K,
      ((Ω x y : ↥p.ker) : E) = ⁅s x, s y⁆ - s ⁅x, y⁆ :=
    ⟨LinearMap.mk₂ K (fun x y => (⟨⁅s x, s y⁆ - s ⁅x, y⁆, hmem x y⟩ : ↥p.ker))
      (fun x x' y => Subtype.ext (by
        change ⁅s (x + x'), s y⁆ - s ⁅x + x', y⁆ = (⁅s x, s y⁆ - s ⁅x, y⁆) + (⁅s x', s y⁆ - s ⁅x', y⁆)
        simp only [map_add, add_lie]; abel))
      (fun c x y => Subtype.ext (by
        change ⁅s (c • x), s y⁆ - s ⁅c • x, y⁆ = c • (⁅s x, s y⁆ - s ⁅x, y⁆)
        simp only [map_smul, smul_lie, smul_sub]))
      (fun x y y' => Subtype.ext (by
        change ⁅s x, s (y + y')⁆ - s ⁅x, y + y'⁆ = (⁅s x, s y⁆ - s ⁅x, y⁆) + (⁅s x, s y'⁆ - s ⁅x, y'⁆)
        simp only [map_add, lie_add]; abel))
      (fun c x y => Subtype.ext (by
        change ⁅s x, s (c • y)⁆ - s ⁅x, c • y⁆ = c • (⁅s x, s y⁆ - s ⁅x, y⁆)
        simp only [map_smul, lie_smul, smul_sub])),
     fun x y => rfl⟩
  have hΩ0 : ∀ x, Ω x x = 0 := fun x => Subtype.ext (by rw [hΩ]; simp)
  obtain ⟨ωc, hωc⟩ : ∃ ωc : twoCochain K (witt K) (TrivialLieModule K (witt K) ↥p.ker),
      ∀ x y, TrivialLieModule.equiv K (witt K) ↥p.ker (ωc x y) = Ω x y :=
    ⟨⟨Ω.compr₂ (TrivialLieModule.equiv K (witt K) ↥p.ker).symm.toLinearMap,
      mem_twoCochain_iff.mpr fun x => by simp only [LinearMap.compr₂_apply, hΩ0, map_zero]⟩,
     fun x y => rfl⟩
  have hωcoc : ωc ∈ twoCocycle K (witt K) (TrivialLieModule K (witt K) ↥p.ker) := by
    rw [mem_twoCocycle_iff_of_trivial]
    intro x y z
    apply (TrivialLieModule.equiv K (witt K) ↥p.ker).injective
    rw [map_add, hωc, hωc, hωc]
    apply Subtype.ext
    change ((Ω x ⁅y, z⁆ : ↥p.ker) : E) = ((Ω ⁅x, y⁆ z : ↥p.ker) : E) + ((Ω y ⁅x, z⁆ : ↥p.ker) : E)
    rw [hΩ, hΩ, hΩ]
    have h1 : ⁅s x, s ⁅y, z⁆⁆ = ⁅s x, ⁅s y, s z⁆⁆ := hbr _ _ _ _ rfl (by simp [hs'])
    have h2 : ⁅s ⁅x, y⁆, s z⁆ = ⁅⁅s x, s y⁆, s z⁆ := hbr _ _ _ _ (by simp [hs']) rfl
    have h3 : ⁅s y, s ⁅x, z⁆⁆ = ⁅s y, ⁅s x, s z⁆⁆ := hbr _ _ _ _ rfl (by simp [hs'])
    have j : s ⁅x, ⁅y, z⁆⁆ = s ⁅⁅x, y⁆, z⁆ + s ⁅y, ⁅x, z⁆⁆ := by
      rw [← map_add, ← leibniz_lie]
    rw [h1, h2, h3, j, leibniz_lie (s x) (s y) (s z)]
    abel
  obtain ⟨a, f, hf⟩ := witt_twoCocycle_eq_vec hωcoc
  have hkey : ∀ x y : witt K, ⁅s x, s y⁆ = s ⁅x, y⁆ +
      ((TrivialLieModule.equiv K (witt K) K ((virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) x y) • a +
        -(TrivialLieModule.equiv K (witt K) ↥p.ker (f ⁅x, y⁆)) : ↥p.ker) : E) := by
    intro x y
    have h := congrArg (fun c : twoCochain K (witt K) (TrivialLieModule K (witt K) ↥p.ker) =>
      TrivialLieModule.equiv K (witt K) ↥p.ker (c x y)) hf
    simp only [hωc, eV_add_apply, virasoroCocycleVec_apply, eV_d₁₂_apply] at h
    have h' := hΩ x y
    rw [h] at h'
    exact sub_eq_iff_eq_add'.mp h'.symm
  -- the linear map `φ (x, c) = s x + c a - F x`
  obtain ⟨κ, hκ⟩ : ∃ κ : witt K × wittTriv K →ₗ[K] ↥p.ker, ∀ (y : witt K) (r : wittTriv K),
      κ (y, r) = TrivialLieModule.equiv K (witt K) K r • a -
        TrivialLieModule.equiv K (witt K) ↥p.ker (f y) :=
    ⟨(LinearMap.toSpanSingleton K ↥p.ker a ∘ₗ (TrivialLieModule.equiv K (witt K) K).toLinearMap ∘ₗ
        LinearMap.snd K (witt K) (wittTriv K)) -
      ((TrivialLieModule.equiv K (witt K) ↥p.ker).toLinearMap ∘ₗ f ∘ₗ LinearMap.fst K (witt K) (wittTriv K)),
     fun y r => rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : witt K × wittTriv K →ₗ[K] E, ∀ z : witt K × wittTriv K,
      ψ' z = s z.1 + ((κ z : ↥p.ker) : E) :=
    ⟨s ∘ₗ LinearMap.fst K (witt K) (wittTriv K) + p.ker.incl.toLinearMap ∘ₗ κ,
     fun z => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : virasoro K →ₗ[K] E, ∀ (y : witt K) (r : wittTriv K),
      ψ (LieAlgebra.ofProd (virasoroCocycle K) (y, r)) = s y + ((κ (y, r) : ↥p.ker) : E) :=
    ⟨ψ' ∘ₗ (virEquiv K).toLinearMap, fun y r => hψ' (y, r)⟩
  have hpk' : ∀ (y : witt K) (r : wittTriv K),
      p (ψ (LieAlgebra.ofProd (virasoroCocycle K) (y, r))) = y := fun y r => by
    rw [hψ, map_add, hs', hpk, add_zero]
  have hpψ : ∀ u : virasoro K, p (ψ u) = virProj K u := by
    intro u
    obtain ⟨⟨y, r⟩, rfl⟩ := (LieAlgebra.ofProd (virasoroCocycle K)).surjective u
    exact hpk' y r
  have hψlie : ∀ u v : virasoro K, ψ ⁅u, v⁆ = ⁅ψ u, ψ v⁆ := by
    intro u v
    obtain ⟨⟨y1, r1⟩, rfl⟩ := (LieAlgebra.ofProd (virasoroCocycle K)).surjective u
    obtain ⟨⟨y2, r2⟩, rfl⟩ := (LieAlgebra.ofProd (virasoroCocycle K)).surjective v
    have hb : ⁅ψ (LieAlgebra.ofProd (virasoroCocycle K) (y1, r1)),
        ψ (LieAlgebra.ofProd (virasoroCocycle K) (y2, r2))⁆ = ⁅s y1, s y2⁆ :=
      hbr _ _ _ _ ((hpk' y1 r1).trans (hs' y1).symm) ((hpk' y2 r2).trans (hs' y2).symm)
    rw [hb, lie_ofProd, hψ, hkey, hκ, sub_eq_add_neg]
  obtain ⟨φ, hφ⟩ : ∃ φ : virasoro K →ₗ⁅K⁆ E, ∀ u, φ u = ψ u :=
    ⟨{ toLinearMap := ψ, map_lie' := fun {u v} => hψlie u v }, fun u => rfl⟩
  have hpφ : ∀ u, p (φ u) = virProj K u := fun u => by rw [hφ, hpψ]
  refine ⟨φ, LieHom.ext fun u => ?_, fun φ' hφ' => ?_⟩
  · rw [LieHom.comp_apply, hpφ]
  · have hp' : ∀ u, p (φ' u) = virProj K u := fun u =>
      congrArg (fun F : virasoro K →ₗ⁅K⁆ witt K => F u) hφ'
    have hlin : φ'.toLinearMap = φ.toLinearMap := by
      apply eq_of_bracket_eq virasoro_perfect
      intro u v
      change φ' ⁅u, v⁆ = φ ⁅u, v⁆
      rw [LieHom.map_lie, LieHom.map_lie]
      exact hbr _ _ _ _ ((hp' u).trans (hpφ u).symm) ((hp' v).trans (hpφ v).symm)
    exact LieHom.ext fun u => LinearMap.congr_fun hlin u

end Lightlike.CFT
