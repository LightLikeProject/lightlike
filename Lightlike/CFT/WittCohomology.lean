import Lightlike.CFT.Virasoro

/-!
# The second cohomology of the Witt algebra with trivial coefficients

Over a field of characteristic zero, every 2-cocycle of the Witt algebra with values in the trivial module is a
multiple of the Virasoro cocycle `(m³ - m)/12 · δ_{m+n,0}` plus a coboundary (`witt_twoCocycle_eq`), and the multiple is
unique (`witt_twoCocycle_unique`, since the Virasoro cocycle is not a coboundary, `virasoroCocycle_not_coboundary`):
the second cohomology is one-dimensional, spanned by the Virasoro class. Over `ℂ`: `witt_twoCocycle_complex`,
`virasoroCocycle_not_coboundary_complex`. This is the Lemma of Rosellen, *A Course in Vertex Algebra*,
§2.1.5, whose universal cocycle `n³ δ_{n+m,0}` differs from ours by the coboundary `n δ_{n+m,0}` (`shiftCochain_eq_d₁₂`)
and the factor `12`.

The proof is Rosellen's: subtracting the coboundary of `Lₙ ↦ -ω(L₀, Lₙ)/n` makes `ω(L₀, ·) = 0` (`normalize_L0`); then
the cocycle condition at `(L₀, L_m, Lₙ)` gives `(m + n) ω(L_m, Lₙ) = 0` (`cv_eq_zero_of_L0`), and at `(L_m, L₁, L_{-m-1})`
the recursion `(m + 2) c_m = (m - 1) c_{m+1} + (2m + 1) c₁` for `c_m = ω(L_m, L_{-m})`, whose solutions are
`A (m³ - m)/12 + B m` (`cv_diag`). Control: a symmetric form such as `δ_{m+n,0}` is not even a 2-cochain
(`symmDelta_not_twoCochain`).

The cocycle `m δ_{m+n,0}` (`shiftCocycle`) is the coboundary of `L₀ ↦ -1/2` (`shiftCochain_eq_d₁₂`), so its extension
splits: it is isomorphic to the trivial extension by the translation by the coboundary (`shiftCocycle_split`, Mathlib's
`LieEquiv.ofCoboundary`), and it has a Lie algebra section of the projection (`shiftCocycle_section`).
-/

namespace Lightlike.CFT

open LieAlgebra LieModule.Cohomology

variable {K : Type*} [Field K]

/-- The values of a 2-cochain on the basis, in `K`. -/
noncomputable def cv (ω : twoCochain K (witt K) (wittTriv K)) (m n : ℤ) : K :=
  TrivialLieModule.equiv K (witt K) K (ω (wittL K m) (wittL K n))

/-- Two bilinear maps on the Witt algebra agree when they agree on the basis. -/
lemma witt_bilin_ext {M : Type*} [AddCommGroup M] [Module K M] {B B' : witt K →ₗ[K] witt K →ₗ[K] M}
    (h : ∀ m n : ℤ, B (wittL K m) (wittL K n) = B' (wittL K m) (wittL K n)) : B = B' := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  induction x using witt_induction with
  | h0 => simp
  | hadd x x' hx hx' => simp [hx, hx']
  | hL m a =>
    induction y using witt_induction with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_smul, LinearMap.smul_apply, map_add] at hy hy' ⊢; rw [hy, hy']
    | hL n b => simp only [map_smul, LinearMap.smul_apply, h m n]

/-- The cocycle condition on basis vectors. -/
lemma cocycle_basis {ω : twoCochain K (witt K) (wittTriv K)} (hω : ω ∈ twoCocycle K (witt K) (wittTriv K))
    (m n p : ℤ) :
    ((n - p : ℤ) : K) * cv ω m (n + p) = ((m - n : ℤ) : K) * cv ω (m + n) p + ((m - p : ℤ) : K) * cv ω n (m + p) := by
  rw [mem_twoCocycle_iff_of_trivial] at hω
  have := congrArg (TrivialLieModule.equiv K (witt K) K) (hω (wittL K m) (wittL K n) (wittL K p))
  simp only [lie_wittL, map_smul, LinearMap.smul_apply, map_add, smul_eq_mul] at this
  simpa [cv] using this


lemma cv_add (ω ω' : twoCochain K (witt K) (wittTriv K)) (m n : ℤ) : cv (ω + ω') m n = cv ω m n + cv ω' m n := by
  simp [cv, add_apply_apply]

lemma cv_smul (r : K) (ω : twoCochain K (witt K) (wittTriv K)) (m n : ℤ) : cv (r • ω) m n = r * cv ω m n := by
  simp [cv, smul_apply_apply]

lemma cv_skew (ω : twoCochain K (witt K) (wittTriv K)) (m n : ℤ) : cv ω n m = -cv ω m n := by
  simp only [cv, ← twoCochain_skew ω (wittL K m) (wittL K n), map_neg]

lemma cv_self (ω : twoCochain K (witt K) (wittTriv K)) (m : ℤ) : cv ω m m = 0 := by
  simp [cv, twoCochain_alt]

/-- A 1-cochain given by its values on the basis. -/
noncomputable def oneCochainOf (g : ℤ → K) : witt K →ₗ[K] wittTriv K :=
  (TrivialLieModule.equiv K (witt K) K).symm.toLinearMap ∘ₗ Finsupp.linearCombination K g ∘ₗ
    (witt.toFinsupp K).toLinearMap

lemma oneCochainOf_wittL (g : ℤ → K) (n : ℤ) :
    oneCochainOf g (wittL K n) = (TrivialLieModule.equiv K (witt K) K).symm (g n) := by
  change (TrivialLieModule.equiv K (witt K) K).symm (Finsupp.linearCombination K g (Finsupp.single n 1)) = _
  simp

lemma cv_d₁₂ (f : witt K →ₗ[K] wittTriv K) (m n : ℤ) :
    cv (d₁₂ K (witt K) (wittTriv K) f) m n =
      -(((m - n : ℤ) : K) * TrivialLieModule.equiv K (witt K) K (f (wittL K (m + n)))) := by
  simp [cv, lie_wittL, trivial_lie_zero]

lemma d₁₂_mem_twoCocycle (f : witt K →ₗ[K] wittTriv K) :
    d₁₂ K (witt K) (wittTriv K) f ∈ twoCocycle K (witt K) (wittTriv K) := by
  rw [mem_twoCocycle_iff]
  exact congrArg (fun F => F f) (d₂₃_comp_d₁₂ K (witt K) (wittTriv K))

variable [CharZero K]

/-- **Step 1**: subtracting a coboundary makes `ω(L₀, Lₙ) = 0`. -/
lemma normalize_L0 (ω : twoCochain K (witt K) (wittTriv K)) (n : ℤ) :
    cv (ω + d₁₂ K (witt K) (wittTriv K) (oneCochainOf fun k => if k = 0 then 0 else -(cv ω 0 k / k))) 0 n = 0 := by
  rw [cv_add, cv_d₁₂, oneCochainOf_wittL, LinearEquiv.apply_symm_apply, zero_add]
  by_cases hn : n = 0
  · subst hn; simp [cv_self]
  · rw [ite_eq_right hn]
    have : (n : K) ≠ 0 := by exact_mod_cast hn
    push_cast; field_simp; ring

/-- **Step 2**: a cocycle vanishing on `(L₀, ·)` vanishes off the diagonal `m + n = 0`. -/
lemma cv_eq_zero_of_L0 {ω : twoCochain K (witt K) (wittTriv K)} (hω : ω ∈ twoCocycle K (witt K) (wittTriv K))
    (h0 : ∀ n, cv ω 0 n = 0) {m n : ℤ} (hmn : m + n ≠ 0) : cv ω m n = 0 := by
  have := cocycle_basis hω 0 m n
  rw [h0, zero_add, zero_add] at this
  have hne : ((m + n : ℤ) : K) ≠ 0 := by exact_mod_cast hmn
  have : ((m + n : ℤ) : K) * cv ω m n = 0 := by push_cast at this ⊢; linear_combination this
  exact (mul_eq_zero.mp this).resolve_left hne

/-- **Step 3**: the diagonal values `c_m = ω(L_m, L_{-m})` of a cocycle are `A (m³ - m)/12 + B m`. -/
lemma cv_diag {ω : twoCochain K (witt K) (wittTriv K)} (hω : ω ∈ twoCocycle K (witt K) (wittTriv K)) (m : ℤ) :
    cv ω m (-m) = 2 * (cv ω 2 (-2) - 2 * cv ω 1 (-1)) * (((m : K) ^ 3 - m) / 12) + cv ω 1 (-1) * m := by
  set A := 2 * (cv ω 2 (-2) - 2 * cv ω 1 (-1))
  set B := cv ω 1 (-1)
  -- the recursion `(m + 2) c_m = (m - 1) c_{m+1} + (2m + 1) c_1`
  have hrec : ∀ m : ℤ, ((m + 2 : ℤ) : K) * cv ω m (-m) = ((m - 1 : ℤ) : K) * cv ω (m + 1) (-(m + 1)) +
      ((2 * m + 1 : ℤ) : K) * B := by
    intro m
    have := cocycle_basis hω m 1 (-m - 1)
    rw [show (1 : ℤ) + (-m - 1) = -m by ring, show m + (-m - 1) = -1 by ring,
      show -m - 1 = -(m + 1) by ring] at this
    rw [show ((m + 2 : ℤ) : K) = ((1 - -(m + 1) : ℤ) : K) by push_cast; ring,
      show ((2 * m + 1 : ℤ) : K) = ((m - -(m + 1) : ℤ) : K) by push_cast; ring]
    linear_combination this
  have pos : ∀ k : ℕ, cv ω (k + 1 : ℕ) (-((k + 1 : ℕ) : ℤ)) = A * ((((k + 1 : ℕ) : ℤ) : K) ^ 3 - (((k + 1 : ℕ) : ℤ) : K)) / 12 +
      B * (((k + 1 : ℕ) : ℤ) : K) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | k
      · simp [B]
      · simp only [A, B]; push_cast; ring
      · have h1 := ih (k + 1) (by omega)
        have hr := hrec ((k + 2 : ℕ) : ℤ)
        rw [show ((k + 2 : ℕ) : ℤ) + 1 = ((k + 1 + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at hr
        rw [show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) by push_cast; ring] at h1
        rw [h1] at hr
        have hne : (((k + 2 : ℕ) : ℤ) - 1 : ℤ) ≠ 0 := by omega
        have hne' : ((((k + 2 : ℕ) : ℤ) - 1 : ℤ) : K) ≠ 0 := by exact_mod_cast hne
        apply mul_left_cancel₀ hne'
        push_cast at hr hne' ⊢
        linear_combination -hr
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -m = (k + 1 : ℕ) := ⟨(-m - 1).toNat, by omega⟩
    have := pos k
    rw [← hk, neg_neg] at this
    rw [cv_skew, this, show m = -((k + 1 : ℕ) : ℤ) by omega]
    push_cast; ring
  · simp [cv_self]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    rw [hk, pos k]; ring

omit [CharZero K] in
lemma cv_virasoro (m n : ℤ) :
    cv (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) m n = if m + n = 0 then ((m : K) ^ 3 - m) / 12 else 0 := by
  unfold cv
  rw [show ((virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) (wittL K m) (wittL K n)) =
    (virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) (wittL K m) (wittL K n) from rfl,
    virasoroCocycle_wittL, LinearEquiv.apply_symm_apply]

/-- The cocycle `m δ_{m+n,0}`. -/
noncomputable def shiftCochain : twoCochain K (witt K) (wittTriv K) :=
  deltaCochain (fun m => (m : K)) (fun m => by push_cast; ring) (by simp)

omit [CharZero K] in
lemma cv_shift (m n : ℤ) : cv (shiftCochain (K := K)) m n = if m + n = 0 then (m : K) else 0 := by
  unfold cv shiftCochain
  rw [deltaCochain_wittL, LinearEquiv.apply_symm_apply]

/-- **Every 2-cocycle of the Witt algebra with trivial coefficients is a multiple of the Virasoro cocycle plus a
coboundary** (characteristic zero; Rosellen, *A Course in Vertex Algebra*, §2.1.5, Lemma). -/
theorem witt_twoCocycle_eq {ω : twoCochain K (witt K) (wittTriv K)} (hω : ω ∈ twoCocycle K (witt K) (wittTriv K)) :
    ∃ (A : K) (f : witt K →ₗ[K] wittTriv K),
      ω = A • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) + d₁₂ K (witt K) (wittTriv K) f := by
  set g : witt K →ₗ[K] wittTriv K := oneCochainOf fun k => if k = 0 then 0 else -(cv ω 0 k / k) with hg
  set ω₁ := ω + d₁₂ K (witt K) (wittTriv K) g with hω₁
  have hω₁c : ω₁ ∈ twoCocycle K (witt K) (wittTriv K) := Submodule.add_mem _ hω (d₁₂_mem_twoCocycle g)
  have h0 : ∀ n, cv ω₁ 0 n = 0 := normalize_L0 ω
  set A := 2 * (cv ω₁ 2 (-2) - 2 * cv ω₁ 1 (-1))
  set B := cv ω₁ 1 (-1)
  have hshape : ω₁ = A • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) + B • shiftCochain := by
    apply Subtype.ext
    apply witt_bilin_ext
    intro m n
    apply (TrivialLieModule.equiv K (witt K) K).injective
    change cv ω₁ m n = cv (A • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) + B • shiftCochain) m n
    rw [show cv (A • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) + B • shiftCochain) m n =
      A * cv (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) m n + B * cv (shiftCochain (K := K)) m n by
        rw [cv_add, cv_smul, cv_smul], cv_virasoro, cv_shift]
    by_cases hmn : m + n = 0
    · obtain rfl : n = -m := by omega
      rw [ite_eq_left hmn, ite_eq_left hmn, cv_diag hω₁c m]
    · rw [ite_eq_right hmn, ite_eq_right hmn, cv_eq_zero_of_L0 hω₁c h0 hmn]; ring
  obtain ⟨hsh⟩ : ∃ _ : shiftCochain (K := K) = d₁₂ K (witt K) (wittTriv K)
      ((TrivialLieModule.equiv K (witt K) K).symm.toLinearMap ∘ₗ ((-1 / 2 : K) • Finsupp.lapply 0) ∘ₗ
        (witt.toFinsupp K).toLinearMap), True := ⟨shiftCochain_eq_d₁₂, trivial⟩
  refine ⟨A, B • ((TrivialLieModule.equiv K (witt K) K).symm.toLinearMap ∘ₗ ((-1 / 2 : K) • Finsupp.lapply 0) ∘ₗ
    (witt.toFinsupp K).toLinearMap) - g, ?_⟩
  have : ω = ω₁ - d₁₂ K (witt K) (wittTriv K) g := by rw [hω₁]; abel
  rw [this, hshape, hsh, map_sub, map_smul]
  abel

/-- **The multiple of the Virasoro cocycle is unique**: it is not a coboundary. -/
theorem witt_twoCocycle_unique {A A' : K} {f f' : witt K →ₗ[K] wittTriv K}
    (h : A • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) + d₁₂ K (witt K) (wittTriv K) f =
      A' • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) + d₁₂ K (witt K) (wittTriv K) f') : A = A' := by
  by_contra hne
  have hne' : A - A' ≠ 0 := sub_ne_zero.mpr hne
  apply virasoroCocycle_not_coboundary ((A - A')⁻¹ • (f' - f))
  rw [map_smul, map_sub]
  have e : (A - A') • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) =
      d₁₂ K (witt K) (wittTriv K) f' - d₁₂ K (witt K) (wittTriv K) f := by
    linear_combination (norm := module) h
  rw [← e, smul_smul, inv_mul_cancel₀ hne', one_smul]

/-- **Control: a symmetric form is not a 2-cochain**: `(Lₘ, Lₙ) ↦ δ_{m+n,0}` is not alternating (its value at
`(L₀, L₀)` is `1`), so it is rejected before the cocycle condition. -/
theorem symmDelta_not_twoCochain :
    ((deltaForm₀ (fun _ => (1 : K))).compr₂ (TrivialLieModule.equiv K (witt K) K).symm.toLinearMap).compl₁₂
      (witt.toFinsupp K).toLinearMap (witt.toFinsupp K).toLinearMap ∉ twoCochain K (witt K) (wittTriv K) := by
  rw [mem_twoCochain_iff]
  intro h
  have := congrArg (TrivialLieModule.equiv K (witt K) K) (h (wittL K 0))
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    map_zero] at this
  change deltaForm₀ (fun _ => (1 : K)) (Finsupp.single 0 1) (Finsupp.single 0 1) = 0 at this
  simp at this

/-! ### Over `ℂ` -/

/-- **The second cohomology of the Witt algebra over `ℂ` is one-dimensional**: every 2-cocycle with values in `ℂ` is
a unique multiple of the Virasoro cocycle plus a coboundary. -/
theorem witt_twoCocycle_complex {ω : twoCochain ℂ (witt ℂ) (wittTriv ℂ)}
    (hω : ω ∈ twoCocycle ℂ (witt ℂ) (wittTriv ℂ)) :
    ∃! A : ℂ, ∃ f : witt ℂ →ₗ[ℂ] wittTriv ℂ,
      ω = A • (virasoroCocycle ℂ : twoCochain ℂ (witt ℂ) (wittTriv ℂ)) + d₁₂ ℂ (witt ℂ) (wittTriv ℂ) f := by
  obtain ⟨A, f, hf⟩ := witt_twoCocycle_eq hω
  refine ⟨A, ⟨f, hf⟩, fun A' ⟨f', hf'⟩ => (witt_twoCocycle_unique (hf.symm.trans hf')).symm⟩

/-- **The Virasoro cocycle over `ℂ` is not a coboundary.** -/
theorem virasoroCocycle_not_coboundary_complex (f : witt ℂ →ₗ[ℂ] wittTriv ℂ) :
    (virasoroCocycle ℂ : twoCochain ℂ (witt ℂ) (wittTriv ℂ)) ≠ d₁₂ ℂ (witt ℂ) (wittTriv ℂ) f :=
  virasoroCocycle_not_coboundary f

/-! ### The coboundary `m δ_{m+n,0}` gives a split extension -/

/-- The 1-cochain `L₀ ↦ -1/2` (`Lₙ ↦ 0` for `n ≠ 0`), whose coboundary is `m δ_{m+n,0}`. -/
noncomputable def shiftPrimitive : witt K →ₗ[K] wittTriv K :=
  (TrivialLieModule.equiv K (witt K) K).symm.toLinearMap ∘ₗ ((-1 / 2 : K) • Finsupp.lapply 0) ∘ₗ
    (witt.toFinsupp K).toLinearMap

/-- The cocycle `m δ_{m+n,0}`, a coboundary. -/
noncomputable def shiftCocycle : twoCocycle K (witt K) (wittTriv K) :=
  ⟨shiftCochain, by
    rw [show (shiftCochain : twoCochain K (witt K) (wittTriv K)) = d₁₂ K (witt K) (wittTriv K) shiftPrimitive from
      shiftCochain_eq_d₁₂]
    exact d₁₂_mem_twoCocycle _⟩

/-- **The extension by `m δ_{m+n,0}` is split**: it is isomorphic, as an extension, to the trivial extension
(the cocycle `0`), by the translation by the coboundary (Mathlib's `LieEquiv.ofCoboundary`). -/
noncomputable def shiftCocycle_split :
    LieAlgebra.ofTwoCocycle (0 : twoCocycle K (witt K) (wittTriv K)) ≃ₗ⁅K⁆
      LieAlgebra.ofTwoCocycle (shiftCocycle (K := K)) :=
  LieEquiv.ofCoboundary (0 : twoCocycle K (witt K) (wittTriv K)) (shiftCocycle (K := K)) shiftPrimitive (by
    rw [ZeroMemClass.coe_zero, zero_add]
    exact shiftCochain_eq_d₁₂)

/-- The section `x ↦ (x, 0)` of the trivial extension is a Lie algebra morphism. -/
noncomputable def trivSection : witt K →ₗ⁅K⁆ LieAlgebra.ofTwoCocycle (0 : twoCocycle K (witt K) (wittTriv K)) where
  toFun x := LieAlgebra.ofProd _ (x, 0)
  map_add' x y := by rw [← LieAlgebra.of_add]; simp
  map_smul' r x := by rw [← LieAlgebra.of_smul]; simp
  map_lie' {x y} := by
    rw [LieAlgebra.bracket_ofTwoCocycle]
    simp

/-- **The extension by `m δ_{m+n,0}` has a Lie algebra section**: a morphism `s` from the Witt algebra with
`proj ∘ s = id`, so the extension splits. -/
theorem shiftCocycle_section :
    ∃ s : witt K →ₗ⁅K⁆ LieAlgebra.ofTwoCocycle (shiftCocycle (K := K)),
      ∀ x, ((LieAlgebra.ofProd (shiftCocycle (K := K))).symm (s x)).1 = x :=
  ⟨(shiftCocycle_split (K := K)).toLieHom.comp trivSection, fun x => by
    simp [shiftCocycle_split, trivSection]⟩

/-! ### Rosellen's normalisation -/

section Rosellen

omit [CharZero K] in
/-- Two 2-cochains of the Witt algebra with trivial coefficients are equal when their values on the basis are. -/
lemma twoCochain_ext_cv {ω ω' : twoCochain K (witt K) (wittTriv K)} (h : ∀ m n : ℤ, cv ω m n = cv ω' m n) :
    ω = ω' :=
  Subtype.ext (witt_bilin_ext fun m n => (TrivialLieModule.equiv K (witt K) K).injective (h m n))

/-- A diagonal cochain `ℓₘ ∧ ℓₙ ↦ (m³ a + m b) δ_{m+n,0}` is `12a` times the Virasoro cocycle plus `a + b` times the
cocycle `m δ_{m+n,0}`. -/
lemma deltaCochain_eq_of_coeffs (c : ℤ → K) (hc : ∀ m, c (-m) = -c m) (h0 : c 0 = 0) {a b : K}
    (hab : ∀ n : ℤ, c n = (n : K) ^ 3 * a + n * b) :
    deltaCochain c hc h0 = (12 * a) • (virasoroCocycle K : twoCochain K (witt K) (wittTriv K)) +
      (a + b) • shiftCochain := by
  refine twoCochain_ext_cv fun m n => ?_
  rw [cv_add, cv_smul, cv_smul, cv_virasoro, cv_shift]
  simp only [cv, deltaCochain_wittL, LinearEquiv.apply_symm_apply]
  split_ifs
  · rw [hab]; ring
  · ring

/-- **Rosellen, §2.1.5, Lemma (ii), the cocycle part**: the diagonal cochain `ℓₘ ∧ ℓₙ ↦ c_m δ_{m+n,0}` is a 2-cocycle
if and only if `c_n = n³ a + n b` for some `a, b`, the source's normalisation (`n³` rather than `(n³ - n)/12`). -/
theorem deltaCochain_mem_twoCocycle_iff (c : ℤ → K) (hc : ∀ m, c (-m) = -c m) (h0 : c 0 = 0) :
    deltaCochain c hc h0 ∈ twoCocycle K (witt K) (wittTriv K) ↔
      ∃ a b : K, ∀ n : ℤ, c n = (n : K) ^ 3 * a + n * b := by
  constructor
  · intro hω
    obtain ⟨A, f, hAf⟩ := witt_twoCocycle_eq hω
    refine ⟨A / 12, -(A / 12) - 2 * TrivialLieModule.equiv K (witt K) K (f (wittL K 0)), fun n => ?_⟩
    have h := congrArg (fun ω => cv ω n (-n)) hAf
    simp only [cv_add, cv_smul, cv_virasoro, cv_d₁₂, add_neg_cancel, if_true] at h
    have hd : cv (deltaCochain c hc h0) n (-n) = c n := by
      simp [cv, deltaCochain_wittL]
    rw [hd] at h
    rw [h]
    push_cast
    ring
  · rintro ⟨a, b, hab⟩
    rw [deltaCochain_eq_of_coeffs c hc h0 hab]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (virasoroCocycle K).2)
      (Submodule.smul_mem _ _ (shiftCocycle (K := K)).2)

/-- **Rosellen, §2.1.5, Lemma (ii), the coboundary part**: a diagonal cocycle `ℓₘ ∧ ℓₙ ↦ (m³ a + m b) δ_{m+n,0}` is a
coboundary if and only if `a = 0`. -/
theorem deltaCochain_coboundary_iff (c : ℤ → K) (hc : ∀ m, c (-m) = -c m) (h0 : c 0 = 0) {a b : K}
    (hab : ∀ n : ℤ, c n = (n : K) ^ 3 * a + n * b) :
    (∃ f : witt K →ₗ[K] wittTriv K, deltaCochain c hc h0 = d₁₂ K (witt K) (wittTriv K) f) ↔ a = 0 := by
  have hshift : (shiftCochain (K := K)) = d₁₂ K (witt K) (wittTriv K) shiftPrimitive := shiftCochain_eq_d₁₂
  rw [deltaCochain_eq_of_coeffs c hc h0 hab, hshift, ← map_smul]
  constructor
  · rintro ⟨f, hf⟩
    have h := witt_twoCocycle_unique (A := 12 * a) (A' := 0) (f := (a + b) • shiftPrimitive) (f' := f)
      (by rw [hf, zero_smul, zero_add])
    have h12 : (12 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.1 h).resolve_left h12
  · rintro rfl
    exact ⟨(0 + b) • shiftPrimitive, by rw [mul_zero, zero_smul, zero_add]⟩

end Rosellen

end Lightlike.CFT
