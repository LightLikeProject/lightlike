import Lightlike.RandomGeometry.PlanarMaps.TutteMap
import Lightlike.RandomGeometry.PlanarMaps.ChordForests
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Plane trees as non-crossing chord diagrams

A plane tree with `m` edges, read along its contour, is a fixed-point-free involution `α` of the
contour positions `Fin (2m)` (each edge is traversed down and up) whose chords do not cross. As a map,
its single face is the contour `i ↦ i + 1` (`finRotate`), so its vertex permutation is
`chordσ α = finRotate⁻¹ * α`.

* `numCycles_chordσ`: a non-crossing chord diagram with `m + 1` chords has `m + 2` vertices.
* `nonCrossing_of_numCycles`: conversely, a chord diagram with `m + 1` chords and `m + 2` vertices is
  non-crossing;
* `isPlanar_contourMap`: the contour map of a plane tree with `e ≥ 1` edges is a planar map with one face.

The labelled forests themselves are encoded in `ChordForests.lean`: `LTree.forestChord_spec` and
`LTree.forestLabel_spec` (the contour is a valid labelled chord diagram), `LTree.exists_forest` and
`LTree.forest_injective` (every valid one comes from exactly one forest), and `LTree.forestsEquivChords`.

The proof removes a chord joining neighbours `k, k + 1` (one exists, `exists_adjacent_chord`):
`k` is a leaf, and the removal deletes exactly one vertex (`numCycles_chordσ_remove`).
-/

open Equiv Finset

namespace Lightlike.RandomGeometry.PlanarMap

section General

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
lemma subtypePerm_pow_val {p : D → Prop} (π : Perm D) (h : ∀ z, p (π z) ↔ p z) (m : ℕ)
    (z : {z // p z}) : (((π.subtypePerm h) ^ m) z).1 = (π ^ m) z.1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pow_succ', Perm.mul_apply, Perm.subtypePerm_apply, ih]

omit [DecidableEq D] in
/-- **Removing fixed points**: if `π` fixes every point outside `p`, it has as many cycles as its
restriction to `p` plus the number of points outside `p`. -/
lemma numCycles_eq_subtype_add {p : D → Prop} [DecidablePred p] (π : Perm D)
    (h : ∀ z, p (π z) ↔ p z) (hfix : ∀ z, ¬ p z → π z = z) :
    numCycles π = numCycles (π.subtypePerm h) + Fintype.card {z // ¬ p z} := by
  have hsc : ∀ z w : {z // p z}, (π.subtypePerm h).SameCycle z w ↔ π.SameCycle z.1 w.1 := by
    intro z w
    rw [sameCycle_iff_nat, sameCycle_iff_nat]
    simp only [Subtype.ext_iff, subtypePerm_pow_val]
  have hfix' : ∀ z w, ¬ p z → π.SameCycle z w → w = z := fun z w hz hw =>
    (hw.eq_of_left (hfix z hz)).symm
  rw [numCycles, numCycles, ← Nat.card_eq_fintype_card, ← Nat.card_sum]
  refine Nat.card_eq_of_bijective (Quotient.lift (fun z : D =>
    if hz : p z then (Sum.inl (Quotient.mk _ ⟨z, hz⟩) : Quotient (Perm.SameCycle.setoid
      (π.subtypePerm h)) ⊕ {z // ¬ p z}) else Sum.inr ⟨z, hz⟩) fun z w hzw => ?_) ⟨?_, ?_⟩
  · change π.SameCycle z w at hzw
    by_cases hz : p z
    · have hw : p w := by
        obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 hzw
        clear hzw
        induction m with
        | zero => exact hz
        | succ m ih => rw [pow_succ', Perm.mul_apply, h]; exact ih
      simp only [hz, hw, dite_true]
      exact congrArg Sum.inl (Quotient.sound ((hsc ⟨z, hz⟩ ⟨w, hw⟩).2 hzw))
    · have := hfix' z w hz hzw
      subst this
      rfl
  · intro a b hab
    induction a using Quotient.ind with | _ z => ?_
    induction b using Quotient.ind with | _ w => ?_
    apply Quotient.sound
    change π.SameCycle z w
    by_cases hz : p z <;> by_cases hw : p w
    · simp only [Quotient.lift_mk, hz, hw, dite_true, Sum.inl.injEq] at hab
      exact (hsc ⟨z, hz⟩ ⟨w, hw⟩).1 (Quotient.exact hab)
    · simp [hz, hw] at hab
    · simp [hz, hw] at hab
    · simp only [Quotient.lift_mk, hz, hw, dite_false, Sum.inr.injEq, Subtype.mk.injEq] at hab
      subst hab
      exact Perm.SameCycle.refl _ _
  · rintro (q | ⟨z, hz⟩)
    · induction q using Quotient.ind with | _ z => ?_
      exact ⟨Quotient.mk _ z.1, by simp only [Quotient.lift_mk, z.2, dite_true]⟩
    · exact ⟨Quotient.mk _ z, by simp only [Quotient.lift_mk, hz, dite_false]⟩

/-- **Intertwining**: if `τ ∘ L = L ∘ τ'` for an injection `L` and `τ` fixes every point outside the
range of `L`, then `τ` has `τ'`'s cycles plus one per point outside the range. -/
lemma numCycles_of_intertwine {D' : Type*} [Fintype D'] [DecidableEq D'] (τ : Perm D) (τ' : Perm D')
    (L : D' → D) (hL : Function.Injective L) (hτ : ∀ y, τ (L y) = L (τ' y))
    (hfix : ∀ x, (∀ y, L y ≠ x) → τ x = x) :
    numCycles τ + Fintype.card D' = numCycles τ' + Fintype.card D := by
  classical
  let p : D → Prop := fun x => x ∈ Set.range L
  have h : ∀ z, p (τ z) ↔ p z := by
    intro z
    constructor
    · rintro ⟨y, hy⟩
      by_contra hz
      have hz' : ∀ y, L y ≠ z := fun y hy => hz ⟨y, hy⟩
      rw [hfix z hz'] at hy
      exact hz ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨τ' y, (hτ y).symm⟩
  have h1 := numCycles_eq_subtype_add τ h (fun z hz => hfix z fun y hy => hz ⟨y, hy⟩)
  let E : D' ≃ {z // p z} := Equiv.ofInjective L hL
  have h2 : E.symm.permCongr (τ.subtypePerm h) = τ' := by
    ext y
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    apply hL
    simp only [E, Equiv.apply_ofInjective_symm, Perm.subtypePerm_apply]
    exact hτ y
  have h3 := numCycles_permCongr E.symm (τ.subtypePerm h)
  rw [h2] at h3
  have h4 : Fintype.card {z // ¬ p z} + Fintype.card D' = Fintype.card D := by
    rw [Fintype.card_congr E, Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le p
    omega
  omega

omit [DecidableEq D] in
/-- A permutation without fixed points has at most half as many cycles as points. -/
lemma two_mul_numCycles_le_of_free (τ : Perm D) (h : ∀ x, τ x ≠ x) :
    2 * numCycles τ ≤ Fintype.card D := by
  classical
  have hs : ∀ q : Quotient (Perm.SameCycle.setoid τ),
      2 ≤ Fintype.card {y // (Quotient.mk _ y : Quotient (Perm.SameCycle.setoid τ)) = q} := by
    intro q
    induction q using Quotient.ind with | _ x => ?_
    refine Fintype.one_lt_card_iff.2 ⟨⟨x, rfl⟩, ⟨τ x, Quotient.sound
      (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))⟩, fun e => h x ?_⟩
    exact (congrArg Subtype.val e).symm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hs q)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv _)] at hsum
  rw [numCycles, Nat.card_eq_fintype_card, mul_comm]
  convert hsum

/-- A permutation with at least one more cycle than half its points has a fixed point other than any
given point. -/
lemma exists_fixed_ne (τ : Perm D) (h : Fintype.card D + 2 ≤ 2 * numCycles τ) (d : D) :
    ∃ x, x ≠ d ∧ τ x = x := by
  classical
  by_contra hne
  push Not at hne
  let p : D → Prop := fun z => τ z ≠ z
  have hp : ∀ z, p (τ z) ↔ p z := fun z => by
    simp only [p, ne_eq]
    exact not_congr ⟨fun e => τ.injective e, fun e => by rw [e, e]⟩
  have h1 := numCycles_eq_subtype_add τ hp (fun z hz => by simpa [p] using hz)
  have h2 := two_mul_numCycles_le_of_free (τ.subtypePerm hp) (fun z e => z.2 (congrArg Subtype.val e))
  have h3 : Fintype.card {z // ¬ p z} ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro u v
    apply Subtype.ext
    have hu : u.1 = d := by by_contra e; exact hne u.1 e (by simpa [p] using u.2)
    have hv : v.1 = d := by by_contra e; exact hne v.1 e (by simpa [p] using v.2)
    rw [hu, hv]
  have h4 := Fintype.card_subtype_compl p
  have h5 := Fintype.card_subtype_le p
  omega

end General

/-! ## Chord diagrams -/

lemma finRotate_val {N : ℕ} (i : Fin N) :
    (finRotate N i).val = if i.val + 1 = N then 0 else i.val + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.isLt; omega⟩
  have h := coe_finRotate i
  simp only [Fin.ext_iff, Fin.val_last] at h
  have := i.isLt
  split_ifs at h ⊢ <;> omega

lemma finRotate_symm_val {N : ℕ} (i : Fin N) :
    ((finRotate N).symm i).val = if i.val = 0 then N - 1 else i.val - 1 := by
  have h := finRotate_val ((finRotate N).symm i)
  rw [Equiv.apply_symm_apply] at h
  have := ((finRotate N).symm i).isLt
  split_ifs at h ⊢ <;> omega

/-- The vertex permutation of the chord diagram `α` with face `finRotate`. -/
def chordσ {N : ℕ} (α : Perm (Fin N)) : Perm (Fin N) := (finRotate N).symm * α

lemma chordσ_val {N : ℕ} (α : Perm (Fin N)) (x : Fin N) :
    (chordσ α x).val = if (α x).val = 0 then N - 1 else (α x).val - 1 := finRotate_symm_val _

/-- The chords of `α` do not cross. -/
def NonCrossing {N : ℕ} (α : Perm (Fin N)) : Prop :=
  ∀ a b : Fin N, a < b → b < α a → a < α b ∧ α b < α a

/-- A non-crossing fixed-point-free involution has a chord joining neighbours. -/
lemma exists_adjacent_chord {N : ℕ} (α : Perm (Fin N)) (hfree : ∀ x, α x ≠ x)
    (hnc : NonCrossing α) (hN : 0 < N) : ∃ i : Fin N, (α i).val = i.val + 1 := by
  classical
  have hex : ∃ k, ∃ a : Fin N, a < α a ∧ (α a).val - a.val = k := by
    let z : Fin N := ⟨0, hN⟩
    have : z < α z := by
      rcases lt_or_gt_of_ne (hfree z) with h | h
      · exact absurd h (by simp [Fin.lt_def, z])
      · exact h
    exact ⟨_, z, this, rfl⟩
  obtain ⟨a, ha, hk⟩ := Nat.find_spec hex
  refine ⟨a, ?_⟩
  by_contra hne
  have ha' : a.val < (α a).val := ha
  let b : Fin N := ⟨a.val + 1, by have := (α a).isLt; omega⟩
  have hab : a < b := by simp [Fin.lt_def, b]
  have hbα : b < α a := by simp only [Fin.lt_def, b]; omega
  obtain ⟨h1, h2⟩ := hnc a b hab hbα
  have hb : b < α b := by
    rcases lt_or_gt_of_ne (hfree b) with h | h
    · exfalso
      simp only [Fin.lt_def, b] at h h1
      omega
    · exact h
  have := Nat.find_min' hex ⟨b, hb, rfl⟩
  simp only [Fin.lt_def, b] at h2 hb this
  omega

/-! ## Removing an adjacent chord -/

section Remove

variable {N : ℕ} (k : ℕ) (hk : k + 1 < N + 2)

/-- The positions of `Fin N` inside `Fin (N + 2)`, skipping `k` and `k + 1`. -/
def skipIn (y : Fin N) : Fin (N + 2) :=
  ⟨if y.val < k then y.val else y.val + 2, by have := y.isLt; split_ifs <;> omega⟩

include hk in
/-- The inverse of `skipIn` away from `k, k + 1`. -/
def skipOut (x : Fin (N + 2)) (hx : x.val ≠ k ∧ x.val ≠ k + 1) : Fin N :=
  ⟨if x.val < k then x.val else x.val - 2, by have := x.isLt; split_ifs <;> omega⟩

lemma skipIn_skipOut (x : Fin (N + 2)) (hx : x.val ≠ k ∧ x.val ≠ k + 1) :
    skipIn k (skipOut k hk x hx) = x := by
  ext; simp only [skipIn, skipOut]; split_ifs <;> omega

lemma skipIn_val (y : Fin N) : (skipIn k y).val = if y.val < k then y.val else y.val + 2 := rfl

lemma skipIn_ne (y : Fin N) : (skipIn k y).val ≠ k ∧ (skipIn k y).val ≠ k + 1 := by
  simp only [skipIn]; split_ifs <;> omega

lemma skipIn_injective : Function.Injective (skipIn (N := N) k) := by
  intro y z h
  simp only [skipIn, Fin.ext_iff] at h
  ext; split_ifs at h <;> omega

lemma skipIn_lt_iff (y z : Fin N) : skipIn k y < skipIn k z ↔ y < z := by
  simp only [Fin.lt_def, skipIn]; split_ifs <;> omega

variable (α : Perm (Fin (N + 2))) (hα : ∀ x, α (α x) = x)
  (hadj : (α ⟨k, by omega⟩).val = k + 1)

include hα hadj in
lemma val_apply_ne (x : Fin (N + 2)) (hx : x.val ≠ k ∧ x.val ≠ k + 1) :
    (α x).val ≠ k ∧ (α x).val ≠ k + 1 := by
  have hb : α ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
    rw [show (⟨k + 1, hk⟩ : Fin (N + 2)) = α ⟨k, by omega⟩ from Fin.ext hadj.symm, hα]
  constructor
  · intro h
    have : α x = ⟨k, by omega⟩ := Fin.ext h
    rw [← hb] at this
    exact hx.2 (congrArg Fin.val (α.injective this))
  · intro h
    have : α x = α ⟨k, by omega⟩ := Fin.ext (h.trans hadj.symm)
    exact hx.1 (congrArg Fin.val (α.injective this))

/-- The chord diagram with the adjacent chord `k, k + 1` removed, as a function. -/
def removeFun (y : Fin N) : Fin N :=
  skipOut k hk (α (skipIn k y)) (val_apply_ne k hk α hα hadj _ (skipIn_ne k y))

lemma skipIn_removeFun (y : Fin N) : skipIn k (removeFun k hk α hα hadj y) = α (skipIn k y) :=
  skipIn_skipOut k hk _ _

lemma removeFun_invol (y : Fin N) : removeFun k hk α hα hadj (removeFun k hk α hα hadj y) = y := by
  apply skipIn_injective k
  rw [skipIn_removeFun, skipIn_removeFun, hα]

/-- The chord diagram with the adjacent chord `k, k + 1` removed. -/
def removeChord : Perm (Fin N) :=
  Function.Involutive.toPerm (removeFun k hk α hα hadj) (removeFun_invol k hk α hα hadj)

lemma removeChord_invol (y : Fin N) :
    removeChord k hk α hα hadj (removeChord k hk α hα hadj y) = y :=
  removeFun_invol k hk α hα hadj y

lemma skipIn_removeChord (y : Fin N) :
    skipIn k (removeChord k hk α hα hadj y) = α (skipIn k y) :=
  skipIn_removeFun k hk α hα hadj y

lemma removeChord_free (hfree : ∀ x, α x ≠ x) (y : Fin N) : removeChord k hk α hα hadj y ≠ y := by
  intro h
  apply hfree (skipIn k y)
  rw [← skipIn_removeChord k hk α hα hadj, h]

lemma removeChord_nonCrossing (hnc : NonCrossing α) : NonCrossing (removeChord k hk α hα hadj) := by
  intro y z hyz hz
  rw [← skipIn_lt_iff k] at hyz hz
  rw [skipIn_removeChord] at hz
  obtain ⟨h1, h2⟩ := hnc _ _ hyz hz
  rw [← skipIn_removeChord k hk α hα hadj z] at h1 h2
  rw [← skipIn_removeChord k hk α hα hadj y] at h2
  exact ⟨(skipIn_lt_iff k _ _).1 h1, (skipIn_lt_iff k _ _).1 h2⟩

/-- **Removing an adjacent chord deletes one vertex.** -/
theorem numCycles_chordσ_remove (hN : 0 < N) :
    numCycles (chordσ α) = numCycles (chordσ (removeChord k hk α hα hadj)) + 1 := by
  set a : Fin (N + 2) := ⟨k, by omega⟩ with ha
  set b : Fin (N + 2) := ⟨k + 1, hk⟩ with hb
  have hab : α a = b := Fin.ext hadj
  have hba : α b = a := by rw [← hab, hα]
  set σ := chordσ α with hσ
  have hσv : ∀ x, (σ x).val = if (α x).val = 0 then N + 1 else (α x).val - 1 := fun x => by
    rw [hσ, chordσ_val]; rfl
  have hσa : σ a = a := Fin.ext (by rw [hσv, hab]; simp [a, b])
  have hσb : σ b ≠ b := fun h => by
    have := congrArg Fin.val h
    rw [hσv, hba] at this
    simp only [a, b] at this
    split_ifs at this <;> omega
  set c := σ⁻¹ b with hc
  have hσc : σ c = b := by rw [hc]; exact perm_apply_inv_self σ b
  have hcb : c ≠ b := fun h => hσb (by rw [← h, hσc, h])
  set σ₃ := σ * swap c b with hσ₃
  have hσ₃b : σ₃ b = b := by rw [hσ₃, Perm.mul_apply, swap_apply_right, hσc]
  have h1 : numCycles σ + 1 = numCycles σ₃ := by
    have hns : ¬ σ₃.SameCycle c b := fun h => hcb (h.eq_of_right hσ₃b)
    have := numCycles_mul_swap_add_one hns
    rwa [hσ₃, mul_assoc, swap_mul_self, mul_one] at this
  have hσ₃x : ∀ x, x ≠ b → σ₃ x = if σ x = b then σ b else σ x := by
    intro x hx
    rw [hσ₃, Perm.mul_apply]
    by_cases hxc : x = c
    · subst hxc; rw [swap_apply_left]; simp [hσc]
    · rw [swap_apply_of_ne_of_ne hxc hx]
      have : σ x ≠ b := fun h => hxc (by rw [hc, ← h, perm_inv_apply_self])
      simp [this]
  have hσ₃a : σ₃ a = a := by
    have hab' : a ≠ b := fun h => absurd (congrArg Fin.val h) (by simp [a, b])
    rw [hσ₃x a hab', hσa]
    simp only [hab', ↓reduceIte]
  have h2 := numCycles_of_intertwine σ₃ (chordσ (removeChord k hk α hα hadj)) (skipIn k)
    (skipIn_injective k) ?_ ?_
  · simp only [Fintype.card_fin] at h2
    omega
  · intro y
    have hne := skipIn_ne k y
    rw [hσ₃x _ (fun h => hne.2 (congrArg Fin.val h))]
    have hw := val_apply_ne k hk α hα hadj _ hne
    have hw' := skipIn_removeChord k hk α hα hadj y
    apply Fin.ext
    have e1 : (removeChord k hk α hα hadj y).val =
        if (α (skipIn k y)).val < k then (α (skipIn k y)).val else (α (skipIn k y)).val - 2 := by
      have := congrArg Fin.val hw'
      rw [skipIn_val] at this
      split_ifs at this ⊢ <;> omega
    have hlt := (α (skipIn k y)).isLt
    have hyl := y.isLt
    split_ifs with hx
    · have hxv := congrArg Fin.val hx
      rw [hσv] at hxv
      rw [hσv, hba, skipIn_val, chordσ_val, e1]
      simp only [a, b] at hxv ⊢
      split_ifs at hxv ⊢ <;> omega
    · have hxv : (σ (skipIn k y)).val ≠ k + 1 := fun h => hx (Fin.ext h)
      rw [hσv] at hxv
      rw [hσv, skipIn_val, chordσ_val, e1]
      split_ifs at hxv ⊢ <;> omega
  · intro x hx
    have : x = a ∨ x = b := by
      by_contra h
      push Not at h
      have hx' : x.val ≠ k ∧ x.val ≠ k + 1 := ⟨fun e => h.1 (Fin.ext e), fun e => h.2 (Fin.ext e)⟩
      exact hx (skipOut k hk x hx') (skipIn_skipOut k hk x hx')
    rcases this with rfl | rfl
    · exact hσ₃a
    · exact hσ₃b

include hk in
/-- Adding an adjacent chord to a non-crossing chord diagram keeps it non-crossing. -/
lemma nonCrossing_of_removeChord (hnc : NonCrossing (removeChord k hk α hα hadj)) : NonCrossing α := by
  have hb : (α ⟨k + 1, hk⟩).val = k := by
    have : (⟨k + 1, hk⟩ : Fin (N + 2)) = α ⟨k, by omega⟩ := Fin.ext hadj.symm
    rw [this, hα]
  intro x z hxz hzx
  have hαx := (α x).isLt
  by_cases hx1 : x.val = k
  · have : α x = α ⟨k, by omega⟩ := congrArg α (Fin.ext hx1)
    rw [this] at hzx
    simp only [Fin.lt_def] at hxz hzx
    omega
  by_cases hx2 : x.val = k + 1
  · have : α x = α ⟨k + 1, hk⟩ := congrArg α (Fin.ext hx2)
    rw [this] at hzx
    simp only [Fin.lt_def] at hxz hzx
    omega
  have hαxne := val_apply_ne k hk α hα hadj x ⟨hx1, hx2⟩
  by_cases hz1 : z.val = k
  · have : α z = α ⟨k, by omega⟩ := congrArg α (Fin.ext hz1)
    rw [this]
    simp only [Fin.lt_def] at hxz hzx ⊢
    constructor <;> omega
  by_cases hz2 : z.val = k + 1
  · have : α z = α ⟨k + 1, hk⟩ := congrArg α (Fin.ext hz2)
    rw [this]
    simp only [Fin.lt_def] at hxz hzx ⊢
    constructor <;> omega
  obtain ⟨x', rfl⟩ : ∃ y, skipIn k y = x := ⟨_, skipIn_skipOut k hk x ⟨hx1, hx2⟩⟩
  obtain ⟨z', rfl⟩ : ∃ y, skipIn k y = z := ⟨_, skipIn_skipOut k hk z ⟨hz1, hz2⟩⟩
  rw [← skipIn_removeChord k hk α hα hadj x'] at hzx ⊢
  rw [← skipIn_removeChord k hk α hα hadj z']
  rw [skipIn_lt_iff] at hxz hzx
  rw [skipIn_lt_iff, skipIn_lt_iff]
  exact hnc x' z' hxz hzx

end Remove

/-- **A non-crossing chord diagram with `m + 1` chords has `m + 2` vertices**: as a map with one face,
it is planar. -/
theorem numCycles_chordσ (m : ℕ) (α : Perm (Fin (2 * m + 2))) (hα : ∀ x, α (α x) = x)
    (hfree : ∀ x, α x ≠ x) (hnc : NonCrossing α) : numCycles (chordσ α) = m + 2 := by
  induction m with
  | zero =>
    have h0 : α 0 = 1 := by
      have := hfree 0; revert this; generalize α 0 = z; fin_cases z <;> simp
    have h1 : α 1 = 0 := by rw [← h0, hα]
    have : chordσ α = 1 := by
      ext x
      fin_cases x
      · simp [chordσ_val, h0]
      · simp [chordσ_val, h1]
    rw [this, numCycles_one, Fintype.card_fin]
  | succ m ih =>
    obtain ⟨i, hi⟩ := exists_adjacent_chord α hfree hnc (by omega)
    have hk : i.val + 1 < (2 * m + 2) + 2 := by have := (α i).isLt; omega
    have hadj : (α ⟨i.val, by omega⟩).val = i.val + 1 := hi
    rw [numCycles_chordσ_remove (N := 2 * m + 2) i.val hk α hα hadj (by omega),
      ih _ (removeChord_invol i.val hk α hα hadj) (removeChord_free i.val hk α hα hadj hfree)
        (removeChord_nonCrossing i.val hk α hα hadj hnc)]


/-- **Conversely, a chord diagram with `m + 1` chords and `m + 2` vertices is non-crossing**: a
one-face map is planar only if its chords do not cross. -/
theorem nonCrossing_of_numCycles (m : ℕ) (α : Perm (Fin (2 * m + 2))) (hα : ∀ x, α (α x) = x)
    (hfree : ∀ x, α x ≠ x) (hc : numCycles (chordσ α) = m + 2) : NonCrossing α := by
  induction m with
  | zero =>
    intro a b hab hb
    have := (α a).isLt
    simp only [Fin.lt_def] at hab hb
    omega
  | succ m ih =>
    obtain ⟨x, hxl, hx⟩ := exists_fixed_ne (chordσ α) (by rw [hc, Fintype.card_fin]; omega)
      ⟨2 * m + 3, by omega⟩
    have hαx : α x = finRotate _ x := by
      rw [chordσ, Perm.mul_apply] at hx
      exact (Equiv.symm_apply_eq _).1 hx
    have hxv : x.val + 1 < (2 * m + 2) + 2 := by
      have := x.isLt
      have : x.val ≠ 2 * m + 3 := fun e => hxl (Fin.ext e)
      omega
    have hadj : (α ⟨x.val, by omega⟩).val = x.val + 1 := by
      have := congrArg Fin.val hαx
      rw [finRotate_val] at this
      have e : x.val + 1 ≠ 2 * (m + 1) + 2 := by omega
      simp only [e, ↓reduceIte] at this
      exact this
    have hrem := numCycles_chordσ_remove (N := 2 * m + 2) x.val hxv α hα hadj (by omega)
    exact nonCrossing_of_removeChord x.val hxv α hα hadj
      (ih _ (removeChord_invol x.val hxv α hα hadj) (removeChord_free x.val hxv α hα hadj hfree)
        (by omega))


/-! ## The contour map of a plane tree -/

lemma finRotate_pow_zero_val {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : k < N) :
    ((finRotate N ^ k) ⟨0, hN⟩).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, finRotate_val, ih (by omega)]
    simp only [show k + 1 ≠ N by omega, ↓reduceIte]

lemma sameCycle_finRotate {N : ℕ} (x y : Fin N) : (finRotate N).SameCycle x y := by
  have hN : 0 < N := by have := x.isLt; omega
  have h0 : ∀ z : Fin N, (finRotate N).SameCycle ⟨0, hN⟩ z := fun z =>
    ⟨z.val, by rw [zpow_natCast]; exact Fin.ext (finRotate_pow_zero_val hN z.val z.isLt)⟩
  exact (h0 x).symm.trans (h0 y)

lemma numCycles_finRotate {N : ℕ} (hN : 0 < N) : numCycles (finRotate N) = 1 := by
  rw [numCycles]
  have : Subsingleton (Quotient (Perm.SameCycle.setoid (finRotate N))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (sameCycle_finRotate x y)⟩
  have : Nonempty (Quotient (Perm.SameCycle.setoid (finRotate N))) := ⟨Quotient.mk _ ⟨0, hN⟩⟩
  exact Nat.card_unique

/-- The permutation of `Fin k` given by a valid chord function. -/
def chordPerm {k : ℕ} (f : ℕ → ℕ) (hf : LTree.ChordValid k f) : Perm (Fin k) :=
  Function.Involutive.toPerm (fun x => ⟨f x, (hf.2.1 x x.isLt).1⟩) (fun x => Fin.ext (hf.2.2.1 x))

lemma chordPerm_val {k : ℕ} (f : ℕ → ℕ) (hf : LTree.ChordValid k f) (x : Fin k) :
    (chordPerm f hf x).val = f x := rfl

lemma nonCrossing_chordPerm {k : ℕ} (f : ℕ → ℕ) (hf : LTree.ChordValid k f) :
    NonCrossing (chordPerm f hf) := by
  intro a b hab hb
  simp only [Fin.lt_def, chordPerm_val] at hab hb ⊢
  exact hf.2.2.2 a b hab hb

/-- **The contour map of a plane tree**: darts are the steps of the contour, edges are the chords,
and the single face is the contour `finRotate`. -/
def contourMap (e : ℕ) (f : ℕ → ℕ) (hf : LTree.ChordValid (2 * e) f) : PreMap e where
  σ := chordσ (chordPerm f hf)
  α := chordPerm f hf
  α_invol x := Fin.ext (hf.2.2.1 x)
  α_fpf x h := (hf.2.1 x x.isLt).2 (congrArg Fin.val h)

lemma contourMap_φ (e : ℕ) (f : ℕ → ℕ) (hf : LTree.ChordValid (2 * e) f) :
    (contourMap e f hf).φ = finRotate (2 * e) := by
  have h : ∀ x, chordPerm f hf (chordPerm f hf x) = x := fun x => Fin.ext (hf.2.2.1 x)
  rw [PreMap.φ, inv_eq_iff_eq_inv]
  ext x
  simp only [contourMap, chordσ, Perm.mul_apply, h]
  rfl

/-- **The contour map of a plane tree with `e ≥ 1` edges is a planar map with one face.** -/
theorem isPlanar_contourMap (e : ℕ) (he : 1 ≤ e) (f : ℕ → ℕ) (hf : LTree.ChordValid (2 * e) f) :
    (contourMap e f hf).IsPlanar := by
  refine ⟨?_, ?_⟩
  · rw [PreMap.isConnected_iff_conn]
    intro x y
    apply conn_of_sameCycle_mul
    have : (contourMap e f hf).σ * (contourMap e f hf).α = (finRotate (2 * e))⁻¹ := by
      rw [← contourMap_φ, PreMap.φ, inv_inv]
    rw [this, Perm.sameCycle_inv]
    exact sameCycle_finRotate x y
  · obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    have hc := numCycles_chordσ m (chordPerm f hf) (fun x => Fin.ext (hf.2.2.1 x))
      (fun x h => (hf.2.1 x x.isLt).2 (congrArg Fin.val h)) (nonCrossing_chordPerm f hf)
    rw [PreMap.euler, contourMap_φ, numCycles_finRotate (by omega)]
    change ((numCycles (chordσ (chordPerm f hf)) : ℕ) : ℤ) - _ + _ = 2
    rw [hc]
    push_cast
    ring

end Lightlike.RandomGeometry.PlanarMap
