import Lightlike.RandomGeometry.PlanarMaps.CvsLabels

/-!
# Distances in a connected map, and first returns

* In a connected map `(σ, α)` with `α` an involution, the graph distance from the vertex of a dart `p`
  is a distance labelling (`exists_isDistLabel`, by breadth-first layers `layer`). If the map is
  bipartite, the label changes by exactly `1` along every edge (`IsDistLabel.edge_eq`).
* For a permutation `π` and a set of points `S`, the first return to `S` (`firstRet`) is a permutation
  of `S` (`firstRetPerm`), and it reaches every point of `S` in the same `π`-cycle
  (`exists_iterate_firstRet`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

section Dist

variable {X : Type*} (σ α : Perm X) (p : X)

/-- The breadth-first layers from the vertex of `p`. -/
def layer : ℕ → Set X
  | 0 => {x | σ.SameCycle x p}
  | k + 1 => layer k ∪ {x | ∃ y, σ.SameCycle x y ∧ α y ∈ layer k}

variable {σ α p}

lemma layer_sameCycle : ∀ (k : ℕ) {x y : X}, σ.SameCycle x y → x ∈ layer σ α p k → y ∈ layer σ α p k
  | 0, x, y, h, hx => h.symm.trans hx
  | k + 1, x, y, h, hx => by
    rcases hx with hx | ⟨z, hz, hz'⟩
    · exact Or.inl (layer_sameCycle k h hx)
    · exact Or.inr ⟨z, h.symm.trans hz, hz'⟩

lemma layer_mono {k l : ℕ} (h : k ≤ l) : layer σ α p k ⊆ layer σ α p l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun x hx => Or.inl hx

lemma layer_succ_of_α {k : ℕ} {x : X} (hx : α x ∈ layer σ α p k) : x ∈ layer σ α p (k + 1) :=
  Or.inr ⟨x, Perm.SameCycle.refl _ _, hx⟩

variable (hα : ∀ x, α (α x) = x) (hc : ∀ x y, conn σ α x y)
include hα hc

lemma exists_layer (x : X) : ∃ k, x ∈ layer σ α p k := by
  have key : ∀ x y, conn σ α x y → ((∃ k, x ∈ layer σ α p k) ↔ ∃ k, y ∈ layer σ α p k) := by
    intro x y h
    rw [conn_iff] at h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact ⟨fun ⟨k, hk⟩ => ⟨k, layer_sameCycle k (Perm.SameCycle.refl _ _ |>.trans
            (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))) hk⟩,
          fun ⟨k, hk⟩ => ⟨k, layer_sameCycle k (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)) hk⟩⟩
      · exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, layer_succ_of_α (by rwa [hα])⟩,
          fun ⟨k, hk⟩ => ⟨k + 1, layer_succ_of_α hk⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key p x (hc p x)).1 ⟨0, Perm.SameCycle.refl _ _⟩

variable (p) in
open Classical in
/-- **The distance** from the vertex of `p`. -/
noncomputable def dist (x : X) : ℕ := Nat.find (exists_layer hα hc (p := p) x)

lemma dist_spec (x : X) : x ∈ layer σ α p (dist p hα hc x) := by
  classical
  exact Nat.find_spec (exists_layer hα hc x)

lemma dist_le {x : X} {k : ℕ} (h : x ∈ layer σ α p k) : dist p hα hc x ≤ k := by
  classical
  exact Nat.find_min' _ h

/-- **The distance is a distance labelling.** -/
theorem exists_isDistLabel [Fintype X] : IsDistLabel σ α p (fun x => (dist p hα hc x : ℤ)) where
  inv x := by
    have h1 := dist_le hα hc (layer_sameCycle _ (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)).symm
      (dist_spec hα hc (p := p) x))
    have h2 := dist_le hα hc (layer_sameCycle _ (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))
      (dist_spec hα hc (p := p) (σ x)))
    exact_mod_cast le_antisymm h1 h2
  edge x := by
    have := dist_le hα hc (layer_succ_of_α (dist_spec hα hc (p := p) (α x)))
    exact_mod_cast this
  nonneg x := by positivity
  zero x := by
    constructor
    · intro h
      have := dist_spec hα hc (p := p) x
      rw [show dist p hα hc x = 0 by exact_mod_cast h] at this
      exact this
    · intro h
      exact_mod_cast Nat.le_zero.1 (dist_le hα hc (k := 0) h)
  desc x hx := by
    obtain ⟨k, hk⟩ : ∃ k, dist p hα hc x = k + 1 := ⟨dist p hα hc x - 1, by omega⟩
    have hmem := dist_spec hα hc (p := p) x
    rw [hk] at hmem
    rcases hmem with hmem | ⟨y, hxy, hy⟩
    · have := dist_le hα hc hmem; omega
    · refine ⟨y, hxy, ?_⟩
      have h1 := dist_le hα hc hy
      have h2 := dist_le hα hc (layer_succ_of_α (dist_spec hα hc (p := p) (α y)))
      have h3 : dist p hα hc y = dist p hα hc x := by
        have a1 := dist_le hα hc (layer_sameCycle _ hxy (dist_spec hα hc (p := p) x))
        have a2 := dist_le hα hc (layer_sameCycle _ hxy.symm (dist_spec hα hc (p := p) y))
        omega
      rw [hk] at h3
      omega

end Dist

/-- **In a bipartite map the labels change by exactly one along each edge.** -/
lemma IsDistLabel.edge_eq {X : Type*} [Fintype X] {σ α : Perm X} {p : X} {lab : X → ℤ}
    (h : IsDistLabel σ α p lab) (hα : ∀ x, α (α x) = x) (col : X → Bool) (hp : col p = false)
    (hσ : ∀ x, col (σ x) = col x) (hcα : ∀ x, col (α x) = !col x) (x : X) :
    lab (α x) = lab x + 1 ∨ lab (α x) = lab x - 1 := by
  have hsc : ∀ {x y}, σ.SameCycle x y → col x = col y := by
    intro x y hxy
    obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 hxy
    clear hxy
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, hσ, ih]
  have par : ∀ k : ℕ, ∀ x, lab x = k → col x = decide (k % 2 = 1) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [hsc ((h.zero x).1 (by exact_mod_cast hx)), hp]; rfl
    | succ k ih =>
      intro x hx
      obtain ⟨y, hxy, hy⟩ := h.desc x (by rw [hx]; positivity)
      have := ih (α y) (by rw [hy, hx]; push_cast; ring)
      rw [hcα] at this
      rw [hsc hxy]
      have e : col y = !decide (k % 2 = 1) := by rw [← this, Bool.not_not]
      rw [e]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, Nat.succ_mod_two_eq_one_iff]
  have hx := par (lab x).toNat x (Int.toNat_of_nonneg (h.nonneg x)).symm
  have hy := par (lab (α x)).toNat (α x) (Int.toNat_of_nonneg (h.nonneg _)).symm
  rw [hcα, hx] at hy
  have e1 := h.edge x
  have e2 := h.edge (α x)
  rw [hα] at e2
  have hne : lab (α x) ≠ lab x := by
    intro e
    rw [e] at hy
    cases decide ((lab x).toNat % 2 = 1) <;> simp at hy
  omega

section Return

variable {X : Type*} (π : Perm X) (S : X → Prop)

open Classical in
/-- The first return of `x` to `S` under `π` (or `x`, if it never reaches `S`). -/
noncomputable def firstRet (x : X) : X :=
  if h : ∃ k, 0 < k ∧ S ((π ^ k) x) then (π ^ Nat.find h) x else x

variable {π S}

lemma exists_return [Fintype X] {x : X} (hx : S x) : ∃ k, 0 < k ∧ S ((π ^ k) x) := by
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  rw [pow_orderOf_eq_one]; exact hx

lemma firstRet_spec {x : X} (h : ∃ k, 0 < k ∧ S ((π ^ k) x)) :
    ∃ k, 0 < k ∧ firstRet π S x = (π ^ k) x ∧ S ((π ^ k) x) ∧ ∀ j, 0 < j → j < k → ¬ S ((π ^ j) x) := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, by simp [firstRet, h], (Nat.find_spec h).2, ?_⟩
  intro j hj1 hj2 hj3
  exact Nat.find_min h hj2 ⟨hj1, hj3⟩

lemma firstRet_mem {x : X} (h : ∃ k, 0 < k ∧ S ((π ^ k) x)) : S (firstRet π S x) := by
  obtain ⟨k, -, e, hk, -⟩ := firstRet_spec h
  rw [e]; exact hk

lemma firstRet_sameCycle (x : X) : π.SameCycle x (firstRet π S x) := by
  unfold firstRet
  split_ifs
  · exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  · exact Perm.SameCycle.refl _ _

/-- One step into `S` is the first return. -/
lemma firstRet_of_mem {x : X} (h : S (π x)) : firstRet π S x = π x := by
  obtain ⟨k, hk0, e, hk, hmin⟩ := firstRet_spec ⟨1, one_pos, by simpa using h⟩
  rw [e]
  rcases Nat.lt_or_ge 1 k with h1 | h1
  · exact absurd (by simpa using h) (hmin 1 one_pos h1)
  · rw [show k = 1 by omega, pow_one]

/-- A step outside `S` does not change the first return. -/
lemma firstRet_of_not_mem {x : X} (h : ¬ S (π x)) (hex : ∃ k, 0 < k ∧ S ((π ^ k) x)) :
    firstRet π S x = firstRet π S (π x) := by
  obtain ⟨k, hk0, e, hk, hmin⟩ := firstRet_spec hex
  have hk1 : 1 < k := by
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · exact h1
    · rw [show k = 1 by omega, pow_one] at hk; exact absurd hk h
  have hex' : ∃ j, 0 < j ∧ S ((π ^ j) (π x)) :=
    ⟨k - 1, by omega, by rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk1.le]; exact hk⟩
  obtain ⟨k', hk0', e', hk', hmin'⟩ := firstRet_spec hex'
  rw [e, e', ← Perm.mul_apply, ← pow_succ]
  congr 2
  rcases lt_trichotomy (k' + 1) k with c | c | c
  · exact absurd (by rw [pow_succ, Perm.mul_apply]; exact hk') (hmin (k' + 1) (by omega) c)
  · exact c.symm
  · refine absurd ?_ (hmin' (k - 1) (by omega) (by omega))
    rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk1.le]; exact hk

lemma firstRet_injOn [Fintype X] {x y : X} (hx : S x) (hy : S y) (e : firstRet π S x = firstRet π S y) : x = y := by
  obtain ⟨k, hk0, ex, -, hmin⟩ := firstRet_spec (exists_return (π := π) hx)
  obtain ⟨k', hk0', ey, -, hmin'⟩ := firstRet_spec (exists_return (π := π) hy)
  rw [ex, ey] at e
  rcases lt_trichotomy k k' with c | c | c
  · have : (π ^ (k' - k)) y = x := by
      apply (π ^ k).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' c.le]; exact e.symm
    exact absurd (this ▸ hx) (hmin' (k' - k) (by omega) (by omega))
  · subst c; exact (π ^ k).injective e
  · have : (π ^ (k - k')) x = y := by
      apply (π ^ k').injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' c.le]; exact e
    exact absurd (this ▸ hy) (hmin (k - k') (by omega) (by omega))

variable (π S) in
/-- **The first-return permutation** of `S`. -/
noncomputable def firstRetPerm [Fintype X] : Perm {x // S x} :=
  Equiv.ofBijective (fun x => ⟨firstRet π S x.1, firstRet_mem (exists_return x.2)⟩)
    (Finite.injective_iff_bijective.1 fun x y e =>
      Subtype.ext (firstRet_injOn x.2 y.2 (congrArg Subtype.val e)))

lemma firstRetPerm_apply [Fintype X] (x : {x // S x}) : (firstRetPerm π S x).1 = firstRet π S x.1 := rfl

/-- **The first return reaches every point of `S` in the same cycle.** -/
lemma exists_iterate_firstRet [Fintype X] {x y : X} (hx : S x) (hy : S y) (h : π.SameCycle x y) :
    ∃ j, (firstRet π S)^[j] x = y := by
  obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 h
  clear h
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, by rw [h0]; rfl⟩
    · obtain ⟨k, hk0, e, hk, hmin⟩ := firstRet_spec (⟨m, h0, hy⟩ : ∃ k, 0 < k ∧ S ((π ^ k) x))
      have hkm : k ≤ m := by
        by_contra c; exact hmin m h0 (by omega) hy
      have e2 : (π ^ m) x = (π ^ (m - k)) (firstRet π S x) := by
        rw [e, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm]
      rw [e2] at hy ⊢
      have hr : S (firstRet π S x) := by rw [e]; exact hk
      obtain ⟨j, hj⟩ := ih (m - k) (by omega) hr hy
      exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj]⟩

end Return

end Lightlike.RandomGeometry.PlanarMap
