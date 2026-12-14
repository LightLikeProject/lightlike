import Lightlike.RandomGeometry.PlanarMaps.CvsIso

/-!
# The Cori–Vauquelin–Schaeffer map is injective

If two labelled trees with signs have isomorphic rooted pointed closures, the isomorphism is a rotation
of the contour (`Closure.Data.iso_rotation`); it keeps the root corner, so it rotates the contour of one
tree onto the contour of the other, and the trees and signs agree (`cvsMap_injective`).

The map is `cvsMap`; the rotation comes from the labels of the closure being its distance labelling from
the extra vertex (`Closure.Data.isDistLabel`), which is unique (`IsDistLabel.unique`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

namespace Closure

section RotateFormula

variable {N : ℕ}

lemma sN_eq {x : ℕ} (hx : x < N) : sN N x = (x + 1) % N := by
  unfold sN
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma pN_succ {y : ℕ} (hy : y < N) : (pN N y + 1) % N = y := by
  unfold pN
  split_ifs with h
  · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hy]

/-- **The rotated contour**: the chord of `x` in the contour started `r` steps later is the chord of
`x + r`, shifted back by `r`, and the label of `x` is the label of `x + r`. -/
lemma rotate_apply (hN : 2 ≤ N) {f : ℕ → ℕ} {L : ℕ → ℤ} (h : Contour N f L) (r : ℕ) :
    ∀ x, x < N → ((rotate N r (f, L)).1 x + r) % N = f ((x + r) % N) ∧
      (rotate N r (f, L)).2 x = L ((x + r) % N) := by
  induction r with
  | zero =>
    intro x hx
    simp only [rotate, Function.iterate_zero, id_eq, add_zero, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt (h.hf.2.1 x hx).1, and_self]
  | succ r ih =>
    intro x hx
    have hr := rotate_contour hN r h
    have hs : sN N x < N := by rw [sN_eq hx]; exact Nat.mod_lt _ (by omega)
    obtain ⟨i1, i2⟩ := ih (sN N x) hs
    have hg : (rotate N r (f, L)).1 (sN N x) < N := (hr.hf.2.1 _ hs).1
    have b : (sN N x + r) % N = (x + (r + 1)) % N := by
      rw [sN_eq hx, Nat.mod_add_mod, show x + 1 + r = x + (r + 1) by ring]
    rw [b] at i1 i2
    rw [rotate, Function.iterate_succ_apply', ← rotate]
    simp only [rot1, hx, ↓reduceIte]
    refine ⟨?_, i2⟩
    rw [show pN N ((rotate N r (f, L)).1 (sN N x)) + (r + 1) =
        (pN N ((rotate N r (f, L)).1 (sN N x)) + 1) + r by ring, ← Nat.mod_add_mod, pN_succ hg, i1]

omit N in
lemma root_add {N c : ℕ} (hc : c < N) : ((N - c) % N + c) % N = 0 := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp
  · rw [Nat.mod_eq_of_lt (show N - c < N by omega), Nat.sub_add_cancel hc.le, Nat.mod_self]

end RotateFormula

end Closure

open Closure

lemma treeRoot_add {n : ℕ} (hn : 1 ≤ n) (t : LabelledTree n) :
    (treeRoot hn t + minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0)) % (2 * n) = 0 :=
  root_add (minPos_spec _ _ _).1

lemma treeData_f {n : ℕ} (hn : 1 ≤ n) (t : LabelledTree n) :
    (treeData hn t).f = (rotate (2 * n) (minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0))
      (LTree.forestChord t.1.children, LTree.forestLabel t.1.children 0)).1 := rfl

lemma treeData_L {n : ℕ} (hn : 1 ≤ n) (t : LabelledTree n) :
    (treeData hn t).L = (rotate (2 * n) (minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0))
      (LTree.forestChord t.1.children, LTree.forestLabel t.1.children 0)).2 := rfl

/-- The contour of a tree, read back from its contour data and its root corner. -/
lemma tree_of_data {n : ℕ} (hn : 1 ≤ n) (t : LabelledTree n) {y : ℕ} (hy : y < 2 * n) :
    LTree.forestChord t.1.children y =
        ((treeData hn t).f ((y + treeRoot hn t) % (2 * n)) +
          minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0)) % (2 * n) ∧
      LTree.forestLabel t.1.children 0 y = (treeData hn t).L ((y + treeRoot hn t) % (2 * n)) := by
  set c := minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0)
  have hc : c < 2 * n := (minPos_spec _ _ _).1
  have hx : (y + treeRoot hn t) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
  obtain ⟨e1, e2⟩ := rotate_apply (by omega) (treeContour t) c _ hx
  have hy' : ((y + treeRoot hn t) % (2 * n) + c) % (2 * n) = y := by
    rw [Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod, treeRoot_add, add_zero, Nat.mod_eq_of_lt hy]
  rw [hy'] at e1 e2
  exact ⟨e1.symm, e2.symm⟩

/-- **The Cori–Vauquelin–Schaeffer map is injective.** -/
theorem cvsMap_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (cvsMap n hn) := by
  rintro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ heq
  obtain ⟨ρ, h1, h2, h3⟩ := Quotient.exact heq
  set D₁ := treeData hn t₁
  set D₂ := treeData hn t₂
  set e := PreMap.dartEquiv n
  change D₂.closure = D₁.closure.relabel ρ at h1
  change e (D₂.dart (treeRoot hn t₂) b₂) = ρ (e (D₁.dart (treeRoot hn t₁) b₁)) at h2
  change D₂.closure.σ.SameCycle (e (D₂.dart 0 false)) (ρ (e (D₁.dart 0 false))) at h3
  set r : Perm (Fin (2 * n) × Bool) := e.symm.permCongr ρ
  have hr : ∀ d, e (r d) = ρ (e d) := fun d => by simp [r, Equiv.permCongr_apply]
  have ee : ∀ x, (PreMap.dartEquiv n).symm (e x) = x := fun x => e.symm_apply_apply x
  have hiso : Data.IsIso D₁ D₂ r := by
    refine ⟨fun d => ?_, fun d => ?_, ?_⟩
    · have hφ := congrArg PreMap.φ h1
      rw [PreMap.φ_relabel, Data.φ_closure, Data.φ_closure] at hφ
      have := congrArg (fun π : Perm (Fin (2 * (2 * n))) => π (ρ (e d))) hφ
      simp only [Equiv.permCongr_apply, Perm.mul_apply, perm_inv_apply_self, ee,
        Data.facePerm_apply] at this
      apply e.injective
      rw [hr]
      exact this.symm
    · have hα := congrArg PreMap.α h1
      have := congrArg (fun π : Perm (Fin (2 * (2 * n))) => π (ρ (e d))) hα
      simp only [PreMap.relabel, Data.closure, Equiv.permCongr_apply, Perm.mul_apply,
        perm_inv_apply_self, ee] at this
      apply e.injective
      rw [hr]
      exact this.symm
    · rw [← hr] at h3
      exact (sameCycle_permCongr e D₂.σc _ _).1 h3
  obtain ⟨k, hk, hrot, hf, hL⟩ := Data.iso_rotation hiso
  -- the roots
  rw [← hr, hrot] at h2
  have h2' := (D₂.dart_eq_iff.1 (e.injective h2))
  obtain ⟨hroot, hb⟩ := h2'
  -- the contours of the trees agree
  have hN : 0 < 2 * n := by omega
  set c₁ := minPos (2 * n) hN (LTree.forestLabel t₁.1.children 0)
  set c₂ := minPos (2 * n) hN (LTree.forestLabel t₂.1.children 0)
  have hR : ∀ (t : LabelledTree n), (treeRoot hn t + minPos (2 * n) hN (LTree.forestLabel t.1.children 0))
      % (2 * n) = 0 := fun t => treeRoot_add hn t
  have hR1 := hR t₁
  have hR2 := hR t₂
  have hR2lt : treeRoot hn t₂ < 2 * n := Nat.mod_lt _ hN
  have hroot' : treeRoot hn t₂ = (treeRoot hn t₁ + k) % (2 * n) := by
    rw [← hroot, Nat.mod_eq_of_lt hR2lt]
  -- `k + c₂ ≡ c₁`
  have hkc : (k + c₂) % (2 * n) = c₁ % (2 * n) := by
    have a1 : (treeRoot hn t₁ + (k + c₂)) % (2 * n) = (treeRoot hn t₁ + c₁) % (2 * n) := by
      rw [hR1, ← add_assoc, ← Nat.mod_add_mod, ← hroot', hR2]
    exact Nat.ModEq.add_left_cancel' _ a1
  have key : ∀ y, y < 2 * n →
      LTree.forestChord t₂.1.children y = LTree.forestChord t₁.1.children y ∧
      LTree.forestLabel t₂.1.children 0 y =
        LTree.forestLabel t₁.1.children 0 y - D₁.L 0 + D₂.L 0 := by
    intro y hy
    obtain ⟨a1, a2⟩ := tree_of_data hn t₁ hy
    obtain ⟨b1', b2'⟩ := tree_of_data hn t₂ hy
    set x₁ := (y + treeRoot hn t₁) % (2 * n)
    have hx₁ : x₁ < 2 * n := Nat.mod_lt _ hN
    have hx₂ : (y + treeRoot hn t₂) % (2 * n) = (x₁ + k) % (2 * n) := by
      rw [hroot', Nat.add_mod_mod, ← add_assoc, Nat.mod_add_mod]
    rw [hx₂] at b1' b2'
    refine ⟨?_, ?_⟩
    · rw [b1', a1]
      change ((D₂.f ((x₁ + k) % (2 * n)) + c₂) % (2 * n)) = (D₁.f x₁ + c₁) % (2 * n)
      rw [hf x₁ hx₁, Nat.mod_add_mod, add_assoc, ← Nat.add_mod_mod, hkc, Nat.add_mod_mod]
    · rw [b2', a2]
      have := hL x₁ hx₁
      change D₂.L ((x₁ + k) % (2 * n)) = D₁.L x₁ - D₁.L 0 + D₂.L 0
      linarith
  have h0 : D₁.L 0 = D₂.L 0 := by
    have := (key 0 hN).2
    rw [LTree.forestLabel_zero, LTree.forestLabel_zero] at this
    linarith
  have hE : ∀ (t : LabelledTree n), LTree.forestEdges t.1.children = n :=
    fun t => (labelledTree_forest t).2
  have hchord : LTree.forestChord t₂.1.children = LTree.forestChord t₁.1.children := by
    funext y
    by_cases hy : y < 2 * n
    · exact (key y hy).1
    · have g1 := (LTree.forestChord_spec t₁.1.children).1 y (by rw [hE]; omega)
      have g2 := (LTree.forestChord_spec t₂.1.children).1 y (by rw [hE]; omega)
      rw [g1, g2]
  have hlabel : LTree.forestLabel t₂.1.children 0 = LTree.forestLabel t₁.1.children 0 := by
    funext y
    by_cases hy : y < 2 * n
    · rw [(key y hy).2, h0]; ring
    · rcases Nat.eq_or_lt_of_le (not_lt.1 hy) with e' | e'
      · subst e'
        have g1 := (LTree.forestLabel_spec t₁.1.children 0 (labelledTree_forest t₁).1).2.1
        have g2 := (LTree.forestLabel_spec t₂.1.children 0 (labelledTree_forest t₂).1).2.1
        rw [hE] at g1 g2
        rw [g1, g2]
      · rw [LTree.forestLabel_eq_zero _ _ _ (by rw [hE]; omega),
          LTree.forestLabel_eq_zero _ _ _ (by rw [hE]; omega)]
  have hcs := LTree.forest_injective _ _ 0 hchord hlabel
  have ht : t₁ = t₂ := by
    apply Subtype.ext
    rw [LTree.eq_node t₁.1, LTree.eq_node t₂.1, t₁.2.1, t₂.2.1, hcs]
  rw [ht, hb]
