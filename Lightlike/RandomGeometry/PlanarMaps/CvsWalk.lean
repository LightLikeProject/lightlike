import Lightlike.RandomGeometry.PlanarMaps.CvsOpen

/-!
# The contour of the tree of a pointed planar quadrangulation

The tree map of a pointed planar quadrangulation `Q` has one face (`Opening.Lab.numCycles_succ`), so
walking along it from a downward arc `s` leaving a vertex at distance `1` visits all `2n` downward arcs
(`walk_bijective`). Reading the chords (`αT`) and the labels of the starts along the walk gives a closed
labelled contour (`Opening.Lab.contour`); its chords do not cross because the tree map has `n + 1`
vertices (`nonCrossing_of_numCycles`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

namespace Opening

namespace Lab

variable {n : ℕ} {Q : PreMap (2 * n)} {p : Fin (2 * (2 * n))} (H : Lab Q p)

lemma sameCycle_succ (c c' : {x // H.IsF x}) : H.succ.SameCycle c c' := by
  classical
  have h1 := H.numCycles_succ.1
  rw [numCycles, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨hs, -⟩ := h1
  exact Quotient.exact (Subsingleton.elim (Quotient.mk (Perm.SameCycle.setoid H.succ) c) (Quotient.mk _ c'))

/-- The walk along the contour from `s`. -/
noncomputable def walk (s : {x // H.IsF x}) (x : ℕ) : {x // H.IsF x} := (⇑H.succ)^[x] s

variable (s : {x // H.IsF x})

lemma walk_succ (x : ℕ) : H.walk s (x + 1) = H.succ (H.walk s x) := Function.iterate_succ_apply' _ _ _

lemma walk_zero : H.walk s 0 = s := rfl

lemma mem_periodicPts : s ∈ Function.periodicPts (⇑H.succ) := by
  refine ⟨orderOf H.succ, orderOf_pos _, ?_⟩
  show (⇑H.succ)^[orderOf H.succ] s = s
  rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl

/-- **The walk visits every downward arc once in `2n` steps.** -/
lemma period : Function.minimalPeriod (⇑H.succ) s = 2 * n := by
  classical
  set k := Function.minimalPeriod (⇑H.succ) s
  have hk := Function.minimalPeriod_pos_of_mem_periodicPts (H.mem_periodicPts s)
  have hsurj : Function.Surjective (fun i : Fin k => H.walk s i) := by
    intro c
    obtain ⟨m, hm⟩ := sameCycle_iff_nat.1 (H.sameCycle_succ s c)
    refine ⟨⟨m % k, Nat.mod_lt _ hk⟩, ?_⟩
    simp only [walk]
    rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow]; exact hm
  have hinj : Function.Injective (fun i : Fin k => H.walk s i) := by
    intro i j e
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt e)
  have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  rw [Fintype.card_fin, H.card_F] at this
  exact this

lemma walk_mod (x : ℕ) : H.walk s (x % (2 * n)) = H.walk s x := by
  have := Function.iterate_mod_minimalPeriod_eq (f := ⇑H.succ) (x := s) (n := x)
  rw [H.period s] at this; exact this

lemma walk_two_n : H.walk s (2 * n) = s := by
  have := Function.iterate_minimalPeriod (f := ⇑H.succ) (x := s)
  rw [H.period s] at this; exact this

lemma walk_bijective : Function.Bijective (fun i : Fin (2 * n) => H.walk s i) := by
  have hk := H.period s
  refine ⟨fun i j e => Fin.ext ?_, fun c => ?_⟩
  · exact Function.iterate_injOn_Iio_minimalPeriod (show i.val < _ by rw [hk]; exact i.isLt)
      (show j.val < _ by rw [hk]; exact j.isLt) e
  · obtain ⟨m, hm⟩ := sameCycle_iff_nat.1 (H.sameCycle_succ s c)
    have h2 : 0 < 2 * n := by rw [← hk]; exact Function.minimalPeriod_pos_of_mem_periodicPts (H.mem_periodicPts s)
    refine ⟨⟨m % (2 * n), Nat.mod_lt _ h2⟩, ?_⟩
    simp only
    rw [H.walk_mod, walk, ← Perm.coe_pow]; exact hm

/-- The positions of the downward arcs along the walk. -/
noncomputable def W : Fin (2 * n) ≃ {x // H.IsF x} := Equiv.ofBijective _ (H.walk_bijective s)

lemma W_apply (i : Fin (2 * n)) : H.W s i = H.walk s i := rfl

/-- The position of a downward arc along the walk. -/
noncomputable def pos (c : {x // H.IsF x}) : ℕ := ((H.W s).symm c).val

lemma pos_lt (c : {x // H.IsF x}) : H.pos s c < 2 * n := ((H.W s).symm c).isLt

lemma walk_pos (c : {x // H.IsF x}) : H.walk s (H.pos s c) = c := by
  rw [pos, ← W_apply, Equiv.apply_symm_apply]

lemma pos_walk {x : ℕ} (hx : x < 2 * n) : H.pos s (H.walk s x) = x := by
  have : H.walk s x = H.W s ⟨x, hx⟩ := rfl
  rw [pos, this, Equiv.symm_apply_apply]

/-! ## The labels along the walk -/

lemma tl_pos (c : {x // H.IsF x}) : 1 ≤ H.tl c := by
  have := (H.isF_iff c.1).1 c.2
  have := H.dist.nonneg c.1
  unfold tl; omega

lemma tl_succ (c : {x // H.IsF x}) : H.tl (H.succ c) = H.tl (H.αT c) := H.tl_ρ _

lemma tl_eq (c : {x // H.IsF x}) : H.tl c = H.lab c.1 + 1 := (H.isF_iff c.1).1 c.2

lemma tl_αT_down {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h : H.IsF (Q.φ d)) :
    H.tl (H.αT ⟨d, hd⟩) = H.tl ⟨d, hd⟩ - 1 := by
  unfold tl; rw [H.αT_down hd h, lab_α_φ, (H.isF_iff d).1 hd]; ring

lemma tl_αT_flat {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d))
    (h2 : H.IsF (Q.φ (Q.φ d))) : H.tl (H.αT ⟨d, hd⟩) = H.tl ⟨d, hd⟩ := by
  unfold tl; rw [H.αT_flat hd h1 h2, lab_α_φ, (H.isF_iff d).1 hd]
  have := H.step_φ d; rw [H.isF_φ] at h1; omega

lemma tl_αT_up {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d))
    (h2 : ¬ H.IsF (Q.φ (Q.φ d))) (h3 : H.IsF (Q.φ (Q.φ (Q.φ d)))) :
    H.tl (H.αT ⟨d, hd⟩) = H.tl ⟨d, hd⟩ + 1 := by
  unfold tl; rw [H.αT_up hd h1 h2 h3, lab_α_φ, (H.isF_iff d).1 hd]
  have e1 := H.step_φ d; rw [H.isF_φ] at h1
  have e2 := H.step_φ (Q.φ d); rw [H.isF_φ] at h2
  omega

/-! ## The contour data -/

/-- The chord function along the walk. -/
noncomputable def cf (x : ℕ) : ℕ := if x < 2 * n then H.pos s (H.αT (H.walk s x)) else x

/-- The labels along the walk. -/
noncomputable def cL (x : ℕ) : ℤ := H.tl (H.walk s x)

lemma walk_cf {x : ℕ} (hx : x < 2 * n) : H.walk s (H.cf s x) = H.αT (H.walk s x) := by
  simp only [cf, hx, ↓reduceIte, walk_pos]

lemma cf_lt {x : ℕ} (hx : x < 2 * n) : H.cf s x < 2 * n := by
  simp only [cf, hx, ↓reduceIte]; exact H.pos_lt s _

lemma cf_cf (x : ℕ) : H.cf s (H.cf s x) = x := by
  by_cases hx : x < 2 * n
  · have h1 := H.cf_lt s hx
    rw [show H.cf s (H.cf s x) = H.pos s (H.αT (H.walk s (H.cf s x))) by rw [cf]; simp only [h1, ↓reduceIte],
      H.walk_cf s hx, H.αT_invol, H.pos_walk s hx]
  · simp only [cf, hx, ↓reduceIte]

lemma cf_ne {x : ℕ} (hx : x < 2 * n) : H.cf s x ≠ x := by
  intro e
  have := H.walk_cf s hx
  rw [e] at this
  exact H.αT_ne _ this.symm

/-- The chords along the walk, as a permutation of the positions. -/
noncomputable def chords : Perm (Fin (2 * n)) := (H.W s).symm.permCongr H.αT

lemma chords_val (i : Fin (2 * n)) : (H.chords s i).val = H.cf s i := by
  simp only [chords, Equiv.permCongr_apply, Equiv.symm_symm, cf, i.isLt, ↓reduceIte, pos]
  rfl

lemma W_finRotate (i : Fin (2 * n)) : H.W s (finRotate (2 * n) i) = H.succ (H.W s i) := by
  rw [W_apply, W_apply, ← walk_succ, ← H.walk_mod s (i.val + 1), finRotate_val]
  congr 1
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma numCycles_chords : numCycles (chordσ (H.chords s)) = n + 1 := by
  have hr : ∀ i, H.W s ((finRotate (2 * n)).symm i) = H.succ⁻¹ (H.W s i) := by
    intro i
    rw [Perm.eq_inv_iff_eq, ← W_finRotate, Equiv.apply_symm_apply]
  have e : (H.W s).permCongr (chordσ (H.chords s)) = (H.αT.symm).permCongr H.ρ⁻¹ := by
    refine Equiv.ext fun c => ?_
    show H.W s ((finRotate _).symm ((H.W s).symm (H.αT (H.W s ((H.W s).symm c))))) =
      H.αT.symm (H.ρ⁻¹ (H.αT c))
    rw [Equiv.apply_symm_apply, hr, Equiv.apply_symm_apply, succ, mul_inv_rev, Perm.mul_apply]
    rfl
  rw [← numCycles_permCongr (H.W s), e, numCycles_permCongr, numCycles_inv, H.numCycles_succ.2]

lemma cf_nc (hn : 1 ≤ n) (a b : ℕ) (h1 : a < b) (h2 : b < H.cf s a) :
    a < H.cf s b ∧ H.cf s b < H.cf s a := by
  have ha : a < 2 * n := by
    by_contra c; simp only [cf, c, ↓reduceIte] at h2; omega
  have hb : b < 2 * n := lt_trans h2 (H.cf_lt s ha)
  have hNC : NonCrossing (H.chords s) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact nonCrossing_of_numCycles m (H.chords s)
      (fun x => by apply Fin.ext; rw [chords_val, chords_val, cf_cf])
      (fun x e => H.cf_ne s x.isLt (by rw [← chords_val, e]))
      (by rw [H.numCycles_chords s])
  have := hNC ⟨a, ha⟩ ⟨b, hb⟩ h1 (by rw [Fin.lt_def, chords_val]; exact h2)
  simp only [Fin.lt_def, chords_val] at this
  exact this

lemma cL_succ (x : ℕ) : H.cL s (x + 1) = H.tl (H.αT (H.walk s x)) := by
  rw [cL, walk_succ, tl_succ]

/-- **The walk is a closed labelled contour**: the contour of the tree of `Q`, read from `s`. -/
lemma contour (hn : 1 ≤ n) : Closure.Contour (2 * n) (H.cf s) (H.cL s) where
  hf := ⟨fun x hx => by simp only [cf, show ¬ x < 2 * n by omega, ↓reduceIte],
    fun x hx => ⟨H.cf_lt s hx, H.cf_ne s hx⟩, H.cf_cf s, H.cf_nc s hn⟩
  step x hx := by
    rw [cL_succ, cL]
    obtain ⟨d, hd⟩ := H.walk s x
    rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [H.tl_αT_down hd a1]; simp
    · rw [H.tl_αT_flat hd a1 a2]; simp
    · rw [H.tl_αT_up hd a1 a2 a3]; simp
  hfL x hx := by rw [cL, H.walk_cf s hx, cL_succ]
  hend := by rw [cL, cL, H.walk_two_n, walk_zero]

end Lab

end Opening

end Lightlike.RandomGeometry.PlanarMap
