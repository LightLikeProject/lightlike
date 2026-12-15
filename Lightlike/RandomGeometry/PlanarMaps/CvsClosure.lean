import Lightlike.RandomGeometry.PlanarMaps.ChordTrees

/-!
# The closure of a labelled tree (Cori–Vauquelin–Schaeffer)

A labelled plane tree with `n` edges is given by its contour, read from a corner of least label: the
chord function `f` of the contour steps `[0, 2n)` and the labels `L` of the corners `0, …, 2n`
(corner `2n` is corner `0` again). The **closure** joins every corner `x` to its successor, the first
later corner with label `L x - 1` (or to an extra vertex when `L x` is least). Its darts are the
corners with a direction, `Fin (2n) × Bool`: `(x, false)` leaves corner `x`, `(x, true)` comes back to
it.

Every tree edge `{x, f x}` lies in exactly one face of the closure, bounded by four arcs that depend on
the label steps at `x` and `f x` (`-1`, `0` or `+1`). This file defines the face permutation `faceFun`
from that rule and proves that it has order `4` with no shorter cycles (`faceFun_four`,
`faceFun_ne`, `faceFun_sq_ne`).

The two facts about successors that make the rule work are `key_up` (after a step up at `z`, the
successor of `z` is reached by a step down, and the last earlier corner with its label is `z - 1`) and
`key_down` (before a step down into `y`, the last earlier corner `w` with the label of `y` is followed
by a step up, and `y` is the successor of `w + 1`).
-/

open Equiv

namespace Lightlike.RandomGeometry.PlanarMap

namespace Closure

/-- The representative in `[1, 2n]` of the corner `y`. -/
def lin (n y : ℕ) : ℕ := if y = 0 then 2 * n else y

/-- **Contour data of a labelled plane tree with `n ≥ 1` edges**, read from a corner of least label. -/
structure Data (n : ℕ) where
  /-- the chord function of the contour -/
  f : ℕ → ℕ
  /-- the labels of the corners -/
  L : ℕ → ℤ
  hn : 1 ≤ n
  hf : LTree.ChordValid (2 * n) f
  step : ∀ x, x < 2 * n → |L (x + 1) - L x| ≤ 1
  hfL : ∀ x, x < 2 * n → L (f x) = L (x + 1)
  hend : L (2 * n) = L 0
  hmin : ∀ x, x ≤ 2 * n → L 0 ≤ L x

namespace Data

variable {n : ℕ} (D : Data n)

lemma f_lt {x : ℕ} (hx : x < 2 * n) : D.f x < 2 * n := (D.hf.2.1 x hx).1

lemma f_ne {x : ℕ} (hx : x < 2 * n) : D.f x ≠ x := (D.hf.2.1 x hx).2

lemma ff (x : ℕ) : D.f (D.f x) = x := D.hf.2.2.1 x

lemma L_f_succ {x : ℕ} (hx : x < 2 * n) : D.L (D.f x + 1) = D.L x := by
  have := D.hfL (D.f x) (D.f_lt hx)
  rw [D.ff] at this
  exact this.symm

/-- The label step at `f x` is opposite to the label step at `x`. -/
lemma step_f {x : ℕ} (hx : x < 2 * n) :
    D.L (D.f x + 1) - D.L (D.f x) = -(D.L (x + 1) - D.L x) := by
  rw [D.L_f_succ hx, D.hfL x hx]; ring

lemma step' {x : ℕ} (hx : x < 2 * n) : D.L (x + 1) ≤ D.L x + 1 ∧ D.L x ≤ D.L (x + 1) + 1 := by
  have := abs_le.1 (D.step x hx)
  constructor <;> linarith [this.1, this.2]

/-- **Discrete intermediate values**, going up. -/
lemma ivt_up (a : ℕ) : ∀ b, a ≤ b → b ≤ 2 * n → ∀ c : ℤ, D.L a ≤ c → c ≤ D.L b →
    ∃ j, a ≤ j ∧ j ≤ b ∧ D.L j = c := by
  intro b
  induction b with
  | zero =>
    intro hab _ c h1 h2
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, le_rfl, le_rfl, by linarith⟩
  | succ b ih =>
    intro hab hb c h1 h2
    rcases Nat.eq_or_lt_of_le hab with rfl | hab'
    · exact ⟨b + 1, le_rfl, le_rfl, by linarith⟩
    · by_cases hc : c ≤ D.L b
      · obtain ⟨j, h3, h4, h5⟩ := ih (by omega) (by omega) c h1 hc
        exact ⟨j, h3, by omega, h5⟩
      · have := (D.step' (x := b) (by omega)).1
        exact ⟨b + 1, by omega, le_rfl, by linarith⟩

/-- **Discrete intermediate values**, going down. -/
lemma ivt_down (a : ℕ) : ∀ b, a ≤ b → b ≤ 2 * n → ∀ c : ℤ, c ≤ D.L a → D.L b ≤ c →
    ∃ j, a ≤ j ∧ j ≤ b ∧ D.L j = c := by
  intro b
  induction b with
  | zero =>
    intro hab _ c h1 h2
    have ha : a = 0 := by omega
    subst ha
    exact ⟨0, le_rfl, le_rfl, by linarith⟩
  | succ b ih =>
    intro hab hb c h1 h2
    rcases Nat.eq_or_lt_of_le hab with rfl | hab'
    · exact ⟨b + 1, le_rfl, le_rfl, by linarith⟩
    · by_cases hc : D.L b ≤ c
      · obtain ⟨j, h3, h4, h5⟩ := ih (by omega) (by omega) c h1 hc
        exact ⟨j, h3, by omega, h5⟩
      · have := (D.step' (x := b) (by omega)).2
        exact ⟨b + 1, by omega, le_rfl, by linarith⟩

open Classical in
/-- The first corner after `z` (up to `2n`) with label `c` (`0` if there is none). -/
noncomputable def next (z : ℕ) (c : ℤ) : ℕ :=
  if h : ∃ j, z < j ∧ j ≤ 2 * n ∧ D.L j = c then Nat.find h else 0

lemma next_spec {z : ℕ} {c : ℤ} (h : ∃ j, z < j ∧ j ≤ 2 * n ∧ D.L j = c) :
    z < D.next z c ∧ D.next z c ≤ 2 * n ∧ D.L (D.next z c) = c ∧
      ∀ j, z < j → j < D.next z c → D.L j ≠ c := by
  classical
  have e : D.next z c = Nat.find h := by
    unfold next; simp only [h, ↓reduceDIte]
  rw [e]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨h1, h2, h3, fun j hj1 hj2 hj3 => ?_⟩
  exact Nat.find_min h hj2 ⟨hj1, by omega, hj3⟩

lemma next_eq {z y : ℕ} {c : ℤ} (h1 : z < y) (h2 : y ≤ 2 * n) (h3 : D.L y = c)
    (h4 : ∀ j, z < j → j < y → D.L j ≠ c) : D.next z c = y := by
  have h : ∃ j, z < j ∧ j ≤ 2 * n ∧ D.L j = c := ⟨y, h1, h2, h3⟩
  obtain ⟨s1, s2, s3, s4⟩ := D.next_spec h
  rcases lt_trichotomy (D.next z c) y with hl | hl | hl
  · exact absurd s3 (h4 _ s1 hl)
  · exact hl
  · exact absurd h3 (s4 y h1 hl)

/-- The last corner before `y` with the label of `y` (`0` if there is none). -/
noncomputable def prev (y : ℕ) : ℕ := Nat.findGreatest (fun j => D.L j = D.L y) (y - 1)

lemma prev_spec {y : ℕ} (h : ∃ j, j ≤ y - 1 ∧ D.L j = D.L y) :
    D.prev y ≤ y - 1 ∧ D.L (D.prev y) = D.L y ∧ ∀ j, D.prev y < j → j ≤ y - 1 → D.L j ≠ D.L y := by
  classical
  obtain ⟨j, hj1, hj2⟩ := h
  refine ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := fun j => D.L j = D.L y) hj1 hj2,
    fun k hk1 hk2 => ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun j => D.L j = D.L y) hk1 hk2

lemma prev_eq {y w : ℕ} (h1 : w ≤ y - 1) (h2 : D.L w = D.L y)
    (h3 : ∀ j, w < j → j ≤ y - 1 → D.L j ≠ D.L y) : D.prev y = w := by
  obtain ⟨s1, s2, s3⟩ := D.prev_spec ⟨w, h1, h2⟩
  rcases lt_trichotomy (D.prev y) w with hl | hl | hl
  · exact absurd h2 (s3 w hl h1)
  · exact hl
  · exact absurd s2 (h3 _ hl s1)

/-- **After a step up at `z`**, the successor `y` of `z` (the first later corner with label
`L (z - 1)`) is reached by a step down, every corner from `z` to `y - 1` is above `L (z - 1)`, and the
last corner before `y` with its label is `z - 1`. -/
lemma key_up {z : ℕ} (hz1 : 1 ≤ z) (hz : z ≤ 2 * n) (hup : D.L z = D.L (z - 1) + 1) :
    z < D.next z (D.L (z - 1)) ∧ D.next z (D.L (z - 1)) ≤ 2 * n ∧
      D.L (D.next z (D.L (z - 1))) = D.L (z - 1) ∧
      D.L (D.next z (D.L (z - 1)) - 1) = D.L (z - 1) + 1 ∧
      D.prev (D.next z (D.L (z - 1))) = z - 1 := by
  have hex : ∃ j, z < j ∧ j ≤ 2 * n ∧ D.L j = D.L (z - 1) := by
    have hz' : z ≠ 2 * n := by
      intro e
      have := D.hmin (z - 1) (by omega)
      rw [e, D.hend] at hup
      rw [e] at this
      linarith
    obtain ⟨j, h1, h2, h3⟩ := D.ivt_down z (2 * n) hz le_rfl (D.L (z - 1)) (by linarith)
      (by rw [D.hend]; exact D.hmin _ (by omega))
    refine ⟨j, ?_, h2, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; linarith
    · exact e
  obtain ⟨s1, s2, s3, s4⟩ := D.next_spec hex
  set y := D.next z (D.L (z - 1)) with hy
  -- every corner from `z` to `y - 1` is above `L (z - 1)`
  have habove : ∀ j, z ≤ j → j < y → D.L (z - 1) + 1 ≤ D.L j := by
    intro j hj1 hj2
    by_contra hc
    push Not at hc
    obtain ⟨k, hk1, hk2, hk3⟩ := D.ivt_down z j hj1 (by omega) (D.L (z - 1)) (by linarith)
      (by linarith)
    rcases Nat.eq_or_lt_of_le hk1 with e | e
    · subst e; linarith
    · exact s4 k e (by omega) hk3
  refine ⟨s1, s2, s3, ?_, ?_⟩
  · have h1 := habove (y - 1) (by omega) (by omega)
    have h2 := (D.step' (x := y - 1) (by omega)).2
    rw [show y - 1 + 1 = y by omega, s3] at h2
    linarith
  · apply D.prev_eq (by omega) s3.symm
    intro j hj1 hj2
    have := habove j (by omega) (by omega)
    rw [s3]; linarith

/-- **Before a step down into `y`**, the last corner `w` before `y` with the label of `y` is followed
by a step up, and `y` is the successor of `w + 1`. -/
lemma key_down {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 2 * n) (hdown : D.L (y - 1) = D.L y + 1) :
    D.prev y + 1 < y ∧ D.L (D.prev y) = D.L y ∧ D.L (D.prev y + 1) = D.L (D.prev y) + 1 ∧
      D.next (D.prev y + 1) (D.L (D.prev y)) = y := by
  have hex : ∃ j, j ≤ y - 1 ∧ D.L j = D.L y := by
    obtain ⟨j, h1, h2, h3⟩ := D.ivt_up 0 (y - 1) (Nat.zero_le _) (by omega) (D.L y)
      (D.hmin y hy) (by linarith)
    exact ⟨j, h2, h3⟩
  obtain ⟨s1, s2, s3⟩ := D.prev_spec hex
  set w := D.prev y with hw
  have hwy : w ≠ y - 1 := fun e => by rw [e] at s2; linarith
  have habove : ∀ j, w < j → j ≤ y - 1 → D.L y + 1 ≤ D.L j := by
    intro j hj1 hj2
    by_contra hc
    push Not at hc
    obtain ⟨k, hk1, hk2, hk3⟩ := D.ivt_up j (y - 1) hj2 (by omega) (D.L y) (by linarith)
      (by linarith)
    exact s3 k (by omega) hk2 hk3
  have hw1 : D.L (w + 1) = D.L w + 1 := by
    have h1 := habove (w + 1) (by omega) (by omega)
    have h2 := (D.step' (x := w) (by omega)).1
    rw [s2] at h2 ⊢
    linarith
  refine ⟨by omega, s2, hw1, ?_⟩
  apply D.next_eq (by omega) hy (by rw [s2])
  intro j hj1 hj2
  have := habove j (by omega) (by omega)
  rw [s2]; linarith

/-! ## The face permutation -/

/-- The face rule on representatives: `(x, false)` is the arc leaving corner `x`, `(y, true)` the arc
arriving back at corner `y`. -/
noncomputable def faceRep (x : ℕ) (b : Bool) : ℕ × Bool :=
  if b = false then
    if D.L (x + 1) < D.L x then (D.f x, false)
    else if D.L (x + 1) = D.L x then (x + 1, true)
    else (D.next (x + 1) (D.L x), true)
  else
    if D.L (if x = 0 then 2 * n else x) < D.L ((if x = 0 then 2 * n else x) - 1) then
      (D.prev (if x = 0 then 2 * n else x) + 1, true)
    else (D.f ((if x = 0 then 2 * n else x) - 1), false)

/-- **The face permutation of the closure**, as a function on darts. -/
noncomputable def faceFun (p : Fin (2 * n) × Bool) : Fin (2 * n) × Bool :=
  (⟨(D.faceRep p.1.val p.2).1 % (2 * n), Nat.mod_lt _ (by have := D.hn; omega)⟩, (D.faceRep p.1.val p.2).2)

/-- The dart with representative `v` (taken modulo `2n`) and direction `b`. -/
def dart (v : ℕ) (b : Bool) : Fin (2 * n) × Bool :=
  (⟨v % (2 * n), Nat.mod_lt _ (by have := D.hn; omega)⟩, b)

lemma faceFun_eq (p : Fin (2 * n) × Bool) : D.faceFun p = D.dart (D.faceRep p.1.val p.2).1
    (D.faceRep p.1.val p.2).2 := rfl

lemma dart_val {x : ℕ} (hx : x < 2 * n) (b : Bool) : (D.dart x b).1.val = x := by
  simp [dart, Nat.mod_eq_of_lt hx]

/-- `(x, false)` after a step down. -/
lemma face_F_down {x : ℕ} (hx : x < 2 * n) (h : D.L (x + 1) < D.L x) :
    D.faceFun (D.dart x false) = D.dart (D.f x) false := by
  rw [faceFun_eq, D.dart_val hx]
  simp only [faceRep, show (D.dart x false).2 = false from rfl, ↓reduceIte, h]

/-- `(x, false)` after a flat step. -/
lemma face_F_flat {x : ℕ} (hx : x < 2 * n) (h : D.L (x + 1) = D.L x) :
    D.faceFun (D.dart x false) = D.dart (x + 1) true := by
  rw [faceFun_eq, D.dart_val hx]
  simp only [faceRep, show (D.dart x false).2 = false from rfl, ↓reduceIte, h, lt_irrefl]

/-- `(x, false)` after a step up. -/
lemma face_F_up {x : ℕ} (hx : x < 2 * n) (h : D.L x < D.L (x + 1)) :
    D.faceFun (D.dart x false) = D.dart (D.next (x + 1) (D.L x)) true := by
  rw [faceFun_eq, D.dart_val hx]
  simp only [faceRep, show (D.dart x false).2 = false from rfl, ↓reduceIte, not_lt.2 h.le, h.ne']

/-- `(y, true)` arriving after a step down, with `y` in `[1, 2n]`. -/
lemma face_T_down {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 2 * n) (h : D.L y < D.L (y - 1)) :
    D.faceFun (D.dart y true) = D.dart (D.prev y + 1) true := by
  have hv : (D.dart y true).1.val = y % (2 * n) := rfl
  have hl : lin n ((D.dart y true).1.val) = y := by
    rw [hv]; unfold lin
    rcases Nat.eq_or_lt_of_le hy with e | e
    · subst e; simp
    · rw [Nat.mod_eq_of_lt e]; simp [show y ≠ 0 by omega]
  rw [faceFun_eq]
  simp only [lin] at hl
  simp only [faceRep, show (D.dart y true).2 = true from rfl, Bool.true_eq_false, ↓reduceIte, hl, h]

/-- `(y, true)` arriving after a flat step or a step up, with `y` in `[1, 2n]`. -/
lemma face_T_up {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 2 * n) (h : D.L (y - 1) ≤ D.L y) :
    D.faceFun (D.dart y true) = D.dart (D.f (y - 1)) false := by
  have hv : (D.dart y true).1.val = y % (2 * n) := rfl
  have hl : lin n ((D.dart y true).1.val) = y := by
    rw [hv]; unfold lin
    rcases Nat.eq_or_lt_of_le hy with e | e
    · subst e; simp
    · rw [Nat.mod_eq_of_lt e]; simp [show y ≠ 0 by omega]
  rw [faceFun_eq]
  simp only [lin] at hl
  simp only [faceRep, show (D.dart y true).2 = true from rfl, Bool.true_eq_false, ↓reduceIte, hl,
    not_lt.2 h]

lemma dart_surj (p : Fin (2 * n) × Bool) : D.dart p.1.val p.2 = p := by
  simp [dart, Nat.mod_eq_of_lt p.1.isLt]

/-- **The face of a tree edge**: from the arc leaving corner `x`, four face steps return to it. -/
lemma faceFun_four_F {x : ℕ} (hx : x < 2 * n) :
    D.faceFun (D.faceFun (D.faceFun (D.faceFun (D.dart x false)))) = D.dart x false := by
  have hfx := D.f_lt hx
  have hs := D.step_f hx
  have st := D.step' hx
  rcases lt_trichotomy (D.L (x + 1)) (D.L x) with h | h | h
  · -- step down at `x`, step up at `f x`
    rw [D.face_F_down hx h, D.face_F_up hfx (by linarith)]
    obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := D.f x + 1) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; linarith)
    simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
    rw [D.face_T_down (by omega) k2 (by rw [k3, k4]; linarith), k5,
      D.face_T_up (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith), Nat.add_sub_cancel, D.ff]
  · rw [D.face_F_flat hx h, D.face_T_up (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith),
      Nat.add_sub_cancel, D.face_F_flat hfx (by linarith),
      D.face_T_up (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith), Nat.add_sub_cancel, D.ff]
  · -- step up at `x`, step down at `f x`
    obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := x + 1) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; linarith)
    simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
    rw [D.face_F_up hx h, D.face_T_down (by omega) k2 (by rw [k3, k4]; linarith), k5,
      D.face_T_up (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith), Nat.add_sub_cancel,
      D.face_F_down hfx (by linarith), D.ff]

/-- Every arriving arc is reached from a leaving arc in at most three face steps. -/
lemma exists_F_of_T {y : ℕ} (hy1 : 1 ≤ y) (hy : y ≤ 2 * n) :
    ∃ x, x < 2 * n ∧ ∃ k ≤ 3, (D.faceFun^[k]) (D.dart x false) = D.dart y true := by
  have st := D.step' (x := y - 1) (by omega)
  rw [show y - 1 + 1 = y by omega] at st
  rcases lt_trichotomy (D.L y) (D.L (y - 1)) with h | h | h
  · obtain ⟨k1, k2, k3, k4⟩ := D.key_down hy1 hy (by linarith)
    refine ⟨D.prev y, by omega, 1, by omega, ?_⟩
    simp only [Function.iterate_one]
    rw [D.face_F_up (by omega) (by linarith), k4]
  · refine ⟨y - 1, by omega, 1, by omega, ?_⟩
    simp only [Function.iterate_one]
    rw [D.face_F_flat (by omega) (by rw [show y - 1 + 1 = y by omega]; exact h),
      show y - 1 + 1 = y by omega]
  · obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := y) hy1 hy (by linarith)
    refine ⟨y - 1, by omega, 2, by omega, ?_⟩
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
    rw [D.face_F_up (by omega) (by rw [show y - 1 + 1 = y by omega]; linarith),
      show y - 1 + 1 = y by omega, D.face_T_down (by omega) k2 (by rw [k3, k4]; linarith), k5,
      show y - 1 + 1 = y by omega]

/-- **The face permutation has order `4`.** -/
theorem faceFun_four (p : Fin (2 * n) × Bool) :
    D.faceFun (D.faceFun (D.faceFun (D.faceFun p))) = p := by
  rw [← D.dart_surj p]
  rcases p with ⟨x, b⟩
  cases b with
  | false => exact D.faceFun_four_F x.isLt
  | true =>
    -- write the arriving arc at `x` with a representative in `[1, 2n]`
    have hrep : D.dart x.val true = D.dart (lin n x.val) true := by
      simp only [lin]; split_ifs with h
      · simp [dart, h]
      · rfl
    have h1 : 1 ≤ lin n x.val := by simp only [lin]; split_ifs <;> omega
    have h2 : lin n x.val ≤ 2 * n := by simp only [lin]; split_ifs <;> omega
    simp only
    rw [hrep]
    obtain ⟨z, hz, k, hk, hzk⟩ := D.exists_F_of_T h1 h2
    have e4 : ∀ q, D.faceFun^[4] q = D.faceFun (D.faceFun (D.faceFun (D.faceFun q))) := fun q => rfl
    rw [← e4, ← hzk, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, e4,
      D.faceFun_four_F hz]

lemma dart_eq_iff {v v' : ℕ} {b b' : Bool} :
    D.dart v b = D.dart v' b' ↔ v % (2 * n) = v' % (2 * n) ∧ b = b' := by
  simp [dart, Prod.ext_iff, Fin.ext_iff]

omit D in
/-- Representatives in `[1, 2n]` are determined by their residue. -/
lemma mod_inj {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 2 * n) (hb1 : 1 ≤ b) (hb : b ≤ 2 * n)
    (h : a % (2 * n) = b % (2 * n)) : a = b := by
  rcases Nat.eq_or_lt_of_le ha with ea | ea <;> rcases Nat.eq_or_lt_of_le hb with eb | eb
  · omega
  · rw [ea, Nat.mod_self, Nat.mod_eq_of_lt eb] at h; omega
  · rw [eb, Nat.mod_self, Nat.mod_eq_of_lt ea] at h; omega
  · rwa [Nat.mod_eq_of_lt ea, Nat.mod_eq_of_lt eb] at h

lemma dart_lin (p : Fin (2 * n) × Bool) : D.dart (lin n p.1.val) p.2 = p := by
  rcases p with ⟨x, b⟩
  simp only [lin]
  split_ifs with h
  · simp [dart, Prod.ext_iff, Fin.ext_iff, h]
  · exact D.dart_surj (x, b)

omit D in
lemma lin_bounds (x : ℕ) (hx : x < 2 * n) : 1 ≤ lin n x ∧ lin n x ≤ 2 * n := by
  simp only [lin]; split_ifs <;> omega

/-- **No face has length `1`.** -/
theorem faceFun_ne (p : Fin (2 * n) × Bool) : D.faceFun p ≠ p := by
  rw [← D.dart_lin p]
  rcases p with ⟨x, b⟩
  obtain ⟨h1, h2⟩ := lin_bounds x.val x.isLt
  simp only
  set Y := lin n x.val
  cases b with
  | false =>
    have hY : D.dart Y false = D.dart x.val false := by
      exact (D.dart_lin (x, false)).trans (D.dart_surj (x, false)).symm
    rw [hY]
    rcases lt_trichotomy (D.L (x.val + 1)) (D.L x.val) with h | h | h
    · rw [D.face_F_down x.isLt h, Ne, dart_eq_iff, Nat.mod_eq_of_lt (D.f_lt x.isLt),
        Nat.mod_eq_of_lt x.isLt]
      exact fun e => D.f_ne x.isLt e.1
    · rw [D.face_F_flat x.isLt h, Ne, dart_eq_iff]; simp
    · rw [D.face_F_up x.isLt h, Ne, dart_eq_iff]; simp
  | true =>
    have st := D.step' (x := Y - 1) (by omega)
    rw [show Y - 1 + 1 = Y by omega] at st
    by_cases h : D.L Y < D.L (Y - 1)
    · obtain ⟨k1, -, -, -⟩ := D.key_down h1 h2 (by linarith)
      rw [D.face_T_down h1 h2 h, Ne, dart_eq_iff]
      exact fun e => by have := mod_inj (by omega) (by omega) h1 h2 e.1; omega
    · rw [D.face_T_up h1 h2 (not_lt.1 h), Ne, dart_eq_iff]; simp

/-- **No face has length `2`.** -/
theorem faceFun_sq_ne (p : Fin (2 * n) × Bool) : D.faceFun (D.faceFun p) ≠ p := by
  rw [← D.dart_lin p]
  rcases p with ⟨x, b⟩
  obtain ⟨h1, h2⟩ := lin_bounds x.val x.isLt
  simp only
  set Y := lin n x.val
  cases b with
  | false =>
    have hY : D.dart Y false = D.dart x.val false := by
      exact (D.dart_lin (x, false)).trans (D.dart_surj (x, false)).symm
    rw [hY]
    have hx := x.isLt
    have hfx := D.f_lt hx
    have hs := D.step_f hx
    have st := D.step' hx
    rcases lt_trichotomy (D.L (x.val + 1)) (D.L x.val) with h | h | h
    · rw [D.face_F_down hx h, D.face_F_up hfx (by linarith), Ne, dart_eq_iff]; simp
    · rw [D.face_F_flat hx h, D.face_T_up (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith),
        Nat.add_sub_cancel, Ne, dart_eq_iff, Nat.mod_eq_of_lt hfx, Nat.mod_eq_of_lt hx]
      exact fun e => D.f_ne hx e.1
    · obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := x.val + 1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; linarith)
      simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
      rw [D.face_F_up hx h, D.face_T_down (by omega) k2 (by rw [k3, k4]; linarith), k5, Ne,
        dart_eq_iff]
      simp
  | true =>
    have st := D.step' (x := Y - 1) (by omega)
    rw [show Y - 1 + 1 = Y by omega] at st
    rcases lt_trichotomy (D.L Y) (D.L (Y - 1)) with h | h | h
    · obtain ⟨k1, k2, k3, k4⟩ := D.key_down h1 h2 (by linarith)
      rw [D.face_T_down h1 h2 h, D.face_T_up (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith),
        Nat.add_sub_cancel, Ne, dart_eq_iff]
      simp
    · have hy' : Y - 1 < 2 * n := by omega
      have hfy := D.f_lt hy'
      have hs := D.step_f hy'
      rw [show Y - 1 + 1 = Y by omega] at hs
      rw [D.face_T_up h1 h2 h.ge, D.face_F_flat hfy (by linarith), Ne, dart_eq_iff]
      intro e
      have := mod_inj (by omega) (by omega) h1 h2 e.1
      exact D.f_ne hy' (by omega)
    · have hy' : Y - 1 < 2 * n := by omega
      have hfy := D.f_lt hy'
      have hs := D.step_f hy'
      rw [show Y - 1 + 1 = Y by omega] at hs
      rw [D.face_T_up h1 h2 h.le, D.face_F_down hfy (by linarith), Ne, dart_eq_iff]
      simp

/-- **The face permutation of the closure.** -/
noncomputable def facePerm : Perm (Fin (2 * n) × Bool) where
  toFun := D.faceFun
  invFun p := D.faceFun (D.faceFun (D.faceFun p))
  left_inv p := D.faceFun_four p
  right_inv p := D.faceFun_four p

lemma facePerm_apply (p : Fin (2 * n) × Bool) : D.facePerm p = D.faceFun p := rfl

/-- **The closure** as a map with `2n` edges: the edge involution reverses the arcs, and the vertex
permutation is `φ⁻¹ α` for the face permutation `φ`. -/
noncomputable def closure : PreMap (2 * n) where
  σ := (PreMap.dartEquiv n).permCongr (D.facePerm⁻¹ * PreMap.tα)
  α := (PreMap.dartEquiv n).permCongr PreMap.tα
  α_invol x := by simp
  α_fpf x h := by
    have := congrArg (PreMap.dartEquiv n).symm h
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, PreMap.tα_apply] at this
    exact Bool.not_ne_self _ (congrArg Prod.snd this)

lemma φ_closure : D.closure.φ = (PreMap.dartEquiv n).permCongr D.facePerm := by
  have htα : (PreMap.tα : Perm (Fin (2 * n) × Bool)) * PreMap.tα = 1 := by ext p <;> simp
  rw [PreMap.φ, closure]
  simp only
  rw [← permCongr_mul, mul_assoc, htα, mul_one, ← permCongr_inv, inv_inv]

/-- **The closure is a quadrangulation.** -/
theorem isQuadrangulation_closure : D.closure.IsQuadrangulation := by
  intro x
  have key : ∀ k, ((D.closure.φ) ^ k) x = x ↔
      (D.facePerm ^ k) ((PreMap.dartEquiv n).symm x) = (PreMap.dartEquiv n).symm x := by
    intro k
    rw [φ_closure, permCongr_pow_apply, ← Equiv.eq_symm_apply]
  have p4 : ∀ p, (D.facePerm ^ 4) p = p := fun p => by
    simp only [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, Perm.mul_apply,
      facePerm_apply]
    exact D.faceFun_four p
  refine ⟨(key 4).2 (p4 _), fun h => D.faceFun_ne ((PreMap.dartEquiv n).symm x) ?_, fun h => ?_⟩
  · have := (key 1).1 (by rw [pow_one]; exact h)
    rwa [pow_one] at this
  · have := (key 2).1 h
    rw [pow_two, Perm.mul_apply] at this
    exact D.faceFun_sq_ne _ this

/-! ## Connectivity -/

/-- The connectivity relation of the closure, on `Fin (2n) × Bool`. -/
noncomputable abbrev R : Setoid (Fin (2 * n) × Bool) := conn (D.facePerm⁻¹ * PreMap.tα) PreMap.tα

lemma tα_mul_tα : (PreMap.tα : Perm (Fin (2 * n) × Bool)) * PreMap.tα = 1 := by ext p <;> simp

lemma R_face (p : Fin (2 * n) × Bool) : D.R p (D.faceFun p) := by
  apply conn_of_sameCycle_mul
  rw [mul_assoc, tα_mul_tα, mul_one]
  exact Perm.sameCycle_inv.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))

lemma R_rev (x : ℕ) (b : Bool) : D.R (D.dart x b) (D.dart x (!b)) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

lemma R_trans {p q r : Fin (2 * n) × Bool} (h1 : D.R p q) (h2 : D.R q r) : D.R p r :=
  (D.R).iseqv.trans h1 h2

lemma R_symm {p q : Fin (2 * n) × Bool} (h : D.R p q) : D.R q p := (D.R).iseqv.symm h

/-- Consecutive leaving arcs are connected. -/
lemma R_succ : ∀ x, x + 1 < 2 * n → D.R (D.dart x false) (D.dart (x + 1) false) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hx
  have hx' : x < 2 * n := by omega
  rcases le_or_gt (D.L x) (D.L (x + 1)) with h | h
  · -- a flat step or a step up: the arc arriving at `x + 1` is in the face of `(x, false)`
    have : D.R (D.dart x false) (D.dart (x + 1) true) := by
      rcases h.eq_or_lt with h | h
      · rw [show D.dart (x + 1) true = D.faceFun (D.dart x false) from (D.face_F_flat hx' h.symm).symm]
        exact D.R_face _
      · obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := x + 1) (by omega) (by omega)
          (by rw [Nat.add_sub_cancel]; have := D.step' hx'; linarith)
        simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
        have e1 := D.face_F_up hx' h
        have e2 := D.face_T_down (by omega) k2 (by rw [k3, k4]; linarith)
        rw [k5] at e2
        refine D.R_trans (D.R_face _) ?_
        rw [e1, ← e2]
        exact D.R_face _
    exact D.R_trans this (D.R_rev _ _)
  · -- a step down into `x + 1`: go back to the last earlier corner `w` with the label of `x + 1`
    obtain ⟨k1, k2, k3, k4⟩ := D.key_down (y := x + 1) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; have := D.step' hx'; linarith)
    set w := D.prev (x + 1)
    have hw : w < 2 * n := by omega
    -- `w` to `x + 1`
    have h1 : D.R (D.dart w false) (D.dart (x + 1) false) := by
      have e := D.face_F_up hw (by linarith)
      rw [k4] at e
      exact D.R_trans (q := D.dart (x + 1) true) (by rw [← e]; exact D.R_face _) (D.R_rev _ _)
    -- `w + 1` to `x`, by the induction hypothesis
    have h2 : ∀ b, w + 1 ≤ b → b ≤ x → D.R (D.dart (w + 1) false) (D.dart b false) := by
      intro b hb1 hb2
      induction b with
      | zero => omega
      | succ b ihb =>
        rcases Nat.eq_or_lt_of_le hb1 with e | e
        · rw [e]
        · exact D.R_trans (ihb (by omega) (by omega)) (ih b (by omega) (by omega))
    -- `w` to `w + 1`
    have h3 : D.R (D.dart w false) (D.dart (w + 1) false) := ih w (by omega) (by omega)
    exact D.R_trans (D.R_symm (h2 x (by omega) le_rfl)) (D.R_trans (D.R_symm h3) h1)

lemma R_zero (p : Fin (2 * n) × Bool) : D.R (D.dart 0 false) p := by
  have hF : ∀ x, x < 2 * n → D.R (D.dart 0 false) (D.dart x false) := by
    intro x hx
    induction x with
    | zero => exact (D.R).iseqv.refl _
    | succ x ih => exact D.R_trans (ih (by omega)) (D.R_succ x hx)
  rw [← D.dart_surj p]
  rcases p with ⟨x, b⟩
  cases b with
  | false => exact hF x.val x.isLt
  | true => exact D.R_trans (hF x.val x.isLt) (D.R_rev _ _)

/-- **The closure is connected.** -/
theorem isConnected_closure : D.closure.IsConnected := by
  rw [PreMap.isConnected_iff_conn]
  intro x y
  have h := D.R_trans (D.R_symm (D.R_zero ((PreMap.dartEquiv n).symm x))) (D.R_zero ((PreMap.dartEquiv n).symm y))
  have := conn_permCongr (PreMap.dartEquiv n) h
  simp only [Equiv.apply_symm_apply] at this
  exact this

/-! ## Planarity -/

/-- The vertices of the closure: the vertices of the tree, and the extra vertex. -/
abbrev V : Type := Quotient (Perm.SameCycle.setoid (chordσ (chordPerm D.f D.hf))) ⊕ Unit

/-- The vertex of the tree at corner `v` (taken modulo `2n`): the end of the contour step `v - 1`. -/
def cv (v : ℕ) : D.V :=
  Sum.inl (Quotient.mk _ ⟨(v + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by have := D.hn; omega)⟩)

open Classical in
/-- The end of the arc leaving corner `v`: the corner of its successor, or the extra vertex. -/
noncomputable def headv (v : ℕ) : D.V :=
  if D.L v ≤ D.L 0 then Sum.inr () else D.cv (D.next v (D.L v - 1))

open Classical in
/-- The vertex at which a dart arrives. -/
noncomputable def hv (p : Fin (2 * n) × Bool) : D.V := if p.2 then D.cv p.1.val else D.headv p.1.val

lemma hv_true (v : ℕ) : D.hv (D.dart v true) = D.cv (v % (2 * n)) := by simp [hv, dart]

lemma hv_false (v : ℕ) : D.hv (D.dart v false) = D.headv (v % (2 * n)) := by simp [hv, dart]

lemma headv_pos {v : ℕ} (h : ¬ D.L v ≤ D.L 0) : D.headv v = D.cv (D.next v (D.L v - 1)) := by
  simp only [headv, h, ↓reduceIte]

lemma cv_mod (v : ℕ) : D.cv (v % (2 * n)) = D.cv v := by
  have := D.hn
  unfold cv
  congr 3
  rw [show v % (2 * n) + 2 * n - 1 = v % (2 * n) + (2 * n - 1) by omega,
    show v + 2 * n - 1 = v + (2 * n - 1) by omega, Nat.mod_add_mod]

lemma cv_succ {x : ℕ} (hx : x < 2 * n) :
    D.cv (x + 1) = Sum.inl (Quotient.mk _ ⟨x, hx⟩) := by
  unfold cv
  congr 3
  rw [show x + 1 + 2 * n - 1 = x + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- The two ends of a tree edge give the same vertex at the far end: `f x` starts where `x` ends. -/
lemma cv_f {x : ℕ} (hx : x < 2 * n) : D.cv (D.f x) = D.cv (x + 1) := by
  rw [D.cv_succ hx]
  unfold cv
  congr 1
  apply Quotient.sound
  change (chordσ (chordPerm D.f D.hf)).SameCycle _ _
  have : (⟨(D.f x + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by have := D.hn; omega)⟩ : Fin (2 * n)) =
      chordσ (chordPerm D.f D.hf) ⟨x, hx⟩ := by
    apply Fin.ext
    rw [chordσ_val]
    show (D.f x + 2 * n - 1) % (2 * n) = if D.f x = 0 then 2 * n - 1 else D.f x - 1
    have := D.f_lt hx
    split_ifs with h
    · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show D.f x + 2 * n - 1 = D.f x - 1 + 2 * n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [this]
  exact (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)).symm

lemma headv_mod {v : ℕ} (hv : v ≤ 2 * n) : D.headv (v % (2 * n)) = D.headv v := by
  rcases Nat.eq_or_lt_of_le hv with e | e
  · subst e
    rw [Nat.mod_self]
    simp [headv, D.hend]
  · rw [Nat.mod_eq_of_lt e]

/-- After a step down, the successor of `x` is `x + 1`. -/
lemma next_down {x : ℕ} (hx : x < 2 * n) (h : D.L (x + 1) < D.L x) :
    D.next x (D.L x - 1) = x + 1 := by
  have := D.step' hx
  exact D.next_eq (by omega) (by omega) (by linarith) (fun j h1 h2 => by omega)

/-- After a flat step, `x` and `x + 1` have the same successor. -/
lemma next_flat {x : ℕ} (hx : x < 2 * n) (h : D.L (x + 1) = D.L x) (hpos : D.L 0 < D.L x) :
    D.next x (D.L x - 1) = D.next (x + 1) (D.L x - 1) := by
  have hex : ∃ j, x + 1 < j ∧ j ≤ 2 * n ∧ D.L j = D.L x - 1 := by
    obtain ⟨j, h1, h2, h3⟩ := D.ivt_down (x + 1) (2 * n) (by omega) le_rfl (D.L x - 1) (by linarith)
      (by rw [D.hend]; linarith)
    refine ⟨j, ?_, h2, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; linarith
    · exact e
  obtain ⟨s1, s2, s3, s4⟩ := D.next_spec hex
  apply D.next_eq (by omega) s2 s3
  intro j hj1 hj2
  rcases Nat.eq_or_lt_of_le (show x + 1 ≤ j by omega) with e | e
  · subst e; rw [h]; linarith
  · exact s4 j e hj2

/-- After a step up at `x`, the successor of `x` is the successor of the successor `Y` of `x + 1`. -/
lemma next_up {x : ℕ} (hx : x < 2 * n) (h : D.L x < D.L (x + 1)) (hpos : D.L 0 < D.L x) :
    D.next x (D.L x - 1) = D.next (D.next (x + 1) (D.L x)) (D.L x - 1) := by
  have st := D.step' hx
  obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := x + 1) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; linarith)
  simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
  set Y := D.next (x + 1) (D.L x)
  have hYex : ∃ j, x + 1 < j ∧ j ≤ 2 * n ∧ D.L j = D.L x :=
    ⟨Y, k1, k2, k3⟩
  obtain ⟨-, -, -, s4⟩ := D.next_spec hYex
  have hex : ∃ j, Y < j ∧ j ≤ 2 * n ∧ D.L j = D.L x - 1 := by
    obtain ⟨j, h1, h2, h3⟩ := D.ivt_down Y (2 * n) k2 le_rfl (D.L x - 1) (by linarith)
      (by rw [D.hend]; linarith)
    refine ⟨j, ?_, h2, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; linarith
    · exact e
  obtain ⟨t1, t2, t3, t4⟩ := D.next_spec hex
  apply D.next_eq (by omega) t2 t3
  intro j hj1 hj2
  rcases lt_trichotomy j Y with e | e | e
  · intro hj
    -- between `x + 1` and `j` the labels pass `L x`, before `Y`
    obtain ⟨k, hk1, hk2, hk3⟩ := D.ivt_down (x + 1) j (by omega) (by omega) (D.L x) (by linarith)
      (by linarith)
    rcases Nat.eq_or_lt_of_le hk1 with e' | e'
    · subst e'; linarith
    · exact s4 k e' (by omega) hk3
  · subst e; rw [k3]; linarith
  · exact t4 j e hj2

/-- **The arrival vertex is constant along the vertex permutation**: the arc after `p` in its face
starts where `p` ends. -/
lemma hv_face (p : Fin (2 * n) × Bool) : D.hv (PreMap.tα (D.faceFun p)) = D.hv p := by
  rw [← D.dart_lin p]
  rcases p with ⟨x, b⟩
  obtain ⟨h1, h2⟩ := lin_bounds x.val x.isLt
  simp only
  set Y := lin n x.val
  have rev : ∀ v b, (PreMap.tα : Perm (Fin (2 * n) × Bool)) (D.dart v b) = D.dart v (!b) :=
    fun v b => rfl
  cases b with
  | false =>
    have hY : D.dart Y false = D.dart x.val false :=
      (D.dart_lin (x, false)).trans (D.dart_surj (x, false)).symm
    rw [hY]
    have hx := x.isLt
    have st := D.step' hx
    rw [hv_false, Nat.mod_eq_of_lt hx]
    rcases lt_trichotomy (D.L (x.val + 1)) (D.L x.val) with h | h | h
    · rw [D.face_F_down hx h, rev, Bool.not_false, hv_true, Nat.mod_eq_of_lt (D.f_lt hx),
        D.cv_f hx, D.headv_pos (by have := D.hmin (x.val + 1) (by omega); linarith),
        D.next_down hx h]
    · rw [D.face_F_flat hx h, rev, Bool.not_true, hv_false, D.headv_mod (by omega)]
      by_cases hp : D.L x.val ≤ D.L 0
      · simp [headv, hp, h]
      · rw [D.headv_pos hp, D.headv_pos (by rw [h]; exact hp), h,
          D.next_flat hx h (by linarith)]
    · obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := x.val + 1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; linarith)
      simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
      rw [D.face_F_up hx h, rev, Bool.not_true, hv_false, D.headv_mod k2]
      by_cases hp : D.L x.val ≤ D.L 0
      · simp [headv, hp, k3]
      · rw [D.headv_pos hp, D.headv_pos (by rw [k3]; exact hp), k3,
          D.next_up hx h (by linarith)]
  | true =>
    have st := D.step' (x := Y - 1) (by omega)
    rw [show Y - 1 + 1 = Y by omega] at st
    rw [hv_true, D.cv_mod]
    by_cases h : D.L Y < D.L (Y - 1)
    · obtain ⟨k1, k2, k3, k4⟩ := D.key_down h1 h2 (by linarith)
      rw [D.face_T_down h1 h2 h, rev, Bool.not_true, hv_false, D.headv_mod (by omega),
        D.headv_pos (by have := D.hmin (D.prev Y) (by omega); linarith), k3, add_sub_cancel_right, k4]
    · have hy' : Y - 1 < 2 * n := by omega
      rw [D.face_T_up h1 h2 (not_lt.1 h), rev, Bool.not_false, hv_true,
        Nat.mod_eq_of_lt (D.f_lt hy'), D.cv_f hy', show Y - 1 + 1 = Y by omega]

/-- The vertex permutation of the closure on `Fin (2n) × Bool`. -/
noncomputable abbrev σc : Perm (Fin (2 * n) × Bool) := D.facePerm⁻¹ * PreMap.tα

lemma hv_σc (p : Fin (2 * n) × Bool) : D.hv (D.σc p) = D.hv p := by
  have h := D.hv_face (D.σc p)
  have e : D.faceFun (D.σc p) = PreMap.tα p := by
    rw [← facePerm_apply, σc, Perm.mul_apply, perm_apply_inv_self]
  rw [e] at h
  have e2 : (PreMap.tα : Perm (Fin (2 * n) × Bool)) (PreMap.tα p) = p := by simp
  rw [e2] at h
  exact h.symm

/-- **The closure has at least `n + 2` vertices**: the `n + 1` vertices of the tree and the extra
vertex. -/
theorem numCycles_σc : n + 2 ≤ numCycles D.σc := by
  classical
  have hinv : ∀ p q, D.σc.SameCycle p q → D.hv p = D.hv q := by
    intro p q h
    obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 h
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, D.hv_σc, ih]
  let g : Quotient (Perm.SameCycle.setoid D.σc) → D.V := Quotient.lift D.hv hinv
  have hg : Function.Surjective g := by
    rintro (q | ⟨⟩)
    · induction q using Quotient.ind with | _ d => ?_
      refine ⟨Quotient.mk _ (D.dart (d.val + 1) true), ?_⟩
      change D.hv _ = _
      rw [hv_true, D.cv_mod, D.cv_succ d.isLt]
    · refine ⟨Quotient.mk _ (D.dart 0 false), ?_⟩
      change D.hv _ = _
      rw [hv_false, Nat.zero_mod]
      simp [headv]
  have h1 := Nat.card_le_card_of_surjective g hg
  have h2 : Nat.card D.V = numCycles (chordσ (chordPerm D.f D.hf)) + 1 := by
    rw [Nat.card_sum, numCycles, Nat.card_unique (α := Unit)]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := D.hn; omega⟩
  have h3 : numCycles (chordσ (chordPerm D.f D.hf)) = n + 1 := by
    subst hm
    exact numCycles_chordσ m (chordPerm D.f D.hf) (fun x => Fin.ext (D.hf.2.2.1 x))
      (fun x h => (D.hf.2.1 x x.isLt).2 (congrArg Fin.val h)) (nonCrossing_chordPerm D.f D.hf)
  rw [numCycles]
  omega

/-- **The closure is a planar quadrangulation.** -/
theorem isPlanar_closure : D.closure.IsPlanar := by
  refine ⟨D.isConnected_closure, ?_⟩
  have hle := D.closure.euler_le_two D.isConnected_closure
  have hφ := four_mul_numCycles D.closure.φ (fun x => (D.isQuadrangulation_closure x).1)
    (fun x => (D.isQuadrangulation_closure x).2.1) (fun x => (D.isQuadrangulation_closure x).2.2)
  rw [Fintype.card_fin] at hφ
  have hσ : numCycles D.closure.σ = numCycles D.σc := numCycles_permCongr _ _
  have h2 := D.numCycles_σc
  unfold PreMap.euler at hle ⊢
  have : (numCycles D.closure.φ : ℤ) = n := by omega
  rw [hσ] at hle ⊢
  push_cast at hle ⊢
  omega

end Data

end Closure

end Lightlike.RandomGeometry.PlanarMap
