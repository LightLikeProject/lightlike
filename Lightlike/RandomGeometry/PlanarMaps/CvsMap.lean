import Lightlike.RandomGeometry.PlanarMaps.CvsClosure

/-!
# The Cori–Vauquelin–Schaeffer map

From a labelled plane tree with `n ≥ 1` edges and a sign, the **CVS map** builds a rooted pointed
planar quadrangulation with `n` faces:

* the contour of the tree (`LTree.forestChord`, `LTree.forestLabel`) is rotated so that it starts at a
  corner of least label (`rot1`, `contour_rotate`);
* the closure of the rotated contour is a planar quadrangulation (`Closure.Data.isPlanar_closure`);
* it is pointed at the extra vertex and rooted at the arc of the root corner of the tree, leaving or
  arriving according to the sign (`cvsMap`).

The rotation keeps the contour a valid closed labelled contour; in particular it keeps the chords
non-crossing (`nonCrossing_iff_no_pattern`: chords cross exactly when four positions alternate).
-/

namespace Lightlike.RandomGeometry.PlanarMap

/-- The children of the root of a tree. -/
def LTree.children : LTree → List LTree
  | LTree.node _ cs => cs

lemma LTree.eq_node (t : LTree) : t = LTree.node t.label t.children := by
  cases t; rfl

namespace Closure

/-- **A closed labelled contour** on `N` steps: a valid chord function, label steps of at most `1`, the
label after each step `x` equal to the label at the step `f x` matched with it, and the same label at
both ends. -/
structure Contour (N : ℕ) (f : ℕ → ℕ) (L : ℕ → ℤ) : Prop where
  hf : LTree.ChordValid N f
  step : ∀ x, x < N → |L (x + 1) - L x| ≤ 1
  hfL : ∀ x, x < N → L (f x) = L (x + 1)
  hend : L N = L 0

/-- Chords cross exactly when four positions alternate. -/
lemma nonCrossing_iff_no_pattern {N : ℕ} {f : ℕ → ℕ} (hf : ∀ x, f (f x) = x) (hfree : ∀ x, x < N → f x ≠ x)
    (hout : ∀ x, N ≤ x → f x = x) :
    (∀ a b, a < b → b < f a → a < f b ∧ f b < f a) ↔ ∀ a b, ¬ (a < b ∧ b < f a ∧ f a < f b) := by
  constructor
  · rintro h a b ⟨h1, h2, h3⟩
    have := (h a b h1 h2).2
    omega
  · intro h a b h1 h2
    have ha : a < N := by
      by_contra ha
      rw [hout a (by omega)] at h2; omega
    have hfa : f a < N := by
      by_contra hc
      have := hout (f a) (by omega)
      rw [hf] at this
      exact hfree a ha this.symm
    have hb : b < N := by omega
    have hfb : f b ≠ b := hfree b hb
    have hfab : f b ≠ f a := fun e => by
      have := congrArg f e; rw [hf, hf] at this; omega
    have hfba : f b ≠ a := fun e => by
      have := congrArg f e; rw [hf] at this; omega
    refine ⟨?_, ?_⟩
    · by_contra hc
      -- `f b < a < b < f a` alternates, with the chord of `b` first
      exact h (f b) a ⟨by omega, by rw [hf]; omega, by rw [hf]; omega⟩
    · by_contra hc
      exact h a b ⟨h1, h2, by omega⟩

section Rotate

variable {N : ℕ}

/-- The next position, cyclically. -/
def sN (N x : ℕ) : ℕ := if x + 1 = N then 0 else x + 1

/-- The previous position, cyclically. -/
def pN (N x : ℕ) : ℕ := if x = 0 then N - 1 else x - 1

/-- The contour started one step later. -/
def rot1 (N : ℕ) (fL : (ℕ → ℕ) × (ℕ → ℤ)) : (ℕ → ℕ) × (ℕ → ℤ) :=
  (fun x => if x < N then pN N (fL.1 (sN N x)) else x,
   fun x => if x < N then fL.2 (sN N x) else fL.2 (sN N 0))

lemma rot1_contour (hN : 2 ≤ N) {f : ℕ → ℕ} {L : ℕ → ℤ} (h : Contour N f L) :
    Contour N (rot1 N (f, L)).1 (rot1 N (f, L)).2 := by
  obtain ⟨⟨f1, f2, f3, f4⟩, st, hfL, hend⟩ := h
  have hs : ∀ x, x < N → sN N x < N := fun x hx => by simp only [sN]; split_ifs <;> omega
  have hp : ∀ x, x < N → pN N x < N := fun x hx => by simp only [pN]; split_ifs <;> omega
  have hps : ∀ x, x < N → pN N (sN N x) = x := fun x hx => by
    unfold sN pN
    by_cases h : x + 1 = N
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hsp : ∀ x, x < N → sN N (pN N x) = x := fun x hx => by
    unfold sN pN
    by_cases h : x = 0
    · subst h; simp only [↓reduceIte, Nat.sub_add_cancel (show 1 ≤ N by omega)]
    · simp only [h, ↓reduceIte, Nat.sub_add_cancel (show 1 ≤ x by omega)]
      rw [ite_eq_right_iff.2 (fun e => absurd e (by omega))]
  have hpinj : ∀ x y, x < N → y < N → pN N x = pN N y → x = y := fun x y hx hy e => by
    rw [← hsp x hx, ← hsp y hy, e]
  -- the rotated chord function
  set g : ℕ → ℕ := (rot1 N (f, L)).1 with hg
  have gv : ∀ x, x < N → g x = pN N (f (sN N x)) := fun x hx => by simp [hg, rot1, hx]
  have gout : ∀ x, N ≤ x → g x = x := fun x hx => by simp [hg, rot1, show ¬ x < N by omega]
  have g2 : ∀ x, x < N → g x < N ∧ g x ≠ x := fun x hx => by
    rw [gv x hx]
    refine ⟨hp _ (f2 _ (hs x hx)).1, fun e => ?_⟩
    have := congrArg (sN N) e
    rw [hsp _ (f2 _ (hs x hx)).1] at this
    exact (f2 _ (hs x hx)).2 this
  have g3 : ∀ x, g (g x) = x := fun x => by
    by_cases hx : x < N
    · rw [gv x hx, gv _ (hp _ (f2 _ (hs x hx)).1), hsp _ (f2 _ (hs x hx)).1, f3, hps x hx]
    · rw [gout x (by omega), gout x (by omega)]
  refine ⟨⟨gout, g2, g3, ?_⟩, ?_, ?_, ?_⟩
  · -- non-crossing, through the alternating pattern
    have hfree : ∀ x, x < N → f x ≠ x := fun x hx => (f2 x hx).2
    have hfree' : ∀ x, x < N → g x ≠ x := fun x hx => (g2 x hx).2
    rw [nonCrossing_iff_no_pattern g3 hfree' gout]
    have hnc := (nonCrossing_iff_no_pattern f3 hfree f1).1 f4
    rintro a b ⟨h1, h2, h3⟩
    have ha' : a < N := by
      by_contra ha; rw [gout a (by omega)] at h2; omega
    have hga : g a < N := (g2 a ha').1
    have hb' : b < N := by omega
    have hb : g b < N := (g2 b hb').1
    rw [gv a ha'] at h2 h3
    rw [gv b hb'] at h3
    -- shift the four positions back by one step
    have e1 := (f2 _ (hs a ha')).1
    have e2 := (f2 _ (hs b hb')).1
    by_cases hlast : pN N (f (sN N b)) = N - 1
    · -- the chord of `b` ends at the last position: it starts at `0` in the original contour
      have hfb0 : f (sN N b) = 0 := by
        by_contra hne
        simp only [pN, hne, ↓reduceIte] at hlast
        omega
      have hsb : sN N b = f 0 := by rw [← hfb0, f3]
      -- original chords `0 — f 0` and `s a — f (s a)` cross
      apply hnc 0 (sN N a)
      simp only [sN, pN] at h2 h3 hlast hsb e1 ⊢
      split_ifs at h2 h3 hlast hsb e1 ⊢ <;> omega
    · simp only [sN, pN] at h2 h3 hlast e1 e2
      apply hnc (sN N a) (sN N b)
      simp only [sN]
      split_ifs at h2 h3 hlast e1 e2 ⊢ <;> omega
  · intro x hx
    have e1 : (rot1 N (f, L)).2 x = L (sN N x) := by simp [rot1, hx]
    by_cases hx1 : x + 1 < N
    · have e2 : (rot1 N (f, L)).2 (x + 1) = L (sN N (x + 1)) := by simp [rot1, hx1]
      rw [e1, e2]
      simp only [sN, show x + 1 ≠ N by omega, ↓reduceIte]
      by_cases hx2 : x + 1 + 1 = N
      · simp only [hx2, ↓reduceIte]
        have := st (x + 1) (by omega)
        rw [hx2, hend] at this
        exact this
      · simp only [hx2, ↓reduceIte]
        exact st (x + 1) (by omega)
    · have hxN : x + 1 = N := by omega
      have e2 : (rot1 N (f, L)).2 (x + 1) = L (sN N 0) := by simp [rot1, hxN]
      rw [e1, e2]
      simp only [sN, hxN, ↓reduceIte, show (0 + 1 : ℕ) ≠ N by omega]
      exact st 0 (by omega)
  · intro x hx
    rw [gv x hx]
    have hfx := (f2 _ (hs x hx)).1
    have e1 : (rot1 N (f, L)).2 (pN N (f (sN N x))) = L (f (sN N x)) := by
      simp [rot1, hp _ hfx, hsp _ hfx]
    rw [e1, hfL _ (hs x hx)]
    by_cases hx1 : x + 1 < N
    · have e2 : (rot1 N (f, L)).2 (x + 1) = L (sN N (x + 1)) := by simp [rot1, hx1]
      rw [e2]
      simp only [sN, show x + 1 ≠ N by omega, ↓reduceIte]
      by_cases hx2 : x + 1 + 1 = N
      · simp only [hx2, ↓reduceIte]; rw [hend]
      · simp only [hx2, ↓reduceIte]
    · have hxN : x + 1 = N := by omega
      have e2 : (rot1 N (f, L)).2 (x + 1) = L (sN N 0) := by simp [rot1, hxN]
      rw [e2]
      simp only [sN, hxN, ↓reduceIte, show (0 + 1 : ℕ) ≠ N by omega]
  · simp [rot1, show 0 < N by omega]

/-- The contour started `r` steps later. -/
def rotate (N r : ℕ) (fL : (ℕ → ℕ) × (ℕ → ℤ)) : (ℕ → ℕ) × (ℕ → ℤ) := (rot1 N)^[r] fL

lemma rotate_contour (hN : 2 ≤ N) (r : ℕ) {f : ℕ → ℕ} {L : ℕ → ℤ} (h : Contour N f L) :
    Contour N (rotate N r (f, L)).1 (rotate N r (f, L)).2 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [rotate, Function.iterate_succ_apply']
    exact rot1_contour hN ih

/-- The labels of the rotated contour are labels of the contour. -/
lemma rotate_label_mem (hN : 2 ≤ N) (r : ℕ) (fL : (ℕ → ℕ) × (ℕ → ℤ)) :
    ∀ x, x ≤ N → ∃ y, y ≤ N ∧ (rotate N r fL).2 x = fL.2 y := by
  induction r with
  | zero => intro x hx; exact ⟨x, hx, rfl⟩
  | succ r ih =>
    intro x hx
    rw [rotate, Function.iterate_succ_apply']
    simp only [rot1]
    have hs : ∀ x, x < N → sN N x < N := fun x hx => by simp only [sN]; split_ifs <;> omega
    split_ifs with h
    · exact ih _ (hs x h).le
    · exact ih _ (hs 0 (by omega)).le

/-- The rotated contour starts with label `L r`. -/
lemma rotate_label_zero (fL : (ℕ → ℕ) × (ℕ → ℤ)) :
    ∀ r x, x + r < N → (rotate N r fL).2 x = fL.2 (x + r) := by
  intro r
  induction r with
  | zero => intro x _; rfl
  | succ r ih =>
    intro x hx
    rw [rotate, Function.iterate_succ_apply']
    simp only [rot1, show x < N by omega, ↓reduceIte, sN, show x + 1 ≠ N by omega]
    rw [← rotate, ih (x + 1) (by omega)]
    ring_nf

end Rotate

/-! ## The contour of a labelled tree -/

/-- **The contour of a labelled forest is a closed labelled contour.** -/
theorem contour_forest (F : List LTree) (l : ℤ) (hF : LTree.forestIsLabelled l F) :
    Contour (2 * LTree.forestEdges F) (LTree.forestChord F) (LTree.forestLabel F l) := by
  obtain ⟨⟨-, -, hv⟩, hend, hfL⟩ := LTree.forestLabel_spec F l hF
  have hc := LTree.forestChord_spec F
  refine ⟨hc, fun x hx => ?_, hfL, by rw [hend, LTree.forestLabel_zero]⟩
  rcases lt_or_gt_of_ne (hc.2.1 x hx).2 with h | h
  · -- a step up the contour: `f x < x`, the matching step `f x` goes down
    set y := LTree.forestChord F x
    have hy : y < 2 * LTree.forestEdges F := (hc.2.1 x hx).1
    have hfy : LTree.forestChord F y = x := hc.2.2.1 x
    have h1 := (hv y hy (by rw [hfy]; exact h)).1
    have e1 := hfL x hx
    have e2 := hfL y hy
    rw [hfy] at e2
    rw [← e1, e2, abs_sub_comm]
    exact h1
  · exact (hv x hx h).1

lemma labelledTree_forest {n : ℕ} (t : LabelledTree n) :
    LTree.forestIsLabelled 0 t.1.children ∧ LTree.forestEdges t.1.children = n := by
  obtain ⟨t, h0, h1, h2⟩ := t
  rw [LTree.eq_node t, h0] at h1 h2
  exact ⟨(LTree.isLabelled_node _ _).1 h1, (LTree.edges_node _ _).symm.trans h2⟩

/-- A contour position of least label. -/
noncomputable def minPos (N : ℕ) (hN : 0 < N) (L : ℕ → ℤ) : ℕ :=
  Classical.choose (Finset.exists_min_image (Finset.range N) L ⟨0, Finset.mem_range.2 hN⟩)

lemma minPos_spec (N : ℕ) (hN : 0 < N) (L : ℕ → ℤ) :
    minPos N hN L < N ∧ ∀ x, x < N → L (minPos N hN L) ≤ L x := by
  have := Classical.choose_spec (Finset.exists_min_image (Finset.range N) L ⟨0, Finset.mem_range.2 hN⟩)
  exact ⟨Finset.mem_range.1 this.1, fun x hx => this.2 x (Finset.mem_range.2 hx)⟩

/-- **The contour data of a closed labelled contour, started at a position of least label.** -/
noncomputable def Contour.toData {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℕ} {L : ℕ → ℤ}
    (h : Contour (2 * n) f L) : Data n :=
  let c := minPos (2 * n) (by omega) L
  have hc := minPos_spec (2 * n) (by omega) L
  have hr := rotate_contour (by omega) c h
  { f := (rotate (2 * n) c (f, L)).1
    L := (rotate (2 * n) c (f, L)).2
    hn := hn
    hf := hr.hf
    step := hr.step
    hfL := hr.hfL
    hend := hr.hend
    hmin := by
      intro x hx
      rw [rotate_label_zero (f, L) c 0 (by omega), zero_add]
      obtain ⟨y, hy, e⟩ := rotate_label_mem (by omega) c (f, L) x hx
      rw [e]
      rcases Nat.eq_or_lt_of_le hy with hy | hy
      · simp only [hy, h.hend]; exact hc.2 0 (by omega)
      · exact hc.2 y hy }

/-- The contour of a labelled tree is a closed labelled contour. -/
theorem treeContour {n : ℕ} (t : LabelledTree n) :
    Contour (2 * n) (LTree.forestChord t.1.children) (LTree.forestLabel t.1.children 0) := by
  have h := contour_forest t.1.children 0 (labelledTree_forest t).1
  rwa [(labelledTree_forest t).2] at h

/-- The contour data of a labelled tree, read from a corner of least label. -/
noncomputable def treeData {n : ℕ} (hn : 1 ≤ n) (t : LabelledTree n) : Data n :=
  Contour.toData hn (treeContour t)

/-- The position of the root corner of the tree in its contour read from a corner of least label. -/
noncomputable def treeRoot {n : ℕ} (hn : 1 ≤ n) (t : LabelledTree n) : ℕ :=
  (2 * n - minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0)) % (2 * n)

end Closure

open Closure in
/-- **The Cori–Vauquelin–Schaeffer map**: a labelled tree with `n ≥ 1` edges and a sign give the closure
of the tree, pointed at the extra vertex and rooted at the arc of the root corner of the tree, leaving
it for the sign `false` and arriving at it for `true`. -/
noncomputable def cvsMap (n : ℕ) (hn : 1 ≤ n) (p : LabelledTree n × Bool) : RootedPointedQuadrangulation n :=
  Quotient.mk _ (⟨(treeData hn p.1).closure, (treeData hn p.1).isPlanar_closure,
    (treeData hn p.1).isQuadrangulation_closure⟩,
    PreMap.dartEquiv n ((treeData hn p.1).dart (treeRoot hn p.1) p.2),
    PreMap.dartEquiv n ((treeData hn p.1).dart 0 false))

end Lightlike.RandomGeometry.PlanarMap
