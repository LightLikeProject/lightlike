import Lightlike.RandomGeometry.PlanarMaps.Statements

/-!
# Labelled forests as labelled chord diagrams

The contour of a plane forest with `e` edges hanging below a vertex is a word of `2e` steps; step `x`
is matched with the step `forestChord F x` that traverses the same edge in the other direction. The
matching is a fixed-point-free involution of `[0, 2e)` with non-crossing chords. The labels seen along
the contour form `forestLabel F l : ℕ → ℤ`, with value `l` at the start and at the end.

* `forestChord_spec`, `forestLabel_spec`: the encoding gives a valid labelled chord diagram;
* `forestsEquivChords`: labelled forests with `e` edges below a vertex of label `l` correspond to
  valid labelled chord diagrams on `2e` points.

A labelled chord diagram is valid when the chord function is a non-crossing fixed-point-free
involution of `[0, k)` (the identity elsewhere), the labels start at `l` and vanish after `k`, every
step down changes the label by at most `1`, and the matching step up returns to the label before the
step down.
-/

namespace Lightlike.RandomGeometry.PlanarMap

namespace LTree

@[simp] lemma forestEdges_nil : forestEdges [] = 0 := by simp [forestEdges]

@[simp] lemma forestEdges_node_cons (m : ℤ) (cs ts : List LTree) :
    forestEdges (node m cs :: ts) = forestEdges cs + 1 + forestEdges ts := by
  rw [forestEdges_cons, edges_node]

/-! ## The encoding -/

/-- The chord function of the contour of a forest. -/
def forestChord : List LTree → ℕ → ℕ
  | [], x => x
  | node _ cs :: ts, x =>
    if x = 0 then 2 * forestEdges cs + 1
    else if x ≤ 2 * forestEdges cs then forestChord cs (x - 1) + 1
    else if x = 2 * forestEdges cs + 1 then 0
    else forestChord ts (x - (2 * forestEdges cs + 2)) + (2 * forestEdges cs + 2)

/-- The labels along the contour of a forest below a vertex of label `l`. -/
def forestLabel : List LTree → ℤ → ℕ → ℤ
  | [], l, z => if z = 0 then l else 0
  | node m cs :: ts, l, z =>
    if z = 0 then l
    else if z ≤ 2 * forestEdges cs + 1 then forestLabel cs m (z - 1)
    else forestLabel ts l (z - (2 * forestEdges cs + 2))

lemma forestChord_nil (x : ℕ) : forestChord [] x = x := by rw [forestChord]

section Cons

variable (m : ℤ) (cs ts : List LTree)

lemma fc_zero : forestChord (node m cs :: ts) 0 = 2 * forestEdges cs + 1 := by
  rw [forestChord]; simp

lemma fc_in {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * forestEdges cs) :
    forestChord (node m cs :: ts) x = forestChord cs (x - 1) + 1 := by
  rw [forestChord]; simp only [show x ≠ 0 by omega, h2, ↓reduceIte]

lemma fc_mid : forestChord (node m cs :: ts) (2 * forestEdges cs + 1) = 0 := by
  rw [forestChord]; simp

lemma fc_out {x : ℕ} (h : 2 * forestEdges cs + 2 ≤ x) :
    forestChord (node m cs :: ts) x =
      forestChord ts (x - (2 * forestEdges cs + 2)) + (2 * forestEdges cs + 2) := by
  rw [forestChord]
  simp only [show x ≠ 0 by omega, show ¬ x ≤ 2 * forestEdges cs by omega,
    show x ≠ 2 * forestEdges cs + 1 by omega, ↓reduceIte]

variable (l : ℤ)

lemma fl_zero : forestLabel (node m cs :: ts) l 0 = l := by rw [forestLabel]; simp

lemma fl_in {z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ 2 * forestEdges cs + 1) :
    forestLabel (node m cs :: ts) l z = forestLabel cs m (z - 1) := by
  rw [forestLabel]; simp only [show z ≠ 0 by omega, h2, ↓reduceIte]

lemma fl_out {z : ℕ} (h : 2 * forestEdges cs + 2 ≤ z) :
    forestLabel (node m cs :: ts) l z = forestLabel ts l (z - (2 * forestEdges cs + 2)) := by
  rw [forestLabel]
  simp only [show z ≠ 0 by omega, show ¬ z ≤ 2 * forestEdges cs + 1 by omega, ↓reduceIte]

end Cons

/-- A valid chord function on `[0, k)`: a non-crossing fixed-point-free involution, the identity
elsewhere. -/
def ChordValid (k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ x, k ≤ x → f x = x) ∧ (∀ x, x < k → f x < k ∧ f x ≠ x) ∧ (∀ x, f (f x) = x) ∧
    ∀ a b, a < b → b < f a → a < f b ∧ f b < f a

/-- Valid labels for the chord function `f` on `[0, k)`, starting at `l`. -/
def LabelValid (k : ℕ) (l : ℤ) (f : ℕ → ℕ) (L : ℕ → ℤ) : Prop :=
  L 0 = l ∧ (∀ z, k < z → L z = 0) ∧
    ∀ x, x < k → x < f x → |L (x + 1) - L x| ≤ 1 ∧ L (f x + 1) = L x

/-- **The contour chord function of a forest is valid.** -/
theorem forestChord_spec : ∀ F : List LTree, ChordValid (2 * forestEdges F) (forestChord F)
  | [] => by
    refine ⟨fun x _ => forestChord_nil x, fun x h => by simp at h, fun x => by
      rw [forestChord_nil, forestChord_nil], fun a b h1 h2 => ?_⟩
    rw [forestChord_nil] at h2; omega
  | node m cs :: ts => by
    obtain ⟨c1, c2, c3, c4⟩ := forestChord_spec cs
    obtain ⟨t1, t2, t3, t4⟩ := forestChord_spec ts
    rw [forestEdges_node_cons]
    set e := forestEdges cs with he
    set g := forestEdges ts with hg
    -- the value of the chord function by region
    have V : ∀ x, (x = 0 ∧ forestChord (node m cs :: ts) x = 2 * e + 1) ∨
        (1 ≤ x ∧ x ≤ 2 * e ∧ forestChord (node m cs :: ts) x = forestChord cs (x - 1) + 1 ∧
          forestChord cs (x - 1) < 2 * e ∧ forestChord cs (x - 1) ≠ x - 1) ∨
        (x = 2 * e + 1 ∧ forestChord (node m cs :: ts) x = 0) ∨
        (2 * e + 2 ≤ x ∧ forestChord (node m cs :: ts) x =
          forestChord ts (x - (2 * e + 2)) + (2 * e + 2)) := by
      intro x
      rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ 2 * e) ∨ x = 2 * e + 1 ∨ 2 * e + 2 ≤ x by omega) with
        h | h | h | h
      · exact Or.inl ⟨h, by rw [h, fc_zero]⟩
      · exact Or.inr (Or.inl ⟨h.1, h.2, fc_in m cs ts h.1 h.2, c2 _ (by omega)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h, fc_mid]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, fc_out m cs ts h⟩))
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun a b hab hb => ?_⟩
    · rcases V x with ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨h, -⟩ | ⟨h, hv⟩
      · omega
      · omega
      · omega
      · rw [hv, t1 _ (by omega)]; omega
    · rcases V x with ⟨h, hv⟩ | ⟨h, h', hv, hc, hc'⟩ | ⟨h, hv⟩ | ⟨h, hv⟩
      · rw [hv]; omega
      · rw [hv]; omega
      · rw [hv]; omega
      · have := t2 (x - (2 * e + 2)) (by omega)
        rw [hv]; omega
    · rcases V x with ⟨h, hv⟩ | ⟨h, h', hv, hc, hc'⟩ | ⟨h, hv⟩ | ⟨h, hv⟩
      · rw [hv, h, ← h, fc_mid]
        exact h.symm
      · rw [hv, fc_in m cs ts (by omega) (by omega), Nat.add_sub_cancel, c3]
        omega
      · rw [hv, fc_zero, h]
      · rw [hv, fc_out m cs ts (by omega), Nat.add_sub_cancel, t3]
        omega
    · rcases V a with ⟨h, hv⟩ | ⟨h, h', hv, hc, hc'⟩ | ⟨h, hv⟩ | ⟨h, hv⟩
      · rw [hv] at hb
        rcases V b with ⟨h2, -⟩ | ⟨h2, h2', hv2, hc2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
        · omega
        · rw [hv, hv2]; omega
        · omega
        · omega
      · rw [hv] at hb
        rcases V b with ⟨h2, -⟩ | ⟨h2, h2', hv2, hc2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
        · omega
        · rw [hv, hv2]
          have := c4 (a - 1) (b - 1) (by omega) (by omega)
          omega
        · omega
        · omega
      · rw [hv] at hb; omega
      · rw [hv] at hb
        rcases V b with ⟨h2, -⟩ | ⟨h2, h2', -, -, -⟩ | ⟨h2, -⟩ | ⟨h2, hv2⟩
        · omega
        · omega
        · omega
        · rw [hv, hv2]
          have := c4 0 0
          have := t4 (a - (2 * e + 2)) (b - (2 * e + 2)) (by omega) (by omega)
          omega

/-- **The contour labels of a labelled forest are valid**, and they return to `l` at the end. -/
theorem forestLabel_spec : ∀ (F : List LTree) (l : ℤ), forestIsLabelled l F →
    LabelValid (2 * forestEdges F) l (forestChord F) (forestLabel F l) ∧
      forestLabel F l (2 * forestEdges F) = l ∧
      ∀ x, x < 2 * forestEdges F → forestLabel F l (forestChord F x) = forestLabel F l (x + 1)
  | [], l, _ => by
    refine ⟨⟨by simp [forestLabel], fun z hz => ?_, fun x hx => by simp at hx⟩, by simp [forestLabel],
      fun x hx => by simp at hx⟩
    simp only [forestLabel]; simp only [forestEdges_nil] at hz; simp [show z ≠ 0 by omega]
  | node m cs :: ts, l, hF => by
    rw [forestIsLabelled_cons, isLabelled_node] at hF
    obtain ⟨hml, hcs, hts⟩ := hF
    have hml' : |m - l| ≤ 1 := hml
    obtain ⟨⟨c0, cz, cv⟩, cend, cs'⟩ := forestLabel_spec cs m hcs
    obtain ⟨⟨t0, tz, tv⟩, tend, ts'⟩ := forestLabel_spec ts l hts
    obtain ⟨-, c2, -, -⟩ := forestChord_spec cs
    obtain ⟨-, t2, -, -⟩ := forestChord_spec ts
    rw [forestEdges_node_cons]
    -- labels by region
    have LI : ∀ z, 1 ≤ z → z ≤ 2 * forestEdges cs + 1 → forestLabel (node m cs :: ts) l z = forestLabel cs m (z - 1) :=
      fun z h1 h2 => fl_in m cs ts l h1 h2
    have LO : ∀ z, 2 * forestEdges cs + 2 ≤ z →
        forestLabel (node m cs :: ts) l z = forestLabel ts l (z - (2 * forestEdges cs + 2)) :=
      fun z h => fl_out m cs ts l h
    refine ⟨⟨fl_zero m cs ts l, fun z hz => ?_, fun x hx hfx => ?_⟩, ?_, fun x hx => ?_⟩
    · rw [LO z (by omega)]; exact tz _ (by omega)
    · rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ 2 * forestEdges cs) ∨ x = 2 * forestEdges cs + 1 ∨ 2 * forestEdges cs + 2 ≤ x by omega) with
        h | h | h | h
      · subst h
        rw [fc_zero, zero_add, LI 1 le_rfl (by omega), LO (2 * forestEdges cs + 1 + 1) (by omega),
          fl_zero, Nat.sub_self, c0, show 2 * forestEdges cs + 1 + 1 - (2 * forestEdges cs + 2) = 0 by omega,
          t0]
        exact ⟨hml', rfl⟩
      · rw [fc_in m cs ts h.1 h.2] at hfx ⊢
        have hc := c2 (x - 1) (by omega)
        have := cv (x - 1) (by omega) (by omega)
        rw [LI (x + 1) (by omega) (by omega), LI x h.1 (by omega),
          LI _ (by omega) (by omega)]
        rw [show x + 1 - 1 = x - 1 + 1 by omega, show forestChord cs (x - 1) + 1 + 1 - 1 =
          forestChord cs (x - 1) + 1 by omega]
        exact this
      · subst h; rw [fc_mid] at hfx; omega
      · rw [fc_out m cs ts h] at hfx ⊢
        have ht := t2 (x - (2 * forestEdges cs + 2)) (by omega)
        have := tv (x - (2 * forestEdges cs + 2)) (by omega) (by omega)
        rw [LO (x + 1) (by omega), LO x h, LO _ (by omega)]
        rw [show x + 1 - (2 * forestEdges cs + 2) = x - (2 * forestEdges cs + 2) + 1 by omega, show
          forestChord ts (x - (2 * forestEdges cs + 2)) + (2 * forestEdges cs + 2) + 1 - (2 * forestEdges cs + 2) =
            forestChord ts (x - (2 * forestEdges cs + 2)) + 1 by omega]
        exact this
    · rw [LO _ (by omega), show 2 * (forestEdges cs + 1 + forestEdges ts) - (2 * forestEdges cs + 2) = 2 * forestEdges ts by omega]
      exact tend
    · rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ 2 * forestEdges cs) ∨ x = 2 * forestEdges cs + 1 ∨ 2 * forestEdges cs + 2 ≤ x by omega) with
        h | h | h | h
      · subst h
        rw [fc_zero, zero_add, LI _ (by omega) le_rfl, LI 1 le_rfl (by omega), Nat.add_sub_cancel, cend,
          Nat.sub_self, c0]
      · rw [fc_in m cs ts h.1 h.2]
        have hc := c2 (x - 1) (by omega)
        rw [LI _ (by omega) (by omega), LI (x + 1) (by omega) (by omega), Nat.add_sub_cancel,
          show x + 1 - 1 = x - 1 + 1 by omega]
        exact cs' (x - 1) (by omega)
      · subst h
        rw [fc_mid, fl_zero, LO _ le_rfl, Nat.sub_self, t0]
      · rw [fc_out m cs ts h]
        have ht := t2 (x - (2 * forestEdges cs + 2)) (by omega)
        rw [LO _ (by omega), LO (x + 1) (by omega), Nat.add_sub_cancel,
          show x + 1 - (2 * forestEdges cs + 2) = x - (2 * forestEdges cs + 2) + 1 by omega]
        exact ts' _ (by omega)

lemma forestLabel_zero : ∀ (F : List LTree) (l : ℤ), forestLabel F l 0 = l
  | [], l => by simp [forestLabel]
  | node m cs :: ts, l => fl_zero m cs ts l

lemma forestLabel_eq_zero : ∀ (F : List LTree) (l : ℤ) (z : ℕ), 2 * forestEdges F < z →
    forestLabel F l z = 0
  | [], l, z, h => by simp only [forestLabel]; simp only [forestEdges_nil] at h; simp [show z ≠ 0 by omega]
  | node m cs :: ts, l, z, h => by
    rw [forestEdges_node_cons] at h
    rw [fl_out m cs ts l (by omega)]
    exact forestLabel_eq_zero ts l _ (by omega)

/-- **Every valid labelled chord diagram is the contour of a labelled forest.** -/
theorem exists_forest (k : ℕ) : ∀ (l : ℤ) (f : ℕ → ℕ) (L : ℕ → ℤ), ChordValid k f →
    LabelValid k l f L → ∃ F : List LTree, 2 * forestEdges F = k ∧ forestIsLabelled l F ∧
      forestChord F = f ∧ forestLabel F l = L := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro l f L hf hL
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨L0, Lz, Lv⟩ := hL
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨[], by simp, by simp [forestIsLabelled], funext fun x => ?_, funext fun z => ?_⟩
    · rw [forestChord_nil, f1 x (Nat.zero_le _)]
    · simp only [forestLabel]
      split_ifs with hz
      · rw [hz, L0]
      · rw [Lz z (by omega)]
  set j := f 0 with hj
  have hj1 := f2 0 hk
  rw [← hj] at hj1
  have hfj : f j = 0 := by rw [hj, f3]
  have hin : ∀ b, 0 < b → b < j → 0 < f b ∧ f b < j := fun b h1 h2 => f4 0 b h1 h2
  have hout : ∀ b, j < b → b < k → j < f b ∧ f b < k := by
    intro b h1 h2
    refine ⟨?_, (f2 b h2).1⟩
    by_contra hc
    have hb0 : f b ≠ 0 := fun e => by have := congrArg f e; rw [f3, ← hj] at this; omega
    have hbj : f b ≠ j := fun e => by have := congrArg f e; rw [f3, hfj] at this; omega
    have := hin (f b) (by omega) (by omega)
    rw [f3] at this
    omega
  let g : ℕ → ℕ := fun x => if x < j - 1 then f (x + 1) - 1 else x
  let h : ℕ → ℕ := fun x => if x < k - j - 1 then f (x + j + 1) - (j + 1) else x
  let Lin : ℕ → ℤ := fun z => if z ≤ j - 1 then L (z + 1) else 0
  let Lout : ℕ → ℤ := fun z => if z ≤ k - j - 1 then L (z + j + 1) else 0
  have hg : ∀ x, x < j - 1 → g x = f (x + 1) - 1 := fun x hx => by simp [g, hx]
  have hg' : ∀ x, j - 1 ≤ x → g x = x := fun x hx => by simp [g, show ¬ x < j - 1 by omega]
  have hh : ∀ x, x < k - j - 1 → h x = f (x + j + 1) - (j + 1) := fun x hx => by simp [h, hx]
  have hh' : ∀ x, k - j - 1 ≤ x → h x = x := fun x hx => by simp [h, show ¬ x < k - j - 1 by omega]
  have hgv : ChordValid (j - 1) g := by
    refine ⟨hg', fun x hx => ?_, fun x => ?_, fun a b hab hb => ?_⟩
    · have := hin (x + 1) (by omega) (by omega)
      have := (f2 (x + 1) (by omega)).2
      rw [hg x hx]; omega
    · by_cases hx : x < j - 1
      · have := hin (x + 1) (by omega) (by omega)
        rw [hg x hx, hg _ (by omega), show f (x + 1) - 1 + 1 = f (x + 1) by omega, f3]
        omega
      · rw [hg' x (by omega), hg' x (by omega)]
    · by_cases ha : a < j - 1
      · rw [hg a ha] at hb
        have := hin (a + 1) (by omega) (by omega)
        rw [hg a ha, hg b (by omega)]
        have := hin (b + 1) (by omega) (by omega)
        have := f4 (a + 1) (b + 1) (by omega) (by omega)
        omega
      · rw [hg' a (by omega)] at hb; omega
  have hhv : ChordValid (k - j - 1) h := by
    refine ⟨hh', fun x hx => ?_, fun x => ?_, fun a b hab hb => ?_⟩
    · have := hout (x + j + 1) (by omega) (by omega)
      have := (f2 (x + j + 1) (by omega)).2
      rw [hh x hx]; omega
    · by_cases hx : x < k - j - 1
      · have := hout (x + j + 1) (by omega) (by omega)
        rw [hh x hx, hh _ (by omega), show f (x + j + 1) - (j + 1) + j + 1 = f (x + j + 1) by omega, f3]
        omega
      · rw [hh' x (by omega), hh' x (by omega)]
    · by_cases ha : a < k - j - 1
      · rw [hh a ha] at hb
        have := hout (a + j + 1) (by omega) (by omega)
        rw [hh a ha, hh b (by omega)]
        have := hout (b + j + 1) (by omega) (by omega)
        have := f4 (a + j + 1) (b + j + 1) (by omega) (by omega)
        omega
      · rw [hh' a (by omega)] at hb; omega
  have hLin : LabelValid (j - 1) (L 1) g Lin := by
    refine ⟨by simp [Lin], fun z hz => by simp [Lin, show ¬ z ≤ j - 1 by omega], fun x hx hgx => ?_⟩
    rw [hg x hx] at hgx ⊢
    have := hin (x + 1) (by omega) (by omega)
    obtain ⟨v1, v2⟩ := Lv (x + 1) (by omega) (by omega)
    simp only [Lin, show x + 1 ≤ j - 1 by omega, show x ≤ j - 1 by omega,
      show f (x + 1) - 1 + 1 ≤ j - 1 by omega, ↓reduceIte, show f (x + 1) - 1 + 1 + 1 = f (x + 1) + 1 by omega]
    exact ⟨v1, v2⟩
  have hLout : LabelValid (k - j - 1) l h Lout := by
    refine ⟨?_, fun z hz => by simp [Lout, show ¬ z ≤ k - j - 1 by omega], fun x hx hhx => ?_⟩
    · simp only [Lout, Nat.zero_le, ↓reduceIte, zero_add]
      rw [show j + 1 = f 0 + 1 from rfl, (Lv 0 hk (by omega)).2, L0]
    rw [hh x hx] at hhx ⊢
    have := hout (x + j + 1) (by omega) (by omega)
    obtain ⟨v1, v2⟩ := Lv (x + j + 1) (by omega) (by omega)
    simp only [Lout, show x + 1 ≤ k - j - 1 by omega, show x ≤ k - j - 1 by omega,
      show f (x + j + 1) - (j + 1) + 1 ≤ k - j - 1 by omega, ↓reduceIte,
      show x + 1 + j + 1 = x + j + 1 + 1 by omega,
      show f (x + j + 1) - (j + 1) + 1 + j + 1 = f (x + j + 1) + 1 by omega]
    exact ⟨v1, v2⟩
  obtain ⟨cs, hcs1, hcs2, hcs3, hcs4⟩ := ih (j - 1) (by omega) (L 1) g Lin hgv hLin
  obtain ⟨ts, hts1, hts2, hts3, hts4⟩ := ih (k - j - 1) (by omega) l h Lout hhv hLout
  refine ⟨node (L 1) cs :: ts, ?_, ?_, funext fun x => ?_, funext fun z => ?_⟩
  · rw [forestEdges_node_cons]; omega
  · rw [forestIsLabelled_cons, isLabelled_node]
    refine ⟨?_, hcs2, hts2⟩
    have := (Lv 0 hk (by omega)).1
    rw [L0] at this
    simpa [label] using this
  · rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ j - 1) ∨ x = j ∨ j + 1 ≤ x by omega) with hx | hx | hx | hx
    · rw [hx, fc_zero, hcs1]; omega
    · rw [fc_in _ cs ts hx.1 (by omega), hcs3, hg _ (by omega), Nat.sub_add_cancel hx.1]
      have := hin x (by omega) (by omega)
      omega
    · rw [hx, show j = 2 * forestEdges cs + 1 by omega, fc_mid, ← show j = 2 * forestEdges cs + 1 by omega,
        hfj]
    · rw [fc_out _ cs ts (by omega), hts3, show 2 * forestEdges cs + 2 = j + 1 by omega]
      by_cases hxk : x < k
      · rw [hh _ (by omega), show x - (j + 1) + j + 1 = x by omega]
        have := hout x (by omega) hxk
        omega
      · rw [hh' _ (by omega), f1 x (by omega)]; omega
  · rcases (show z = 0 ∨ (1 ≤ z ∧ z ≤ j) ∨ j + 1 ≤ z by omega) with hz | hz | hz
    · rw [hz, fl_zero, L0]
    · rw [fl_in _ cs ts l hz.1 (by omega), hcs4]
      simp only [Lin, show z - 1 ≤ j - 1 by omega, ↓reduceIte, Nat.sub_add_cancel hz.1]
    · rw [fl_out _ cs ts l (by omega), hts4, show 2 * forestEdges cs + 2 = j + 1 by omega]
      simp only [Lout]
      split_ifs with hz'
      · rw [show z - (j + 1) + j + 1 = z by omega]
      · rw [Lz z (by omega)]

/-- **The contour determines the labelled forest.** -/
theorem forest_injective : ∀ (F G : List LTree) (l : ℤ), forestChord F = forestChord G →
    forestLabel F l = forestLabel G l → F = G
  | [], [], _, _, _ => rfl
  | [], node m cs :: ts, l, hc, _ => by
    have := congrFun hc 0
    rw [forestChord_nil, fc_zero] at this; omega
  | node m cs :: ts, [], l, hc, _ => by
    have := congrFun hc 0
    rw [forestChord_nil, fc_zero] at this; omega
  | node m cs :: ts, node m' cs' :: ts', l, hc, hl => by
    have he : forestEdges cs = forestEdges cs' := by
      have := congrFun hc 0
      rw [fc_zero, fc_zero] at this; omega
    have hm : m = m' := by
      have := congrFun hl 1
      rw [fl_in m cs ts l le_rfl (by omega), fl_in m' cs' ts' l le_rfl (by omega), Nat.sub_self,
        forestLabel_zero, forestLabel_zero] at this
      exact this
    subst hm
    obtain ⟨c1, -, -, -⟩ := forestChord_spec cs
    obtain ⟨c1', -, -, -⟩ := forestChord_spec cs'
    obtain ⟨t1, -, -, -⟩ := forestChord_spec ts
    obtain ⟨t1', -, -, -⟩ := forestChord_spec ts'
    have hcs : cs = cs' := by
      refine forest_injective cs cs' m (funext fun x => ?_) (funext fun z => ?_)
      · by_cases hx : x < 2 * forestEdges cs
        · have := congrFun hc (x + 1)
          rw [fc_in m cs ts (by omega) (by omega), fc_in m cs' ts' (by omega) (by omega),
            Nat.add_sub_cancel] at this
          omega
        · rw [c1 x (by omega), c1' x (by omega)]
      · by_cases hz : z ≤ 2 * forestEdges cs
        · have := congrFun hl (z + 1)
          rwa [fl_in m cs ts l (by omega) (by omega), fl_in m cs' ts' l (by omega) (by omega),
            Nat.add_sub_cancel] at this
        · rw [forestLabel_eq_zero cs m z (by omega), forestLabel_eq_zero cs' m z (by omega)]
    have hts : ts = ts' := by
      refine forest_injective ts ts' l (funext fun x => ?_) (funext fun z => ?_)
      · have := congrFun hc (x + (2 * forestEdges cs + 2))
        rw [fc_out m cs ts (by omega), fc_out m cs' ts' (by omega), ← he, Nat.add_sub_cancel] at this
        omega
      · have := congrFun hl (z + (2 * forestEdges cs + 2))
        rwa [fl_out m cs ts l (by omega), fl_out m cs' ts' l (by omega), ← he, Nat.add_sub_cancel] at this
    rw [hcs, hts]

/-- Valid labelled chord diagrams on `[0, k)` with labels starting at `l`. -/
def LChords (k : ℕ) (l : ℤ) : Type :=
  {p : (ℕ → ℕ) × (ℕ → ℤ) // ChordValid k p.1 ∧ LabelValid k l p.1 p.2}

/-- The contour of a labelled forest. -/
def toChords (l : ℤ) (e : ℕ) (F : ForestsAt l e) : LChords (2 * e) l :=
  ⟨(forestChord F.1, forestLabel F.1 l), by
    obtain ⟨F, hF, he⟩ := F
    subst he
    exact ⟨forestChord_spec F, (forestLabel_spec F l hF).1⟩⟩

/-- **Labelled forests with `e` edges below a vertex of label `l` correspond to valid labelled chord
diagrams on `2e` points.** -/
noncomputable def forestsEquivChords (l : ℤ) (e : ℕ) : ForestsAt l e ≃ LChords (2 * e) l :=
  Equiv.ofBijective (toChords l e) ⟨fun F G h => by
    have h' := congrArg Subtype.val h
    simp only [toChords, Prod.mk.injEq] at h'
    exact Subtype.ext (forest_injective F.1 G.1 l h'.1 h'.2), fun p => by
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_forest (2 * e) l p.1.1 p.1.2 p.2.1 p.2.2
    exact ⟨⟨F, h2, by omega⟩, Subtype.ext (by simp only [toChords, h3, h4])⟩⟩

end LTree

end Lightlike.RandomGeometry.PlanarMap
