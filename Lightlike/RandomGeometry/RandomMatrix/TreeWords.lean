import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.GetD
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting tree words

A closed word `w : Fin (2m) → α` is a *tree word* when no step is a loop, every edge
`{w t, w (t + 1)}` (read cyclically) is used exactly zero or two times, and `w` has `m + 1` letters.
We show that there are `Cat(m) · n (n − 1) ⋯ (n − m)` tree words with letters in a set of `n`
elements (`card_treeWords`), the count of Anderson, Guionnet and Zeitouni, Lemma 2.1.6.

The proof runs a depth-first stack machine (`Run`) along the closed path `w 0, w 1, …, w (2m-1), w 0`:
a step to a letter not seen before is a push (`U`), any other step must return to the letter below the
top of the stack (`D`). Every tree word is such a run and conversely (`treePath_iff_run`): one direction
is an invariant on the remaining edge counts (`run_counts`); the other also uses that every edge of a
tree word is the edge along which its later letter was first reached (`eq_of_mem_edges`), which comes
from counting (a word with `m` distinct edges and `m + 1` letters). The step types of a run form a Dyck
word, and for a fixed Dyck word the runs are counted by the choice of the new letters (`card_runs`).
-/

open Finset DyckStep

namespace Lightlike.RandomGeometry.TreeWords

variable {α : Type*}

/-! ## Edges of a path -/

/-- The steps of a path, as unordered pairs. -/
def edges (l : List α) : List (Sym2 α) := List.zipWith (fun a b => s(a, b)) l l.tail

@[simp] lemma edges_nil : edges ([] : List α) = [] := rfl
@[simp] lemma edges_singleton (a : α) : edges [a] = [] := rfl
@[simp] lemma edges_cons_cons (a b : α) (l : List α) :
    edges (a :: b :: l) = s(a, b) :: edges (b :: l) := rfl

lemma length_edges (l : List α) : (edges l).length = l.length - 1 := by
  simp [edges]

lemma getElem_edges (l : List α) (i : ℕ) (h : i < (edges l).length) :
    (edges l)[i] = s(l[i]'(by rw [length_edges] at h; omega),
      l[i + 1]'(by rw [length_edges] at h; omega)) := by
  simp [edges, List.getElem_zipWith, List.getElem_tail]

lemma mem_of_mem_edges {l : List α} {e : Sym2 α} (he : e ∈ edges l) {a : α} (ha : a ∈ e) :
    a ∈ l := by
  induction l with
  | nil => simp at he
  | cons x l ih =>
    cases l with
    | nil => simp at he
    | cons y l =>
      rw [edges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · rcases Sym2.mem_iff.1 ha with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

lemma edges_append (l₁ l₂ : List α) (a : α) :
    edges (l₁ ++ a :: l₂) = edges (l₁ ++ [a]) ++ edges (a :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons y l₁ =>
      simp only [List.cons_append, edges_cons_cons, List.cons_append] at ih ⊢
      rw [ih]

lemma mk_mem_edges (l : List α) (i : ℕ) (h : i + 1 < l.length) :
    s(l[i], l[i + 1]) ∈ edges l := by
  rw [← getElem_edges l i (by rw [length_edges]; omega)]
  exact List.getElem_mem _

/-- The edges of a list without repetitions are not loops, and an edge from the head of such a list
goes to its second letter. -/
lemma eq_of_mk_mem_edges {x y : α} {st : List α} (hnd : (x :: st).Nodup)
    (he : s(x, y) ∈ edges (x :: st)) : ∃ st', st = y :: st' := by
  cases st with
  | nil => simp at he
  | cons z st =>
    rw [edges_cons_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨st, rfl⟩
      · exact absurd (List.mem_cons_self) (List.nodup_cons.1 hnd).1
    · exact absurd (mem_of_mem_edges he (Sym2.mem_mk_left x y)) (List.nodup_cons.1 hnd).1

/-! ## The stack machine -/

variable [DecidableEq α]

/-- A depth-first run: with the letters `S` seen and the stack `st` (top first), the path continues
with the letters `ys`, and its steps are of the types `ds` (`U`: a new letter, pushed; `D`: the letter
below the top, popped back to). It ends with one letter on the stack. -/
def Run : Finset α → List α → List α → List DyckStep → Prop
  | _, st, [], [] => st.length = 1
  | _, _, [], _ :: _ => False
  | _, _, _ :: _, [] => False
  | _, [], _ :: _, _ :: _ => False
  | S, x :: st, y :: ys, U :: ds => y ∉ S ∧ Run (insert y S) (y :: x :: st) ys ds
  | _, [_], _ :: _, D :: _ => False
  | S, _ :: z :: st, y :: ys, D :: ds => y = z ∧ Run S (z :: st) ys ds

/-- The prefix condition of a Dyck word started at height `h`. -/
def Bal (h : ℕ) (ds : List DyckStep) : Prop :=
  (∀ i, (ds.take i).count D ≤ (ds.take i).count U + h) ∧ ds.count U + h = ds.count D

@[simp] lemma count_U_cons_U (l : List DyckStep) : (U :: l).count U = l.count U + 1 := by
  simp
@[simp] lemma count_D_cons_U (l : List DyckStep) : (U :: l).count D = l.count D := by
  simp
@[simp] lemma count_U_cons_D (l : List DyckStep) : (D :: l).count U = l.count U := by
  simp
@[simp] lemma count_D_cons_D (l : List DyckStep) : (D :: l).count D = l.count D + 1 := by
  simp

lemma count_U_add_count_D (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih => cases d <;> simp <;> omega

lemma bal_nil {h : ℕ} : Bal h [] ↔ h = 0 := by
  simp [Bal]

lemma bal_cons_U {h : ℕ} {ds : List DyckStep} : Bal h (U :: ds) ↔ Bal (h + 1) ds := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, by simp at h2; omega⟩
    have := h1 (i + 1)
    simp at this; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, by simp; omega⟩
    cases i with
    | zero => simp
    | succ i => have := h1 i; simp; omega

lemma bal_cons_D {h : ℕ} {ds : List DyckStep} : Bal h (D :: ds) ↔ 1 ≤ h ∧ Bal (h - 1) ds := by
  constructor
  · rintro ⟨h1, h2⟩
    have h0 := h1 1
    simp at h0
    refine ⟨h0, fun i => ?_, by simp at h2; omega⟩
    have := h1 (i + 1)
    simp at this; omega
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => ?_, by simp; omega⟩
    cases i with
    | zero => simp
    | succ i => have := h1 i; simp; omega

lemma run_bal {S : Finset α} {st ys : List α} {ds : List DyckStep} (h : Run S st ys ds) :
    Bal (st.length - 1) ds := by
  induction ds generalizing S st ys with
  | nil =>
    cases ys with
    | nil => simp only [Run] at h; rw [bal_nil]; omega
    | cons y ys => simp [Run] at h
  | cons d ds ih =>
    cases ys with
    | nil => simp [Run] at h
    | cons y ys =>
      cases d with
      | U =>
        rcases st with _ | ⟨x, st⟩
        · simp [Run] at h
        · simp only [Run] at h
          have := ih h.2
          rw [bal_cons_U]; simpa using this
      | D =>
        rcases st with _ | ⟨x, _ | ⟨z, st⟩⟩
        · simp [Run] at h
        · simp [Run] at h
        · simp only [Run] at h
          have := ih h.2
          rw [bal_cons_D]; simpa using this

lemma run_length {S : Finset α} {st ys : List α} {ds : List DyckStep} (h : Run S st ys ds) :
    ys.length = ds.length := by
  induction ds generalizing S st ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp [Run] at h
  | cons d ds ih =>
    cases ys with
    | nil => simp [Run] at h
    | cons y ys =>
      cases d with
      | U =>
        rcases st with _ | ⟨x, st⟩
        · simp [Run] at h
        · simp only [Run] at h; simp [ih h.2]
      | D =>
        rcases st with _ | ⟨x, _ | ⟨z, st⟩⟩
        · simp [Run] at h
        · simp [Run] at h
        · simp only [Run] at h; simp [ih h.2]

/-- The step types of a run are determined by the path, while the stack lies in the seen letters. -/
lemma run_det {S : Finset α} {st ys : List α} {ds ds' : List DyckStep} (h1 : Run S st ys ds)
    (h2 : Run S st ys ds') (hst : ∀ a ∈ st, a ∈ S) : ds = ds' := by
  induction ys generalizing S st ds ds' with
  | nil =>
    cases ds with
    | nil => cases ds' with
      | nil => rfl
      | cons _ _ => simp [Run] at h2
    | cons _ _ => simp [Run] at h1
  | cons y ys ih =>
    rcases ds with _ | ⟨d, ds⟩
    · simp [Run] at h1
    rcases ds' with _ | ⟨d', ds'⟩
    · simp [Run] at h2
    rcases st with _ | ⟨x, st⟩
    · simp [Run] at h1
    cases d <;> cases d'
    · simp only [Run] at h1 h2
      refine congrArg _ (ih h1.2 h2.2 fun a ha => ?_)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hst a ha)
    · rcases st with _ | ⟨z, st⟩
      · simp [Run] at h2
      simp only [Run] at h1 h2
      exact absurd (h2.1 ▸ hst z (by simp)) h1.1
    · rcases st with _ | ⟨z, st⟩
      · simp [Run] at h1
      simp only [Run] at h1 h2
      exact absurd (h1.1 ▸ hst z (by simp)) h2.1
    · rcases st with _ | ⟨z, st⟩
      · simp [Run] at h1
      simp only [Run] at h1 h2
      exact congrArg _ (ih h1.2 h2.2 fun a ha => hst a (List.mem_cons_of_mem _ ha))

/-- The bottom of the stack is the last letter of the path. -/
lemma run_getLast {S : Finset α} {st ys : List α} {ds : List DyckStep} (h : Run S st ys ds)
    (hys : ys ≠ []) : ∃ hst : st ≠ [], ys.getLast hys = st.getLast hst := by
  induction ds generalizing S st ys with
  | nil => cases ys with
    | nil => exact absurd rfl hys
    | cons y ys => simp [Run] at h
  | cons d ds ih =>
    cases ys with
    | nil => exact absurd rfl hys
    | cons y ys =>
      cases d with
      | U =>
        rcases st with _ | ⟨x, st⟩
        · simp [Run] at h
        simp only [Run] at h
        rcases ys with _ | ⟨y', ys⟩
        · cases ds with
          | nil => simp [Run] at h
          | cons _ _ => simp [Run] at h
        obtain ⟨_, h'⟩ := ih h.2 (List.cons_ne_nil _ _)
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [List.getLast_cons (List.cons_ne_nil _ _), h', List.getLast_cons (List.cons_ne_nil _ _)]
      | D =>
        rcases st with _ | ⟨x, _ | ⟨z, st⟩⟩
        · simp [Run] at h
        · simp [Run] at h
        simp only [Run] at h
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rcases ys with _ | ⟨y', ys⟩
        · cases ds with
          | nil =>
            simp only [Run, List.length_cons] at h
            have hst : st = [] := List.length_eq_zero_iff.1 (by omega)
            subst hst; simp [h.1]
          | cons _ _ => simp [Run] at h
        obtain ⟨_, h'⟩ := ih h.2 (List.cons_ne_nil _ _)
        rw [List.getLast_cons (List.cons_ne_nil _ _), h', List.getLast_cons (List.cons_ne_nil _ _)]

/-! ## Counting the runs of a Dyck word -/

/-- The runs with letters in `A`, as a finset. -/
def runs (A : Finset α) : Finset α → List α → List DyckStep → Finset (List α)
  | _, st, [] => if st.length = 1 then {[]} else ∅
  | _, [], _ :: _ => ∅
  | S, x :: st, U :: ds =>
    (A \ S).biUnion fun y => (runs A (insert y S) (y :: x :: st) ds).image (List.cons y)
  | _, [_], D :: _ => ∅
  | S, _ :: z :: st, D :: ds => (runs A S (z :: st) ds).image (List.cons z)

lemma mem_runs {A S : Finset α} {st : List α} {ds : List DyckStep} (hst : ∀ a ∈ st, a ∈ A)
    {ys : List α} : ys ∈ runs A S st ds ↔ (∀ a ∈ ys, a ∈ A) ∧ Run S st ys ds := by
  induction ds generalizing S st ys with
  | nil =>
    cases ys with
    | nil => simp only [runs, Run]; split_ifs with h <;> simp [h]
    | cons y ys => simp only [runs, Run]; split_ifs <;> simp
  | cons d ds ih =>
    cases d with
    | U =>
      rcases st with _ | ⟨x, st⟩
      · cases ys <;> simp [runs, Run]
      cases ys with
      | nil => simp [runs, Run]
      | cons y ys =>
        simp only [runs, Run, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨y', ⟨hyA, hyS⟩, ys', hys', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 heq
          have hst' : ∀ a ∈ y' :: x :: st, a ∈ A := by
            intro a ha
            rcases List.mem_cons.1 ha with rfl | ha
            · exact hyA
            · exact hst a ha
          rw [ih hst'] at hys'
          refine ⟨fun a ha => ?_, hyS, hys'.2⟩
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hyA
          · exact hys'.1 a ha
        · rintro ⟨hA, hyS, hrun⟩
          have hyA : y ∈ A := hA y List.mem_cons_self
          have hst' : ∀ a ∈ y :: x :: st, a ∈ A := by
            intro a ha
            rcases List.mem_cons.1 ha with rfl | ha
            · exact hyA
            · exact hst a ha
          exact ⟨y, ⟨hyA, hyS⟩, ys, (ih hst').2 ⟨fun a ha => hA a (List.mem_cons_of_mem _ ha), hrun⟩,
            rfl⟩
    | D =>
      rcases st with _ | ⟨x, _ | ⟨z, st⟩⟩
      · cases ys <;> simp [runs, Run]
      · cases ys <;> simp [runs, Run]
      cases ys with
      | nil => simp [runs, Run]
      | cons y ys =>
        have hst' : ∀ a ∈ z :: st, a ∈ A := fun a ha => hst a (List.mem_cons_of_mem _ ha)
        simp only [runs, Run, Finset.mem_image]
        constructor
        · rintro ⟨ys', hys', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 heq
          rw [ih hst'] at hys'
          refine ⟨fun a ha => ?_, rfl, hys'.2⟩
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hst' _ List.mem_cons_self
          · exact hys'.1 a ha
        · rintro ⟨hA, rfl, hrun⟩
          exact ⟨ys, (ih hst').2 ⟨fun a ha => hA a (List.mem_cons_of_mem _ ha), hrun⟩, rfl⟩

lemma descFactorial_succ' (n k : ℕ) : n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_descFactorial_succ]; rfl

/-- **The runs of a Dyck word**: a choice of a new letter at each up-step. -/
lemma card_runs {A S : Finset α} {st : List α} {ds : List DyckStep} (hSA : S ⊆ A) (hst : st ≠ [])
    (hb : Bal (st.length - 1) ds) : #(runs A S st ds) = (#A - #S).descFactorial (ds.count U) := by
  induction ds generalizing S st with
  | nil =>
    rw [bal_nil] at hb
    have : st.length = 1 := by have := List.length_pos_iff.2 hst; omega
    simp [runs, this]
  | cons d ds ih =>
    cases d with
    | U =>
      rcases st with _ | ⟨x, st⟩
      · exact absurd rfl hst
      rw [bal_cons_U] at hb
      simp only [runs, count_U_cons_U]
      rw [card_biUnion]
      · have hterm : ∀ y ∈ A \ S, #((runs A (insert y S) (y :: x :: st) ds).image (List.cons y)) =
            (#A - #S - 1).descFactorial (ds.count U) := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          rw [card_image_of_injective _ (List.cons_injective), ih (insert_subset hy.1 hSA)
            (List.cons_ne_nil _ _) (by simpa using hb), card_insert_of_notMem hy.2]
          congr 1
        rw [sum_congr rfl hterm, sum_const, card_sdiff_of_subset hSA, smul_eq_mul,
          descFactorial_succ']
      · intro y _ y' _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hl hl'
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hl
        obtain ⟨_, -, h⟩ := Finset.mem_image.1 hl'
        exact hne (List.cons_eq_cons.1 h).1.symm
    | D =>
      rw [bal_cons_D] at hb
      rcases st with _ | ⟨x, _ | ⟨z, st⟩⟩
      · exact absurd rfl hst
      · simp at hb
      simp only [runs, count_U_cons_D]
      rw [card_image_of_injective _ (List.cons_injective), ih hSA (List.cons_ne_nil _ _)
        (by simpa using hb.2)]

/-! ## The invariant of a run: the remaining edge counts -/

/-- Along a run, an edge of the stack is used once more, an edge among the seen letters off the stack is
not used again, and an edge reaching an unseen letter is used zero or two times. -/
lemma run_counts {S : Finset α} {x : α} {st ys : List α} {ds : List DyckStep}
    (h : Run S (x :: st) ys ds) (hnd : (x :: st).Nodup) (hsub : ∀ a ∈ x :: st, a ∈ S)
    (e : Sym2 α) :
    (e ∈ edges (x :: st) → (edges (x :: ys)).count e = 1) ∧
    (e ∉ edges (x :: st) → (∀ a ∈ e, a ∈ S) → (edges (x :: ys)).count e = 0) ∧
    ((∃ a ∈ e, a ∉ S) → (edges (x :: ys)).count e = 0 ∨ (edges (x :: ys)).count e = 2) := by
  induction ys generalizing S x st ds with
  | nil =>
    cases ds with
    | nil =>
      simp only [Run, List.length_cons] at h
      have : st = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      simp
    | cons _ _ => simp [Run] at h
  | cons y ys ih =>
    rcases ds with _ | ⟨d, ds⟩
    · simp [Run] at h
    cases d with
    | U =>
      simp only [Run] at h
      obtain ⟨hyS, h⟩ := h
      have hyst : y ∉ x :: st := fun hy => hyS (hsub y hy)
      have hnd' : (y :: x :: st).Nodup := List.nodup_cons.2 ⟨hyst, hnd⟩
      have hsub' : ∀ a ∈ y :: x :: st, a ∈ insert y S := by
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hsub a ha)
      obtain ⟨hb, hc, he⟩ := ih h hnd' hsub'
      rw [edges_cons_cons, List.count_cons]
      have hxy : s(x, y) ∈ edges (y :: x :: st) := by simp [Sym2.eq_swap]
      have hne : e ∈ edges (x :: st) → s(x, y) ≠ e := by
        rintro hm rfl
        exact hyst (mem_of_mem_edges hm (Sym2.mem_mk_right x y))
      refine ⟨fun hm => ?_, fun hm hS => ?_, fun ⟨a, ha, haS⟩ => ?_⟩
      · rw [hb (by simp [hm]), ite_eq_right (by simpa using hne hm)]
      · have hne' : s(x, y) ≠ e := by
          rintro rfl; exact hyS (hS y (Sym2.mem_mk_right x y))
        have hm' : e ∉ edges (y :: x :: st) := by
          rw [edges_cons_cons, List.mem_cons, not_or]
          exact ⟨fun h' => hne' (h'.trans Sym2.eq_swap).symm, hm⟩
        rw [hc hm' fun a ha => mem_insert_of_mem (hS a ha), ite_eq_right (by simpa using hne')]
      · by_cases hexy : s(x, y) = e
        · subst hexy; rw [hb hxy]; simp
        rw [ite_eq_right (by simpa using hexy)]
        by_cases hout : ∃ b ∈ e, b ∉ insert y S
        · simpa using he hout
        push Not at hout
        left
        refine hc (fun hm => ?_) hout
        rw [edges_cons_cons, List.mem_cons] at hm
        rcases hm with hm | hm
        · exact hexy (Sym2.eq_swap.trans hm.symm)
        · exact haS (hsub a (mem_of_mem_edges hm ha))
    | D =>
      rcases st with _ | ⟨z, st⟩
      · simp [Run] at h
      simp only [Run] at h
      obtain ⟨rfl, h⟩ := h
      have hxz : x ∉ y :: st := (List.nodup_cons.1 hnd).1
      obtain ⟨hb, hc, he⟩ := ih h (List.nodup_cons.1 hnd).2
        (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
      have hnot : s(x, y) ∉ edges (y :: st) := fun hm =>
        hxz (mem_of_mem_edges hm (Sym2.mem_mk_left x y))
      rw [show (edges (x :: y :: ys)).count e = (edges (y :: ys)).count e +
        if s(x, y) = e then 1 else 0 by rw [edges_cons_cons, List.count_cons]; simp]
      refine ⟨fun hm => ?_, fun hm hS => ?_, fun ⟨a, ha, haS⟩ => ?_⟩
      · rw [edges_cons_cons, List.mem_cons] at hm
        rcases hm with rfl | hm
        · rw [hc hnot fun a ha => ?_]
          · simp
          rcases Sym2.mem_iff.1 ha with rfl | rfl
          · exact hsub _ List.mem_cons_self
          · exact hsub _ (by simp)
        · have hne : s(x, y) ≠ e := by rintro rfl; exact hnot hm
          rw [hb hm, ite_eq_right (by simpa using hne)]
      · rw [edges_cons_cons, List.mem_cons, not_or] at hm
        rw [hc hm.2 hS, ite_eq_right (by simpa using Ne.symm hm.1)]
      · have hne : s(x, y) ≠ e := by
          rintro rfl
          rcases Sym2.mem_iff.1 ha with rfl | rfl
          · exact haS (hsub _ List.mem_cons_self)
          · exact haS (hsub _ (by simp))
        rw [ite_eq_right (by simpa using hne)]
        simpa using he ⟨a, ha, haS⟩

lemma run_noLoop {S : Finset α} {x : α} {st ys : List α} {ds : List DyckStep}
    (h : Run S (x :: st) ys ds) (hnd : (x :: st).Nodup) (hsub : ∀ a ∈ x :: st, a ∈ S) :
    ∀ e ∈ edges (x :: ys), ¬ e.IsDiag := by
  induction ys generalizing S x st ds with
  | nil => simp
  | cons y ys ih =>
    rcases ds with _ | ⟨d, ds⟩
    · simp [Run] at h
    intro e he
    rw [edges_cons_cons, List.mem_cons] at he
    cases d with
    | U =>
      simp only [Run] at h
      have hyst : y ∉ x :: st := fun hy => h.1 (hsub y hy)
      rcases he with rfl | he
      · rw [Sym2.mk_isDiag_iff]
        rintro rfl; exact hyst List.mem_cons_self
      · refine ih h.2 (List.nodup_cons.2 ⟨hyst, hnd⟩) (fun a ha => ?_) e he
        rcases List.mem_cons.1 ha with rfl | ha
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hsub a ha)
    | D =>
      rcases st with _ | ⟨z, st⟩
      · simp [Run] at h
      simp only [Run] at h
      obtain ⟨rfl, h⟩ := h
      rcases he with rfl | he
      · rw [Sym2.mk_isDiag_iff]
        rintro rfl; exact (List.nodup_cons.1 hnd).1 List.mem_cons_self
      · exact ih h (List.nodup_cons.1 hnd).2 (fun a ha => hsub a (List.mem_cons_of_mem _ ha)) e he

lemma run_card {S : Finset α} {st ys : List α} {ds : List DyckStep} (h : Run S st ys ds)
    (hsub : ∀ a ∈ st, a ∈ S) : #(S ∪ ys.toFinset) = #S + ds.count U := by
  induction ys generalizing S st ds with
  | nil =>
    cases ds with
    | nil => simp
    | cons _ _ => simp [Run] at h
  | cons y ys ih =>
    rcases ds with _ | ⟨d, ds⟩
    · simp [Run] at h
    rcases st with _ | ⟨x, st⟩
    · simp [Run] at h
    cases d with
    | U =>
      simp only [Run] at h
      have := ih h.2 (fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hsub a ha))
      rw [List.toFinset_cons, union_insert, ← insert_union, this, card_insert_of_notMem h.1,
        count_U_cons_U]
      ring
    | D =>
      rcases st with _ | ⟨z, st⟩
      · simp [Run] at h
      simp only [Run] at h
      obtain ⟨rfl, h⟩ := h
      have := ih h (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
      rw [List.toFinset_cons, union_insert, insert_eq_of_mem (mem_union_left _ (hsub _ (by simp))),
        this, count_U_cons_D]

/-! ## Every edge of a tree word is a discovery edge -/

lemma idxOf_getElem_le (l : List α) (i : ℕ) (h : i < l.length) : l.idxOf l[i] ≤ i := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < l.length := by simpa using h
      simp only [List.getElem_cons_succ]
      by_cases ha : a = l[i]
      · rw [List.idxOf_cons_eq _ ha]; omega
      · rw [List.idxOf_cons_ne _ ha]
        have := ih i hi
        omega

/-- The edge along which a letter `v` was first reached: from the letter just before its first
occurrence. -/
def discEdge (p : List α) (v : α) : Sym2 α := s(p.getD (p.idxOf v - 1) v, v)

/-- If a path has one edge fewer than it has letters, every edge is the discovery edge of a letter other
than the first. -/
lemma exists_discEdge (a₀ : α) (rest : List α)
    (hcard : #(edges (a₀ :: rest)).toFinset + 1 = #(a₀ :: rest).toFinset) {e : Sym2 α}
    (he : e ∈ edges (a₀ :: rest)) : ∃ v ∈ a₀ :: rest, v ≠ a₀ ∧ discEdge (a₀ :: rest) v = e := by
  set p := a₀ :: rest with hp
  have hidx : ∀ v, v ∈ p → v ≠ a₀ → 1 ≤ p.idxOf v ∧ p.idxOf v < p.length := by
    intro v hv hva
    refine ⟨?_, List.idxOf_lt_length_of_mem hv⟩
    rw [List.idxOf_cons_ne _ (Ne.symm hva)]; omega
  have hdisc : ∀ v (hv : v ∈ p) (hva : v ≠ a₀), discEdge p v =
      s(p[p.idxOf v - 1]'(by have := hidx v hv hva; omega), p[p.idxOf v]'(hidx v hv hva).2) := by
    intro v hv hva
    unfold discEdge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := hidx v hv hva; omega),
      Option.getD_some, List.getElem_idxOf]
  set T := p.toFinset.erase a₀ with hT
  have hsub : T.image (discEdge p) ⊆ (edges p).toFinset := by
    intro f hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hf
    rw [hT, Finset.mem_erase, List.mem_toFinset] at hv
    rw [List.mem_toFinset, hdisc v hv.2 hv.1]
    have h1 := hidx v hv.2 hv.1
    have := mk_mem_edges p (p.idxOf v - 1) (by omega)
    simpa [show p.idxOf v - 1 + 1 = p.idxOf v by omega] using this
  have hinj : Set.InjOn (discEdge p) T := by
    intro b hb c hc hbc
    simp only [hT, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset,
      Set.mem_singleton_iff] at hb hc
    have hb1 := hidx b hb.1 hb.2
    have hc1 := hidx c hc.1 hc.2
    rw [hdisc b hb.1 hb.2, hdisc c hc.1 hc.2, Sym2.eq_iff] at hbc
    rcases hbc with ⟨-, h⟩ | ⟨h1, h2⟩
    · rw [List.getElem_idxOf, List.getElem_idxOf] at h; exact h
    · rw [List.getElem_idxOf] at h1 h2
      have := idxOf_getElem_le p (p.idxOf b - 1) (by omega)
      have := idxOf_getElem_le p (p.idxOf c - 1) (by omega)
      rw [h1] at *
      rw [← h2] at *
      omega
  have hcardT : #T + 1 = #p.toFinset := by
    rw [hT, card_erase_of_mem (by simp [hp])]
    have : 0 < #p.toFinset := Finset.card_pos.2 ⟨a₀, by simp [hp]⟩
    omega
  have heq : T.image (discEdge p) = (edges p).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj]; omega)
  have : e ∈ T.image (discEdge p) := by rw [heq]; exact List.mem_toFinset.2 he
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 this
  rw [hT, Finset.mem_erase, List.mem_toFinset] at hv
  exact ⟨v, hv.2, hv.1, rfl⟩

/-- **The discovery edges**: in a path with one edge fewer than letters, an edge from a letter `y`, first
reached from `x`, to a letter seen before `y` is the edge `{x, y}`. -/
lemma eq_of_mem_edges {p : List α} (hcard : #(edges p).toFinset + 1 = #p.toFinset)
    {pre post : List α} {x y z : α} (hp : p = pre ++ x :: y :: post) (hy : y ∉ pre) (hyx : y ≠ x)
    (hz : z ∈ pre ∨ z = x) (he : s(y, z) ∈ edges p) : z = x := by
  obtain ⟨a₀, rest, hpr⟩ : ∃ a₀ rest, p = a₀ :: rest := by
    cases pre with
    | nil => exact ⟨x, y :: post, hp⟩
    | cons a pre => exact ⟨a, pre ++ x :: y :: post, hp⟩
  subst hpr
  obtain ⟨c, hc, hca, hce⟩ := exists_discEdge a₀ rest hcard he
  rw [hp] at hce hc
  have hyidx : (pre ++ x :: y :: post).idxOf y = pre.length + 1 := by
    rw [List.idxOf_append_of_notMem hy, List.idxOf_cons_ne _ (Ne.symm hyx), List.idxOf_cons_self]
  have hzidx : (pre ++ x :: y :: post).idxOf z ≤ pre.length := by
    rcases hz with hz | rfl
    · rw [List.idxOf_append_of_mem hz]; exact (List.idxOf_lt_length_of_mem hz).le
    · by_cases hz : z ∈ pre
      · rw [List.idxOf_append_of_mem hz]; exact (List.idxOf_lt_length_of_mem hz).le
      · rw [List.idxOf_append_of_notMem hz, List.idxOf_cons_self]; omega
  unfold discEdge at hce
  rw [Sym2.eq_iff] at hce
  rcases hce with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · -- `c = z`, reached from `y`: then `y` occurs before `z`, inside `pre`
    exfalso
    have hc1 : 1 ≤ (pre ++ x :: y :: post).idxOf c := by
      rw [← hp, List.idxOf_cons_ne _ (Ne.symm hca)]; omega
    rw [List.getD_append _ _ _ _ (by omega)] at h1
    apply hy
    rw [← h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  · -- `c = y`, reached from `x`
    rw [hyidx, show pre.length + 1 - 1 = pre.length by omega,
      List.getD_append_right _ _ _ _ le_rfl] at h1
    simpa using h1.symm

/-! ## Tree paths are runs -/

/-- A closed path `r :: ys` whose word is a tree word of length `2m`. -/
def TreePath (p : List α) (m : ℕ) : Prop :=
  (∀ e ∈ edges p, ¬ e.IsDiag) ∧ (∀ e, (edges p).count e = 0 ∨ (edges p).count e = 2) ∧
    #p.toFinset = m + 1

lemma exists_run {p : List α} (hloop : ∀ e ∈ edges p, ¬ e.IsDiag)
    (hG : ∀ (pre post : List α) (x y z : α), p = pre ++ x :: y :: post → y ∉ pre → y ≠ x →
      (z ∈ pre ∨ z = x) → s(y, z) ∈ edges p → z = x) :
    ∀ (ys pre : List α) (x : α) (st : List α) (S : Finset α), p = pre ++ x :: ys →
      (∀ a, a ∈ S ↔ a ∈ pre ∨ a = x) → (x :: st).Nodup → (∀ a ∈ x :: st, a ∈ S) →
      (∀ e ∈ edges (x :: st), (edges (x :: ys)).count e = 1) →
      (∀ e, e ∉ edges (x :: st) → (∀ a ∈ e, a ∈ S) → (edges (x :: ys)).count e = 0) →
      (∀ e, (∃ a ∈ e, a ∉ S) → (edges (x :: ys)).count e = 0 ∨ (edges (x :: ys)).count e = 2) →
      ∃ ds, Run S (x :: st) ys ds := by
  intro ys
  induction ys with
  | nil =>
    intro pre x st S _ _ _ _ hb _ _
    refine ⟨[], ?_⟩
    cases st with
    | nil => simp [Run]
    | cons z st => simpa using hb s(x, z) (by simp)
  | cons y ys ih =>
    intro pre x st S hp hS hnd hsub hb hc he
    have hp' : p = (pre ++ [x]) ++ y :: ys := by simp [hp]
    have hR : ∀ e ∈ edges (y :: ys), e ∈ edges p := by
      intro e hm
      rw [hp, edges_append, edges_cons_cons]
      simp [hm]
    have hcnt : ∀ e, (edges (x :: y :: ys)).count e =
        (edges (y :: ys)).count e + if s(x, y) = e then 1 else 0 := by
      intro e; rw [edges_cons_cons, List.count_cons]; simp
    have hxS : x ∈ S := hsub x List.mem_cons_self
    by_cases hyS : y ∈ S
    · -- a step back: the edge is on the stack, so `y` is the letter below the top
      have hmem : s(x, y) ∈ edges (x :: st) := by
        by_contra hm
        have := hc _ hm fun a ha => by
          rcases Sym2.mem_iff.1 ha with rfl | rfl
          · exact hxS
          · exact hyS
        rw [hcnt] at this; simp at this
      obtain ⟨st', rfl⟩ := eq_of_mk_mem_edges hnd hmem
      have hxst : x ∉ y :: st' := (List.nodup_cons.1 hnd).1
      have hne : ∀ e ∈ edges (y :: st'), s(x, y) ≠ e := by
        rintro e hm rfl; exact hxst (mem_of_mem_edges hm (Sym2.mem_mk_left x y))
      obtain ⟨ds, hds⟩ := ih (pre ++ [x]) y st' S hp'
        (fun a => by
          rw [hS a]
          constructor
          · rintro (h | h)
            · exact Or.inl (List.mem_append_left _ h)
            · exact Or.inl (by simp [h])
          · rintro (h | h)
            · rcases List.mem_append.1 h with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_singleton.1 h)
            · subst h; exact (hS a).1 hyS)
        (List.nodup_cons.1 hnd).2 (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
        (fun e hm => by
          have := hb e (by rw [edges_cons_cons]; exact List.mem_cons_of_mem _ hm)
          rw [hcnt, ite_eq_right (hne e hm)] at this; simpa using this)
        (fun e hm hes => by
          by_cases hex : s(x, y) = e
          · subst hex
            have := hb _ hmem
            rw [hcnt] at this; simpa using this
          · have := hc e (by rw [edges_cons_cons, List.mem_cons, not_or]; exact ⟨Ne.symm hex, hm⟩) hes
            rw [hcnt, ite_eq_right hex] at this; simpa using this)
        (fun e hout => by
          have hex : s(x, y) ≠ e := by
            rintro rfl
            obtain ⟨a, ha, haS⟩ := hout
            rcases Sym2.mem_iff.1 ha with rfl | rfl
            · exact haS hxS
            · exact haS hyS
          have := he e hout
          rwa [hcnt, ite_eq_right hex, add_zero] at this)
      exact ⟨D :: ds, rfl, hds⟩
    · -- a new letter: push
      have hyst : y ∉ x :: st := fun hy => hyS (hsub y hy)
      have hyx : y ≠ x := fun h => hyS (h ▸ hxS)
      have hypre : y ∉ pre := fun h => hyS ((hS y).2 (Or.inl h))
      have h2 : (edges (y :: ys)).count s(x, y) = 1 := by
        have := he s(x, y) ⟨y, Sym2.mem_mk_right x y, hyS⟩
        rw [hcnt, ite_eq_left rfl] at this; omega
      obtain ⟨ds, hds⟩ := ih (pre ++ [x]) y (x :: st) (insert y S) hp'
        (fun a => by
          rw [mem_insert, hS a]
          constructor
          · rintro (h | h | h)
            · exact Or.inr h
            · exact Or.inl (List.mem_append_left _ h)
            · exact Or.inl (by simp [h])
          · rintro (h | h)
            · rcases List.mem_append.1 h with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (List.mem_singleton.1 h))
            · exact Or.inl h)
        (List.nodup_cons.2 ⟨hyst, hnd⟩)
        (fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (hsub a ha))
        (fun e hm => by
          rw [edges_cons_cons, List.mem_cons] at hm
          rcases hm with rfl | hm
          · rw [Sym2.eq_swap]; exact h2
          · have hex : s(x, y) ≠ e := by
              rintro rfl; exact hyst (mem_of_mem_edges hm (Sym2.mem_mk_right x y))
            have := hb e hm
            rwa [hcnt, ite_eq_right hex, add_zero] at this)
        (fun e hm hes => by
          by_cases hye : y ∈ e
          · obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hye
            rw [List.count_eq_zero]
            intro hz
            have hzS : z ∈ insert y S := hes z (Sym2.mem_mk_right y z)
            rcases mem_insert.1 hzS with rfl | hzS
            · exact hloop _ (hR _ hz) (Sym2.mk_isDiag_iff.2 rfl)
            · have hzx : z = x := hG pre ys x y z hp hypre hyx ((hS z).1 hzS) (hR _ hz)
              subst hzx
              exact hm (by simp)
          · have hes' : ∀ a ∈ e, a ∈ S := fun a ha => by
              rcases mem_insert.1 (hes a ha) with rfl | h
              · exact absurd ha hye
              · exact h
            have := hc e (fun h => hm (by rw [edges_cons_cons]; exact List.mem_cons_of_mem _ h)) hes'
            rw [hcnt] at this; omega)
        (fun e hout => by
          obtain ⟨a, ha, haS⟩ := hout
          rw [mem_insert, not_or] at haS
          have hex : s(x, y) ≠ e := by
            rintro rfl
            rcases Sym2.mem_iff.1 ha with rfl | rfl
            · exact haS.2 hxS
            · exact haS.1 rfl
          have := he e ⟨a, ha, haS.2⟩
          rwa [hcnt, ite_eq_right hex, add_zero] at this)
      exact ⟨U :: ds, hyS, hds⟩

/-- **Tree paths are exactly the runs.** -/
theorem treePath_iff_run (r : α) (ys : List α) (m : ℕ) (hlen : ys.length = 2 * m) :
    TreePath (r :: ys) m ↔ ∃ ds, Run {r} [r] ys ds := by
  have hsub : ∀ a ∈ [r], a ∈ ({r} : Finset α) := by simp
  constructor
  · rintro ⟨hloop, hcnt, hlet⟩
    have hE : #(edges (r :: ys)).toFinset = m := by
      have hsum := List.sum_toFinset_count_eq_length (edges (r :: ys))
      rw [length_edges, List.length_cons, hlen, Finset.sum_congr rfl (g := fun _ => 2) fun e he => by
        rcases hcnt e with h | h
        · exact absurd (List.count_pos_iff.2 (List.mem_toFinset.1 he)) (by omega)
        · exact h, sum_const, smul_eq_mul] at hsum
      omega
    obtain ⟨ds, h⟩ := exists_run hloop
      (fun pre post x y z hp hy hyx hz he => eq_of_mem_edges (by omega) hp hy hyx hz he)
      ys [] r [] {r} rfl (by simp) (by simp) hsub (by simp)
      (fun e hm hes => by
        obtain ⟨a, b⟩ := e
        have ha := hes a (Sym2.mem_mk_left a b)
        have hb := hes b (Sym2.mem_mk_right a b)
        rw [Finset.mem_singleton] at ha hb
        subst ha hb
        rw [List.count_eq_zero]
        exact fun h => hloop _ h (Sym2.mk_isDiag_iff.2 rfl))
      (fun e _ => hcnt e)
    exact ⟨ds, h⟩
  · rintro ⟨ds, h⟩
    have hb := run_bal h
    have hl := run_length h
    have hc := count_U_add_count_D ds
    simp only [List.length_singleton, Nat.sub_self, Bal] at hb
    refine ⟨run_noLoop h (by simp) hsub, fun e => ?_, ?_⟩
    · by_cases hout : ∃ a ∈ e, a ∉ ({r} : Finset α)
      · exact (run_counts h (by simp) hsub e).2.2 hout
      · push Not at hout
        exact Or.inl ((run_counts h (by simp) hsub e).2.1 (by simp) hout)
    · have := run_card h hsub
      rw [List.toFinset_cons, insert_eq]
      rw [this]
      simp only [card_singleton]
      omega

/-! ## Closed words -/

lemma count_ofFn {n : ℕ} (f : Fin n → α) (b : α) : (List.ofFn f).count b = #{i | f i = b} := by
  rw [← Multiset.coe_count, ← Fin.univ_val_map, Multiset.count_map]
  change _ = (Finset.univ.filter fun i => f i = b).val.card
  rw [Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun x _ => eq_comm

omit [DecidableEq α] in
lemma ofFn_eq_cons {k : ℕ} (hk : 0 < k) (w : Fin k → α) :
    List.ofFn w = w ⟨0, hk⟩ :: (List.ofFn w).tail := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.ofFn_succ]; rfl

omit [DecidableEq α] in
lemma getElem_closed {k : ℕ} (hk : 0 < k) (w : Fin k → α) (j : ℕ)
    (hj : j < (List.ofFn w ++ [w ⟨0, hk⟩]).length) :
    (List.ofFn w ++ [w ⟨0, hk⟩])[j] = if h : j < k then w ⟨j, h⟩ else w ⟨0, hk⟩ := by
  by_cases h : j < k
  · rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn, dite_eq_left h]
  · rw [List.getElem_append_right (by simp; omega), dite_eq_right h]
    simp

omit [DecidableEq α] in
lemma edges_closed {k : ℕ} (hk : 0 < k) (w : Fin k → α) :
    edges (List.ofFn w ++ [w ⟨0, hk⟩]) = List.ofFn fun t => s(w t, w (finRotate k t)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  apply List.ext_getElem
  · simp [length_edges]
  · intro i h1 h2
    rw [getElem_edges, List.getElem_ofFn, getElem_closed, getElem_closed]
    simp only [List.length_ofFn] at h2
    rw [dite_eq_left h2]
    by_cases hi : i < k
    · rw [finRotate_of_lt hi, dite_eq_left (by omega)]
    · have hik : i = k := by omega
      subst hik
      rw [finRotate_last', dite_eq_right (by omega)]

lemma toFinset_closed {k : ℕ} (hk : 0 < k) (w : Fin k → α) :
    (List.ofFn w ++ [w ⟨0, hk⟩]).toFinset = univ.image w := by
  ext a
  simp only [List.mem_toFinset, List.mem_append, List.mem_ofFn, List.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h | rfl)
    · exact h
    · exact ⟨_, rfl⟩
  · exact Or.inl

/-- A **tree word** of length `2m`: no loop, every edge used zero or two times, and `m + 1` letters. -/
def IsTree {m : ℕ} (w : Fin (2 * m) → α) : Prop :=
  (∀ t, w t ≠ w (finRotate (2 * m) t)) ∧
    (∀ e, #{t | s(w t, w (finRotate (2 * m) t)) = e} = 0 ∨
      #{t | s(w t, w (finRotate (2 * m) t)) = e} = 2) ∧
    #(univ.image w) = m + 1

lemma isTree_iff {m : ℕ} (hm : 0 < 2 * m) (w : Fin (2 * m) → α) :
    IsTree w ↔ TreePath (List.ofFn w ++ [w ⟨0, hm⟩]) m := by
  unfold IsTree TreePath
  rw [edges_closed, toFinset_closed]
  simp only [List.forall_mem_ofFn_iff, Sym2.mk_isDiag_iff, count_ofFn]

omit [DecidableEq α] in
lemma closed_eq {m : ℕ} {r : α} {ys : List α} (hlen : ys.length = 2 * m) (hm : 0 < 2 * m)
    (hlast : ys.getLast? = some r) :
    List.ofFn (fun t : Fin (2 * m) => (r :: ys).getD t r) ++ [r] = r :: ys := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
    by_cases hi : i < 2 * m
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    · have hi' : i = 2 * m := by omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      rw [List.getLast?_eq_getElem?, hlen] at hlast
      obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
      rw [List.getElem_cons, dite_eq_right (by omega)]
      rw [hk, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)] at hlast
      simp only [hk, Nat.add_sub_cancel]
      exact (Option.some.inj hlast).symm

/-! ## The count -/

lemma dyck_of_run {r : α} {ys : List α} {ds : List DyckStep} {m : ℕ} (h : Run {r} [r] ys ds)
    (hlen : ds.length = 2 * m) :
    ∃ d : DyckWord, d.toList = ds ∧ d.semilength = m := by
  have hb := run_bal h
  simp only [List.length_singleton, Nat.sub_self, Bal, add_zero] at hb
  have hc := count_U_add_count_D ds
  exact ⟨⟨ds, hb.2, hb.1⟩, rfl, by simp only [DyckWord.semilength]; omega⟩

/-- The closed paths `r :: ys` with letters in `A` that are runs of a Dyck word of semilength `m`. -/
def runPairs (A : Finset α) (m : ℕ) : Finset (α × List α) :=
  A.biUnion fun r => (univ : Finset {d : DyckWord // d.semilength = m}).biUnion fun d =>
    (runs A {r} [r] d.1.toList).image (Prod.mk r)

lemma mem_runPairs {A : Finset α} {m : ℕ} {q : α × List α} :
    q ∈ runPairs A m ↔ q.1 ∈ A ∧ (∀ a ∈ q.2, a ∈ A) ∧
      ∃ ds, Run {q.1} [q.1] q.2 ds ∧ ds.length = 2 * m := by
  obtain ⟨r, ys⟩ := q
  simp only [runPairs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr, d, ys', hys, rfl, rfl⟩
    rw [mem_runs (by simpa using hr)] at hys
    refine ⟨hr, hys.1, d.1.toList, hys.2, ?_⟩
    have := count_U_add_count_D d.1.toList
    have h1 := d.1.count_U_eq_count_D
    have h2 : d.1.semilength = m := d.2
    simp only [DyckWord.semilength] at h2
    omega
  · rintro ⟨hr, hA, ds, h, hlen⟩
    obtain ⟨d, hd, hdm⟩ := dyck_of_run h hlen
    refine ⟨r, hr, ⟨d, hdm⟩, ys, ?_, rfl, rfl⟩
    rw [mem_runs (by simpa using hr), hd]
    exact ⟨hA, h⟩

lemma card_runPairs (A : Finset α) (m : ℕ) :
    #(runPairs A m) = #A * (catalan m * (#A - 1).descFactorial m) := by
  unfold runPairs
  rw [card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => catalan m * (#A - 1).descFactorial m), sum_const,
      smul_eq_mul]
    intro r hr
    rw [card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => (#A - 1).descFactorial m), sum_const, smul_eq_mul,
        Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan]
      intro d _
      have hb : Bal ([r].length - 1) d.1.toList := by
        simp only [List.length_singleton, Nat.sub_self, Bal, add_zero]
        exact ⟨d.1.count_D_le_count_U, d.1.count_U_eq_count_D⟩
      rw [card_image_of_injective _ (Prod.mk_right_injective r),
        card_runs (by simpa using hr) (List.cons_ne_nil _ _) hb, card_singleton]
      congr 1
      exact d.2
    · intro d _ d' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨ys, hys, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨ys', hys', hq''⟩ := Finset.mem_image.1 hq'
      obtain rfl : ys' = ys := (Prod.mk.inj hq'').2
      rw [mem_runs (by simpa using hr)] at hys hys'
      exact hne (Subtype.ext (DyckWord.ext (run_det hys.2 hys'.2 (by simp))))
  · intro r _ r' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_biUnion, Finset.mem_image] at hq hq'
    obtain ⟨_, -, _, -, rfl⟩ := hq
    obtain ⟨_, -, _, -, h⟩ := hq'
    exact hne (Prod.mk.inj h).1.symm

/-- **The number of tree words** of length `2m` with letters in a finite set `A`:
`Cat(m) · |A| (|A| − 1) ⋯ (|A| − m)`. -/
theorem card_treeWords (A : Finset α) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {w : Fin (2 * m) → α // (∀ t, w t ∈ A) ∧ IsTree w} =
      catalan m * (#A).descFactorial (m + 1) := by
  have hm2 : 0 < 2 * m := by omega
  let z : Fin (2 * m) := ⟨0, hm2⟩
  have key : ∀ (r : α) (ys : List α), ys.length = 2 * m → ys.getLast? = some r →
      (IsTree (fun t : Fin (2 * m) => (r :: ys).getD t r) ↔ ∃ ds, Run {r} [r] ys ds) := by
    intro r ys hlen hlast
    rw [isTree_iff hm2]
    have h0 : (r :: ys).getD (z : ℕ) r = r := rfl
    simp only [z] at h0
    rw [h0, closed_eq hlen hm2 hlast, treePath_iff_run r ys m hlen]
  have hlenw : ∀ w : Fin (2 * m) → α, ((List.ofFn w).tail ++ [w z]).length = 2 * m := by
    intro w; simp; omega
  have hpath : ∀ w : Fin (2 * m) → α, w z :: ((List.ofFn w).tail ++ [w z]) = List.ofFn w ++ [w z] := by
    intro w; rw [ofFn_eq_cons hm2 w]; rfl
  have hgetD : ∀ (w : Fin (2 * m) → α) (t : Fin (2 * m)),
      (w z :: ((List.ofFn w).tail ++ [w z])).getD t (w z) = w t := by
    intro w t
    rw [hpath, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_left (by simp), List.getElem_ofFn]
  let e : {w : Fin (2 * m) → α // (∀ t, w t ∈ A) ∧ IsTree w} ≃ {q // q ∈ runPairs A m} :=
    { toFun := fun w => ⟨(w.1 z, (List.ofFn w.1).tail ++ [w.1 z]), by
        rw [mem_runPairs]
        refine ⟨w.2.1 z, fun a ha => ?_, ?_⟩
        · rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_tail ha)
            exact w.2.1 t
          · rw [List.mem_singleton.1 ha]; exact w.2.1 z
        · have hT := w.2.2
          rw [isTree_iff hm2, ← hpath] at hT
          obtain ⟨ds, h⟩ := (treePath_iff_run _ _ m (hlenw w.1)).1 hT
          exact ⟨ds, h, (run_length h).symm.trans (hlenw w.1)⟩⟩
      invFun := fun q => ⟨fun t => (q.1.1 :: q.1.2).getD t q.1.1, by
        obtain ⟨hr, hA, ds, h, hlen⟩ := mem_runPairs.1 q.2
        have hys : q.1.2.length = 2 * m := (run_length h).trans hlen
        have hne : q.1.2 ≠ [] := by intro h'; rw [h'] at hys; simp at hys; omega
        obtain ⟨_, hl⟩ := run_getLast h hne
        have hlast : q.1.2.getLast? = some q.1.1 := by
          rw [List.getLast?_eq_some_getLast hne, hl]; rfl
        refine ⟨fun t => ?_, (key _ _ hys hlast).2 ⟨ds, h⟩⟩
        beta_reduce
        rw [List.getD_eq_getElem?_getD]
        cases hget : (q.1.1 :: q.1.2)[(t : ℕ)]? with
        | none => exact hr
        | some a =>
          have := List.mem_of_getElem? hget
          rcases List.mem_cons.1 this with rfl | ha
          · exact hr
          · exact hA a ha⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext t
        exact hgetD w.1 t
      right_inv := fun q => by
        obtain ⟨⟨r, ys⟩, hq⟩ := q
        obtain ⟨hr, hA, ds, h, hlen⟩ := mem_runPairs.1 hq
        have hys : ys.length = 2 * m := (run_length h).trans hlen
        have hne : ys ≠ [] := by intro h'; rw [h'] at hys; simp at hys; omega
        obtain ⟨_, hl⟩ := run_getLast h hne
        have hlast : ys.getLast? = some r := by
          rw [List.getLast?_eq_some_getLast hne, hl]; rfl
        apply Subtype.ext
        have hc := closed_eq hys hm2 hlast
        rw [ofFn_eq_cons hm2] at hc
        simp only [List.cons_append, List.cons.injEq] at hc
        simp only [Prod.mk.injEq]
        exact ⟨hc.1, hc.1 ▸ hc.2⟩ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_runPairs,
    descFactorial_succ']
  ring

end Lightlike.RandomGeometry.TreeWords
