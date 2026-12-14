import Lightlike.RandomGeometry.RandomMatrix.TreeWords
import Lightlike.RandomGeometry.RandomMatrix.NarayanaDyck

/-!
# Tree words alternating between two alphabets

A closed word of length `2m` whose letters at even positions lie in a finite set `R` and at odd
positions in a disjoint finite set `C` (the row and column indices of a Wishart matrix). The tree words
among them correspond to the depth-first runs of `TreeWords` that push a letter of `C` at the
up-steps in even positions and a letter of `R` at the others. The runs of one Dyck word `d` are counted by
`|R| (|R| - 1) ⋯` and `|C| (|C| - 1) ⋯`, with `evenUps d` letters of `C`. Summed over Dyck words with
the Narayana count:

`#{alternating tree words} = Σ_{o=1}^{m} N(m, m + 1 - o) · |R|^{(m + 1 - o)} · |C|^{(o)}`

(falling factorials).

* `runsC`, `mem_runsC`, `card_runsC`: the runs with alternating alphabets;
* `card_altTreeWords`: the count.
-/

open Finset DyckStep
open Lightlike.RandomGeometry.NarayanaDyck

namespace Lightlike.RandomGeometry.TreeWords

variable {α : Type*} [DecidableEq α]

/-- A list whose letters alternate between `P` (first) and `Q`. -/
def AltW (P Q : Finset α) : List α → Prop
  | [] => True
  | y :: ys => y ∈ P ∧ AltW Q P ys

omit [DecidableEq α] in
lemma altW_iff (P Q : Finset α) (ys : List α) :
    AltW P Q ys ↔ ∀ j (h : j < ys.length), ys[j] ∈ if Even j then P else Q := by
  induction ys generalizing P Q with
  | nil => simp [AltW]
  | cons y ys ih =>
    simp only [AltW, ih, List.length_cons]
    constructor
    · rintro ⟨hy, hys⟩ j hj
      cases j with
      | zero => simpa using hy
      | succ j =>
        have := hys j (by omega)
        simp only [List.getElem_cons_succ, Nat.even_add_one]
        split_ifs at this ⊢ <;> exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      simp only [List.getElem_cons_succ, Nat.even_add_one] at this
      split_ifs at this ⊢ <;> exact this

/-- **The runs with alternating alphabets**: at an up-step the new letter is taken from `P`, and the
two alphabets swap at every step. -/
def runsC : Finset α → Finset α → Finset α → List α → List DyckStep → Finset (List α)
  | _, _, _, st, [] => if st.length = 1 then {[]} else ∅
  | _, _, _, [], _ :: _ => ∅
  | P, Q, S, x :: st, U :: ds =>
    (P \ S).biUnion fun y => (runsC Q P (insert y S) (y :: x :: st) ds).image (List.cons y)
  | _, _, _, [_], D :: _ => ∅
  | P, Q, S, _ :: z :: st, D :: ds =>
    if z ∈ P then (runsC Q P S (z :: st) ds).image (List.cons z) else ∅

lemma mem_runsC {P Q S : Finset α} {st : List α} {ds : List DyckStep} {ys : List α} :
    ys ∈ runsC P Q S st ds ↔ AltW P Q ys ∧ Run S st ys ds := by
  induction ds generalizing P Q S st ys with
  | nil =>
    cases ys with
    | nil => simp only [runsC, Run, AltW]; split_ifs with h <;> simp [h]
    | cons y ys => simp only [runsC, Run]; split_ifs <;> simp
  | cons d ds ih =>
    cases d with
    | U =>
      rcases st with _ | ⟨x, st⟩
      · cases ys <;> simp [runsC, Run]
      cases ys with
      | nil => simp [runsC, Run]
      | cons y ys =>
        simp only [runsC, Run, AltW, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨y', ⟨hyP, hyS⟩, ys', hys', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 heq
          rw [ih] at hys'
          exact ⟨⟨hyP, hys'.1⟩, hyS, hys'.2⟩
        · rintro ⟨⟨hyP, hA⟩, hyS, hrun⟩
          exact ⟨y, ⟨hyP, hyS⟩, ys, ih.2 ⟨hA, hrun⟩, rfl⟩
    | D =>
      rcases st with _ | ⟨x, _ | ⟨z, st⟩⟩
      · cases ys <;> simp [runsC, Run]
      · cases ys <;> simp [runsC, Run]
      cases ys with
      | nil => simp only [runsC, Run, and_false, iff_false]; split_ifs <;> simp
      | cons y ys =>
        simp only [runsC, Run, AltW]
        split_ifs with hz
        · simp only [Finset.mem_image]
          constructor
          · rintro ⟨ys', hys', heq⟩
            obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 heq
            rw [ih] at hys'
            exact ⟨⟨hz, hys'.1⟩, rfl, hys'.2⟩
          · rintro ⟨⟨-, hA⟩, rfl, hrun⟩
            exact ⟨ys, ih.2 ⟨hA, hrun⟩, rfl⟩
        · simp only [Finset.notMem_empty, false_iff]
          rintro ⟨⟨hy, -⟩, rfl, -⟩
          exact hz hy

lemma evenUps_add (l : List DyckStep) : evenUps true l + evenUps false l = l.count U := by
  induction l with
  | nil => simp [evenUps]
  | cons s l ih => cases s <;> simp [evenUps] <;> omega

/-- **The number of alternating runs** of a Dyck path: falling factorials of the letters left in
each alphabet, with the up-steps at even offsets taking letters of `P`. -/
lemma card_runsC {P Q S : Finset α} {st : List α} {ds : List DyckStep} (hPQ : Disjoint P Q)
    (hst : st ≠ []) (halt : AltW Q P st) (hb : Bal (st.length - 1) ds) :
    #(runsC P Q S st ds) = (#P - #(S ∩ P)).descFactorial (evenUps true ds) *
      (#Q - #(S ∩ Q)).descFactorial (evenUps false ds) := by
  induction ds generalizing P Q S st with
  | nil =>
    rw [bal_nil] at hb
    have : st.length = 1 := by have := List.length_pos_iff.2 hst; omega
    simp [runsC, this, evenUps]
  | cons d ds ih =>
    cases d with
    | U =>
      rcases st with _ | ⟨x, st⟩
      · exact absurd rfl hst
      rw [bal_cons_U] at hb
      simp only [runsC, evenUps, ↓reduceIte, Bool.not_true, Bool.false_eq_true, zero_add]
      rw [card_biUnion]
      · have hterm : ∀ y ∈ P \ S, #((runsC Q P (insert y S) (y :: x :: st) ds).image (List.cons y)) =
            (#Q - #(S ∩ Q)).descFactorial (evenUps true ds) *
              (#P - #(S ∩ P) - 1).descFactorial (evenUps false ds) := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          have hyQ : y ∉ Q := Finset.disjoint_left.1 hPQ hy.1
          have halt' : AltW P Q (y :: x :: st) := ⟨hy.1, halt⟩
          rw [card_image_of_injective _ (List.cons_injective), ih hPQ.symm (List.cons_ne_nil _ _)
            halt' (by simpa using hb), Finset.insert_inter_of_notMem hyQ,
            Finset.insert_inter_of_mem hy.1,
            Finset.card_insert_of_notMem (fun h => hy.2 (Finset.mem_inter.1 h).1)]
          congr 2
        rw [sum_congr rfl hterm, sum_const, Finset.card_sdiff, smul_eq_mul, add_comm 1, descFactorial_succ', Bool.not_false]
        ring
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
      obtain ⟨-, hz, halt'⟩ : x ∈ Q ∧ z ∈ P ∧ AltW Q P st := halt
      simp only [runsC, evenUps, ite_eq_left hz, Bool.not_true, Bool.not_false]
      rw [card_image_of_injective _ (List.cons_injective), ih hPQ.symm (List.cons_ne_nil _ _)
        ⟨hz, halt'⟩ (by simpa using hb.2), mul_comm]

omit [DecidableEq α] in
lemma altW_closed {m : ℕ} (R C : Finset α) (hm : 0 < 2 * m) (w : Fin (2 * m) → α) :
    AltW R C (List.ofFn w ++ [w ⟨0, hm⟩]) ↔ ∀ t : Fin (2 * m), w t ∈ if Even (t : ℕ) then R else C := by
  rw [altW_iff]
  constructor
  · intro h t
    have := h t (by simp)
    rwa [List.getElem_append_left (by simp), List.getElem_ofFn] at this
  · intro h j hj
    simp only [List.length_append, List.length_ofFn, List.length_singleton] at hj
    by_cases hj' : j < 2 * m
    · rw [List.getElem_append_left (by simpa using hj'), List.getElem_ofFn]
      exact h ⟨j, hj'⟩
    · obtain rfl : j = 2 * m := by omega
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      have := h ⟨0, hm⟩
      simpa using this

/-- The closed alternating paths `r :: ys` that are runs of a Dyck word of semilength `m`. -/
def runPairsC (R C : Finset α) (m : ℕ) : Finset (α × List α) :=
  R.biUnion fun r => (univ : Finset {d : DyckWord // d.semilength = m}).biUnion fun d =>
    (runsC C R {r} [r] d.1.toList).image (Prod.mk r)

lemma mem_runPairsC {R C : Finset α} {m : ℕ} {q : α × List α} :
    q ∈ runPairsC R C m ↔ q.1 ∈ R ∧ AltW C R q.2 ∧
      ∃ ds, Run {q.1} [q.1] q.2 ds ∧ ds.length = 2 * m := by
  obtain ⟨r, ys⟩ := q
  simp only [runPairsC, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr, d, ys', hys, rfl, rfl⟩
    rw [mem_runsC] at hys
    refine ⟨hr, hys.1, d.1.toList, hys.2, ?_⟩
    have := count_U_add_count_D d.1.toList
    have h1 := d.1.count_U_eq_count_D
    have h2 : d.1.semilength = m := d.2
    simp only [DyckWord.semilength] at h2
    omega
  · rintro ⟨hr, hA, ds, h, hlen⟩
    obtain ⟨d, hd, hdm⟩ := dyck_of_run h hlen
    refine ⟨r, hr, ⟨d, hdm⟩, ys, ?_, rfl, rfl⟩
    rw [mem_runsC, hd]
    exact ⟨hA, h⟩

lemma card_runPairsC {R C : Finset α} (hRC : Disjoint R C) (m : ℕ) :
    #(runPairsC R C m) = #R * ∑ d : {d : DyckWord // d.semilength = m},
      (#C).descFactorial (evenUps true d.1.toList) *
        (#R - 1).descFactorial (evenUps false d.1.toList) := by
  unfold runPairsC
  rw [card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => ∑ d : {d : DyckWord // d.semilength = m},
      (#C).descFactorial (evenUps true d.1.toList) *
        (#R - 1).descFactorial (evenUps false d.1.toList)), sum_const, smul_eq_mul]
    intro r hr
    rw [card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hb : Bal ([r].length - 1) d.1.toList := by
        simp only [List.length_singleton, Nat.sub_self, Bal, add_zero]
        exact ⟨d.1.count_D_le_count_U, d.1.count_U_eq_count_D⟩
      have hrC : r ∉ C := Finset.disjoint_left.1 hRC hr
      rw [card_image_of_injective _ (Prod.mk_right_injective r),
        card_runsC hRC.symm (List.cons_ne_nil _ _) (show AltW R C [r] from ⟨hr, trivial⟩) hb,
        Finset.singleton_inter_of_notMem hrC, Finset.singleton_inter_of_mem hr, card_empty,
        card_singleton, Nat.sub_zero]
    · intro d _ d' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨ys, hys, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨ys', hys', hq''⟩ := Finset.mem_image.1 hq'
      obtain rfl : ys' = ys := (Prod.mk.inj hq'').2
      rw [mem_runsC] at hys hys'
      exact hne (Subtype.ext (DyckWord.ext (run_det hys.2 hys'.2 (by simp))))
  · intro r _ r' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_biUnion, Finset.mem_image] at hq hq'
    obtain ⟨_, -, _, -, rfl⟩ := hq
    obtain ⟨_, -, _, -, h⟩ := hq'
    exact hne (Prod.mk.inj h).1.symm

/-- **The number of alternating tree words** of length `2m`, letters at even positions in `R` and
at odd positions in `C` (disjoint):
`Σ_{o=1}^{m} N(m, m + 1 - o) · |R|^{(m + 1 - o)} · |C|^{(o)}` (falling factorials). -/
theorem card_altTreeWords (R C : Finset α) (hRC : Disjoint R C) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {w : Fin (2 * m) → α //
        (∀ t : Fin (2 * m), w t ∈ if Even (t : ℕ) then R else C) ∧ IsTree w} =
      ∑ o ∈ Finset.Icc 1 m,
        narayana m (m + 1 - o) * ((#R).descFactorial (m + 1 - o) * (#C).descFactorial o) := by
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
  let e : {w : Fin (2 * m) → α //
      (∀ t : Fin (2 * m), w t ∈ if Even (t : ℕ) then R else C) ∧ IsTree w} ≃
      {q // q ∈ runPairsC R C m} :=
    { toFun := fun w => ⟨(w.1 z, (List.ofFn w.1).tail ++ [w.1 z]), by
        rw [mem_runPairsC]
        have hA : AltW R C (w.1 z :: ((List.ofFn w.1).tail ++ [w.1 z])) := by
          rw [hpath]; exact (altW_closed R C hm2 w.1).2 w.2.1
        obtain ⟨hA1, hA2⟩ := hA
        refine ⟨hA1, hA2, ?_⟩
        have hT := w.2.2
        rw [isTree_iff hm2, ← hpath] at hT
        obtain ⟨ds, h⟩ := (treePath_iff_run _ _ m (hlenw w.1)).1 hT
        exact ⟨ds, h, (run_length h).symm.trans (hlenw w.1)⟩⟩
      invFun := fun q => ⟨fun t => (q.1.1 :: q.1.2).getD t q.1.1, by
        obtain ⟨hr, hA, ds, h, hlen⟩ := mem_runPairsC.1 q.2
        have hys : q.1.2.length = 2 * m := (run_length h).trans hlen
        have hne : q.1.2 ≠ [] := by intro h'; rw [h'] at hys; simp at hys; omega
        obtain ⟨_, hl⟩ := run_getLast h hne
        have hlast : q.1.2.getLast? = some q.1.1 := by
          rw [List.getLast?_eq_some_getLast hne, hl]; rfl
        refine ⟨?_, (key _ _ hys hlast).2 ⟨ds, h⟩⟩
        have hA' : AltW R C (q.1.1 :: q.1.2) := ⟨hr, hA⟩
        rw [← closed_eq hys hm2 hlast] at hA'
        exact (altW_closed R C hm2 _).1 hA'⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext t
        exact hgetD w.1 t
      right_inv := fun q => by
        obtain ⟨⟨r, ys⟩, hq⟩ := q
        obtain ⟨hr, hA, ds, h, hlen⟩ := mem_runPairsC.1 hq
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
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_runPairsC hRC,
    Finset.mul_sum]
  have hterm : ∀ d : {d : DyckWord // d.semilength = m},
      #R * ((#C).descFactorial (evenUps true d.1.toList) *
        (#R - 1).descFactorial (evenUps false d.1.toList)) =
      (#R).descFactorial (m + 1 - evenUps true d.1.toList) *
        (#C).descFactorial (evenUps true d.1.toList) := by
    intro d
    have h1 := evenUps_add d.1.toList
    have h2 := evenUps_le true d.1.toList
    have h3 : d.1.toList.count U = m := d.2
    rw [show m + 1 - evenUps true d.1.toList = evenUps false d.1.toList + 1 by omega,
      descFactorial_succ']
    ring
  rw [Finset.sum_congr rfl fun d _ => hterm d,
    sum_dyck_evenUps hm (fun o => (#R).descFactorial (m + 1 - o) * (#C).descFactorial o)]
  simp only [smul_eq_mul]

end Lightlike.RandomGeometry.TreeWords
