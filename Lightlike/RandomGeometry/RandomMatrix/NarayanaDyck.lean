import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Dyck words by their up-steps at even positions: the Narayana numbers

The number of Dyck words of semilength `k ≥ 1` with exactly `o` up-steps at even positions
(positions `0, 2, 4, …`) is the Narayana number `C(k, o) C(k, o - 1) / k`.

The proof counts the nonnegative prefixes of length `n` by their up-steps at even and at odd
positions, `o` and `v`. By the reflection principle, applied separately to even and odd positions,
their number is `C(⌈n/2⌉, o) C(⌊n/2⌋, v) − C(⌈n/2⌉ − 1, o) C(⌊n/2⌋ + 1, v + 1)`. Here it is proved
by induction on `n`, from the one-step recurrence and Pascal's rule; the reflection appears as the
vanishing of the formula one step below the axis.

* `card_prefixes_even`, `card_prefixes_odd`: the prefix counts;
* `card_dyck_evenUps`: the Narayana count of Dyck words.
-/

open Finset DyckStep

namespace Lightlike.RandomGeometry.NarayanaDyck

/-- The up-steps at even positions of a list of steps, read with a flag `b` that says whether the
current position is even. -/
def evenUps : Bool → List DyckStep → ℕ
  | _, [] => 0
  | b, U :: l => (if b then 1 else 0) + evenUps (!b) l
  | b, D :: l => evenUps (!b) l

lemma evenUps_append (b : Bool) (l : List DyckStep) (s : DyckStep) :
    evenUps b (l ++ [s]) =
      evenUps b l + (if s = U ∧ b = decide (Even l.length) then 1 else 0) := by
  induction l generalizing b with
  | nil =>
    cases s <;> cases b <;> simp [evenUps]
  | cons d l ih =>
    have hpar : (b = decide (Even (d :: l).length)) ↔ ((!b) = decide (Even l.length)) := by
      simp only [List.length_cons, Nat.even_add_one]
      cases b <;> simp
    cases d <;> simp only [List.cons_append, evenUps, ih, hpar]
    ring

lemma evenUps_le (b : Bool) (l : List DyckStep) : evenUps b l ≤ l.count U := by
  induction l generalizing b with
  | nil => simp [evenUps]
  | cons d l ih =>
    have h1 := ih true
    have h2 := ih false
    cases d <;> cases b <;> simp [evenUps] <;> omega

lemma count_U_add_count_D (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp <;> omega

/-- Nonnegative prefixes: no initial segment has more down-steps than up-steps. -/
def Pre (l : List DyckStep) : Prop := ∀ i, (l.take i).count D ≤ (l.take i).count U

lemma take_append_single (l : List DyckStep) (s : DyckStep) (i : ℕ) :
    (l ++ [s]).take i = if i ≤ l.length then l.take i else l ++ [s] := by
  split_ifs with h
  · rw [List.take_append_of_le_length h]
  · rw [List.take_of_length_le (by simp; omega)]

lemma pre_append_U (l : List DyckStep) : Pre (l ++ [U]) ↔ Pre l := by
  constructor
  · intro h i
    by_cases hi : i ≤ l.length
    · have := h i
      rwa [take_append_single, ite_eq_left hi] at this
    · have := h l.length
      rw [take_append_single, ite_eq_left le_rfl, List.take_length] at this
      rwa [List.take_of_length_le (by omega)]
  · intro h i
    rw [take_append_single]
    split_ifs with hi
    · exact h i
    · have := h l.length
      rw [List.take_length] at this
      simp only [List.count_append, List.count_singleton]
      simp
      omega

lemma pre_append_D (l : List DyckStep) :
    Pre (l ++ [D]) ↔ Pre l ∧ l.count D + 1 ≤ l.count U := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ≤ l.length
      · have := h i
        rwa [take_append_single, ite_eq_left hi] at this
      · have := h (l.length + 1)
        rw [take_append_single, ite_eq_right (by omega)] at this
        rw [List.take_of_length_le (by omega)]
        simp only [List.count_append] at this
        simp at this
        omega
    · have := h (l.length + 1)
      rw [take_append_single, ite_eq_right (by omega)] at this
      simp only [List.count_append] at this
      simp at this
      omega
  · rintro ⟨h, hc⟩ i
    rw [take_append_single]
    split_ifs with hi
    · exact h i
    · simp only [List.count_append]
      simp
      omega

open Classical in
/-- All lists of `n` steps. -/
def lists : ℕ → Finset (List DyckStep)
  | 0 => {[]}
  | n + 1 => (lists n).image (· ++ [U]) ∪ (lists n).image (· ++ [D])

lemma length_of_mem_lists {n : ℕ} {l : List DyckStep} (h : l ∈ lists n) : l.length = n := by
  induction n generalizing l with
  | zero => simp [lists] at h; simp [h]
  | succ n ih =>
    simp only [lists, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;> simp [ih hl']

open Classical

/-- The nonnegative prefixes of length `n` with `o` up-steps at even positions and `v` at odd
positions. -/
noncomputable def cnt (n o v : ℕ) : ℕ :=
  #{l ∈ lists n | Pre l ∧ evenUps true l = o ∧ l.count U = o + v}

lemma cnt_eq_zero {n o v : ℕ} (h : 2 * (o + v) < n) : cnt n o v = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro l hl ⟨hp, -, hc⟩
  have h1 := hp l.length
  rw [List.take_length] at h1
  have h2 := count_U_add_count_D l
  have := length_of_mem_lists hl
  omega

/-- The one-step recurrence: a prefix of length `n + 1` ends with an up-step or a down-step. -/
lemma cnt_succ (n o v : ℕ) :
    cnt (n + 1) o v =
      #{l ∈ lists n | Pre l ∧ evenUps true l + (if Even n then 1 else 0) = o ∧
        l.count U + 1 = o + v} +
      (if n + 1 ≤ 2 * (o + v) then cnt n o v else 0) := by
  have hinj : ∀ s : DyckStep, Function.Injective fun l : List DyckStep => l ++ [s] :=
    fun s => List.append_left_injective [s]
  rw [cnt]
  simp only [lists]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj U)]
      congr 1
      apply Finset.filter_congr
      intro l hl
      have hlen := length_of_mem_lists hl
      simp only [pre_append_U, evenUps_append, hlen, List.count_append,
        List.count_singleton]
      simp
    · rw [Finset.filter_image, Finset.card_image_of_injective _ (hinj D)]
      split_ifs with hle
      · rw [cnt]
        congr 1
        apply Finset.filter_congr
        intro l hl
        have hlen := length_of_mem_lists hl
        have h2 := count_U_add_count_D l
        simp only [pre_append_D, evenUps_append, List.count_append,
          List.count_singleton]
        simp
        omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro l hl
        have hlen := length_of_mem_lists hl
        have h2 := count_U_add_count_D l
        simp only [pre_append_D, evenUps_append, List.count_append,
          List.count_singleton]
        simp
        omega
  · rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_filter, Finset.mem_image] at hl hl'
    obtain ⟨⟨a, -, rfl⟩, -⟩ := hl
    obtain ⟨⟨b, -, hb⟩, -⟩ := hl'
    have := congrArg List.getLast? hb
    simp at this

/-- The formula at even length `2m`. -/
def fe : ℕ → ℕ → ℕ → ℤ
  | 0, o, v => if o = 0 ∧ v = 0 then 1 else 0
  | m + 1, o, v => ((m + 1).choose o * (m + 1).choose v : ℕ) - (m.choose o * (m + 2).choose (v + 1) : ℕ)

/-- The formula at odd length `2m + 1`. -/
def fo (m o v : ℕ) : ℤ :=
  ((m + 1).choose o * m.choose v : ℕ) - (m.choose o * (m + 1).choose (v + 1) : ℕ)

/-- The reflection: the formula vanishes one step below the axis. -/
lemma fo_boundary {m o w : ℕ} (h : o + w = m) : fo m o w = 0 := by
  have ho : o ≤ m := by omega
  have h1 : m.choose w = m.choose o := by
    rw [show w = m - o by omega, Nat.choose_symm ho]
  have h2 : (m + 1).choose (w + 1) = (m + 1).choose o := by
    rw [show w + 1 = m + 1 - o by omega, Nat.choose_symm (by omega)]
  rw [fo, h1, h2, mul_comm (m.choose o)]
  simp

lemma fo_eq_fe {m o v : ℕ} (h : m + 1 ≤ o + v) :
    fo m o v = (if 1 ≤ o then fe m (o - 1) v else 0) + fe m o v := by
  cases m with
  | zero =>
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      simp [fo, fe, Nat.choose_succ_succ]
    · rw [ite_eq_left (show 1 ≤ o from ho)]
      rcases Nat.lt_or_ge o 2 with h2 | h2
      · obtain rfl : o = 1 := by omega
        rcases Nat.eq_zero_or_pos v with rfl | hv
        · simp [fo, fe]
        · obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
          simp [fo, fe, Nat.choose_succ_succ]
      · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 2 := ⟨o - 2, by omega⟩
        simp [fo, fe, Nat.choose_succ_succ]
  | succ m =>
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · simp [fo, fe]
    · rw [ite_eq_left (show 1 ≤ o from ho)]
      obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
      simp only [fo, fe, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_mul, Nat.cast_add]
      ring

lemma fe_eq_fo {m o v : ℕ} (h : m + 1 ≤ o + v) :
    fe (m + 1) o v = (if 1 ≤ v then fo m o (v - 1) else 0) + fo m o v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [ite_eq_right (by omega), zero_add]
    have h0 : m.choose o = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [fe, fo, h0]
  · rw [ite_eq_left (show 1 ≤ v from hv)]
    obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    simp only [fo, fe, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_mul, Nat.cast_add]
    ring

lemma cnt_zero (o v : ℕ) : (cnt 0 o v : ℤ) = fe 0 o v := by
  have hP : Pre [] := fun i => by simp
  simp only [cnt, lists, fe]
  rw [Finset.filter_singleton]
  by_cases h : o = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [hP, evenUps]
  · rw [ite_eq_right h]
    split_ifs with h'
    · exfalso
      obtain ⟨-, h1, h2⟩ := h'
      simp only [evenUps, List.count_nil] at h1 h2
      omega
    · simp

lemma cnt_odd (m o v : ℕ) (h : m + 1 ≤ o + v) :
    cnt (2 * m + 1) o v = (if 1 ≤ o then cnt (2 * m) (o - 1) v else 0) + cnt (2 * m) o v := by
  rw [cnt_succ, ite_eq_left (show 2 * m + 1 ≤ 2 * (o + v) by omega),
    ite_eq_left (show Even (2 * m) from even_two_mul m)]
  congr 1
  split_ifs with ho
  · rw [cnt]
    congr 1
    apply Finset.filter_congr
    intro l _
    exact and_congr_right fun _ => by omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro l _ ⟨-, h1, -⟩
    omega

lemma cnt_even (m o v : ℕ) (h : m + 1 ≤ o + v) :
    cnt (2 * m + 2) o v = (if 1 ≤ v then cnt (2 * m + 1) o (v - 1) else 0) + cnt (2 * m + 1) o v := by
  rw [cnt_succ, ite_eq_left (show 2 * m + 1 + 1 ≤ 2 * (o + v) by omega),
    ite_eq_right (show ¬ Even (2 * m + 1) by simp)]
  congr 1
  split_ifs with hv
  · rw [cnt]
    congr 1
    apply Finset.filter_congr
    intro l _
    exact and_congr_right fun _ => by omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro l _ ⟨-, h1, h2⟩
    have := evenUps_le true l
    omega

/-- **The prefix counts**, at even and at odd length. -/
theorem card_prefixes (m : ℕ) :
    (∀ o v, m ≤ o + v → (cnt (2 * m) o v : ℤ) = fe m o v) ∧
      (∀ o v, m + 1 ≤ o + v → (cnt (2 * m + 1) o v : ℤ) = fo m o v) := by
  have step : ∀ m, (∀ o v, m ≤ o + v → (cnt (2 * m) o v : ℤ) = fe m o v) →
      ∀ o v, m + 1 ≤ o + v → (cnt (2 * m + 1) o v : ℤ) = fo m o v := by
    intro m he o v h
    rw [fo_eq_fe h, cnt_odd m o v h]
    push_cast
    rw [he o v (by omega)]
    congr 1
    split_ifs with ho
    · exact he (o - 1) v (by omega)
    · simp
  induction m with
  | zero => exact ⟨fun o v _ => cnt_zero o v, step 0 fun o v _ => cnt_zero o v⟩
  | succ m ih =>
    obtain ⟨-, hodd⟩ := ih
    have heven : ∀ o v, m + 1 ≤ o + v → (cnt (2 * (m + 1)) o v : ℤ) = fe (m + 1) o v := by
      intro o v h
      rw [fe_eq_fo h, show 2 * (m + 1) = 2 * m + 2 by ring, cnt_even m o v h]
      push_cast
      rw [hodd o v h]
      congr 1
      split_ifs with hv
      · rcases Nat.lt_or_ge (o + (v - 1)) (m + 1) with hlt | hge
        · rw [cnt_eq_zero (by omega), fo_boundary (by omega)]
          simp
        · exact hodd o (v - 1) hge
      · simp
    exact ⟨heven, step (m + 1) heven⟩

/-- The Narayana number `N(k, j) = C(k, j) C(k, j - 1) / k`. -/
def narayana (k j : ℕ) : ℕ := k.choose j * k.choose (j - 1) / k

/-- The closed formula at height `0` is the Narayana number `N(k, k + 1 - o)`. -/
lemma fe_closed {k o : ℕ} (hk : 1 ≤ k) (ho : 1 ≤ o) (hok : o ≤ k) :
    fe k o (k - o) = narayana k (k + 1 - o) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = o + d := ⟨k - o, by omega⟩
  have hs1 : (o + d + 1).choose (o + d + 1 - (o + 1)) = (o + d + 1).choose (o + 1) :=
    Nat.choose_symm (by omega)
  have hs2 : (o + d + 2).choose (o + d + 1 - (o + 1) + 1) = (o + d + 2).choose (o + 1) := by
    rw [show o + d + 1 - (o + 1) + 1 = o + d + 2 - (o + 1) by omega, Nat.choose_symm (by omega)]
  have hn1 : (o + d + 1).choose (o + d + 1 + 1 - (o + 1)) = (o + d + 1).choose o := by
    rw [show o + d + 1 + 1 - (o + 1) = o + d + 1 - o by omega, Nat.choose_symm (by omega)]
  have hn2 : (o + d + 1).choose (o + d + 1 + 1 - (o + 1) - 1) = (o + d + 1).choose (o + 1) := by
    rw [show o + d + 1 + 1 - (o + 1) - 1 = o + d + 1 - (o + 1) by omega, Nat.choose_symm (by omega)]
  set A := (o + d + 1).choose (o + 1) with hA
  set B := (o + d).choose (o + 1) with hB
  set C := (o + d + 2).choose (o + 1) with hC
  set C' := (o + d + 1).choose o with hC'
  have r1 : (o + d + 1) * B = d * A := by
    have := Nat.choose_mul_succ_eq (o + d) (o + 1)
    rw [show o + d + 1 - (o + 1) = d by omega] at this
    linarith
  have r2 : (d + 1) * C = (o + d + 2) * A := by
    have := Nat.choose_mul_succ_eq (o + d + 1) (o + 1)
    rw [show o + d + 1 + 1 - (o + 1) = d + 1 by omega] at this
    linarith
  have r3 : A * (o + 1) = C' * (d + 1) := by
    have := Nat.choose_succ_right_eq (o + d + 1) o
    rw [show o + d + 1 - o = d + 1 by omega] at this
    exact this
  have key : ((o + d + 1 : ℕ) : ℤ) * fe (o + d + 1) (o + 1) (o + d + 1 - (o + 1)) = (C' * A : ℕ) := by
    simp only [fe]
    rw [hs1, hs2]
    have e1 : ((o : ℤ) + d + 1) * B = d * A := by exact_mod_cast r1
    have e2 : ((d : ℤ) + 1) * C = ((o : ℤ) + d + 2) * A := by exact_mod_cast r2
    have e3 : (A : ℤ) * ((o : ℤ) + 1) = C' * ((d : ℤ) + 1) := by exact_mod_cast r3
    have hd : ((d : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hd
    push_cast
    linear_combination (-((d : ℤ) + 1) * C) * e1 + (-(d : ℤ) * A) * e2 + (A : ℤ) * e3
  have hdiv : narayana (o + d + 1) (o + d + 1 + 1 - (o + 1)) = C' * A / (o + d + 1) := by
    rw [narayana, hn1, hn2]
  rw [hdiv, Int.natCast_div, ← key, Int.mul_ediv_cancel_left _ (by positivity)]

lemma mem_lists {n : ℕ} {l : List DyckStep} : l ∈ lists n ↔ l.length = n := by
  refine ⟨length_of_mem_lists, fun h => ?_⟩
  induction n generalizing l with
  | zero => simp [lists, List.length_eq_zero_iff.1 h]
  | succ n ih =>
    have hne : l ≠ [] := by rintro rfl; simp at h
    obtain ⟨l', s, rfl⟩ : ∃ l' s, l = l' ++ [s] :=
      ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h
    simp only [lists, Finset.mem_union, Finset.mem_image]
    cases s
    · exact Or.inl ⟨l', ih h, rfl⟩
    · exact Or.inr ⟨l', ih h, rfl⟩

/-- Dyck words of semilength `k` with `o` up-steps at even positions are the nonnegative prefixes
of length `2k` with `o` up-steps at even and `k - o` at odd positions. -/
lemma card_dyck_evenUps_eq_cnt (k o : ℕ) (hok : o ≤ k) :
    #{d : {d : DyckWord // d.semilength = k} | evenUps true d.1.toList = o} = cnt (2 * k) o (k - o) := by
  rw [cnt]
  refine Finset.card_bij (fun d _ => d.1.toList) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨mem_lists.2 ?_, d.1.count_D_le_count_U, hd.2, ?_⟩
    · rw [← DyckWord.two_mul_semilength_eq_length, d.2]
    · have := d.2
      simp only [DyckWord.semilength] at this
      omega
  · intro d _ d' _ h
    exact Subtype.ext (DyckWord.ext h)
  · intro l hl
    rw [Finset.mem_filter, mem_lists] at hl
    obtain ⟨hlen, hpre, he, hc⟩ := hl
    have h2 := count_U_add_count_D l
    refine ⟨⟨⟨l, by omega, hpre⟩, ?_⟩, ?_, rfl⟩
    · simp only [DyckWord.semilength]
      omega
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, he⟩

lemma one_le_evenUps (d : DyckWord) (hd : d ≠ 0) : 1 ≤ evenUps true d.toList := by
  obtain ⟨s, l, hl⟩ : ∃ s l, d.toList = s :: l := List.exists_cons_of_ne_nil (DyckWord.toList_ne_nil.2 hd)
  have hs : s = U := by
    have := d.head_eq_U (DyckWord.toList_ne_nil.2 hd)
    simp only [hl, List.head_cons] at this
    exact this
  rw [hl, hs]
  simp [evenUps]

/-- **The Narayana count**: for `1 ≤ o ≤ k`, the Dyck words of semilength `k` with `o` up-steps at
even positions number `N(k, k + 1 - o)`. -/
theorem card_dyck_evenUps {k o : ℕ} (hk : 1 ≤ k) (ho : 1 ≤ o) (hok : o ≤ k) :
    #{d : {d : DyckWord // d.semilength = k} | evenUps true d.1.toList = o} =
      narayana k (k + 1 - o) := by
  rw [card_dyck_evenUps_eq_cnt k o hok]
  have h := (card_prefixes k).1 o (k - o) (by omega)
  rw [fe_closed hk ho hok] at h
  exact_mod_cast h

/-- **Summing over Dyck words** by their up-steps at even positions. -/
theorem sum_dyck_evenUps {R : Type*} [AddCommMonoid R] {k : ℕ} (hk : 1 ≤ k) (f : ℕ → R) :
    ∑ d : {d : DyckWord // d.semilength = k}, f (evenUps true d.1.toList) =
      ∑ o ∈ Finset.Icc 1 k, narayana k (k + 1 - o) • f o := by
  have hmaps : ∀ d ∈ (Finset.univ : Finset {d : DyckWord // d.semilength = k}),
      evenUps true d.1.toList ∈ Finset.Icc 1 k := by
    intro d _
    have hne : d.1 ≠ 0 := by
      intro h0
      have := d.2
      rw [h0, DyckWord.semilength_zero] at this
      omega
    refine Finset.mem_Icc.2 ⟨one_le_evenUps d.1 hne, ?_⟩
    have := evenUps_le true d.1.toList
    have h2 := d.2
    simp only [DyckWord.semilength] at h2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [Finset.mem_Icc] at ho
  rw [Finset.sum_congr rfl (g := fun _ => f o) (fun d hd => by rw [(Finset.mem_filter.1 hd).2]),
    Finset.sum_const, card_dyck_evenUps hk ho.1 ho.2]

end Lightlike.RandomGeometry.NarayanaDyck
