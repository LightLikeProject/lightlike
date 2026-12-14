import Mathlib
import Lightlike.TemperleyLieb.StrandWord
import Lightlike.TemperleyLieb.EdgeComponents

/-!
# The loops of a closed strand word are the components of its strand graph

The strand graph of a strand word has one vertex per generator (indexed in the order of application) and, for each
cap, an edge to the cup that made each of its two strands. Every vertex of a closed word then has degree two, and
its components are its closed loops.

`gRun` runs the word on the strands: it records, for each open strand, the cup that made it (`StrandState.at`), and
adds the two edges of each cap. The cup list of `sRun` describes which open strands lie on one open path
(`partner`). The invariant (`gRun_inv`) says that two open strands are connected in the graph exactly when they
are partners, and that the number of components is the number of loops closed, plus the open paths, plus the
generators still to come. For a closed word this gives `ncomp_eq_loops`: the number of components of the strand
graph is the number of loops of `sRun`, so the closed value is `loopVal q` to that power
(`closedVal_sWordEval_eq_pow_ncomp`). The count is a cardinality of a quotient, so it is invariant under any
relabelling of the vertices that keeps the edges.

Beyond QU2: any isotopy-invariance argument for Temperley–Lieb or spin networks can compare loop counts through this graph.
-/

namespace Lightlike.TemperleyLieb

open Relation

/-! ### Shifts of positions -/

/-- The position `i` of a frame with two strands removed at `p`, read in the frame before the removal. -/
def liftPos (p i : ℕ) : ℕ := if i < p then i else i + 2

/-- The inverse of `liftPos` off the two removed positions. -/
def unliftPos (p x : ℕ) : ℕ := if x < p then x else x - 2

/-! ### The open paths of a cup state -/

/-- The cup list of a state is valid when each cup is made within the strands already present. -/
def CupsValid : List ℕ → Prop
  | [] => True
  | c :: cs => c ≤ 2 * cs.length ∧ CupsValid cs

/-- The partner of an open strand: the other open end of its path, for the state of the cup list `cs`. -/
def partner : List ℕ → ℕ → ℕ
  | [], i => i
  | c :: cs, i => if i = c then c + 1 else if i = c + 1 then c else liftPos c (partner cs (unliftPos c i))

/-- `liftPos p` avoids the two removed positions. -/
lemma liftPos_ne (p z : ℕ) : liftPos p z ≠ p ∧ liftPos p z ≠ p + 1 := by
  unfold liftPos; split_ifs <;> omega

/-- `unliftPos p` undoes `liftPos p`. -/
lemma unliftPos_liftPos (p z : ℕ) : unliftPos p (liftPos p z) = z := by
  unfold liftPos unliftPos; split_ifs <;> omega

/-- The partner in the state with one more cup, off that cup. -/
lemma partner_cons_of {c i : ℕ} (cs : List ℕ) (h1 : i ≠ c) (h2 : i ≠ c + 1) :
    partner (c :: cs) i = liftPos c (partner cs (unliftPos c i)) := by
  simp [partner, h1, h2]

/-- The new cup's left end is partnered with its right end. -/
lemma partner_cons_self (c : ℕ) (cs : List ℕ) : partner (c :: cs) c = c + 1 := by simp [partner]

/-- The new cup's right end is partnered with its left end. -/
lemma partner_cons_succ (c : ℕ) (cs : List ℕ) : partner (c :: cs) (c + 1) = c := by simp [partner]

/-- Partners stay within the open strands. -/
theorem partner_lt : ∀ {cs : List ℕ}, CupsValid cs → ∀ {x}, x < 2 * cs.length → partner cs x < 2 * cs.length
  | [], _, _, hx => by simp at hx
  | c :: cs, ⟨hc, hv⟩, x, hx => by
    simp only [List.length_cons] at hx ⊢
    simp only [partner]
    split_ifs with h1 h2
    · omega
    · omega
    · have hu : unliftPos c x < 2 * cs.length := by unfold unliftPos; split_ifs <;> omega
      have := partner_lt hv hu
      unfold liftPos; split_ifs <;> omega

/-- No open strand is its own partner. -/
theorem partner_ne : ∀ {cs : List ℕ}, CupsValid cs → ∀ {x}, x < 2 * cs.length → partner cs x ≠ x
  | [], _, _, hx => by simp at hx
  | c :: cs, ⟨hc, hv⟩, x, hx => by
    simp only [List.length_cons] at hx
    simp only [partner]
    split_ifs with h1 h2
    · omega
    · omega
    · have hu : unliftPos c x < 2 * cs.length := by unfold unliftPos; split_ifs <;> omega
      have := partner_ne hv hu
      unfold liftPos unliftPos at *; split_ifs at * <;> omega

/-- Partnering is an involution. -/
theorem partner_partner : ∀ {cs : List ℕ}, CupsValid cs → ∀ {x}, x < 2 * cs.length →
    partner cs (partner cs x) = x
  | [], _, _, hx => by simp at hx
  | c :: cs, ⟨hc, hv⟩, x, hx => by
    simp only [List.length_cons] at hx
    by_cases h1 : x = c
    · subst h1; simp [partner]
    by_cases h2 : x = c + 1
    · subst h2; simp [partner]
    have hu : unliftPos c x < 2 * cs.length := by unfold unliftPos; split_ifs <;> omega
    set y := partner cs (unliftPos c x) with hy
    have hyy := partner_partner hv hu
    have hyl := partner_lt hv hu
    have hp : partner (c :: cs) x = liftPos c y := by simp [partner, h1, h2, hy]
    rw [hp]
    have hl1 : liftPos c y ≠ c := by unfold liftPos; split_ifs <;> omega
    have hl2 : liftPos c y ≠ c + 1 := by unfold liftPos; split_ifs <;> omega
    have hul : unliftPos c (liftPos c y) = y := by unfold liftPos unliftPos; split_ifs <;> omega
    rw [partner_cons_of cs hl1 hl2, hul, hyy]
    unfold liftPos unliftPos; split_ifs <;> omega

/-! ### A cap against the cup state -/

/-- The partner function after a cap at `p` and `p + 1`: the two ends joined. -/
def splice (f : ℕ → ℕ) (p x : ℕ) : ℕ := if f x = p then f (p + 1) else if f x = p + 1 then f p else f x

/-- A cap within the open strands always meets a cup. -/
theorem capThrough_isSome : ∀ {cs : List ℕ} {p : ℕ}, CupsValid cs → p + 1 < 2 * cs.length →
    ∃ e cs', capThrough p cs = some (e, cs')
  | [], _, _, hp => by simp at hp
  | c :: cs, p, ⟨hc, hv⟩, hp => by
    simp only [List.length_cons] at hp
    unfold capThrough
    by_cases h1 : p = c
    · exact ⟨1, cs, by simp [h1]⟩
    by_cases h2 : p + 1 = c ∨ p = c + 1
    · exact ⟨0, cs, by simp [h1, h2]⟩
    by_cases h3 : p + 2 ≤ c
    · obtain ⟨e, cs', h⟩ := capThrough_isSome (p := p) hv (by omega)
      exact ⟨e, (c - 2) :: cs', by simp [h1, h2, h3, h]⟩
    · obtain ⟨e, cs', h⟩ := capThrough_isSome (p := p - 2) hv (by omega)
      exact ⟨e, c :: cs', by simp [h1, h2, h3, h]⟩

/-- Below the shift point, `liftPos` is the identity on values. -/
lemma liftPos_eq_iff_of_lt {c x z : ℕ} (h : x < c) : liftPos c z = x ↔ z = x := by
  unfold liftPos; split_ifs <;> omega

/-- Above the shift point, `liftPos` adds two to values. -/
lemma liftPos_eq_iff_of_ge {c x z : ℕ} (h : c + 2 ≤ x) : liftPos c z = x ↔ z = x - 2 := by
  unfold liftPos; split_ifs <;> omega

/-- A cup far to the right of a cap: the two shifts commute off the cap's positions. -/
lemma liftPos_unliftPos_far_right {p c z : ℕ} (hpc : p + 2 ≤ c) (h0 : z ≠ p) (h1 : z ≠ p + 1) :
    liftPos (c - 2) (unliftPos p z) = unliftPos p (liftPos c z) := by
  unfold liftPos unliftPos; split_ifs <;> omega

/-- A cup far to the left of a cap: the two shifts commute off the cap's positions. -/
lemma liftPos_unliftPos_far_left {p c z : ℕ} (hcp : c + 2 ≤ p) (h0 : z ≠ p - 2) (h1 : z ≠ p - 2 + 1) :
    liftPos c (unliftPos (p - 2) z) = unliftPos p (liftPos c z) := by
  unfold liftPos unliftPos; split_ifs <;> omega

set_option maxHeartbeats 1000000 in
/-- **The cap step on partners**: the cup list after a cap at `p` is valid and one shorter; the cap closes a loop
exactly when `p` and `p + 1` are partners; and the new partners are the old ones with the two ends joined. -/
theorem capThrough_spec : ∀ {cs : List ℕ} {p e : ℕ} {cs' : List ℕ}, CupsValid cs → p + 1 < 2 * cs.length →
    capThrough p cs = some (e, cs') →
      CupsValid cs' ∧ cs'.length + 1 = cs.length ∧ (e = 1 ↔ partner cs p = p + 1) ∧ e ≤ 1 ∧
        ∀ i, i < 2 * cs'.length → partner cs' i = unliftPos p (splice (partner cs) p (liftPos p i))
  | [], _, _, _, _, hp, _ => by simp at hp
  | c :: cs, p, e, cs', ⟨hc, hv⟩, hp, h => by
    simp only [List.length_cons] at hp ⊢
    unfold capThrough at h
    by_cases h1 : p = c
    · simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst h1
      refine ⟨hv, rfl, by simp [partner], le_rfl, fun i hi => ?_⟩
      obtain ⟨hn1, hn2⟩ := liftPos_ne p i
      have hPa : partner (p :: cs) (liftPos p i) = liftPos p (partner cs i) := by
        rw [partner_cons_of cs hn1 hn2, unliftPos_liftPos]
      obtain ⟨hm1, hm2⟩ := liftPos_ne p (partner cs i)
      simp only [splice, hPa, hm1, hm2, ite_false, unliftPos_liftPos]
    by_cases h2 : p + 1 = c ∨ p = c + 1
    · simp only [h1, h2, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases h2 with h2 | h2
      · -- the cap at `p` and the cup at `p + 1` form a zigzag
        subst h2
        have hpp : p < 2 * cs.length := by omega
        have z0l := partner_lt hv hpp
        have z0n := partner_ne hv hpp
        have hP0 : partner ((p + 1) :: cs) p = liftPos (p + 1) (partner cs p) := by
          rw [partner_cons_of cs (by omega) (by omega)]
          congr 2; unfold unliftPos; split_ifs <;> omega
        have hP1 : partner ((p + 1) :: cs) (p + 1) = p + 2 := partner_cons_self _ _
        refine ⟨hv, rfl, ?_, by omega, fun i hi => ?_⟩
        · constructor
          · intro h; omega
          · intro h; rw [hP0] at h; unfold liftPos at h; split_ifs at h <;> omega
        · by_cases hip : i = p
          · subst hip
            have hl : liftPos i i = i + 1 + 1 := by unfold liftPos; split_ifs <;> omega
            simp only [splice, hl, partner_cons_succ, show ¬ i + 1 = i by omega, ite_false, ite_true, hP0]
            unfold liftPos unliftPos; split_ifs <;> omega
          · have hl1 : liftPos p i ≠ p + 1 := (liftPos_ne p i).2
            have hl2 : liftPos p i ≠ p + 1 + 1 := by unfold liftPos; split_ifs <;> omega
            have hu : unliftPos (p + 1) (liftPos p i) = i := by unfold liftPos unliftPos; split_ifs <;> omega
            have hPa : partner ((p + 1) :: cs) (liftPos p i) = liftPos (p + 1) (partner cs i) := by
              rw [partner_cons_of cs hl1 hl2, hu]
            have zal := partner_lt hv hi
            have zan := partner_ne hv hi
            simp only [splice, hPa, hP0, hP1]
            generalize partner cs i = za at *
            generalize partner cs p = z0 at *
            unfold liftPos unliftPos; split_ifs <;> omega
      · -- the cup at `p - 1` and the cap at `p` form a zigzag
        subst h2
        have hcc : c < 2 * cs.length := by omega
        have z1l := partner_lt hv hcc
        have z1n := partner_ne hv hcc
        have hP0 : partner (c :: cs) (c + 1) = c := partner_cons_succ _ _
        have hP1 : partner (c :: cs) (c + 1 + 1) = liftPos c (partner cs c) := by
          rw [partner_cons_of cs (by omega) (by omega)]
          congr 2; unfold unliftPos; split_ifs <;> omega
        refine ⟨hv, rfl, ?_, by omega, fun i hi => ?_⟩
        · constructor
          · intro h; omega
          · intro h; rw [hP0] at h; omega
        · by_cases hic : i = c
          · subst hic
            have hl : liftPos (i + 1) i = i := by unfold liftPos; split_ifs <;> omega
            simp only [splice, hl, partner_cons_self, ite_true, hP1]
            unfold liftPos unliftPos; split_ifs <;> omega
          · have hl1 : liftPos (c + 1) i ≠ c := by unfold liftPos; split_ifs <;> omega
            have hl2 : liftPos (c + 1) i ≠ c + 1 := (liftPos_ne (c + 1) i).1
            have hu : unliftPos c (liftPos (c + 1) i) = i := by
              unfold liftPos unliftPos; split_ifs <;> omega
            have hPa : partner (c :: cs) (liftPos (c + 1) i) = liftPos c (partner cs i) := by
              rw [partner_cons_of cs hl1 hl2, hu]
            have zal := partner_lt hv hi
            have zan := partner_ne hv hi
            simp only [splice, hPa, hP0, hP1]
            generalize partner cs i = za at *
            generalize partner cs c = z1 at *
            unfold liftPos unliftPos; split_ifs <;> omega
    by_cases h3 : p + 2 ≤ c
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_left_of_eq_true _ _ (eq_true h3), Option.map_eq_some_iff] at h
      obtain ⟨⟨e', cs''⟩, hr, hre⟩ := h
      simp only [Prod.mk.injEq] at hre
      obtain ⟨rfl, rfl⟩ := hre
      obtain ⟨hv', hlen, he, hle, hpart⟩ := capThrough_spec hv (by omega) hr
      have hpp : p < 2 * cs.length := by omega
      have hpp1 : p + 1 < 2 * cs.length := by omega
      have y0 := partner_lt hv hpp
      have y0ne := partner_ne hv hpp
      have y0y := partner_partner hv hpp
      have y1 := partner_lt hv hpp1
      have y1ne := partner_ne hv hpp1
      have y1y := partner_partner hv hpp1
      have hP0 : partner (c :: cs) p = liftPos c (partner cs p) := by
        rw [partner_cons_of cs (by omega) (by omega)]
        congr 2; unfold unliftPos; split_ifs <;> omega
      have hP1 : partner (c :: cs) (p + 1) = liftPos c (partner cs (p + 1)) := by
        rw [partner_cons_of cs (by omega) (by omega)]
        congr 2; unfold unliftPos; split_ifs <;> omega
      refine ⟨⟨by omega, hv'⟩, by simp only [List.length_cons]; omega, ?_, hle, fun i hi => ?_⟩
      · rw [he, hP0]
        unfold liftPos; split_ifs <;> omega
      · simp only [List.length_cons] at hi
        by_cases hi1 : i = c - 2
        · subst hi1
          have hl : liftPos p (c - 2) = c := by unfold liftPos; split_ifs <;> omega
          have hc2 : c - 2 + 1 = c - 1 := by omega
          rw [partner_cons_self, hl]
          simp only [splice, partner_cons_self, show ¬ c + 1 = p by omega, show ¬ c + 1 = p + 1 by omega,
            ite_false]
          unfold unliftPos; split_ifs <;> omega
        by_cases hi2 : i = c - 2 + 1
        · subst hi2
          have hl : liftPos p (c - 2 + 1) = c + 1 := by unfold liftPos; split_ifs <;> omega
          rw [partner_cons_succ, hl]
          simp only [splice, partner_cons_succ, show ¬ c = p by omega, show ¬ c = p + 1 by omega, ite_false]
          unfold unliftPos; split_ifs <;> omega
        have hua : unliftPos (c - 2) i < 2 * cs''.length := by unfold unliftPos; split_ifs <;> omega
        have hrec := hpart _ hua
        have ha : unliftPos c (liftPos p i) = liftPos p (unliftPos (c - 2) i) := by
          unfold liftPos unliftPos; split_ifs <;> omega
        have hla : liftPos p (unliftPos (c - 2) i) < 2 * cs.length := by
          unfold liftPos unliftPos; split_ifs <;> omega
        obtain ⟨hap, hap1⟩ := liftPos_ne p (unliftPos (c - 2) i)
        have ya := partner_lt hv hla
        have yane := partner_ne hv hla
        have yay := partner_partner hv hla
        have hli1 : liftPos p i ≠ c := by unfold liftPos; split_ifs <;> omega
        have hli2 : liftPos p i ≠ c + 1 := by unfold liftPos; split_ifs <;> omega
        have hPa : partner (c :: cs) (liftPos p i) = liftPos c (partner cs (liftPos p (unliftPos (c - 2) i))) := by
          rw [partner_cons_of cs hli1 hli2, ha]
        rw [partner_cons_of cs'' hi1 hi2, hrec]
        simp only [splice, hPa, hP0, hP1]
        generalize liftPos p (unliftPos (c - 2) i) = a at *
        generalize hya : partner cs a = za at *
        generalize hy0 : partner cs p = z0 at *
        generalize hy1 : partner cs (p + 1) = z1 at *
        have i1 : za = p → z0 = a := fun h => by rw [h] at yay; rw [hy0] at yay; exact yay
        have i2 : za = p + 1 → z1 = a := fun h => by rw [h] at yay; rw [hy1] at yay; exact yay
        have i3 : z1 = p → z0 = p + 1 := fun h => by rw [h] at y1y; rw [hy0] at y1y; exact y1y
        have i4 : z0 = p + 1 → z1 = p := fun h => by rw [h] at y0y; rw [hy1] at y0y; exact y0y
        have e0 : liftPos c za = p ↔ za = p := liftPos_eq_iff_of_lt (by omega)
        have e1 : liftPos c za = p + 1 ↔ za = p + 1 := liftPos_eq_iff_of_lt (by omega)
        by_cases hz0 : za = p
        · have hz1 : z1 ≠ p := fun h => hap1 (by rw [← i1 hz0]; exact i3 h)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hz0), ite_eq_left_of_eq_true _ _ (eq_true (e0.2 hz0))]
          exact liftPos_unliftPos_far_right h3 hz1 y1ne
        by_cases hz1 : za = p + 1
        · have hz0' : z0 ≠ p + 1 := fun h => hap (by rw [← i2 hz1]; exact i4 h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hz0), ite_eq_left_of_eq_true _ _ (eq_true hz1),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz0 (e0.1 h))), ite_eq_left_of_eq_true _ _ (eq_true (e1.2 hz1))]
          exact liftPos_unliftPos_far_right h3 y0ne hz0'
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz0), ite_eq_right_of_eq_false _ _ (eq_false hz1),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz0 (e0.1 h))),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz1 (e1.1 h)))]
        exact liftPos_unliftPos_far_right h3 hz0 hz1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false h3), Option.map_eq_some_iff] at h
      obtain ⟨⟨e', cs''⟩, hr, hre⟩ := h
      simp only [Prod.mk.injEq] at hre
      obtain ⟨rfl, rfl⟩ := hre
      have hcp : c + 2 ≤ p := by omega
      obtain ⟨hv', hlen, he, hle, hpart⟩ := capThrough_spec (p := p - 2) hv (by omega) hr
      have hpp : p - 2 < 2 * cs.length := by omega
      have hpp1 : p - 2 + 1 < 2 * cs.length := by omega
      have y0 := partner_lt hv hpp
      have y0ne := partner_ne hv hpp
      have y0y := partner_partner hv hpp
      have y1 := partner_lt hv hpp1
      have y1ne := partner_ne hv hpp1
      have y1y := partner_partner hv hpp1
      have hP0 : partner (c :: cs) p = liftPos c (partner cs (p - 2)) := by
        rw [partner_cons_of cs (by omega) (by omega)]
        congr 2; unfold unliftPos; split_ifs <;> omega
      have hP1 : partner (c :: cs) (p + 1) = liftPos c (partner cs (p - 2 + 1)) := by
        rw [partner_cons_of cs (by omega) (by omega)]
        congr 2; unfold unliftPos; split_ifs <;> omega
      refine ⟨⟨by omega, hv'⟩, by simp only [List.length_cons]; omega, ?_, hle, fun i hi => ?_⟩
      · rw [he, hP0]
        unfold liftPos; split_ifs <;> omega
      · simp only [List.length_cons] at hi
        by_cases hi1 : i = c
        · subst hi1
          have hl : liftPos p i = i := by unfold liftPos; split_ifs <;> omega
          rw [partner_cons_self, hl]
          simp only [splice, partner_cons_self, show ¬ i + 1 = p by omega, show ¬ i + 1 = p + 1 by omega,
            ite_false]
          unfold unliftPos; split_ifs <;> omega
        by_cases hi2 : i = c + 1
        · subst hi2
          have hl : liftPos p (c + 1) = c + 1 := by unfold liftPos; split_ifs <;> omega
          rw [partner_cons_succ, hl]
          simp only [splice, partner_cons_succ, show ¬ c = p by omega, show ¬ c = p + 1 by omega, ite_false]
          unfold unliftPos; split_ifs <;> omega
        have hua : unliftPos c i < 2 * cs''.length := by unfold unliftPos; split_ifs <;> omega
        have hrec := hpart _ hua
        have ha : unliftPos c (liftPos p i) = liftPos (p - 2) (unliftPos c i) := by
          unfold liftPos unliftPos; split_ifs <;> omega
        have hla : liftPos (p - 2) (unliftPos c i) < 2 * cs.length := by
          unfold liftPos unliftPos; split_ifs <;> omega
        obtain ⟨hap, hap1⟩ := liftPos_ne (p - 2) (unliftPos c i)
        have ya := partner_lt hv hla
        have yane := partner_ne hv hla
        have yay := partner_partner hv hla
        have hli1 : liftPos p i ≠ c := by unfold liftPos; split_ifs <;> omega
        have hli2 : liftPos p i ≠ c + 1 := by unfold liftPos; split_ifs <;> omega
        have hPa : partner (c :: cs) (liftPos p i) = liftPos c (partner cs (liftPos (p - 2) (unliftPos c i))) := by
          rw [partner_cons_of cs hli1 hli2, ha]
        rw [partner_cons_of cs'' hi1 hi2, hrec]
        simp only [splice, hPa, hP0, hP1]
        generalize liftPos (p - 2) (unliftPos c i) = a at *
        generalize hya : partner cs a = za at *
        generalize hy0 : partner cs (p - 2) = z0 at *
        generalize hy1 : partner cs (p - 2 + 1) = z1 at *
        have i1 : za = p - 2 → z0 = a := fun h => by rw [h] at yay; rw [hy0] at yay; exact yay
        have i2 : za = p - 2 + 1 → z1 = a := fun h => by rw [h] at yay; rw [hy1] at yay; exact yay
        have i3 : z1 = p - 2 → z0 = p - 2 + 1 := fun h => by rw [h] at y1y; rw [hy0] at y1y; exact y1y
        have i4 : z0 = p - 2 + 1 → z1 = p - 2 := fun h => by rw [h] at y0y; rw [hy1] at y0y; exact y0y
        have e0 : liftPos c za = p ↔ za = p - 2 := liftPos_eq_iff_of_ge (by omega)
        have e1 : liftPos c za = p + 1 ↔ za = p - 2 + 1 := by
          rw [liftPos_eq_iff_of_ge (by omega), show p + 1 - 2 = p - 2 + 1 by omega]
        by_cases hz0 : za = p - 2
        · have hz1 : z1 ≠ p - 2 := fun h => hap1 (by rw [← i1 hz0]; exact i3 h)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hz0), ite_eq_left_of_eq_true _ _ (eq_true (e0.2 hz0))]
          exact liftPos_unliftPos_far_left hcp hz1 y1ne
        by_cases hz1 : za = p - 2 + 1
        · have hz0' : z0 ≠ p - 2 + 1 := fun h => hap (by rw [← i2 hz1]; exact i4 h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hz0), ite_eq_left_of_eq_true _ _ (eq_true hz1),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz0 (e0.1 h))), ite_eq_left_of_eq_true _ _ (eq_true (e1.2 hz1))]
          exact liftPos_unliftPos_far_left hcp y0ne hz0'
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz0), ite_eq_right_of_eq_false _ _ (eq_false hz1),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz0 (e0.1 h))),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hz1 (e1.1 h)))]
        exact liftPos_unliftPos_far_left hcp hz0 hz1

/-! ### The strand graph -/

/-- The edge relation of an edge list on the vertices below `N`. -/
def edgeRel (N : ℕ) (E : List (ℕ × ℕ)) (u v : Fin N) : Prop := (u.1, v.1) ∈ E

/-- The number of components of the graph of an edge list on the vertices below `N`. -/
noncomputable def ncomp (N : ℕ) (E : List (ℕ × ℕ)) : ℕ := Nat.card (Quot (edgeRel N E))

/-- Prepending an edge adds it to the relation. -/
lemma edgeRel_cons {N a b : ℕ} (E : List (ℕ × ℕ)) (ha : a < N) (hb : b < N) :
    edgeRel N ((a, b) :: E) = addEdge (edgeRel N E) ⟨a, ha⟩ ⟨b, hb⟩ := by
  funext u v
  simp only [edgeRel, addEdge, List.mem_cons, Prod.mk.injEq, Fin.ext_iff, eq_iff_iff]
  exact Or.comm

/-- With no edges every vertex is its own component. -/
lemma ncomp_nil (N : ℕ) : ncomp N [] = N := by
  have e : Quot (edgeRel N []) ≃ Fin N :=
    { toFun := Quot.lift id fun _ _ h => by simp [edgeRel] at h
      invFun := Quot.mk _
      left_inv := fun x => Quot.inductionOn x fun _ => rfl
      right_inv := fun _ => rfl }
  rw [ncomp, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A vertex on no edge is connected only to itself. -/
lemma eqvGen_edgeRel_isolated {N : ℕ} {E : List (ℕ × ℕ)} {v : ℕ} (hv : ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v)
    {x y : Fin N} (h : EqvGen (edgeRel N E) x y) : (x.1 = v ↔ y.1 = v) := by
  induction h with
  | rel x y hxy =>
    have := hv _ hxy
    simp only at this
    constructor <;> intro h <;> exact absurd h (by tauto)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The state of the strand graph: the open strands and, for each, the generator that made it, and the edges. -/
structure GState where
  /-- the number of open strands -/
  len : ℕ
  /-- the generator (a cup) that made each open strand -/
  src : ℕ → ℕ
  /-- the edges so far: from each cap to the makers of its two strands -/
  edges : List (ℕ × ℕ)

/-- One generator, the `j`-th applied, on the strand graph. -/
def gStep (j : ℕ) : SGen → GState → Option GState
  | .cup i, st => if i ≤ st.len then
      some ⟨st.len + 2, fun s => if s < i then st.src s else if s < i + 2 then j else st.src (s - 2), st.edges⟩
    else none
  | .cap p, st => if p + 1 < st.len then
      some ⟨st.len - 2, fun s => st.src (liftPos p s), (st.src (p + 1), j) :: (j, st.src p) :: st.edges⟩
    else none

/-- The strand graph of a strand word, built in the order of application; `none` when a cup is made outside the
open strands or a cap does not meet two of them. -/
def gRun : List SGen → Option GState
  | [] => some ⟨0, fun _ => 0, []⟩
  | g :: w => (gRun w).bind (gStep w.length g)

/-- Connectivity in the graph of an edge list, for vertices below `N`. -/
def Conn (N : ℕ) (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∃ (ha : a < N) (hb : b < N), EqvGen (edgeRel N E) ⟨a, ha⟩ ⟨b, hb⟩

/-- **The invariant of the strand graph**: the cup list of `sRun` describes connectivity of the open strands, and
the components are the loops closed, plus the open paths, plus the generators still to come. -/
theorem gRun_inv : ∀ (w : List SGen) (N : ℕ), w.length ≤ N → ∀ st, gRun w = some st →
    ∃ L cs, sRun w = some (L, cs) ∧ CupsValid cs ∧ st.len = 2 * cs.length ∧
      (∀ s, s < st.len → st.src s < w.length) ∧ (∀ e ∈ st.edges, e.1 < w.length ∧ e.2 < w.length) ∧
      (∀ s t, s < st.len → t < st.len → s ≠ t → (Conn N st.edges (st.src s) (st.src t) ↔ partner cs s = t)) ∧
      ncomp N st.edges = L + cs.length + (N - w.length)
  | [], N, _, st, h => by
    simp only [gRun, Option.some.injEq] at h
    subst h
    refine ⟨0, [], rfl, trivial, rfl, fun s hs => by simp at hs, fun e he => by simp at he,
      fun s t hs => by simp at hs, ?_⟩
    simp [ncomp_nil]
  | g :: w, N, hN, st, h => by
    simp only [List.length_cons] at hN ⊢
    simp only [gRun, Option.bind_eq_some_iff] at h
    obtain ⟨st0, h0, hst⟩ := h
    obtain ⟨L, cs, hs, hv, hlen, hsrc, hedge, hconn, hcount⟩ := gRun_inv w N (by omega) st0 h0
    have hiso : ∀ e ∈ st0.edges, e.1 ≠ w.length ∧ e.2 ≠ w.length := fun e he => by
      have := hedge e he; omega
    cases g with
    | cup i =>
      simp only [gStep] at hst
      split_ifs at hst with hi
      simp only [Option.some.injEq] at hst
      subst hst
      refine ⟨L, i :: cs, by simp [sRun, hs, sStep], ⟨by omega, hv⟩, by simp [hlen]; ring, ?_, ?_, ?_, ?_⟩
      · intro s hs'
        simp only at hs' ⊢
        split_ifs with h1 h2
        · have := hsrc s (by omega); omega
        · omega
        · have := hsrc (s - 2) (by omega); omega
      · intro e he; have := hedge e he; omega
      · intro s t hs' ht' hst'
        simp only at hs' ht' ⊢
        have hval : ∀ u, u < st0.len + 2 → u ≠ i → u ≠ i + 1 →
            (if u < i then st0.src u else if u < i + 2 then w.length else st0.src (u - 2)) =
              st0.src (unliftPos i u) ∧ unliftPos i u < st0.len := by
          intro u hu h1 h2
          unfold unliftPos
          split_ifs <;> first | exact ⟨rfl, by omega⟩ | omega
        have hj : ∀ u, u < st0.len + 2 → (u = i ∨ u = i + 1) →
            (if u < i then st0.src u else if u < i + 2 then w.length else st0.src (u - 2)) = w.length := by
          intro u hu hu'
          split_ifs <;> omega
        have hnj : ∀ x, x < w.length → ¬ Conn N st0.edges w.length x := by
          rintro x hx ⟨ha, hb, hc⟩
          have := (eqvGen_edgeRel_isolated (v := w.length) hiso hc).1 rfl
          simp only at this; omega
        by_cases hs1 : s = i ∨ s = i + 1
        · by_cases ht1 : t = i ∨ t = i + 1
          · rw [hj s hs' hs1, hj t ht' ht1]
            have : partner (i :: cs) s = t := by
              rcases hs1 with rfl | rfl <;> rcases ht1 with rfl | rfl
              · exact absurd rfl hst'
              · exact partner_cons_self _ _
              · exact partner_cons_succ _ _
              · exact absurd rfl hst'
            simp only [this, iff_true]
            exact ⟨by omega, by omega, EqvGen.refl _⟩
          · push Not at ht1
            obtain ⟨hv1, hv2⟩ := hval t ht' ht1.1 ht1.2
            rw [hj s hs' hs1, hv1]
            have hp : partner (i :: cs) s ≠ t := by
              rcases hs1 with rfl | rfl
              · rw [partner_cons_self]; omega
              · rw [partner_cons_succ]; omega
            simp only [hp, iff_false]
            exact hnj _ (hsrc _ hv2)
        · push Not at hs1
          obtain ⟨hv1, hv2⟩ := hval s hs' hs1.1 hs1.2
          rw [hv1, partner_cons_of cs hs1.1 hs1.2]
          by_cases ht1 : t = i ∨ t = i + 1
          · rw [hj t ht' ht1]
            have : liftPos i (partner cs (unliftPos i s)) ≠ t := by
              obtain ⟨n1, n2⟩ := liftPos_ne i (partner cs (unliftPos i s)); rcases ht1 with h | h <;> (rw [h]; assumption)
            simp only [this, iff_false]
            intro hc
            obtain ⟨ha, hb, hc⟩ := hc
            exact hnj _ (hsrc _ hv2) ⟨hb, ha, EqvGen.symm _ _ hc⟩
          · push Not at ht1
            obtain ⟨hw1, hw2⟩ := hval t ht' ht1.1 ht1.2
            rw [hw1]
            have hne : unliftPos i s ≠ unliftPos i t := by
              unfold unliftPos; split_ifs <;> omega
            rw [hconn _ _ hv2 hw2 hne]
            constructor
            · intro h; rw [h]; unfold liftPos unliftPos; split_ifs <;> omega
            · intro h
              have hl : liftPos i (unliftPos i t) = t := by unfold liftPos unliftPos; split_ifs <;> omega
              rw [← hl] at h
              have := unliftPos_liftPos i (partner cs (unliftPos i s))
              rw [h, unliftPos_liftPos] at this
              exact this.symm
      · simp only [List.length_cons]; rw [hcount]; omega
    | cap p =>
      simp only [gStep] at hst
      split_ifs at hst with hp
      simp only [Option.some.injEq] at hst
      subst hst
      simp only at *
      rw [hlen] at hp
      obtain ⟨e, cs', hct⟩ := capThrough_isSome hv hp
      obtain ⟨hv', hlen', he, hle, hpart⟩ := capThrough_spec hv hp hct
      have hj : w.length < N := by omega
      have ha : st0.src p < w.length := hsrc p (by omega)
      have hb : st0.src (p + 1) < w.length := hsrc (p + 1) (by omega)
      set J : Fin N := ⟨w.length, hj⟩
      set A : Fin N := ⟨st0.src p, by omega⟩
      set B : Fin N := ⟨st0.src (p + 1), by omega⟩
      have hR2 : edgeRel N ((st0.src (p + 1), w.length) :: (w.length, st0.src p) :: st0.edges) =
          addEdge (addEdge (edgeRel N st0.edges) J A) B J := by
        rw [edgeRel_cons _ (by omega) hj, edgeRel_cons _ hj (by omega)]
      have hJ : ∀ x : Fin N, EqvGen (edgeRel N st0.edges) J x → x = J := fun x hx =>
        Fin.ext ((eqvGen_edgeRel_isolated hiso hx).1 rfl)
      have hJ' : ∀ x : Fin N, EqvGen (edgeRel N st0.edges) x J → x = J := fun x hx =>
        hJ x (EqvGen.symm _ _ hx)
      have hAJ : ¬ EqvGen (edgeRel N st0.edges) J A := fun h => by
        have := congrArg Fin.val (hJ A h); simp [A, J] at this; omega
      -- connectivity after the first edge, for vertices other than J
      have h1 : ∀ U V : Fin N, U ≠ J → V ≠ J →
          (EqvGen (addEdge (edgeRel N st0.edges) J A) U V ↔ EqvGen (edgeRel N st0.edges) U V) := by
        intro U V hU hV
        rw [eqvGen_addEdge_iff]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · exact h
          · exact absurd (hJ' U h) hU
          · exact absurd (hJ V h) hV
        · exact Or.inl
      have h1J : ∀ U : Fin N, U ≠ J →
          (EqvGen (addEdge (edgeRel N st0.edges) J A) U J ↔ EqvGen (edgeRel N st0.edges) U A) := by
        intro U hU
        rw [eqvGen_addEdge_iff]
        constructor
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd (hJ' U h) hU
          · exact absurd (hJ' U h) hU
          · exact h
        · intro h; exact Or.inr (Or.inr ⟨h, EqvGen.refl _⟩)
      have hBne : B ≠ J := fun h => by have := congrArg Fin.val h; simp [B, J] at this; omega
      have hAB : EqvGen (edgeRel N st0.edges) B A ↔ partner cs p = p + 1 := by
        have := hconn p (p + 1) (by omega) (by omega) (by omega)
        constructor
        · intro h; exact this.1 ⟨by omega, by omega, EqvGen.symm _ _ h⟩
        · intro h; obtain ⟨_, _, h'⟩ := this.2 h; exact EqvGen.symm _ _ h'
      refine ⟨L + e, cs', by simp [sRun, hs, sStep, hct], hv', by omega, ?_, ?_, ?_, ?_⟩
      · intro s hs'; have := hsrc (liftPos p s) (by unfold liftPos; split_ifs <;> omega); omega
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · simp only; omega
        · simp only; omega
        · have := hedge e he; omega
      · intro s t hs' ht' hst'
        have hls : liftPos p s < st0.len := by unfold liftPos; split_ifs <;> omega
        have hlt : liftPos p t < st0.len := by unfold liftPos; split_ifs <;> omega
        have hlne : liftPos p s ≠ liftPos p t := by unfold liftPos; split_ifs <;> omega
        obtain ⟨ns1, ns2⟩ := liftPos_ne p s
        obtain ⟨nt1, nt2⟩ := liftPos_ne p t
        have hXs := hsrc _ hls
        have hYt := hsrc _ hlt
        set X : Fin N := ⟨st0.src (liftPos p s), by omega⟩
        set Y : Fin N := ⟨st0.src (liftPos p t), by omega⟩
        have hXJ : X ≠ J := fun h => by have := congrArg Fin.val h; simp [X, J] at this; omega
        have hYJ : Y ≠ J := fun h => by have := congrArg Fin.val h; simp [Y, J] at this; omega
        -- connectivity in the new graph between two old open strands
        have key : Conn N ((st0.src (p + 1), w.length) :: (w.length, st0.src p) :: st0.edges)
              (st0.src (liftPos p s)) (st0.src (liftPos p t)) ↔
            (EqvGen (edgeRel N st0.edges) X Y ∨ (EqvGen (edgeRel N st0.edges) X B ∧
              EqvGen (edgeRel N st0.edges) A Y) ∨ (EqvGen (edgeRel N st0.edges) X A ∧
              EqvGen (edgeRel N st0.edges) B Y)) := by
          constructor
          · rintro ⟨_, _, hc⟩
            rw [hR2, eqvGen_addEdge_iff] at hc
            rcases hc with hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · exact Or.inl ((h1 X Y hXJ hYJ).1 hc)
            · refine Or.inr (Or.inl ⟨(h1 X B hXJ hBne).1 hc1, ?_⟩)
              have := (h1J Y hYJ).1 (EqvGen.symm _ _ hc2)
              exact EqvGen.symm _ _ this
            · exact Or.inr (Or.inr ⟨(h1J X hXJ).1 hc1, (h1 B Y hBne hYJ).1 hc2⟩)
          · intro hc
            refine ⟨by omega, by omega, ?_⟩
            show EqvGen (edgeRel N _) X Y
            rw [hR2, eqvGen_addEdge_iff]
            rcases hc with hc | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · exact Or.inl ((h1 X Y hXJ hYJ).2 hc)
            · exact Or.inr (Or.inl ⟨(h1 X B hXJ hBne).2 hc1,
                EqvGen.symm _ _ ((h1J Y hYJ).2 (EqvGen.symm _ _ hc2))⟩)
            · exact Or.inr (Or.inr ⟨(h1J X hXJ).2 hc1, (h1 B Y hBne hYJ).2 hc2⟩)
        have tr : ∀ u v (hu : u < st0.len) (hv' : v < st0.len), u ≠ v →
            (EqvGen (edgeRel N st0.edges) ⟨st0.src u, by have := hsrc u hu; omega⟩
              ⟨st0.src v, by have := hsrc v hv'; omega⟩ ↔ partner cs u = v) := by
          intro u v hu hv' huv
          rw [← hconn u v hu hv' huv]
          exact ⟨fun h => ⟨_, _, h⟩, fun ⟨_, _, h⟩ => h⟩
        rw [key, tr _ _ hls hlt hlne, tr _ _ hls (show p + 1 < st0.len by omega) ns2,
          tr _ _ (show p < st0.len by omega) hlt (Ne.symm nt1), tr _ _ hls (show p < st0.len by omega) ns1,
          tr _ _ (show p + 1 < st0.len by omega) hlt (Ne.symm nt2), hpart s (by omega)]
        have hlc := partner_lt hv (show liftPos p s < 2 * cs.length by omega)
        have hln := partner_ne hv (show liftPos p s < 2 * cs.length by omega)
        have hll := partner_partner hv (show liftPos p s < 2 * cs.length by omega)
        have h0n := partner_ne hv (show p < 2 * cs.length by omega)
        have h0p := partner_partner hv (show p < 2 * cs.length by omega)
        have h1n := partner_ne hv (show p + 1 < 2 * cs.length by omega)
        have h1p := partner_partner hv (show p + 1 < 2 * cs.length by omega)
        have hlt' : liftPos p t = liftPos p t := rfl
        unfold splice
        generalize hza : partner cs (liftPos p s) = za at *
        generalize hz0 : partner cs p = z0 at *
        generalize hz1 : partner cs (p + 1) = z1 at *
        have i1 : za = p → z0 = liftPos p s := fun h => by rw [h, hz0] at hll; exact hll
        have i2 : za = p + 1 → z1 = liftPos p s := fun h => by rw [h, hz1] at hll; exact hll
        have i3 : z1 = p → z0 = p + 1 := fun h => by rw [h, hz0] at h1p; exact h1p
        have i4 : z0 = p + 1 → z1 = p := fun h => by rw [h, hz1] at h0p; exact h0p
        have key2 : ∀ z, z ≠ p → z ≠ p + 1 → (unliftPos p z = t ↔ z = liftPos p t) := by
          intro z hz1' hz2'
          unfold liftPos unliftPos; split_ifs <;> omega
        by_cases a0 : za = p
        · rw [ite_eq_left_of_eq_true _ _ (eq_true a0)]
          have hz1p : z1 ≠ p := fun h => ns2 (by rw [← i1 a0]; exact i3 h)
          rw [key2 z1 hz1p h1n]
          constructor
          · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
            · omega
            · omega
            · exact h
          · intro h; exact Or.inr (Or.inr ⟨a0, h⟩)
        by_cases a1 : za = p + 1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false a0), ite_eq_left_of_eq_true _ _ (eq_true a1)]
          have hz0p : z0 ≠ p + 1 := fun h => ns1 (by rw [← i2 a1]; exact i4 h)
          rw [key2 z0 h0n hz0p]
          constructor
          · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
            · omega
            · exact h
            · omega
          · intro h; exact Or.inr (Or.inl ⟨a1, h⟩)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false a0), ite_eq_right_of_eq_false _ _ (eq_false a1),
            key2 za a0 a1]
          constructor
          · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
            · exact h
            · exact absurd h a1
            · exact absurd h a0
          · exact Or.inl
      · -- the count: one merge for the first edge, and a merge or a loop for the second
        have hc1 : Nat.card (Quot (addEdge (edgeRel N st0.edges) J A)) + 1 = ncomp N st0.edges :=
          natCard_quot_addEdge hAJ
        have hBJ : EqvGen (addEdge (edgeRel N st0.edges) J A) B J ↔ partner cs p = p + 1 := by
          rw [h1J B hBne, hAB]
        rw [ncomp, hR2]
        by_cases hl : partner cs p = p + 1
        · have he1 : e = 1 := he.2 hl
          rw [natCard_quot_addEdge_of_eqvGen (hBJ.2 hl)]
          omega
        · have he0 : e = 0 := by have := he.not.2 hl; omega
          have := natCard_quot_addEdge (r := addEdge (edgeRel N st0.edges) J A) (a := B) (b := J)
            (fun h => hl (hBJ.1 h))
          omega

/-- **The loops of a closed strand word are the components of its strand graph.** -/
theorem ncomp_eq_loops {w : List SGen} {st : GState} (hg : gRun w = some st) (h0 : st.len = 0) :
    sRun w = some (ncomp w.length st.edges, []) := by
  obtain ⟨L, cs, hs, _, hlen, _, _, _, hcount⟩ := gRun_inv w w.length le_rfl st hg
  have hcs : cs = [] := List.length_eq_zero_iff.1 (by omega)
  subst hcs
  rw [hs, hcount]
  simp

/-- **The closed value of a strand word** is the loop value to the number of components of its strand graph. -/
theorem closedVal_sWordEval_eq_pow_ncomp {k : Type*} [Field k] (q : kˣ) {w : List SGen} {st : GState}
    (hg : gRun w = some st) (h0 : st.len = 0) :
    closedVal (sWordEval q w : Module.End k (ModelSpace k)) = loopVal q ^ ncomp w.length st.edges := by
  rw [closedVal_sWordEval, ncomp_eq_loops hg h0]

/-- The number of components is invariant under a relabelling of the vertices that keeps the edges. -/
theorem ncomp_congr {N N' : ℕ} {E E' : List (ℕ × ℕ)} (f : Fin N ≃ Fin N')
    (hf : ∀ u v, (u.1, v.1) ∈ E ↔ ((f u).1, (f v).1) ∈ E') : ncomp N E = ncomp N' E' :=
  Nat.card_congr (Quot.congr f fun u v => hf u v)

/-- Non-vacuity: two nested cups closed by two caps leave no open strand and close two loops. -/
example : (gRun [.cap 0, .cap 1, .cup 1, .cup 0]).map GState.len = some 0 ∧
    sRun [.cap 0, .cap 1, .cup 1, .cup 0] = some (2, []) := by decide

end Lightlike.TemperleyLieb
