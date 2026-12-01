import Mathlib
import Lightlike.TemperleyLieb.CrossingPush

/-!
# Planar ordering, rainbow merging and the twist as rewrite rules

Extensions of the crossing-push rules (`Lightlike/TemperleyLieb/CrossingPush.lean`) for words of the Temperley–Lieb
model:

* **planar ordering**: a generator at a lower position moves to the left of (above) a generator at a higher position.
  The position of the passed generator shifts by the change in width (`order_Vop`, `order_Wop`, `order_cap`,
  `order_cup` for a translated operator `sh q Y`; the same with a nest of caps or cups in place of `sh q Y`,
  `order_*_cap`, `order_*_cup`). The rules apply only when the moving generator lies entirely to the left of the
  passed one, so a pair is never swapped back.
* **rainbow merging**: adjacent nested caps or cups merge into one rainbow (`merge_caps`, `merge_cups`), so that a
  crossing on the legs of a rainbow slides (`push_cap_slide`) whatever the grouping of the caps.
* **the twist**: a crossing directly above a vertex with the same two legs is the twist eigenvalue times the vertex
  with exchanged legs (`push_twist`), a rule once the hypothesis on the quantum dimensions is supplied.
* **the snake identities of a bundle**: a rainbow of caps against the adjacent rainbow of cups, on either side, is
  the identity (`nestCap_mul_nestCup_shift`, `nestCap_shift_mul_nestCup`, and their rule forms `snake_right`,
  `snake_left`).

The tactic `push_crossings` applies all the rules, the crossing-push rules of `CrossingPush.lean` included, and then
compares the positions of the two sides by `omega`; `push_crossings [h₁, …]` adds the given rules, for instance
`push_twist a hd` with the hypothesis `hd` on the quantum dimensions in the context.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

local notation "bX" a:max s:max m:max n:max => bundleX ((a : kˣ) : k) (eA a) s m n

/-! ### Planar ordering, the passed generator a translated operator -/

/-- A vertex at a lower position moves above a translated operator. -/
theorem order_Vop (q : kˣ) {p x y f r : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ r)
    (Y Z : Module.End k (ModelSpace k)) :
    sh r Y * (sh p (Vop q x y f) * Z) = sh p (Vop q x y f) * (sh (r - 2 * f) Y * Z) := by
  have h1 := sh_Vop_comm_sh q p hfx hfy (sh (r - p - (x + y)) Y)
  rw [sh_sh, sh_sh, show p + (x + y - 2 * f) + (r - p - (x + y)) = r - 2 * f by omega,
    show p + (x + y) + (r - p - (x + y)) = r by omega] at h1
  exact push_aux h1.symm Z

/-- A dual vertex at a lower position moves above a translated operator. -/
theorem order_Wop (q : kˣ) {p x y f r : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ r)
    (Y Z : Module.End k (ModelSpace k)) :
    sh r Y * (sh p (Wop q x y f) * Z) = sh p (Wop q x y f) * (sh (r + 2 * f) Y * Z) := by
  have h1 := sh_Wop_comm_sh q p hfx hfy (sh (r - p - (x + y - 2 * f)) Y)
  rw [sh_sh, sh_sh, show p + (x + y) + (r - p - (x + y - 2 * f)) = r + 2 * f by omega,
    show p + (x + y - 2 * f) + (r - p - (x + y - 2 * f)) = r by omega] at h1
  exact push_aux h1.symm Z

/-- A nest of caps at a lower position moves above a translated operator. -/
theorem order_cap (q : kˣ) {l i r : ℕ} (h : l ≤ r) (Y Z : Module.End k (ModelSpace k)) :
    sh r Y * (nestCap q l i * Z) = nestCap q l i * (sh (r + 2 * i) Y * Z) :=
  push_aux (nestCap_comm_sh q h Y i).symm Z

/-- A nest of cups at a lower position moves above a translated operator. -/
theorem order_cup (q : kˣ) {l i r : ℕ} (h : l + 2 * i ≤ r) (Y Z : Module.End k (ModelSpace k)) :
    sh r Y * (nestCup q l i * Z) = nestCup q l i * (sh (r - 2 * i) Y * Z) := by
  have h1 := nestCup_comm_sh q (s := r - 2 * i) (l := l) (by omega) Y i
  rw [show r - 2 * i + 2 * i = r by omega] at h1
  exact push_aux h1.symm Z

/-! ### Planar ordering, the passed generator a nest of caps or cups -/

lemma nestCap_eq_sh (q : kˣ) (l i : ℕ) :
    (nestCap q l i : Module.End k (ModelSpace k)) = sh l (nestCap q 0 i) := by rw [sh_nestCap, zero_add]

lemma nestCup_eq_sh (q : kˣ) (l i : ℕ) :
    (nestCup q l i : Module.End k (ModelSpace k)) = sh l (nestCup q 0 i) := by rw [sh_nestCup, zero_add]

theorem order_Vop_cap (q : kˣ) {p x y f r j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ r)
    (Z : Module.End k (ModelSpace k)) :
    nestCap q r j * (sh p (Vop q x y f) * Z) = sh p (Vop q x y f) * (nestCap q (r - 2 * f) j * Z) := by
  rw [nestCap_eq_sh q r, nestCap_eq_sh q (r - 2 * f)]; exact order_Vop q hfx hfy h _ Z

theorem order_Vop_cup (q : kˣ) {p x y f r j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ r)
    (Z : Module.End k (ModelSpace k)) :
    nestCup q r j * (sh p (Vop q x y f) * Z) = sh p (Vop q x y f) * (nestCup q (r - 2 * f) j * Z) := by
  rw [nestCup_eq_sh q r, nestCup_eq_sh q (r - 2 * f)]; exact order_Vop q hfx hfy h _ Z

theorem order_Wop_cap (q : kˣ) {p x y f r j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ r)
    (Z : Module.End k (ModelSpace k)) :
    nestCap q r j * (sh p (Wop q x y f) * Z) = sh p (Wop q x y f) * (nestCap q (r + 2 * f) j * Z) := by
  rw [nestCap_eq_sh q r, nestCap_eq_sh q (r + 2 * f)]; exact order_Wop q hfx hfy h _ Z

theorem order_Wop_cup (q : kˣ) {p x y f r j : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ r)
    (Z : Module.End k (ModelSpace k)) :
    nestCup q r j * (sh p (Wop q x y f) * Z) = sh p (Wop q x y f) * (nestCup q (r + 2 * f) j * Z) := by
  rw [nestCup_eq_sh q r, nestCup_eq_sh q (r + 2 * f)]; exact order_Wop q hfx hfy h _ Z

theorem order_cap_cap (q : kˣ) {l i r j : ℕ} (h : l ≤ r) (Z : Module.End k (ModelSpace k)) :
    nestCap q r j * (nestCap q l i * Z) = nestCap q l i * (nestCap q (r + 2 * i) j * Z) := by
  rw [nestCap_eq_sh q r, nestCap_eq_sh q (r + 2 * i)]; exact order_cap q h _ Z

theorem order_cap_cup (q : kˣ) {l i r j : ℕ} (h : l ≤ r) (Z : Module.End k (ModelSpace k)) :
    nestCup q r j * (nestCap q l i * Z) = nestCap q l i * (nestCup q (r + 2 * i) j * Z) := by
  rw [nestCup_eq_sh q r, nestCup_eq_sh q (r + 2 * i)]; exact order_cap q h _ Z

theorem order_cup_cap (q : kˣ) {l i r j : ℕ} (h : l + 2 * i ≤ r) (Z : Module.End k (ModelSpace k)) :
    nestCap q r j * (nestCup q l i * Z) = nestCup q l i * (nestCap q (r - 2 * i) j * Z) := by
  rw [nestCap_eq_sh q r, nestCap_eq_sh q (r - 2 * i)]; exact order_cup q h _ Z

theorem order_cup_cup (q : kˣ) {l i r j : ℕ} (h : l + 2 * i ≤ r) (Z : Module.End k (ModelSpace k)) :
    nestCup q r j * (nestCup q l i * Z) = nestCup q l i * (nestCup q (r - 2 * i) j * Z) := by
  rw [nestCup_eq_sh q r, nestCup_eq_sh q (r - 2 * i)]; exact order_cup q h _ Z

/-! ### Rainbow merging and the twist -/

/-- Two nested rainbows of caps merge. -/
theorem merge_caps (q : kˣ) {l i p j : ℕ} (hp : p = l + i) (Z : Module.End k (ModelSpace k)) :
    nestCap q l i * (nestCap q p j * Z) = nestCap q l (i + j) * Z := by
  subst hp; rw [← mul_assoc, ← nestCap_add]

/-- Two nested rainbows of cups merge. -/
theorem merge_cups (q : kˣ) {l i p j : ℕ} (hp : p = l + i) (Z : Module.End k (ModelSpace k)) :
    nestCup q p j * (nestCup q l i * Z) = nestCup q l (i + j) * Z := by
  subst hp; rw [← mul_assoc, ← nestCup_add]

/-- **The twist as a rule**: a crossing directly above a vertex with the same two legs. -/
theorem push_twist (a : kˣ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) {s p m b i : ℕ}
    (hp : p = s) (him : i ≤ m) (hib : i ≤ b) (hN : m + b + 2 ≤ N) (Z : Module.End k (ModelSpace k)) :
    (bX a s m b) * (sh p (Vop (a ^ 2) m b i) * Z) = twistEig a m b i • (sh s (Vop (a ^ 2) b m i) * Z) := by
  subst hp
  rw [← mul_assoc, twist_Vop_sh a p him hib hd hN, smul_mul_assoc]

/-! ### Naturality through a part of the crossed block -/

/-- A vertex on a part of the output of the crossed block passes the crossing. -/
theorem push_Vop_crossed_sub (a : kˣ) {p x y f s m n u w : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hp : p = s + n + u)
    (hm : m = u + (x + y - 2 * f) + w) (Z : Module.End k (ModelSpace k)) :
    sh p (Vop (a ^ 2) x y f) * ((bX a s m n) * Z) =
      (bX a s (u + (x + y) + w) n) * (sh (s + u) (Vop (a ^ 2) x y f) * Z) := by
  subst hp hm
  rw [show u + (x + y - 2 * f) + w = u + (x + y - 2 * f + w) by omega,
    ← push_merge a (s := s) (x := u) (y := x + y - 2 * f + w) (p := s + u) rfl,
    ← push_merge a (s := s + u) (x := x + y - 2 * f) (y := w) (p := s + u + (x + y - 2 * f)) rfl,
    push_far_left a (by omega), push_Vop_crossed a hfx hfy (s := s + u) (by omega) rfl,
    push_far_right_Vop a hfx hfy (s := s + u + (x + y - 2 * f)) (by omega),
    push_merge a (s := s + u) (x := x + y) (p := s + u + (x + y - 2 * f) + 2 * f) (by omega),
    push_merge a (s := s) (x := u) (p := s + u) rfl, show u + (x + y + w) = u + (x + y) + w by omega]

/-- A dual vertex on a part of the output of the crossed block passes the crossing. -/
theorem push_Wop_crossed_sub (a : kˣ) {p x y f s m n u w : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hp : p = s + n + u)
    (hm : m = u + (x + y) + w) (Z : Module.End k (ModelSpace k)) :
    sh p (Wop (a ^ 2) x y f) * ((bX a s m n) * Z) =
      (bX a s (u + (x + y - 2 * f) + w) n) * (sh (s + u) (Wop (a ^ 2) x y f) * Z) := by
  subst hp hm
  rw [show u + (x + y) + w = u + (x + y + w) by omega,
    ← push_merge a (s := s) (x := u) (y := x + y + w) (p := s + u) rfl,
    ← push_merge a (s := s + u) (x := x + y) (y := w) (p := s + u + (x + y)) rfl,
    push_far_left a (by omega), push_Wop_crossed a hfx hfy (s := s + u) (by omega) rfl,
    push_far_right_Wop a hfx hfy (s := s + u + (x + y)) (by omega),
    push_merge a (s := s + u) (x := x + y - 2 * f) (p := s + u + (x + y) - 2 * f) (by omega),
    push_merge a (s := s) (x := u) (p := s + u) rfl, show u + (x + y - 2 * f + w) = u + (x + y - 2 * f) + w by omega]

/-- A vertex on a part of the output of the crossed block passes the crossing (rule form). -/
theorem push_Vop_in (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h1 : s + n ≤ p)
    (h2 : p - s - n + (x + y - 2 * f) ≤ m) (Z : Module.End k (ModelSpace k)) :
    sh p (Vop (a ^ 2) x y f) * ((bX a s m n) * Z) =
      (bX a s (m + 2 * f) n) * (sh (p - n) (Vop (a ^ 2) x y f) * Z) := by
  rw [push_Vop_crossed_sub a hfx hfy (u := p - s - n) (w := m - (p - s - n) - (x + y - 2 * f)) (by omega) (by omega),
    show p - s - n + (x + y) + (m - (p - s - n) - (x + y - 2 * f)) = m + 2 * f by omega,
    show s + (p - s - n) = p - n by omega]

/-- A dual vertex on a part of the output of the crossed block passes the crossing (rule form). -/
theorem push_Wop_in (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h1 : s + n ≤ p)
    (h2 : p - s - n + (x + y) ≤ m) (Z : Module.End k (ModelSpace k)) :
    sh p (Wop (a ^ 2) x y f) * ((bX a s m n) * Z) =
      (bX a s (m - 2 * f) n) * (sh (p - n) (Wop (a ^ 2) x y f) * Z) := by
  rw [push_Wop_crossed_sub a hfx hfy (u := p - s - n) (w := m - (p - s - n) - (x + y)) (by omega) (by omega),
    show p - s - n + (x + y - 2 * f) + (m - (p - s - n) - (x + y)) = m - 2 * f by omega,
    show s + (p - s - n) = p - n by omega]

/-- The part of a crossing to the left of a translated operator that overlaps its crossed block passes it. -/
theorem push_split_left (a : kˣ) {r s m n : ℕ} (h1 : s + n < r) (h2 : r - s - n ≤ m) (Y Z : Module.End k (ModelSpace k)) :
    sh r Y * ((bX a s m n) * Z) = (bX a s (r - s - n) n) * (sh r Y * ((bX a (r - n) (m - (r - s - n)) n) * Z)) := by
  conv_lhs => rw [show m = r - s - n + (m - (r - s - n)) by omega,
    ← push_merge a (s := s) (x := r - s - n) (y := m - (r - s - n)) (p := r - n) (by omega)]
  rw [push_far_left a (by omega)]

/-! ### The snake identities of a bundle -/

/-- **Snake identity**: a rainbow of caps on the left of a rainbow of cups straightens. -/
theorem nestCap_mul_nestCup_shift (q : kˣ) (l : ℕ) :
    ∀ n, (nestCap q l n : Module.End k (ModelSpace k)) * nestCup q (l + n) n = 1
  | 0 => by simp [nestCap, nestCup]
  | n + 1 => by
    have hc : (nestCap q l (n + 1) : Module.End k (ModelSpace k)) = nestCap q l n * capOp q (l + n) := rfl
    have hu : (nestCup q (l + (n + 1)) (n + 1) : Module.End k (ModelSpace k)) =
        nestCup q (l + n + 2) n * cupOp q (l + n + 1) := by
      rw [show n + 1 = 1 + n by ring, nestCup_add]
      simp only [nestCup, mul_one]
      congr 2 <;> omega
    have hcomm : capOp q (l + n) * (nestCup q (l + n + 2) n : Module.End k (ModelSpace k)) =
        nestCup q (l + n) n * capOp q (l + n) := by
      rw [nestCup_eq_sh q (l + n + 2), nestCup_eq_sh q (l + n)]
      exact capOp_comm_sh q le_rfl _
    rw [hc, hu, show nestCap q l n * capOp q (l + n) * (nestCup q (l + n + 2) n * cupOp q (l + n + 1)) =
        nestCap q l n * (capOp q (l + n) * nestCup q (l + n + 2) n) * cupOp q (l + n + 1) by simp only [mul_assoc],
      hcomm, show nestCap q l n * (nestCup q (l + n) n * capOp q (l + n)) * cupOp q (l + n + 1) =
        (nestCap q l n * nestCup q (l + n) n) * (capOp q (l + n) * cupOp q (l + n + 1)) by simp only [mul_assoc],
      nestCap_mul_nestCup_shift q l n, cap_cup_succ, one_mul]

/-- **Snake identity**: a rainbow of caps on the right of a rainbow of cups straightens. -/
theorem nestCap_shift_mul_nestCup (q : kˣ) (l : ℕ) :
    ∀ n, (nestCap q (l + n) n : Module.End k (ModelSpace k)) * nestCup q l n = 1
  | 0 => by simp [nestCap, nestCup]
  | n + 1 => by
    have hc : (nestCap q (l + (n + 1)) (n + 1) : Module.End k (ModelSpace k)) =
        capOp q (l + n + 1) * nestCap q (l + n + 2) n := by
      rw [show n + 1 = 1 + n by ring, nestCap_add]
      simp only [nestCap, one_mul]
      congr 2 <;> omega
    have hu : (nestCup q l (n + 1) : Module.End k (ModelSpace k)) = cupOp q (l + n) * nestCup q l n := rfl
    have hcomm : (nestCap q (l + n + 2) n : Module.End k (ModelSpace k)) * cupOp q (l + n) =
        cupOp q (l + n) * nestCap q (l + n) n := by
      rw [nestCap_eq_sh q (l + n + 2), nestCap_eq_sh q (l + n)]
      exact (cupOp_comm_sh q le_rfl _).symm
    rw [hc, hu, show capOp q (l + n + 1) * nestCap q (l + n + 2) n * (cupOp q (l + n) * nestCup q l n) =
        capOp q (l + n + 1) * (nestCap q (l + n + 2) n * cupOp q (l + n)) * nestCup q l n by simp only [mul_assoc],
      hcomm, show capOp q (l + n + 1) * (cupOp q (l + n) * nestCap q (l + n) n) * nestCup q l n =
        (capOp q (l + n + 1) * cupOp q (l + n)) * (nestCap q (l + n) n * nestCup q l n) by simp only [mul_assoc],
      nestCap_shift_mul_nestCup q l n, cap_succ_cup, one_mul]

/-- The snake identity as a rule: caps on the left. -/
theorem snake_right (q : kˣ) {l n p : ℕ} (hp : p = l + n) (Z : Module.End k (ModelSpace k)) :
    nestCap q l n * (nestCup q p n * Z) = Z := by
  subst hp; rw [← mul_assoc, nestCap_mul_nestCup_shift, one_mul]

/-- The snake identity as a rule: caps on the right. -/
theorem snake_left (q : kˣ) {l n p : ℕ} (hp : p = l + n) (Z : Module.End k (ModelSpace k)) :
    nestCap q p n * (nestCup q l n * Z) = Z := by
  subst hp; rw [← mul_assoc, nestCap_shift_mul_nestCup, one_mul]

/-- **The isotopy tactic** of the model: every oriented rule, then the positions by `omega`. -/
macro "push_crossings" : tactic => `(tactic| (
  simp (disch := omega) only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, one_smul,
      push_far_left, push_far_left_cap, push_far_left_cup, push_far_right_Vop, push_far_right_Wop,
      push_far_right_cap, push_far_right_cup, push_Vop_crossed, push_Wop_crossed, push_cap_crossed,
      push_cup_crossed, push_Vop_moving, push_cup_moving, push_cap_slide, push_merge,
      push_Vop_in, push_Wop_in, push_split_left,
      order_Vop, order_Wop, order_cap, order_cup, order_Vop_cap, order_Vop_cup, order_Wop_cap, order_Wop_cup,
      order_cap_cap, order_cap_cup, order_cup_cap, order_cup_cup, merge_caps, merge_cups, snake_right, snake_left]
  all_goals repeat' (first | with_reducible rfl | omega | congr 1)))

/-- The isotopy tactic with additional rules, for instance `push_twist a hd`. -/
macro "push_crossings" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, one_smul,
      push_far_left, push_far_left_cap, push_far_left_cup, push_far_right_Vop, push_far_right_Wop,
      push_far_right_cap, push_far_right_cup, push_Vop_crossed, push_Wop_crossed, push_cap_crossed,
      push_cup_crossed, push_Vop_moving, push_cup_moving, push_cap_slide, push_merge,
      push_Vop_in, push_Wop_in, push_split_left,
      order_Vop, order_Wop, order_cap, order_cup, order_Vop_cap, order_Vop_cup, order_Wop_cap, order_Wop_cup,
      order_cap_cap, order_cap_cup, order_cup_cap, order_cup_cup, merge_caps, merge_cups, snake_right, snake_left, $hs,*]
  all_goals repeat' (first | with_reducible rfl | omega | congr 1)))

end Lightlike.TemperleyLieb
