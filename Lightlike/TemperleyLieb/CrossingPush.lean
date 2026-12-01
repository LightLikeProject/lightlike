import Mathlib
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.TemperleyLieb.Naturality

/-!
# Oriented rewrite rules that push a bundle crossing up a word

Rewrite rules for words of the Temperley–Lieb model built from `nestCap`, `nestCup`, translated vertices `sh p (Vop …)`,
`sh p (Wop …)` and bundle crossings `bundleX s m n`. Each rule moves a bundle crossing one generator to the left (up
the word) and states the positions of the result as ℕ-expressions in the positions of the input, with the conditions
on the positions as hypotheses, so that `simp (disch := omega)` can apply the rules to a word whose positions are
arbitrary linear expressions in the colours.

* far commutation: the generator acts on strands to the right of the crossing (`push_far_left`, `push_far_left_cap`,
  `push_far_left_cup`) or to its left (`push_far_right_Vop`, `push_far_right_Wop`, `push_far_right_cap`,
  `push_far_right_cup`);
* naturality through the crossed block (`push_Vop_crossed`, `push_Wop_crossed`, `push_cap_crossed`,
  `push_cup_crossed`) and through the moving block (`push_Vop_moving`, `push_cup_moving`);
* a cap rainbow on the legs of a crossing (`push_cap_slide`) and the merging of two adjacent crossings of the same
  block (`push_merge`).

Every rule is stated with a tail `Z`, so that it rewrites inside a right-associated product. The rules are the library
lemmas `bundleX_comm_sh`, `nestCap_comm_sh`, `nestCup_comm_sh`, `sh_Vop_comm_sh`, `sh_Wop_comm_sh`,
`bundleX_Vop_crossed`, `bundleX_Wop_crossed`, `bundleX_nestCap_crossed`, `bundleX_nestCup_crossed`, `bundleX_Vop`,
`bundleX_nestCup`, `nestCap_mul_bundleX_slide` and `bundleX_split`, reoriented and translated.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 2 and 3.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The bundle crossing of the model at `q = a²`. -/
local notation "bX" a:max s:max m:max n:max => bundleX ((a : kˣ) : k) (eA a) s m n

lemma push_aux {A B C D : Module.End k (ModelSpace k)} (h : A * B = C * D) (Z : Module.End k (ModelSpace k)) :
    A * (B * Z) = C * (D * Z) := by
  rw [← mul_assoc, h, mul_assoc]

/-- A crossing passes a translated operator to its right. -/
theorem push_far_left (a : kˣ) {s m n p : ℕ} (h : s + m + n ≤ p) (G Z : Module.End k (ModelSpace k)) :
    sh p G * ((bX a s m n) * Z) = (bX a s m n) * (sh p G * Z) :=
  push_aux (bundleX_comm_sh a s m n h G).symm Z

/-- A crossing passes a nest of caps to its right. -/
theorem push_far_left_cap (a : kˣ) {s m n l : ℕ} (h : s + m + n ≤ l) (i : ℕ) (Z : Module.End k (ModelSpace k)) :
    nestCap (a ^ 2) l i * ((bX a s m n) * Z) = (bX a s m n) * (nestCap (a ^ 2) l i * Z) := by
  have e : (nestCap (a ^ 2) l i : Module.End k (ModelSpace k)) = sh l (nestCap (a ^ 2) 0 i) := by
    rw [sh_nestCap, zero_add]
  rw [e]; exact push_far_left a h _ Z

/-- A crossing passes a nest of cups to its right. -/
theorem push_far_left_cup (a : kˣ) {s m n l : ℕ} (h : s + m + n ≤ l) (i : ℕ) (Z : Module.End k (ModelSpace k)) :
    nestCup (a ^ 2) l i * ((bX a s m n) * Z) = (bX a s m n) * (nestCup (a ^ 2) l i * Z) := by
  have e : (nestCup (a ^ 2) l i : Module.End k (ModelSpace k)) = sh l (nestCup (a ^ 2) 0 i) := by
    rw [sh_nestCup, zero_add]
  rw [e]; exact push_far_left a h _ Z

/-- A crossing passes a vertex to its left. -/
theorem push_far_right_Vop (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ s)
    (Z : Module.End k (ModelSpace k)) :
    sh p (Vop (a ^ 2) x y f) * ((bX a s m n) * Z) = (bX a (s + 2 * f) m n) * (sh p (Vop (a ^ 2) x y f) * Z) := by
  have h1 := sh_Vop_comm_sh (a ^ 2) p hfx hfy (sh (s - p - (x + y - 2 * f)) (bX a 0 m n))
  rw [sh_sh, sh_sh, sh_bundleX, sh_bundleX, show p + (x + y - 2 * f) + (s - p - (x + y - 2 * f)) = s by omega,
    show p + (x + y) + (s - p - (x + y - 2 * f)) = s + 2 * f by omega] at h1
  exact push_aux h1 Z

/-- A crossing passes a dual vertex to its left. -/
theorem push_far_right_Wop (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ s)
    (Z : Module.End k (ModelSpace k)) :
    sh p (Wop (a ^ 2) x y f) * ((bX a s m n) * Z) = (bX a (s - 2 * f) m n) * (sh p (Wop (a ^ 2) x y f) * Z) := by
  have h1 := sh_Wop_comm_sh (a ^ 2) p hfx hfy (sh (s - p - (x + y)) (bX a 0 m n))
  rw [sh_sh, sh_sh, sh_bundleX, sh_bundleX, show p + (x + y) + (s - p - (x + y)) = s by omega,
    show p + (x + y - 2 * f) + (s - p - (x + y)) = s - 2 * f by omega] at h1
  exact push_aux h1 Z

/-- A crossing passes a nest of caps to its left. -/
theorem push_far_right_cap (a : kˣ) {l i s m n : ℕ} (h : l + 2 * i ≤ s) (Z : Module.End k (ModelSpace k)) :
    nestCap (a ^ 2) l i * ((bX a s m n) * Z) = (bX a (s - 2 * i) m n) * (nestCap (a ^ 2) l i * Z) := by
  have h1 := nestCap_comm_sh (a ^ 2) (s := s - 2 * i) (l := l) (by omega) (bX a 0 m n) i
  rw [sh_bundleX, sh_bundleX, show s - 2 * i + 2 * i = s by omega] at h1
  exact push_aux h1 Z

/-- A crossing passes a nest of cups to its left. -/
theorem push_far_right_cup (a : kˣ) {l i s m n : ℕ} (h : l ≤ s) (Z : Module.End k (ModelSpace k)) :
    nestCup (a ^ 2) l i * ((bX a s m n) * Z) = (bX a (s + 2 * i) m n) * (nestCup (a ^ 2) l i * Z) := by
  have h1 := nestCup_comm_sh (a ^ 2) (s := s) (l := l) h (bX a 0 m n) i
  rw [sh_bundleX, sh_bundleX] at h1
  exact push_aux h1 Z

/-- A vertex on the output of the crossed block passes the crossing. -/
theorem push_Vop_crossed (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hp : p = s + n)
    (hm : m = x + y - 2 * f) (Z : Module.End k (ModelSpace k)) :
    sh p (Vop (a ^ 2) x y f) * ((bX a s m n) * Z) = (bX a s (x + y) n) * (sh s (Vop (a ^ 2) x y f) * Z) := by
  have h1 := congrArg (sh s) (bundleX_Vop_crossed a (n := n) hfx hfy)
  rw [sh_mul, sh_mul, sh_bundleX, sh_sh, sh_bundleX, show s + n = p by omega, ← hm] at h1
  exact push_aux h1.symm Z

/-- A dual vertex on the output of the crossed block passes the crossing. -/
theorem push_Wop_crossed (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hp : p = s + n)
    (hm : m = x + y) (Z : Module.End k (ModelSpace k)) :
    sh p (Wop (a ^ 2) x y f) * ((bX a s m n) * Z) = (bX a s (x + y - 2 * f) n) * (sh s (Wop (a ^ 2) x y f) * Z) := by
  subst hm
  have h1 := congrArg (sh s) (bundleX_Wop_crossed a (n := n) hfx hfy)
  rw [sh_mul, sh_mul, sh_bundleX, sh_sh, sh_bundleX, show s + n = p by omega] at h1
  exact push_aux h1.symm Z

/-- A nest of caps inside the output of the crossed block passes the crossing. -/
theorem push_cap_crossed (a : kˣ) {l i s m n : ℕ} (h1 : s + n ≤ l) (h2 : l - n - s + 2 * i ≤ m)
    (Z : Module.End k (ModelSpace k)) :
    nestCap (a ^ 2) l i * ((bX a s m n) * Z) = (bX a s (m - 2 * i) n) * (nestCap (a ^ 2) (l - n) i * Z) := by
  have e := bundleX_nestCap_crossed a s (m - 2 * i) n (j := l - n - s) (by omega) i
  rw [show s + (l - n - s) = l - n by omega, show s + n + (l - n - s) = l by omega,
    show m - 2 * i + 2 * i = m by omega] at e
  exact push_aux e.symm Z

/-- A nest of cups inside the output of the crossed block passes the crossing. -/
theorem push_cup_crossed (a : kˣ) {l i s m n : ℕ} (h1 : s + n ≤ l) (h2 : l - n - s ≤ m)
    (Z : Module.End k (ModelSpace k)) :
    nestCup (a ^ 2) l i * ((bX a s m n) * Z) = (bX a s (m + 2 * i) n) * (nestCup (a ^ 2) (l - n) i * Z) := by
  have e := bundleX_nestCup_crossed a s m n (j := l - n - s) h2 i
  rw [show s + (l - n - s) = l - n by omega, show s + n + (l - n - s) = l by omega] at e
  exact push_aux e.symm Z

/-- A vertex on the output of the moving block passes the crossing. -/
theorem push_Vop_moving (a : kˣ) {p x y f s m n : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (hp : p = s)
    (hn : n = x + y - 2 * f) (Z : Module.End k (ModelSpace k)) :
    sh p (Vop (a ^ 2) x y f) * ((bX a s m n) * Z) = (bX a s m (x + y)) * (sh (s + m) (Vop (a ^ 2) x y f) * Z) := by
  subst hp hn
  have h1 := congrArg (sh p) (bundleX_Vop a (c := m) hfx hfy)
  rw [sh_mul, sh_mul, sh_bundleX, sh_sh, sh_bundleX] at h1
  exact push_aux h1.symm Z

/-- A nest of cups inside the output of the moving block passes the crossing. -/
theorem push_cup_moving (a : kˣ) {l i s m n : ℕ} (h1 : s ≤ l) (h2 : l - s ≤ n) (Z : Module.End k (ModelSpace k)) :
    nestCup (a ^ 2) l i * ((bX a s m n) * Z) = (bX a s m (n + 2 * i)) * (nestCup (a ^ 2) (l + m) i * Z) := by
  have e := bundleX_nestCup a s m n (j := l - s) h2 i
  rw [show s + (l - s) = l by omega, show s + m + (l - s) = l + m by omega] at e
  exact push_aux e.symm Z

/-- A crossing on the right legs of a cap rainbow moves to its left legs. -/
theorem push_cap_slide (a : kˣ) {l i p m n : ℕ} (hi : i = m + n) (hp : p = l + i) (Z : Module.End k (ModelSpace k)) :
    nestCap (a ^ 2) l i * ((bX a p m n) * Z) = nestCap (a ^ 2) l i * ((bX a l m n) * Z) := by
  subst hi hp
  exact push_aux (nestCap_mul_bundleX_slide a l m n) Z

/-- Two adjacent crossings of the same moving block merge. -/
theorem push_merge (a : kˣ) {s x y p n : ℕ} (hp : p = s + x) (Z : Module.End k (ModelSpace k)) :
    (bX a s x n) * ((bX a p y n) * Z) = (bX a s (x + y) n) * Z := by
  have e := congrArg (sh s) (bundleX_split a x y n)
  rw [sh_mul, sh_bundleX, sh_bundleX, sh_bundleX_add, ← hp] at e
  rw [← mul_assoc, ← e]

end Lightlike.TemperleyLieb
