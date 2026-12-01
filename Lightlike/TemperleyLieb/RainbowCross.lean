import Lightlike.TemperleyLieb.Slide
import Lightlike.TemperleyLieb.Adjoint
import Lightlike.TemperleyLieb.CrossingCap
import Lightlike.TemperleyLieb.Twist
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.BraidTrees

/-!
# A crossing below a rainbow of caps moves to the mirror legs

A generator below a nest of caps slides to its mirror position (`nestCap_mul_e_slide`, the dual of
`e_mul_nestCup_slide`, by the basis pairing); so do the model crossing (`nestCap_mul_crossA_slide`) and a strand
crossing (`nestCap_mul_strandT_slide`, the word reversed and mirrored), and a bundle crossing on the right legs of a
rainbow of caps is the same bundle crossing on its left legs (`nestCap_mul_bundleX_slide`):
`N(l, m + n) X(l + m + n; m, n) = N(l, m + n) X(l; m, n)`.
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

lemma pairB_sub_right (x y y' : ModelSpace k) : pairB x (y - y') = pairB x y - pairB x y' := by
  rw [sub_eq_add_neg, pairB_add_right, ← neg_one_smul k y', pairB_smul_right]; ring

/-- Operators are equal when all their matrix elements in the basis pairing are. -/
lemma ext_pairB {S T : Module.End k (ModelSpace k)} (h : ∀ x y, pairB x (S y) = pairB x (T y)) : S = T := by
  by_contra hne
  obtain ⟨x, y, hxy⟩ := exists_pairB_ne (sub_ne_zero.2 hne)
  apply hxy
  rw [LinearMap.sub_apply, pairB_sub_right, h, sub_self]

/-- **A generator slides through a nest of caps** to its mirror position. -/
theorem nestCap_mul_e_slide (q : kˣ) (l i t : ℕ) (h : t + 2 ≤ i) :
    nestCap q l i * modelE q (l + i + t) =
      (nestCap q l i * modelE q (l + i - 2 - t) : Module.End k (ModelSpace k)) := by
  have hc : ((-(q : k)) ^ i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 q.ne_zero)
  have key : ∀ (j : ℕ) (x y : ModelSpace k), pairB x ((nestCap q l i * modelE q j) y) =
      ((-(q : k)) ^ i)⁻¹ * pairB ((modelE q j * nestCup q l i) x) y := by
    intro j x y
    rw [Module.End.mul_apply, Module.End.mul_apply, isSelfAdj_modelE, pairB_nestCup]
    field_simp
  refine ext_pairB fun x y => ?_
  rw [key, key, e_mul_nestCup_slide q l i t h]

/-- The model crossing slides through a nest of caps. -/
theorem nestCap_mul_crossA_slide (a : kˣ) (l W t : ℕ) (h : t + 2 ≤ W) :
    nestCap (a ^ 2) l W * crossA a (l + W + t) = nestCap (a ^ 2) l W * crossA a (l + W - 2 - t) := by
  unfold crossA cross eA
  simp only [mul_add, mul_smul_comm]
  rw [nestCap_mul_e_slide _ l W t h]

/-- The two decompositions of a bundle crossing: `X(s; m, n + 1) = X(s + 1; m, n) T(s, m)`. -/
theorem bundleX_succ_right (a : kˣ) (s m : ℕ) : ∀ n,
    bundleX (a : k) (eA a) s m (n + 1) = bundleX (a : k) (eA a) (s + 1) m n * strandT (a : k) (eA a) s m
  | 0 => by simp [bundleX]
  | n + 1 => by
    rw [bundleX, bundleX_succ_right a s m n, bundleX, ← mul_assoc, show s + 1 + n = s + (n + 1) by ring]

/-- A strand crossing left of a translated operator commutes with it. -/
theorem strandT_comm_sh (a : kˣ) (t n : ℕ) {s : ℕ} (hs : t + n + 1 ≤ s) (Y : Module.End k (ModelSpace k)) :
    strandT (a : k) (eA a) t n * sh s Y = sh s Y * strandT (a : k) (eA a) t n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [strandT]
  exact CSub_comm_sh (a ^ 2) (N := t + n) (by omega) (strandT_mem a t n le_rfl) Y

/-- **A strand crossing slides through a nest of caps**, reversed and mirrored:
`N(l, W) T(t, m) = N(l, W) T(2(l + W) - 1 - t - m, m)` for a strand crossing in the right legs. -/
theorem nestCap_mul_strandT_slide (a : kˣ) (l W : ℕ) :
    ∀ m t, l + W ≤ t → t + m + 1 ≤ l + 2 * W →
      nestCap (a ^ 2) l W * strandT (a : k) (eA a) t m =
        nestCap (a ^ 2) l W * strandT (a : k) (eA a) (2 * (l + W) - 1 - t - m) m
  | 0, t, _, _ => by simp [strandT]
  | m + 1, t, ht, hm => by
    have ih := nestCap_mul_strandT_slide a l W m t ht (by omega)
    have hc := nestCap_mul_crossA_slide a l W (t + m - (l + W)) (by omega)
    rw [show l + W + (t + m - (l + W)) = t + m by omega] at hc
    have hfar : strandT (a : k) (eA a) (2 * (l + W) - 1 - t - m) m * crossA a (t + m) =
        crossA a (t + m) * strandT (a : k) (eA a) (2 * (l + W) - 1 - t - m) m :=
      strandT_cross_far (isTL_eA a) _ m (by omega)
    rw [strandT, ← mul_assoc, ih, mul_assoc, hfar, ← mul_assoc, hc, mul_assoc,
      show l + W - 2 - (t + m - (l + W)) = 2 * (l + W) - 1 - t - (m + 1) by omega,
      strandT_succ_left (a : k) (eA a) (2 * (l + W) - 1 - t - (m + 1)) m,
      show 2 * (l + W) - 1 - t - (m + 1) + 1 = 2 * (l + W) - 1 - t - m by omega]

/-- The partial bundle crossings slide through the nest of caps. -/
theorem nestCap_mul_bundleX_slide_aux (a : kˣ) (l W m : ℕ) :
    ∀ n, m + n ≤ W → 0 < m →
      nestCap (a ^ 2) l W * bundleX (a : k) (eA a) (l + W) m n =
        nestCap (a ^ 2) l W * bundleX (a : k) (eA a) (l + W - n - m) m n
  | 0, _, _ => by simp [bundleX]
  | n + 1, h, hm => by
    have ih := nestCap_mul_bundleX_slide_aux a l W m n (by omega) hm
    have hs := nestCap_mul_strandT_slide a l W m (l + W + n) (by omega) (by omega)
    rw [show 2 * (l + W) - 1 - (l + W + n) - m = l + W - (n + 1) - m by omega] at hs
    have hcomm : strandT (a : k) (eA a) (l + W - (n + 1) - m) m * bundleX (a : k) (eA a) (l + W) m n =
        bundleX (a : k) (eA a) (l + W) m n * strandT (a : k) (eA a) (l + W - (n + 1) - m) m := by
      rw [← sh_bundleX]; exact strandT_comm_sh a _ m (by omega) _
    rw [bundleX, ← mul_assoc, hs, mul_assoc, hcomm, ← mul_assoc, ih, mul_assoc,
      bundleX_succ_right a (l + W - (n + 1) - m) m n, show l + W - (n + 1) - m + 1 = l + W - n - m by omega]

/-- Crossing an empty block is the identity. -/
theorem bundleX_zero_block (a : kˣ) (s : ℕ) : ∀ n, bundleX (a : k) (eA a) s 0 n = 1
  | 0 => by simp [bundleX]
  | n + 1 => by simp [bundleX, strandT, bundleX_zero_block a s n]

/-- **A bundle crossing on the right legs of a rainbow of caps is the same crossing on its left legs**:
`N(l, m + n) X(l + m + n; m, n) = N(l, m + n) X(l; m, n)`. -/
theorem nestCap_mul_bundleX_slide (a : kˣ) (l m n : ℕ) :
    nestCap (a ^ 2) l (m + n) * bundleX (a : k) (eA a) (l + (m + n)) m n =
      nestCap (a ^ 2) l (m + n) * bundleX (a : k) (eA a) l m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bundleX_zero_block, bundleX_zero_block]
  rw [nestCap_mul_bundleX_slide_aux a l (m + n) m n le_rfl hm, show l + (m + n) - n - m = l by omega]

/-- **The dual vertex `W` carries a translate of the tail through**: `W(a, b; e) sh_{a+b} Y = sh_{a+b-2e} Y W(a, b; e)`. -/
theorem Wop_comm_sh (q : kˣ) {a b e : ℕ} (hea : e ≤ a) (heb : e ≤ b) (Y : Module.End k (ModelSpace k)) :
    Wop q a b e * sh (a + b) Y = sh (a + b - 2 * e) Y * Wop q a b e := by
  have h1 : Qab q a b * sh (a + b) Y = sh (a + b) Y * Qab q a b := by
    unfold Qab
    rw [mul_assoc, jwAt_comm_sh q (u := a) (n := b) (by omega), ← mul_assoc,
      jwAt_comm_sh q (u := 0) (n := a) (by omega), mul_assoc]
  have h2 : nestCap q (a - e) e * sh (a + b) Y = sh (a + b - 2 * e) Y * nestCap q (a - e) e := by
    have := nestCap_comm_sh q (s := a + b - 2 * e) (l := a - e) (by omega) Y e
    rwa [show a + b - 2 * e + 2 * e = a + b by omega] at this
  have h3 : jwAt q 0 (a + b - 2 * e) * sh (a + b - 2 * e) Y = sh (a + b - 2 * e) Y * jwAt q 0 (a + b - 2 * e) :=
    jwAt_comm_sh q (by omega) Y
  unfold Wop
  rw [mul_assoc, h1, ← mul_assoc, mul_assoc (jwAt q 0 _), h2, ← mul_assoc (jwAt q 0 _), h3]
  simp only [mul_assoc]

/-- The translated form: `sh_p W(a, b; e) sh_{p+a+b} Y = sh_{p+a+b-2e} Y sh_p W(a, b; e)`. -/
theorem sh_Wop_comm_sh (q : kˣ) (p : ℕ) {a b e : ℕ} (hea : e ≤ a) (heb : e ≤ b) (Y : Module.End k (ModelSpace k)) :
    sh p (Wop q a b e) * sh (p + (a + b)) Y = sh (p + (a + b - 2 * e)) Y * sh p (Wop q a b e) := by
  rw [← sh_sh p (a + b), ← sh_sh p (a + b - 2 * e), ← sh_mul, Wop_comm_sh q hea heb, sh_mul]

/-- The translated form for `V`: `sh_p V(a, b; e) sh_{p+a+b-2e} Y = sh_{p+a+b} Y sh_p V(a, b; e)`. -/
theorem sh_Vop_comm_sh (q : kˣ) (p : ℕ) {a b e : ℕ} (hea : e ≤ a) (heb : e ≤ b) (Y : Module.End k (ModelSpace k)) :
    sh p (Vop q a b e) * sh (p + (a + b - 2 * e)) Y = sh (p + (a + b)) Y * sh p (Vop q a b e) := by
  rw [← sh_sh p (a + b), ← sh_sh p (a + b - 2 * e), ← sh_mul, Vop_comm_sh q hea heb, sh_mul]

/-- A bundle crossing starting at `x` is the translate by `x` of one starting at `0`; translating it again adds. -/
theorem sh_bundleX_add (a : kˣ) (s x m n : ℕ) :
    sh s (bundleX (a : k) (eA a) x m n) = bundleX (a : k) (eA a) (s + x) m n := by
  rw [← sh_bundleX a x m n, sh_sh, sh_bundleX]

end Lightlike.TemperleyLieb
