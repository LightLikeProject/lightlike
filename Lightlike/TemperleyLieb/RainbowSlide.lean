import Mathlib
import Lightlike.TemperleyLieb.VertexBend
import Lightlike.TemperleyLieb.Kappa
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.TemperleyLieb.Rotation
import Lightlike.TemperleyLieb.Iterated

/-!
# Projector pairs and channels slide through a rainbow of caps

Under the rainbow `N*(l, n)` of `n = a + b` caps, an operator on the right legs moves to the mirror strands of the
left legs, its legs exchanged:
* the projector pair: `N*(l, n) · sh_{l+n} Q(a, b) = N*(l, n) · sh_l Q(b, a)` (`nestCap_mul_Qab_slide`);
* the channel: `N*(l, n) · sh_{l+n} (V_i W_i)(a, b) = N*(l, n) · sh_l (V_i W_i)(b, a)` (`nestCap_mul_channel_slide`).

The channel slide follows from two bends of a whole vertex (`nestCap_mul_sh_Vop_bend`, `nestCap_mul_sh_Wop_bend`):
the outputs of `V(a, b; i)` on the right legs of `N*(0, a + b)` are the inputs of `W(b, a; i)` under `N*(0, e)`, and
dually. These reduce to the slide of the projectors (`nestCap_mul_jwAt_slide`) and to a cup or cap inside the right
legs of a rainbow (`nestCap_mul_nestCup_inside`, `nestCap_mul_nestCap_inside`, snake identities). The fusion
coefficients are symmetric in the legs (`lamRec_comm`, `kapRec_comm`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-! ### Single caps and cups -/

lemma capOp_mul_cupOp_far (q : kˣ) (m t : ℕ) :
    capOp q m * cupOp q (m + 2 + t) = (cupOp q (m + t) * capOp q m : Module.End k (ModelSpace k)) := by
  have h := capOp_comm_sh (k := k) q (s := m + t) (m := m) (by omega) (cupOp q 0)
  rwa [sh_cupOp, sh_cupOp, zero_add, zero_add, show m + t + 2 = m + 2 + t by ring] at h

lemma capOp_mul_capOp_far (q : kˣ) (m t : ℕ) :
    capOp q m * capOp q (m + 2 + t) = (capOp q (m + t) * capOp q m : Module.End k (ModelSpace k)) := by
  have h := capOp_comm_sh (k := k) q (s := m + t) (m := m) (by omega) (capOp q 0)
  rwa [sh_capOp, sh_capOp, zero_add, zero_add, show m + t + 2 = m + 2 + t by ring] at h

lemma cupOp_mul_capOp_le (q : kˣ) {j s : ℕ} (h : j ≤ s) :
    cupOp q j * capOp q s = (capOp q (s + 2) * cupOp q j : Module.End k (ModelSpace k)) := by
  have h1 := cupOp_comm_sh (k := k) q (s := s) (m := j) h (capOp q 0)
  rwa [sh_capOp, sh_capOp, zero_add, zero_add] at h1

lemma capOp_mul_nestCup_far (q : kˣ) {x p : ℕ} (h : x + 2 ≤ p) (i : ℕ) :
    capOp q x * nestCup q p i = (nestCup q (p - 2) i * capOp q x : Module.End k (ModelSpace k)) := by
  have h1 := capOp_comm_sh (k := k) q (s := p - 2) (m := x) (by omega) (nestCup q 0 i)
  rwa [sh_nestCup, sh_nestCup, zero_add, zero_add, show p - 2 + 2 = p by omega] at h1

lemma nestCup_mul_capOp_le (q : kˣ) {l s : ℕ} (h : l ≤ s) (i : ℕ) :
    nestCup q l i * capOp q s = (capOp q (s + 2 * i) * nestCup q l i : Module.End k (ModelSpace k)) := by
  have h1 := nestCup_comm_sh (k := k) q h (capOp q 0) i
  rwa [sh_capOp, sh_capOp, zero_add, zero_add] at h1

/-! ### A cup or a cap inside the right legs of a rainbow -/

lemma nestCap_zero_succ (q : kˣ) (m : ℕ) :
    (nestCap q 0 (m + 1) : Module.End k (ModelSpace k)) = nestCap q 0 m * capOp q m := by
  simp [nestCap]


/-- A cup inside the right legs of a rainbow is a cap on the mirror left legs. -/
theorem nestCap_mul_cupOp_inside (q : kˣ) :
    ∀ d m, d ≤ m → nestCap q 0 (m + 2) * cupOp q (m + 2 + d) =
      (nestCap q 0 m * capOp q (m - d) : Module.End k (ModelSpace k))
  | 0, m, _ => by
    rw [nestCap_zero_succ, mul_assoc, add_zero, show m + 2 = m + 1 + 1 by ring, cap_cup_succ, mul_one, Nat.sub_zero,
      nestCap_zero_succ]
  | d + 1, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show m + 1 + 2 = m + 2 + 1 by ring, nestCap_zero_succ, mul_assoc,
      show m + 2 + 1 + (d + 1) = m + 2 + 2 + d by ring, capOp_mul_cupOp_far, ← mul_assoc,
      nestCap_mul_cupOp_inside q d m (by omega), mul_assoc,
      show (capOp q (m - d) * capOp q (m + 2) : Module.End k (ModelSpace k)) = capOp q (m - d + d) * capOp q (m - d) by
        rw [← capOp_mul_capOp_far q (m - d) d, show m - d + 2 + d = m + 2 by omega],
      show m - d + d = m by omega, ← mul_assoc, ← nestCap_zero_succ, show m + 1 - (d + 1) = m - d by omega]

/-- **A rainbow of cups inside the right legs of a rainbow** is a rainbow of caps on the mirror left legs. -/
theorem nestCap_mul_nestCup_inside (q : kˣ) :
    ∀ i m c, c ≤ m → nestCap q 0 (m + 2 * i) * nestCup q (m + 2 * i + c) i =
      (nestCap q 0 m * nestCap q (m - c) i : Module.End k (ModelSpace k))
  | 0, m, c, _ => by simp [nestCup, nestCap]
  | i + 1, m, c, h => by
    rw [show nestCup q (m + 2 * (i + 1) + c) (i + 1) =
        cupOp q (m + 2 * (i + 1) + c + i) * nestCup q (m + 2 * (i + 1) + c) i from rfl, ← mul_assoc,
      show m + 2 * (i + 1) = m + 2 * i + 2 by ring,
      show m + 2 * i + 2 + c + i = m + 2 * i + 2 + (c + i) by ring,
      nestCap_mul_cupOp_inside q (c + i) (m + 2 * i) (by omega), mul_assoc,
      capOp_mul_nestCup_far q (by omega), show m + 2 * i + 2 + c - 2 = m + 2 * i + c by omega, ← mul_assoc,
      nestCap_mul_nestCup_inside q i m c h, mul_assoc]
    rw [show nestCap q (m - c) (i + 1) = nestCap q (m - c) i * capOp q (m - c + i) from rfl,
      show m + 2 * i - (c + i) = m - c + i by omega]

/-- A cap inside the right legs of a rainbow is a cup on the mirror left legs. -/
theorem nestCap_mul_capOp_inside (q : kˣ) :
    ∀ d m, d ≤ m → nestCap q 0 m * capOp q (m + d) =
      (nestCap q 0 (m + 2) * cupOp q (m - d) : Module.End k (ModelSpace k))
  | 0, m, _ => by
    rw [add_zero, Nat.sub_zero, show m + 2 = m + 1 + 1 by ring, nestCap_zero_succ, mul_assoc, cap_succ_cup, mul_one,
      nestCap_zero_succ]
  | d + 1, m, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [nestCap_zero_succ, mul_assoc, show m + 1 + (d + 1) = m + 2 + d by ring, capOp_mul_capOp_far, ← mul_assoc,
      nestCap_mul_capOp_inside q d m (by omega), mul_assoc, cupOp_mul_capOp_le q (by omega : m - d ≤ m), ← mul_assoc,
      ← nestCap_zero_succ, show m + 1 - (d + 1) = m - d by omega]

/-- **A rainbow of caps inside the right legs of a rainbow** is a rainbow of cups on the mirror left legs. -/
theorem nestCap_mul_nestCap_inside (q : kˣ) :
    ∀ i m c, c ≤ m → nestCap q 0 m * nestCap q (m + c) i =
      (nestCap q 0 (m + 2 * i) * nestCup q (m - c) i : Module.End k (ModelSpace k))
  | 0, m, c, _ => by simp [nestCup, nestCap]
  | i + 1, m, c, h => by
    rw [show nestCap q (m + c) (i + 1) = nestCap q (m + c) i * capOp q (m + c + i) from rfl, ← mul_assoc,
      nestCap_mul_nestCap_inside q i m c h, mul_assoc, nestCup_mul_capOp_le q (by omega : m - c ≤ m + c + i), ← mul_assoc,
      show m + c + i + 2 * i = m + 2 * i + (c + i) by ring,
      nestCap_mul_capOp_inside q (c + i) (m + 2 * i) (by omega), mul_assoc,
      show m + 2 * (i + 1) = m + 2 * i + 2 by ring,
      show nestCup q (m - c) (i + 1) = cupOp q (m - c + i) * nestCup q (m - c) i from rfl,
      show m + 2 * i - (c + i) = m - c + i by omega]

/-! ### The projector pair -/

/-- **The projector pair slides through a rainbow**, its legs exchanged. -/
theorem nestCap_mul_Qab_slide (q : kˣ) {a b : ℕ} (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0) (l : ℕ) :
    nestCap q l (a + b) * sh (l + (a + b)) (Qab q a b) =
      (nestCap q l (a + b) * sh l (Qab q b a) : Module.End k (ModelSpace k)) := by
  have hda : ∀ j, j < a → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (lt_max_of_lt_left hj)
  have hdb : ∀ j, j < b → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (lt_max_of_lt_right hj)
  have s1 := nestCap_mul_jwAt_slide (k := k) q l (a + b) 0 a (by omega) hda
  have s2 := nestCap_mul_jwAt_slide (k := k) q l (a + b) a b (by omega) hdb
  rw [show l + (a + b) + 0 = l + (a + b) by ring, show l + (a + b) - 0 - a = l + b by omega] at s1
  rw [show l + (a + b) - a - b = l by omega] at s2
  have hc : (jwAt q (l + b) a * jwAt q (l + (a + b) + a) b : Module.End k (ModelSpace k)) =
      jwAt q (l + (a + b) + a) b * jwAt q (l + b) a := jwAt_comm_far q (by omega)
  simp only [Qab, sh_mul, sh_jwAt, zero_add]
  rw [show a + (l + (a + b)) = l + (a + b) + a by ring, ← mul_assoc, s1, mul_assoc, hc, ← mul_assoc, s2, mul_assoc,
    show b + l = l + b by ring]

/-! ### A whole vertex bent, and the channel -/

/-- A projector pair passes an operator translated beyond its strands. -/
lemma Qab_comm_sh (q : kˣ) {x y s : ℕ} (h : x + y ≤ s) (Y : Module.End k (ModelSpace k)) :
    Qab q x y * sh s Y = sh s Y * Qab q x y := by
  rw [Qab, mul_assoc, jwAt_comm_sh q (u := x) (by omega) Y, ← mul_assoc, jwAt_comm_sh q (u := 0) (by omega) Y,
    mul_assoc]

/-- **The outputs of a vertex bent down**: `N*(0, a + b) · sh_{a+b} V(a, b; i) = N*(0, e) · W(b, a; i)`. -/
theorem nestCap_mul_sh_Vop_bend (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0) :
    nestCap q 0 (a + b) * sh (a + b) (Vop q a b i) =
      (nestCap q 0 (a + b - 2 * i) * Wop q b a i : Module.End k (ModelSpace k)) := by
  obtain ⟨e, he⟩ : ∃ e, a + b - 2 * i = e := ⟨_, rfl⟩
  rw [he] at hde
  have hQ := nestCap_mul_Qab_slide (k := k) q hd 0
  rw [zero_add, sh_zero_left] at hQ
  have c1 : (Qab q b a : Module.End k (ModelSpace k)) * nestCup q (a + b + (a - i)) i =
      nestCup q (a + b + (a - i)) i * Qab q b a := by
    have := Qab_comm_sh (k := k) q (x := b) (y := a) (s := a + b + (a - i)) (by omega) (nestCup q 0 i)
    rwa [sh_nestCup, zero_add] at this
  have c2 : (Qab q b a : Module.End k (ModelSpace k)) * jwAt q (a + b) e = jwAt q (a + b) e * Qab q b a := by
    have := Qab_comm_sh (k := k) q (x := b) (y := a) (s := a + b) (by omega) (jwAt q 0 e)
    rwa [sh_jwAt, zero_add] at this
  have hC1 := nestCap_mul_nestCup_inside (k := k) q i e (a - i) (by omega)
  rw [show e + 2 * i = a + b by omega, show e - (a - i) = b - i by omega] at hC1
  have c3 : nestCap q (b - i) i * jwAt q (a + b) e =
      (jwAt q e e * nestCap q (b - i) i : Module.End k (ModelSpace k)) := by
    have := nestCap_comm_sh (k := k) q (s := e) (l := b - i) (by omega) (jwAt q 0 e) i
    rwa [sh_jwAt, sh_jwAt, zero_add, zero_add, show e + 2 * i = a + b by omega] at this
  have s4 := nestCap_mul_jwAt_slide (k := k) q 0 e 0 e (by omega) hde
  rw [show 0 + e + 0 = e by ring, show 0 + e - 0 - e = 0 by omega] at s4
  rw [he, Vop, Wop, show b + a - 2 * i = e by omega, he, sh_mul, sh_mul, sh_nestCup, sh_jwAt, zero_add,
    show a - i + (a + b) = a + b + (a - i) by ring]
  simp only [mul_assoc]
  rw [← mul_assoc (nestCap q 0 (a + b)) (sh (a + b) (Qab q a b)), hQ, mul_assoc,
    ← mul_assoc (Qab q b a) (nestCup q (a + b + (a - i)) i), c1, mul_assoc, c2,
    ← mul_assoc (nestCap q 0 (a + b)) (nestCup q (a + b + (a - i)) i), hC1, mul_assoc,
    ← mul_assoc (nestCap q (b - i) i) (jwAt q (a + b) e), c3, mul_assoc,
    ← mul_assoc (nestCap q 0 e) (jwAt q e e), s4, mul_assoc]

/-- **The inputs of a dual vertex bent up**: `N*(0, e) · sh_e W(a, b; i) = N*(0, a + b) · V(b, a; i)`. -/
theorem nestCap_mul_sh_Wop_bend (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0) :
    nestCap q 0 (a + b - 2 * i) * sh (a + b - 2 * i) (Wop q a b i) =
      (nestCap q 0 (a + b) * Vop q b a i : Module.End k (ModelSpace k)) := by
  obtain ⟨e, he⟩ : ∃ e, a + b - 2 * i = e := ⟨_, rfl⟩
  rw [he] at hde
  have s1 := nestCap_mul_jwAt_slide (k := k) q 0 e 0 e (by omega) hde
  rw [show 0 + e + 0 = e by ring, show 0 + e - 0 - e = 0 by omega] at s1
  have c1 := jwAt_mul_nestCap (k := k) q (a := e) (l := e + (a - i)) (by omega) i
  have hC2 := nestCap_mul_nestCap_inside (k := k) q i e (a - i) (by omega)
  rw [show e + 2 * i = a + b by omega, show e - (a - i) = b - i by omega] at hC2
  have c2 : (jwAt q 0 e : Module.End k (ModelSpace k)) * sh e (Qab q a b) = sh e (Qab q a b) * jwAt q 0 e :=
    jwAt_comm_sh q (by omega) _
  have c3 := nestCup_comm_sh (k := k) q (s := e) (l := b - i) (by omega) (Qab q a b) i
  rw [show e + 2 * i = a + b by omega] at c3
  have hQ := nestCap_mul_Qab_slide (k := k) q hd 0
  rw [zero_add, sh_zero_left] at hQ
  rw [he, Wop, Vop, show b + a - 2 * i = e by omega, he, sh_mul, sh_mul, sh_nestCap, sh_jwAt, zero_add,
    show a - i + e = e + (a - i) by ring]
  simp only [mul_assoc]
  rw [← mul_assoc (nestCap q 0 e) (jwAt q e e), s1, mul_assoc,
    ← mul_assoc (jwAt q 0 e) (nestCap q (e + (a - i)) i), c1, mul_assoc,
    ← mul_assoc (nestCap q 0 e) (nestCap q (e + (a - i)) i), hC2, mul_assoc, c2,
    ← mul_assoc (nestCup q (b - i) i) (sh e (Qab q a b)), c3, mul_assoc,
    ← mul_assoc (nestCap q 0 (a + b)) (sh (a + b) (Qab q a b)), hQ, mul_assoc]

/-- **The channel slides through a rainbow**, its legs exchanged: under `N*(l, a + b)`,
`sh_{l+a+b} (V_i W_i)(a, b) = sh_l (V_i W_i)(b, a)`. -/
theorem nestCap_mul_channel_slide (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0) (l : ℕ) :
    nestCap q l (a + b) * sh (l + (a + b)) (Vop q a b i * Wop q a b i) =
      (nestCap q l (a + b) * sh l (Vop q b a i * Wop q b a i) : Module.End k (ModelSpace k)) := by
  have hc : (Wop q b a i : Module.End k (ModelSpace k)) * sh (a + b) (Wop q a b i) =
      sh (a + b - 2 * i) (Wop q a b i) * Wop q b a i := by
    have h1 := sh_Wop_comm_sh (k := k) q 0 (a := b) (b := a) (e := i) hib hia (Wop q a b i)
    rwa [sh_zero_left, zero_add, zero_add, show b + a = a + b by ring] at h1
  have h0 : nestCap q 0 (a + b) * sh (a + b) (Vop q a b i * Wop q a b i) =
      (nestCap q 0 (a + b) * (Vop q b a i * Wop q b a i) : Module.End k (ModelSpace k)) := by
    rw [sh_mul, ← mul_assoc, nestCap_mul_sh_Vop_bend q hia hib hd hde, mul_assoc, hc, ← mul_assoc,
      nestCap_mul_sh_Wop_bend q hia hib hd hde, mul_assoc]
  have h1 := congrArg (sh l) h0
  rwa [sh_mul l (nestCap q 0 (a + b)), sh_mul l (nestCap q 0 (a + b)), sh_nestCap, sh_sh, zero_add] at h1

/-! ### The fusion coefficients are symmetric in the legs -/

theorem lamRec_comm (q : kˣ) : ∀ i a b, lamRec q a b i = lamRec q b a i
  | 0, _, _ => rfl
  | i + 1, a, b => by simp only [lamRec, lamRec_comm q i (a - 1) (b - 1)]; ring

theorem kapRec_comm (q : kˣ) : ∀ i a b, kapRec q a b i = kapRec q b a i
  | 0, _, _ => rfl
  | i + 1, a, b => by simp only [kapRec, lamRec_comm q (i + 1) a b, kapRec_comm q i (a - 1) (b - 1)]

end Lightlike.TemperleyLieb
