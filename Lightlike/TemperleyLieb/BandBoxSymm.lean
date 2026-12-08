import Mathlib
import Lightlike.TemperleyLieb.VertexBendCup
import Lightlike.TemperleyLieb.RainbowSlide

/-!
# The boxes of a band word turned by band cups and caps

In a band word (`BWord`, `BandWord.lean`) a box is turned by the band cups and caps around it: the projector on a band
under a band cup on one side and a band cap on the other is the projector turned by 180°, a leg of the vertex `V` bent
down by a band cap is the dual vertex `W`, and an input leg of `W` bent up by a band cup is `V`. This file proves the
operator identities these turns reduce to at the offset `s` of the box (the strands of the bands below it), in the
operators `BGenB.op` uses, with no scalar:

* the projector, the cup on its right or on its left (`nestCap_jwAt_nestCup_bend_right`,
  `nestCap_jwAt_nestCup_bend_left`);
* the left or right leg of `V(x, y)` on a band `e` bent down (`nestCap_sh_Vop_rot_left`, `nestCap_sh_Vop_rot_right`);
* the left or right input leg of `W` from bands `x, y` to `e` bent up (`sh_Wop_nestCup_rot_left`,
  `sh_Wop_nestCup_rot_right`);
* the projector pair `Q(y, x)` turned by 180° into `Q(x, y)` (`nestCap_Qab_nestCup_bend`).

The vertex arguments are written as `BGenB.op` writes them, `(x + y - e) / 2`, under the parity and triangle
conditions. The hypothesis on `chebD` is for the bent band only: it makes its projector the Jones–Wenzl projector and
not the junk value of the recursion (numerically the identities fail at a root of unity once the bent band is as wide
as the level).

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 4.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-! ### The projector turned by 180° -/

/-- **The projector turned by a band cup on its right**: `N*(s, n) · P(s + n, n) · N(s + n, n) = P(s, n)`.

This is the band word `[cap i, jw (i+1), cup (i+1) ℓ]` on a band `ℓ` of `n` strands at offset `s`, which is
`[jw i]`. Use: any evaluation of a network drawn as a band word (spin networks, Turaev–Viro and Crane–Yetter state
sums) may turn a projector upside down through a zigzag of its band. -/
theorem nestCap_jwAt_nestCup_bend_right (q : kˣ) (s n : ℕ) (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    nestCap q s n * jwAt q (s + n) n * nestCup q (s + n) n = (jwAt q s n : Module.End k (ModelSpace k)) := by
  have hs := jwAt_mul_nestCup_slide (k := k) q (l := s + n) (i := n) (m := n) le_rfl hd
  rw [Nat.add_sub_cancel] at hs
  have hc := nestCap_comm_sh (k := k) q (le_refl s) (jwAt q 0 n) n
  rw [sh_jwAt, sh_jwAt, zero_add, zero_add, show s + 2 * n = s + n + n by ring] at hc
  rw [mul_assoc, ← hs, ← mul_assoc, hc, mul_assoc, nestCap_mul_nestCup_shift, mul_one]

/-- **The projector turned by a band cup on its left**: `N*(s + n, n) · P(s + n, n) · N(s, n) = P(s, n)`.

This is the band word `[cap (i+1), jw (i+1), cup i ℓ]` on a band `ℓ` of `n` strands at offset `s`, which is
`[jw i]`. Use: as `nestCap_jwAt_nestCup_bend_right`, with the zigzag of the band the other way round. -/
theorem nestCap_jwAt_nestCup_bend_left (q : kˣ) (s n : ℕ) (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    nestCap q (s + n) n * jwAt q (s + n) n * nestCup q s n = (jwAt q s n : Module.End k (ModelSpace k)) := by
  have hs := nestCap_mul_jwAt_slide (k := k) q (s + n) n 0 n (by omega) hd
  rw [show s + n + n + 0 = s + n + n by ring, show s + n + n - 0 - n = s + n by omega] at hs
  have hc := nestCup_comm_sh (k := k) q (le_refl s) (jwAt q 0 n) n
  rw [sh_jwAt, sh_jwAt, zero_add, zero_add, show s + 2 * n = s + n + n by ring] at hc
  rw [← hs, mul_assoc, ← hc, ← mul_assoc, nestCap_shift_mul_nestCup, one_mul]

/-! ### A leg of a vertex bent -/

/-- **The left leg of a vertex bent down by a band cap**:
`N*(s, x) · sh_{s+x} V(x, y; (x + y - e)/2) = sh_s W(x, e; (x + e - y)/2)`.

This is the band word `[cap i, V (i+1) x y]` on the bands `x, e` at offset `s`, which is `[W i y]`. Use: in any
network drawn as a band word, a trivalent vertex may have its left output leg moved to the inputs on its left; with
the other three turns of this file a vertex can be drawn with any of its legs at the bottom. -/
theorem nestCap_sh_Vop_rot_left (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < x → chebD (loopVal q) j ≠ 0) :
    nestCap q s x * sh (s + x) (Vop q x y ((x + y - e) / 2)) =
      (sh s (Wop q x e ((x + e - y) / 2)) : Module.End k (ModelSpace k)) := by
  obtain ⟨t, ht⟩ := hp
  have h := congrArg (sh s) (nestCap_Vop_left (k := k) q (a := x) (b := y) (f := (x + y - e) / 2)
    (by omega) (by omega) hd)
  rw [sh_mul, sh_nestCap, sh_sh, zero_add, show x + y - 2 * ((x + y - e) / 2) = e by omega,
    show x - (x + y - e) / 2 = (x + e - y) / 2 by omega] at h
  exact h

/-- **The right leg of a vertex bent down by a band cap**:
`N*(s + x, y) · sh_s V(x, y; (x + y - e)/2) = sh_s W(e, y; (e + y - x)/2)`.

This is the band word `[cap (i+1), V i x y]` on the bands `e, y` at offset `s`, which is `[W i x]`. Use: as
`nestCap_sh_Vop_rot_left`, for the right output leg moved to the inputs on its right. -/
theorem nestCap_sh_Vop_rot_right (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < y → chebD (loopVal q) j ≠ 0) :
    nestCap q (s + x) y * sh s (Vop q x y ((x + y - e) / 2)) =
      (sh s (Wop q e y ((e + y - x) / 2)) : Module.End k (ModelSpace k)) := by
  obtain ⟨t, ht⟩ := hp
  have h := congrArg (sh s) (nestCap_Vop_right (k := k) q (a := x) (b := y) (f := (x + y - e) / 2)
    (by omega) (by omega) hd)
  rw [sh_mul, sh_nestCap, show x + y - 2 * ((x + y - e) / 2) = e by omega,
    show y - (x + y - e) / 2 = (e + y - x) / 2 by omega, add_comm x s] at h
  exact h

/-- **The left input leg of a dual vertex bent up by a band cup**:
`sh_{s+x} W(x, y; (x + y - e)/2) · N(s, x) = sh_s V(x, e; (x + e - y)/2)`.

This is the band word `[W (i+1) e, cup i x]` on the band `y` at offset `s`, which is `[V i x e]`. Use: in any network
drawn as a band word, a dual trivalent vertex may have its left input leg moved to the outputs on its left. -/
theorem sh_Wop_nestCup_rot_left (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < x → chebD (loopVal q) j ≠ 0) :
    sh (s + x) (Wop q x y ((x + y - e) / 2)) * nestCup q s x =
      (sh s (Vop q x e ((x + e - y) / 2)) : Module.End k (ModelSpace k)) := by
  obtain ⟨t, ht⟩ := hp
  have h := congrArg (sh s) (Wop_nestCup_left (k := k) q (a := x) (b := y) (f := (x + y - e) / 2)
    (by omega) (by omega) hd)
  rw [sh_mul, sh_nestCup, sh_sh, zero_add, show x + y - 2 * ((x + y - e) / 2) = e by omega,
    show x - (x + y - e) / 2 = (x + e - y) / 2 by omega] at h
  exact h

/-- **The right input leg of a dual vertex bent up by a band cup**:
`sh_s W(x, y; (x + y - e)/2) · N(s + x, y) = sh_s V(e, y; (e + y - x)/2)`.

This is the band word `[W i e, cup (i+1) y]` on the band `x` at offset `s`, which is `[V i e y]`. Use: as
`sh_Wop_nestCup_rot_left`, for the right input leg moved to the outputs on its right. -/
theorem sh_Wop_nestCup_rot_right (q : kˣ) (s : ℕ) {x y e : ℕ} (hp : Even (x + y + e)) (hxy : e ≤ x + y)
    (hx : x ≤ y + e) (hy : y ≤ x + e) (hd : ∀ j, j < y → chebD (loopVal q) j ≠ 0) :
    sh s (Wop q x y ((x + y - e) / 2)) * nestCup q (s + x) y =
      (sh s (Vop q e y ((e + y - x) / 2)) : Module.End k (ModelSpace k)) := by
  obtain ⟨t, ht⟩ := hp
  have h := congrArg (sh s) (Wop_nestCup_right (k := k) q (a := x) (b := y) (f := (x + y - e) / 2)
    (by omega) (by omega) hd)
  rw [sh_mul, sh_nestCup, show x + y - 2 * ((x + y - e) / 2) = e by omega,
    show y - (x + y - e) / 2 = (e + y - x) / 2 by omega, add_comm x s] at h
  exact h

/-! ### The projector pair turned by 180° -/

/-- **The projector pair turned by 180°**: the pair `Q(y, x)` on the left half of two nested band cups, closed by two
nested band caps, is `Q(x, y)`:
`N*(s, x) · N*(s + x, y) · (P(s + x + y, y) · P(s + x + 2y, x)) · N(s + x + 2y, x) · N(s + x + y, y) = sh_s Q(x, y)`.

This is the band word `[cap i, cap (i+1), jw (i+2), jw (i+3), cup (i+3) x, cup (i+2) y]` on the bands `x, y` at offset
`s`, which is `[jw i, jw (i+1)]`. Use: in any network drawn as a band word, a box on two bands may be turned upside
down, its two bands exchanged. -/
theorem nestCap_Qab_nestCup_bend (q : kˣ) (s x y : ℕ) (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0) :
    nestCap q s x * nestCap q (s + x) y * (jwAt q (s + x + y) y * jwAt q (s + x + 2 * y) x) *
        nestCup q (s + x + 2 * y) x * nestCup q (s + x + y) y =
      (sh s (Qab q x y) : Module.End k (ModelSpace k)) := by
  have hcap : (nestCap q s x * nestCap q (s + x) y : Module.End k (ModelSpace k)) = nestCap q s (x + y) :=
    (nestCap_add q s x y).symm
  have hcup : (nestCup q (s + x + 2 * y) x * nestCup q (s + x + y) y : Module.End k (ModelSpace k)) =
      nestCup q (s + (x + y)) (x + y) := by
    rw [show s + (x + y) = s + x + y by ring, show x + y = y + x by ring, nestCup_add,
      show s + x + y + y = s + x + 2 * y by ring]
  have hbox : (jwAt q (s + x + y) y * jwAt q (s + x + 2 * y) x : Module.End k (ModelSpace k)) =
      sh (s + (x + y)) (Qab q y x) := by
    rw [Qab, sh_mul, sh_jwAt, sh_jwAt, show 0 + (s + (x + y)) = s + x + y by ring,
      show y + (s + (x + y)) = s + x + 2 * y by ring]
  have hslide := nestCap_mul_Qab_slide (k := k) q (a := y) (b := x) (by rwa [max_comm]) s
  rw [show y + x = x + y by ring] at hslide
  have hcomm : (sh s (Qab q x y) * nestCup q (s + (x + y)) (x + y) : Module.End k (ModelSpace k)) =
      nestCup q (s + (x + y)) (x + y) * sh s (Qab q x y) := by
    have h1 : (nestCup q (s + (x + y)) (x + y) : Module.End k (ModelSpace k)) =
        sh s (sh (x + y) (nestCup q 0 (x + y))) := by
      rw [sh_nestCup, sh_nestCup, zero_add, add_comm s]
    rw [h1, ← sh_mul, ← sh_mul, Qab_comm_sh q (le_refl (x + y))]
  rw [hcap, hbox, mul_assoc _ (nestCup q (s + x + 2 * y) x), hcup, hslide, mul_assoc, hcomm, ← mul_assoc,
    nestCap_mul_nestCup_shift, one_mul]

/-! ### Non-vacuity -/

/-- The hypotheses of the vertex turns hold at a vertex `V(1, 1)` on a band of two strands. -/
example (q : kˣ) (s : ℕ) :
    nestCap q s 1 * sh (s + 1) (Vop q 1 1 ((1 + 1 - 2) / 2)) =
      (sh s (Wop q 1 2 ((1 + 2 - 1) / 2)) : Module.End k (ModelSpace k)) :=
  nestCap_sh_Vop_rot_left q s ⟨2, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
    (fun j hj => by interval_cases j; simp [chebD])

end Lightlike.TemperleyLieb
