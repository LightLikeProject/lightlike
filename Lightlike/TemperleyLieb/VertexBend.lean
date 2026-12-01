import Mathlib
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.TemperleyLieb.CrossingPushPlanar
import Lightlike.TemperleyLieb.ChannelFusion

/-!
# Bending the legs of a vertex

A Jones–Wenzl projector under a rainbow of caps slides to the mirror strands (`nestCap_mul_jwAt_slide`). The proof
uses the recursion of the projector, the slide of the generators (`nestCap_mul_e_slide`) and the projector property:
the projector on the mirror strands is absorbed by the projector on the original strands under the rainbow
(`nestCap_jwAt_absorb_left`, `nestCap_jwAt_absorb_right`), and the two projectors commute.

With the snake identities of the rainbows, a leg of the vertex `V(a, b; f)` bent down by a rainbow of caps is the
dual vertex with the bent leg as an input: the left leg gives `W(a, c; a - f)` (`nestCap_Vop_left`), the right leg
`W(c, b; b - f)` (`nestCap_Vop_right`), `c = a + b - 2f`. These are the rotations of a trivalent vertex in the
diagram calculus.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 4.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A projector on the first `n` strands is a translate. -/
lemma jwAt_eq_sh (q : kˣ) (s n : ℕ) : (jwAt q s n : Module.End k (ModelSpace k)) = sh s (jwAt q 0 n) := by
  rw [sh_jwAt, zero_add]

/-- **Under a rainbow, the projector on the mirror strands absorbs into the projector on the right half**: for the
projector `P` on the strands `l + i + u, …` and the mirror strands starting at `L = l + i - u - n`,
`N*(l, i) · P_L(m) · P = N*(l, i) · P` for `m ≤ n`. -/
theorem nestCap_jwAt_absorb_left (q : kˣ) (l i u n : ℕ) (hu : u + n ≤ i)
    (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    ∀ m, m ≤ n → nestCap q l i * jwAt q (l + i - u - n) m * jwAt q (l + i + u) n =
      (nestCap q l i * jwAt q (l + i + u) n : Module.End k (ModelSpace k)) := by
  set L := l + i - u - n with hL
  set R := l + i + u with hR
  have hP := jwProps_of_le (isTL_shift q R) n hd n le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m, ih, hm with
    | 0, _, _ => simp [jwAt, jw]
    | 1, _, _ => simp [jwAt, jw]
    | m + 2, ih, hm =>
      have ih1 := ih (m + 1) (by omega) (by omega)
      set J := (jwAt q L (m + 1) : Module.End k (ModelSpace k)) with hJ
      set P := (jwAt q R n : Module.End k (ModelSpace k)) with hPdef
      set e := (modelE q (m + L) : Module.End k (ModelSpace k)) with he
      have hrec : (jwAt q L (m + 2) : Module.End k (ModelSpace k)) =
          J - (chebD (loopVal q) m / chebD (loopVal q) (m + 1)) • (J * e * J) := by
        rw [hJ, he]; unfold jwAt; exact jw_succ_succ m
      have cJP : J * P = P * J := by
        rw [hPdef, jwAt_eq_sh q R n, hJ]; exact jwAt_comm_sh q (by omega) _
      have ceP : e * P = P * e := by
        rw [hPdef, jwAt_eq_sh q R n, he]; exact modelE_comm_sh q (by omega) _
      have hslide : nestCap q l i * e = (nestCap q l i * modelE q (R + (n - 2 - m)) : Module.End k (ModelSpace k)) := by
        have := nestCap_mul_e_slide (k := k) q l i (u + n - 2 - m) (by omega)
        rw [he, show m + L = l + i - 2 - (u + n - 2 - m) by omega, show R + (n - 2 - m) = l + i + (u + n - 2 - m) by
          omega]
        exact this.symm
      have hkill : modelE q (R + (n - 2 - m)) * P = 0 := by
        have := hP.killL (n - 2 - m) (by omega)
        rw [hPdef]; unfold jwAt
        rwa [show n - 2 - m + R = R + (n - 2 - m) by ring] at this
      have h2 : nestCap q l i * (J * e * J) * P = 0 := by
        calc nestCap q l i * (J * e * J) * P = nestCap q l i * J * P * e * J := by
              simp only [mul_assoc]; rw [cJP, ← mul_assoc e, ceP]; simp only [mul_assoc]
          _ = nestCap q l i * e * P * J := by
              rw [show nestCap q l i * J * P = nestCap q l i * P from ih1]; simp only [mul_assoc]; rw [← mul_assoc P,
                ← ceP]; simp only [mul_assoc]
          _ = 0 := by rw [hslide, mul_assoc (nestCap q l i), hkill]; simp
      have hdist : ∀ (A B C D : Module.End k (ModelSpace k)) (c : k), A * C * D = 0 →
          A * (B - c • C) * D = A * B * D := fun A B C D c h => by
        refine LinearMap.ext fun x => ?_
        have hx := LinearMap.congr_fun h x
        simp only [Module.End.mul_apply, LinearMap.zero_apply] at hx
        simp [hx]
      rw [hrec, hdist _ _ _ _ _ h2, ih1]

/-- **Under a rainbow, the projector on the right half absorbs into the projector on the mirror strands**. -/
theorem nestCap_jwAt_absorb_right (q : kˣ) (l i u n : ℕ) (hu : u + n ≤ i)
    (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    ∀ m, m ≤ n → nestCap q l i * jwAt q (l + i + u) m * jwAt q (l + i - u - n) n =
      (nestCap q l i * jwAt q (l + i - u - n) n : Module.End k (ModelSpace k)) := by
  set L := l + i - u - n with hL
  set R := l + i + u with hR
  have hP := jwProps_of_le (isTL_shift q L) n hd n le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    match m, ih, hm with
    | 0, _, _ => simp [jwAt, jw]
    | 1, _, _ => simp [jwAt, jw]
    | m + 2, ih, hm =>
      have ih1 := ih (m + 1) (by omega) (by omega)
      set J := (jwAt q R (m + 1) : Module.End k (ModelSpace k)) with hJ
      set P := (jwAt q L n : Module.End k (ModelSpace k)) with hPdef
      set e := (modelE q (m + R) : Module.End k (ModelSpace k)) with he
      have hrec : (jwAt q R (m + 2) : Module.End k (ModelSpace k)) =
          J - (chebD (loopVal q) m / chebD (loopVal q) (m + 1)) • (J * e * J) := by
        rw [hJ, he]; unfold jwAt; exact jw_succ_succ m
      have hPmem : P ∈ CSub q (L + n - 1) := jwAt_mem q L n
      have cJP : J * P = P * J := by
        rw [hJ, jwAt_eq_sh q R (m + 1)]; exact (CSub_comm_sh q (by omega) hPmem _).symm
      have ceP : e * P = P * e := by
        rw [he, show m + R = 0 + m + R by ring, ← sh_modelE]; exact (CSub_comm_sh q (by omega) hPmem _).symm
      have hslide : nestCap q l i * e = (nestCap q l i * modelE q (L + (n - 2 - m)) : Module.End k (ModelSpace k)) := by
        have := nestCap_mul_e_slide (k := k) q l i (m + u) (by omega)
        rw [he, show m + R = l + i + (m + u) by omega, show L + (n - 2 - m) = l + i - 2 - (m + u) by omega]
        exact this
      have hkill : modelE q (L + (n - 2 - m)) * P = 0 := by
        have := hP.killL (n - 2 - m) (by omega)
        rw [hPdef]; unfold jwAt
        rwa [show n - 2 - m + L = L + (n - 2 - m) by ring] at this
      have h2 : nestCap q l i * (J * e * J) * P = 0 := by
        calc nestCap q l i * (J * e * J) * P = nestCap q l i * J * P * e * J := by
              simp only [mul_assoc]; rw [cJP, ← mul_assoc e, ceP]; simp only [mul_assoc]
          _ = nestCap q l i * e * P * J := by
              rw [show nestCap q l i * J * P = nestCap q l i * P from ih1]; simp only [mul_assoc]; rw [← mul_assoc P,
                ← ceP]; simp only [mul_assoc]
          _ = 0 := by rw [hslide, mul_assoc (nestCap q l i), hkill]; simp
      have hdist : ∀ (A B C D : Module.End k (ModelSpace k)) (c : k), A * C * D = 0 →
          A * (B - c • C) * D = A * B * D := fun A B C D c h => by
        refine LinearMap.ext fun x => ?_
        have hx := LinearMap.congr_fun h x
        simp only [Module.End.mul_apply, LinearMap.zero_apply] at hx
        simp [hx]
      rw [hrec, hdist _ _ _ _ _ h2, ih1]

/-- **A Jones–Wenzl projector slides through a rainbow of caps** to the mirror strands:
`N*(l, i) P(l + i + u, n) = N*(l, i) P(l + i - u - n, n)` for `u + n ≤ i`. -/
theorem nestCap_mul_jwAt_slide (q : kˣ) (l i u n : ℕ) (hu : u + n ≤ i)
    (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    nestCap q l i * jwAt q (l + i + u) n =
      (nestCap q l i * jwAt q (l + i - u - n) n : Module.End k (ModelSpace k)) := by
  have h1 := nestCap_jwAt_absorb_left q l i u n hu hd n le_rfl
  have h2 := nestCap_jwAt_absorb_right q l i u n hu hd n le_rfl
  have hc : (jwAt q (l + i - u - n) n : Module.End k (ModelSpace k)) * jwAt q (l + i + u) n =
      jwAt q (l + i + u) n * jwAt q (l + i - u - n) n := by
    rw [jwAt_eq_sh q (l + i + u) n]; exact jwAt_comm_sh q (by omega) _
  rw [← h1, mul_assoc, hc, ← mul_assoc, h2]

/-- **The left leg of a vertex bent down**: `N*(0, a) · sh_a V(a, b; f) = W(a, c; a - f)`, `c = a + b - 2f`. -/
theorem nestCap_Vop_left (q : kˣ) {a b f : ℕ} (hfa : f ≤ a) (hfb : f ≤ b)
    (hd : ∀ j, j < a → chebD (loopVal q) j ≠ 0) :
    nestCap q 0 a * sh a (Vop q a b f) = (Wop q a (a + b - 2 * f) (a - f) : Module.End k (ModelSpace k)) := by
  set c := a + b - 2 * f with hc
  have hs : nestCap q 0 a * jwAt q a a = (nestCap q 0 a * jwAt q 0 a : Module.End k (ModelSpace k)) := by
    have := nestCap_mul_jwAt_slide (k := k) q 0 a 0 a (by omega) hd
    rwa [show 0 + a + 0 = a by ring, show 0 + a - 0 - a = 0 by omega] at this
  have c1 : (jwAt q 0 a : Module.End k (ModelSpace k)) * jwAt q (a + a) b = jwAt q (a + a) b * jwAt q 0 a := by
    rw [jwAt_eq_sh q (a + a) b]; exact jwAt_comm_sh q (by omega) _
  have c2 : (jwAt q 0 a : Module.End k (ModelSpace k)) * nestCup q (a - f + a) f = nestCup q (a - f + a) f * jwAt q 0 a := by
    rw [show (nestCup q (a - f + a) f : Module.End k (ModelSpace k)) = sh (a - f + a) (nestCup q 0 f) by
      rw [sh_nestCup, zero_add]]
    exact jwAt_comm_sh q (by omega) _
  have c3 : nestCap q 0 a * jwAt q (a + a) b = (jwAt q 0 b * nestCap q 0 a : Module.End k (ModelSpace k)) := by
    have := nestCap_comm_sh (k := k) q (le_refl 0) (jwAt q 0 b) a
    rwa [sh_jwAt, sh_jwAt, zero_add, zero_add, show 2 * a = a + a by ring] at this
  have c4 : nestCap q 0 a * nestCup q (a - f + a) f = (nestCap q f (a - f) : Module.End k (ModelSpace k)) := by
    have hsplit : (nestCap q 0 a : Module.End k (ModelSpace k)) = nestCap q 0 f * nestCap q f (a - f) := by
      rw [show (nestCap q f (a - f) : Module.End k (ModelSpace k)) = nestCap q (0 + f) (a - f) by rw [zero_add],
        ← nestCap_add, show f + (a - f) = a by omega]
    have hcomm : nestCap q f (a - f) * nestCup q (a - f + a) f = (nestCup q f f * nestCap q f (a - f) :
        Module.End k (ModelSpace k)) := by
      have := nestCap_comm_sh (k := k) q (le_refl f) (nestCup q 0 f) (a - f)
      rwa [sh_nestCup, sh_nestCup, zero_add, zero_add, show f + 2 * (a - f) = a - f + a by omega] at this
    rw [hsplit, mul_assoc, hcomm, ← mul_assoc]
    have := nestCap_mul_nestCup_shift (k := k) q 0 f
    rw [zero_add] at this
    rw [this, one_mul]
  unfold Vop Qab Wop
  rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_jwAt, sh_nestCup, sh_jwAt]
  simp only [zero_add]
  rw [show a + c - 2 * (a - f) = b by omega, show a - (a - f) = f by omega, ← hc]
  calc nestCap q 0 a * (jwAt q a a * jwAt q (a + a) b * nestCup q (a - f + a) f * jwAt q a c)
      = nestCap q 0 a * jwAt q a a * jwAt q (a + a) b * nestCup q (a - f + a) f * jwAt q a c := by
        simp only [mul_assoc]
    _ = nestCap q 0 a * jwAt q 0 a * jwAt q (a + a) b * nestCup q (a - f + a) f * jwAt q a c := by rw [hs]
    _ = jwAt q 0 b * (nestCap q 0 a * nestCup q (a - f + a) f) * (jwAt q 0 a * jwAt q a c) := by
        simp only [mul_assoc]
        rw [← mul_assoc (jwAt q 0 a), c1, mul_assoc, ← mul_assoc (jwAt q 0 a), c2, ← mul_assoc (nestCap q 0 a),
          c3]
        simp only [mul_assoc]
    _ = jwAt q 0 b * nestCap q f (a - f) * (jwAt q 0 a * jwAt q a c) := by rw [c4]

/-- **The right leg of a vertex bent down**: `N*(a, b) · V(a, b; f) = W(c, b; b - f)`, `c = a + b - 2f`. -/
theorem nestCap_Vop_right (q : kˣ) {a b f : ℕ} (hfa : f ≤ a) (hfb : f ≤ b)
    (hd : ∀ j, j < b → chebD (loopVal q) j ≠ 0) :
    nestCap q a b * Vop q a b f = (Wop q (a + b - 2 * f) b (b - f) : Module.End k (ModelSpace k)) := by
  set c := a + b - 2 * f with hc
  have hs : nestCap q a b * jwAt q a b = (nestCap q a b * jwAt q (a + b) b : Module.End k (ModelSpace k)) := by
    have := nestCap_mul_jwAt_slide (k := k) q a b 0 b (by omega) hd
    rw [show a + b + 0 = a + b by ring, show a + b - 0 - b = a by omega] at this
    exact this.symm
  have c1 : nestCap q a b * jwAt q 0 a = (jwAt q 0 a * nestCap q a b : Module.End k (ModelSpace k)) := by
    rw [show (nestCap q a b : Module.End k (ModelSpace k)) = sh a (nestCap q 0 b) by rw [sh_nestCap, zero_add]]
    exact (jwAt_comm_sh q (by omega) _).symm
  have c2 : (jwAt q (a + b) b : Module.End k (ModelSpace k)) * nestCup q (a - f) f = nestCup q (a - f) f * jwAt q c b := by
    have := nestCup_comm_sh (k := k) q (show a - f ≤ c by omega) (jwAt q 0 b) f
    rw [sh_jwAt, sh_jwAt, zero_add, zero_add, show c + 2 * f = a + b by omega] at this
    exact this.symm
  have c4 : nestCap q a b * nestCup q (a - f) f = (nestCap q (a - f) (b - f) : Module.End k (ModelSpace k)) := by
    have hsplit : (nestCap q a b : Module.End k (ModelSpace k)) = nestCap q a f * nestCap q (a + f) (b - f) := by
      rw [← nestCap_add, show f + (b - f) = b by omega]
    have hcomm : nestCap q (a + f) (b - f) * nestCup q (a - f) f = (nestCup q (a - f) f * nestCap q (a - f) (b - f) :
        Module.End k (ModelSpace k)) := by
      have := nestCup_comm_sh (k := k) q (le_refl (a - f)) (nestCap q 0 (b - f)) f
      rw [sh_nestCap, sh_nestCap, zero_add, zero_add, show a - f + 2 * f = a + f by omega] at this
      exact this.symm
    rw [hsplit, mul_assoc, hcomm, ← mul_assoc]
    have := nestCap_shift_mul_nestCup (k := k) q (a - f) f
    rw [show a - f + f = a by omega] at this
    rw [this, one_mul]
  have c5 : (jwAt q 0 c : Module.End k (ModelSpace k)) * jwAt q c b = jwAt q c b * jwAt q 0 c := by
    rw [jwAt_eq_sh q c b]; exact jwAt_comm_sh q (by omega) _
  unfold Vop Qab Wop
  rw [show a + b - 2 * f + b - 2 * (b - f) = a by omega, show a + b - 2 * f - (b - f) = a - f by omega, ← hc]
  calc nestCap q a b * (jwAt q 0 a * jwAt q a b * nestCup q (a - f) f * jwAt q 0 c)
      = jwAt q 0 a * (nestCap q a b * jwAt q a b) * nestCup q (a - f) f * jwAt q 0 c := by
        simp only [← mul_assoc]; rw [c1]
    _ = jwAt q 0 a * (nestCap q a b * nestCup q (a - f) f) * (jwAt q 0 c * jwAt q c b) := by
        rw [hs]; simp only [mul_assoc]; rw [← mul_assoc (jwAt q (a + b) b), c2, c5]; simp only [mul_assoc]
    _ = jwAt q 0 a * nestCap q (a - f) (b - f) * (jwAt q 0 c * jwAt q c b) := by rw [c4]

end Lightlike.TemperleyLieb
