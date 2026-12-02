import Lightlike.TemperleyLieb.MirrorTree
import Lightlike.TemperleyLieb.RecouplingKL

/-!
# The F-move in a slot of a closed word

Step 1, at generic `q`: the first-bracketing tree vector `UL(a, b, c; e, d)` expanded in the second-bracketing ones,
`UL(a,b,c; e,d) = Σ_{g,h} Fc(c,b,a; g,h; e,d) · UR(a,b,c; g,h)` (`UL_expand_UR`): the expansion of the second
bracketing of the mirrored blocks `(c, b, a)` (`expansion`), conjugated by the reflection (`reflect_UL`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The first bracketing in the second-bracketing basis** at generic `q`. -/
theorem UL_expand_UR [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d : ℕ} (hcb : 1 ≤ c + b)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) :
    UL q a b c e d = ∑ g : Fin (min c b + 1), ∑ h : Fin (min (c + b - 2 * g) a + 1),
      Fc q c b a g h e d • UR q a b c g h := by
  have hd' : ∀ j, j ≤ c + b + a → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hq2' : ∀ j, 1 ≤ j → j ≤ c + b + a + 1 → (q : k) ^ (2 * j) ≠ 1 := fun j h1 h2 => hq2 j h1 (by omega)
  -- the expansion of the mirrored second bracketing, with the coefficients `Fc`
  have hexp := expansion q hδ c b a e d hcb hd' hq2' heb hea hdc (by omega)
  have hexp' : UR q c b a e d = ∑ g : Fin (min c b + 1), ∑ h : Fin (min (c + b - 2 * g) a + 1),
      Fc q c b a g h e d • UL q c b a g h := by
    rw [hexp]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    unfold Fc
    rw [ite_eq_left ⟨Nat.lt_succ_iff.mp g.2, Nat.lt_succ_iff.mp h.2⟩]
  set N := a + b + c
  set D := a + b - 2 * e + c - 2 * d
  have hρL := reflect_UL q a b c e d heb hea hdc hdA (fun j hj => hd j (by omega))
  have hρN := reflectOp_mul_self (k := k) N
  have hρD := reflectOp_mul_self (k := k) D
  -- UL = ρ_N (UR(c,b,a) ρ_D)
  have h1 : UL q a b c e d = reflectOp k N * (UR q c b a e d * reflectOp k D) := by
    rw [← hρL, ← mul_assoc, hρN, one_mul]
  rw [h1, hexp', sum_mul, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have hg := Nat.lt_succ_iff.mp g.2
  have hh := Nat.lt_succ_iff.mp h.2
  have hgc : (g : ℕ) ≤ c := hg.trans (min_le_left _ _)
  have hgb : (g : ℕ) ≤ b := hg.trans (min_le_right _ _)
  have hhC : (h : ℕ) ≤ c + b - 2 * g := hh.trans (min_le_left _ _)
  have hha : (h : ℕ) ≤ a := hh.trans (min_le_right _ _)
  by_cases hF : Fc q c b a g h e d = 0
  · rw [hF, zero_smul, zero_smul, zero_mul, mul_zero]
  · have htot := Fc_total q hδ c b a g h e d (by omega) hd' heb hea hdc (by omega) hF
    -- reflect the mirrored first bracketing back
    have hρ' := reflect_UL q c b a g h hgb hgc hha hhC (fun j hj => hd j (by omega))
    rw [show c + b + a = N by omega, show c + b - 2 * g + a - 2 * h = D by omega] at hρ'
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, hρ', mul_assoc, hρD, mul_one]

/-- The projector of the second block is absorbed by a vertex. -/
lemma sh_jwAt_mul_Vop (q : kˣ) {a F h : ℕ} (hd : ∀ j, j < F → chebD (loopVal q) j ≠ 0) :
    sh a (jwAt q 0 F) * Vop q a F h = Vop q a F h := by
  have hid : (jwAt q a F : Module.End k (ModelSpace k)) * jwAt q a F = jwAt q a F := by
    have := congrArg (sh a) (jwAt_idem (k := k) q (le_refl F) hd)
    rwa [sh_mul, sh_jwAt, zero_add] at this
  have hc := jwAt_comm_jwAt (k := k) q (le_refl a) F
  unfold Vop Qab
  rw [sh_jwAt, zero_add]
  simp only [← mul_assoc]
  rw [← hc, mul_assoc (jwAt q 0 a), hid]

/-- **The generic Schur identity**: the second-bracketing vertex of channel `f` on the blocks `b, c` applied to the
first-bracketing tree vector is a multiple of the vertex `V(a, b + c - 2f)` of the matching total. -/
theorem shW_mul_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d f : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c) :
    sh a (Wop q b c f) * UL q a b c e d = ∑ h : Fin (min (c + b - 2 * f) a + 1),
      (Fc q c b a f h e d * kapRec q b c f) • Vop q a (b + c - 2 * f) h := by
  rw [UL_expand_UR q hδ (by omega) hd hq2 hea heb hdc hdA, mul_sum]
  have hfm : f < min c b + 1 := Nat.lt_succ_of_le (le_min hfc hfb)
  rw [sum_eq_single ⟨f, hfm⟩]
  · rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    unfold UR
    rw [mul_smul_comm, ← mul_assoc, ← sh_mul,
      Wop_mul_Vop q b c f hfb hfc (fun j hj => hd j (by omega)), sh_smul, smul_mul_assoc,
      sh_jwAt_mul_Vop q (fun j hj => hd j (by omega)), smul_smul]
  · intro g _ hg
    rw [mul_sum]
    refine sum_eq_zero fun h _ => ?_
    have hgc : (g : ℕ) ≤ c := (Nat.lt_succ_iff.mp g.2).trans (min_le_left _ _)
    have hgb : (g : ℕ) ≤ b := (Nat.lt_succ_iff.mp g.2).trans (min_le_right _ _)
    have hne : (g : ℕ) ≠ f := fun h' => hg (Fin.ext h')
    unfold UR
    rw [mul_smul_comm, ← mul_assoc, ← sh_mul,
      channel_orth q b c f g hb hc hfb hfc hgb hgc (fun t ht => hd t (by omega))
        (lamRec_ne q b c f g hfb hfc hgb hgc (Ne.symm hne) (fun j h1 h2 => hq2 j h1 (by omega))),
      sh_zero, zero_mul, smul_zero]
  · intro h; exact absurd (mem_univ _) h

end Lightlike.TV
