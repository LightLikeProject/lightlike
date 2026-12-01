import Mathlib
import Lightlike.TemperleyLieb.MirrorTree
import Lightlike.TemperleyLieb.Pentagon
import Lightlike.TemperleyLieb.ChannelFusion
import Lightlike.TemperleyLieb.VertexBend

/-!
# A rung of a ladder on a fused pair of rails

A rung of a ladder joins the rail `a` to the rail `b`: the vertex `V(a', c; f)` splits the rail `a` into the next
rail `a'` and the rung `c`, and the dual vertex `W(c, b; g)` merges the rung with the rail `b` into the next rail
`b' = c + b - 2g`. On the pair of rails fused into one channel by `V(a, b; i)` (`a = a' + c - 2f`), the rung is the
left tree `UL(a', c, b; f, i)` closed by `W(c, b; g)` on its last two legs. By the recoupling of the trees it is a
combination of the vertices of the next pair of rails (`rung_UL`):

`sh_{a'} W(c, b; g) · UL(a', c, b; f, i) = Σ_d Fc(b, c, a'; g, d, f, i) κ(c, b; g) · V(a', b'; d)`.

Only the channel `d` with the same total colour contributes (`Fc_total`). The proof mirrors the left tree to a right
tree (`reflect_UL`), expands it in the left trees (`expansion_range`), mirrors back, and closes the bubble
`W(c, b; g) V(c, b; e)` (`Wop_mul_Vop`, `channel_orth`). The statement holds at a generic `q`
(`q^{2j} ≠ 1` for `1 ≤ j ≤ a' + b + c + 1`); at a root of unity it is reached by continuity.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 7.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The projector of the second band of a vertex is absorbed. -/
lemma jwAt_second_mul_Vop (q : kˣ) {x y f : ℕ} (hd : ∀ j, j < y → chebD (loopVal q) j ≠ 0) :
    jwAt q x y * Vop q x y f = (Vop q x y f : Module.End k (ModelSpace k)) := by
  have hc : (jwAt q x y : Module.End k (ModelSpace k)) * jwAt q 0 x = jwAt q 0 x * jwAt q x y := by
    rw [jwAt_eq_sh q x y]; exact (jwAt_comm_sh q (by omega) _).symm
  have hi : (jwAt q x y : Module.End k (ModelSpace k)) * jwAt q x y = jwAt q x y := by
    have h := jwProps_of_le (isTL_shift q 0) y hd y le_rfl
    rw [jwAt_eq_sh q x y, ← sh_mul]
    exact congrArg (sh x) h.idem
  unfold Vop Qab
  simp only [← mul_assoc]
  rw [hc, mul_assoc (jwAt q 0 x), hi]

/-- **The left tree as a combination of right trees** with the same three legs reversed in the bracketing:
`UL(a', c, b; f, i) = Σ_{e, d} Fc(b, c, a'; e, d, f, i) · UR(a', c, b; e, d)`. -/
theorem UL_eq_sum_UR [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i : ℕ} (hbc : 1 ≤ b + c)
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ a' + c - 2 * f) :
    (UL q a' c b f i : Module.End k (ModelSpace k)) = ∑ e ∈ Finset.range (b + 1), ∑ d ∈ Finset.range (a' + 1),
      Fc q b c a' e d f i • UR q a' c b e d := by
  set N := a' + c + b with hN
  set D := a' + c - 2 * f + b - 2 * i with hD
  have hρN := reflectOp_mul_self (k := k) N
  have hρD := reflectOp_mul_self (k := k) D
  have h1 := reflect_UL (k := k) q a' c b f i hfc hfa hib hia (fun j hj => hd j (by omega))
  have hUL : (UL q a' c b f i : Module.End k (ModelSpace k)) = reflectOp k N * UR q b c a' f i * reflectOp k D := by
    rw [mul_assoc, ← h1, ← mul_assoc, hρN, one_mul]
  have hexp := expansion_range (k := k) q hδ b c a' f i hbc (fun j hj => hd j (by omega))
    (fun j h1 h2 => hq2 j h1 (by omega)) hfc hfa hib (by omega)
  rw [hUL, hexp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd' => ?_
  by_cases hF : Fc (k := k) q b c a' e d f i = 0
  · rw [hF, zero_smul, zero_smul, mul_zero, zero_mul]
  obtain ⟨he, hdd⟩ := Fc_guard hF
  have htot := Fc_total (k := k) q hδ b c a' e d f i (by omega) (fun j hj => hd j (by omega)) hfc hfa hib (by omega) hF
  have h2 := reflect_UL (k := k) q b c a' e d (he.trans (min_le_right _ _)) (he.trans (min_le_left _ _))
    (hdd.trans (min_le_right _ _)) (hdd.trans (min_le_left _ _)) (fun j hj => hd j (by omega))
  rw [show b + c + a' = N by omega, show b + c - 2 * e + a' - 2 * d = D by omega] at h2
  rw [mul_smul_comm, smul_mul_assoc, h2, mul_assoc, hρD, mul_one]

/-- **A rung on a fused pair of rails**: `sh_{a'} W(c, b; g) · UL(a', c, b; f, i) =
Σ_d Fc(b, c, a'; g, d, f, i) κ(c, b; g) · V(a', c + b - 2g; d)`. -/
theorem rung_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ a' + c - 2 * f) (hgc : g ≤ c) (hgb : g ≤ b) :
    sh a' (Wop q c b g) * UL q a' c b f i = ∑ d ∈ Finset.range (a' + 1),
      (Fc q b c a' g d f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d : Module.End k (ModelSpace k)) := by
  rw [UL_eq_sum_UR q hδ (by omega) hd hq2 hfa hfc hib hia, Finset.mul_sum]
  have hbub : ∀ e d, e ≤ c → e ≤ b → sh a' (Wop q c b g) * UR q a' c b e d =
      if e = g then kapRec q c b g • (Vop q a' (c + b - 2 * g) d : Module.End k (ModelSpace k)) else 0 := by
    intro e d hec heb
    unfold UR
    rw [← mul_assoc, ← sh_mul]
    split_ifs with heg
    · subst heg
      rw [Wop_mul_Vop q c b e hec heb (fun j hj => hd j (by omega)), sh_smul, sh_jwAt, zero_add, smul_mul_assoc,
        jwAt_second_mul_Vop q (fun j hj => hd j (by omega))]
    · rw [channel_orth q c b g e hc hb hgc hgb hec heb (fun t ht => hd t (by omega))
        (lamRec_ne q c b g e hgc hgb hec heb (Ne.symm heg) (fun m h1 h2 => hq2 m h1 (by omega))), sh_zero, zero_mul]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_range.2 (Nat.lt_succ_of_le hgb))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [hbub g d hgc hgb]
    simp only [↓reduceIte, smul_smul]
  · intro e _ heg
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hF : Fc (k := k) q b c a' e d f i = 0
    · rw [hF, zero_smul]
    obtain ⟨he, _⟩ := Fc_guard hF
    rw [hbub e d (he.trans (min_le_right _ _)) (he.trans (min_le_left _ _))]
    simp only [heg, ↓reduceIte, smul_zero]

/-- **A rung on a fused pair of rails, one channel**: only the channel `d₀` of the next pair with the same total
colour contributes, `sh_{a'} W(c, b; g) · UL(a', c, b; f, i) = Fc(b, c, a'; g, d₀, f, i) κ(c, b; g) · V(a', b'; d₀)`. -/
theorem rung_UL_single [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g d₀ : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ a' + c - 2 * f) (hgc : g ≤ c) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ a') (htot : b + c - 2 * g + a' - 2 * d₀ = b + (c + a' - 2 * f) - 2 * i) :
    sh a' (Wop q c b g) * UL q a' c b f i =
      (Fc q b c a' g d₀ f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d₀ : Module.End k (ModelSpace k)) := by
  rw [rung_UL q hδ hb hc hd hq2 hfa hfc hib hia hgc hgb,
    Finset.sum_eq_single_of_mem d₀ (Finset.mem_range.2 (Nat.lt_succ_of_le hd₀))]
  intro d _ hdd
  by_cases hF : Fc (k := k) q b c a' g d f i = 0
  · rw [hF, zero_mul, zero_smul]
  have := Fc_total (k := k) q hδ b c a' g d f i (by omega) (fun j hj => hd j (by omega)) hfc hfa hib (by omega) hF
  obtain ⟨_, hdg⟩ := Fc_guard hF
  have h1 := hdg.trans (min_le_left _ _)
  have h2 := hdg.trans (min_le_right _ _)
  exact absurd (by omega : d = d₀) hdd

end Lightlike.TemperleyLieb
