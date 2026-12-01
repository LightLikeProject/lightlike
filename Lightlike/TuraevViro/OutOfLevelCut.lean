import Lightlike.TuraevViro.Star33Schur
import Lightlike.TuraevViro.FusionRootGlue
import Lightlike.TemperleyLieb.WordTrace
import Lightlike.TemperleyLieb.VertexBend
import Lightlike.TuraevViro.QNumber

/-!
# A channel not admissible with the legs of a cut vanishes at the root of unity

Close a network `U L` on `a + b` strands with the channel idempotent `V_i W_i` of `(a, b)` inserted, where
`L : a + b → c + d` and `U : c + d → a + b` are words and the band `(c, d)` between them carries the projectors
`Q(c, d)`. At `q = e^{±iπ/r}`, if the channel `x = a + b - 2i` is within the level for `(a, b)` but `(c, d, x)` is not
admissible at the level (`¬ qAdm r c d x`), the closed value is `0` (`closedVal_word_cut_not_qAdm_root`). The Markov
trace is turned to the band (`mtr_mul_comm_word`) and fused there at the root (`closedVal_Qab_root`); every channel
`e` of `(c, d)` left in the sum differs from `x`, and the word `W_e L V_i` between the two channels vanishes
(`Wop_mul_word_mul_Vop_ne`). If a leg of the band is empty its only channel is `c + d ≠ x`, and `L V_i` vanishes
already (`closedVal_word_cut_zero_leg`).

The projectors of the band come out of the two shapes of a rung (`Qab_mul_sh_Wop_mul_Vop`,
`Qab_mul_Wop_mul_sh_Vop`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The band of a rung `sh p (W(y, z)) · V(p, y)` carries its projectors**: `Q(p, y + z - 2g)` absorbs it. -/
theorem Qab_mul_sh_Wop_mul_Vop (q : kˣ) {N p y z g f : ℕ} (hd : ∀ j, j < N → chebD (loopVal q) j ≠ 0)
    (hp : p ≤ N) (hb : y + z - 2 * g ≤ N) :
    Qab q p (y + z - 2 * g) * (sh p (Wop q y z g) * Vop q p y f) = sh p (Wop q y z g) * Vop q p y f := by
  have h1 : jwAt q p (y + z - 2 * g) * sh p (Wop q y z g) = sh p (Wop q y z g) := by
    rw [jwAt_eq_sh, ← sh_mul]; congr 1
    unfold Wop; simp only [← mul_assoc, jwAt_idem (k := k) q hb hd]
  have h2 : jwAt q 0 p * Vop q p y f = Vop q p y f := by
    unfold Vop Qab; simp only [← mul_assoc, jwAt_idem (k := k) q hp hd]
  have h3 : jwAt q 0 p * sh p (Wop q y z g) = sh p (Wop q y z g) * jwAt q 0 p :=
    jwAt_comm_sh q (u := 0) (n := p) (s := p) (by omega) _
  rw [Qab, mul_assoc, ← mul_assoc (jwAt q p _), h1, ← mul_assoc, h3, mul_assoc, h2]

/-- **The band of a rung `W(u, v) · sh u (V(v, z))` carries its projectors**: `Q(u + v - 2g, z)` absorbs it. -/
theorem Qab_mul_Wop_mul_sh_Vop (q : kˣ) {N u v z g f : ℕ} (hd : ∀ j, j < N → chebD (loopVal q) j ≠ 0)
    (hgu : g ≤ u) (hgv : g ≤ v) (ha : u + v - 2 * g ≤ N) (hz : z ≤ N) :
    Qab q (u + v - 2 * g) z * (Wop q u v g * sh u (Vop q v z f)) = Wop q u v g * sh u (Vop q v z f) := by
  set a := u + v - 2 * g with ha_def
  have c1 : jwAt q a z * Wop q u v g = Wop q u v g * jwAt q (u + v) z := by
    rw [jwAt_eq_sh q a, jwAt_eq_sh q (u + v)]
    unfold Wop
    rw [← ha_def, ← mul_assoc, ← mul_assoc, ← jwAt_comm_sh q (u := 0) (n := a) (s := a) (by omega),
      mul_assoc (jwAt q 0 a) (sh a _) (nestCap q (u - g) g),
      ← nestCap_comm_sh q (s := a) (l := u - g) (by omega) _ g,
      show a + 2 * g = u + v by omega, mul_assoc, mul_assoc, mul_assoc,
      ← CSub_comm_sh_pred q (Qab_mem q u v) _]
    simp only [mul_assoc]
  have c2 : jwAt q (u + v) z * sh u (Vop q v z f) = sh u (Vop q v z f) := by
    rw [show (jwAt q (u + v) z : Module.End k (ModelSpace k)) = sh u (jwAt q v z) by rw [sh_jwAt, add_comm],
      ← sh_mul]
    congr 1
    unfold Vop Qab
    have hc : jwAt q v z * jwAt q 0 v = (jwAt q 0 v * jwAt q v z : Module.End k (ModelSpace k)) := by
      rw [jwAt_eq_sh q v]; exact (jwAt_comm_sh q (u := 0) (n := v) (s := v) (by omega) _).symm
    have hi : jwAt q v z * jwAt q v z = (jwAt q v z : Module.End k (ModelSpace k)) := by
      rw [jwAt_eq_sh q v, ← sh_mul, jwAt_idem (k := k) q hz hd]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hc, mul_assoc (jwAt q 0 v), hi]
  have c3 : jwAt q 0 a * Wop q u v g = Wop q u v g := by
    unfold Wop; rw [← ha_def]; simp only [← mul_assoc, jwAt_idem (k := k) q ha hd]
  rw [Qab, mul_assoc, ← mul_assoc (jwAt q a z), c1, mul_assoc, c2, ← mul_assoc, c3]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- With one leg of the band empty, the dual vertex of its only channel is the projector of the band. -/
theorem Wop_zero_eq_Qab_of_zero (q : ℂˣ) {c d : ℕ} (h0 : c = 0 ∨ d = 0)
    (hd : ∀ j, j < c + d → chebD (loopVal q) j ≠ 0) : Wop q c d 0 = Qab q c d := by
  rcases h0 with rfl | rfl
  · simp only [Wop, Qab, nestCap, zero_add, Nat.sub_zero, Nat.mul_zero, mul_one]
    rw [show (jwAt q 0 0 : Module.End ℂ (ModelSpace ℂ)) = 1 by simp [jwAt, jw_zero], one_mul]
    exact jwAt_idem (k := ℂ) q le_rfl (fun j hj => hd j (by omega))
  · simp only [Wop, Qab, nestCap, add_zero, Nat.sub_zero, Nat.mul_zero, mul_one]
    rw [show (jwAt q c 0 : Module.End ℂ (ModelSpace ℂ)) = 1 by simp [jwAt, jw_zero], mul_one]
    exact jwAt_idem (k := ℂ) q le_rfl (fun j hj => hd j (by omega))

/-- The zero-leg case of `closedVal_word_cut_not_qAdm_root`: the band `(c, d)` with `c = 0` or `d = 0` has the one
channel `c + d`, which differs from `x`, so `L V_i = W_0 L V_i = 0`. -/
theorem closedVal_word_cut_zero_leg {r a b c d i : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hδ : loopVal (qE θ₀) ≠ 0) (hc' : c ≤ r - 2) (hd' : d ≤ r - 2) (hia : i ≤ a) (hib : i ≤ b)
    (hx : a + b - i ≤ r - 2)
    (hout : ¬ qAdm r c d (a + b - 2 * i)) (h0 : c = 0 ∨ d = 0) {U L : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hL : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (L θ)) (hQ : Qab (qE θ₀) c d * L θ₀ = L θ₀) :
    closedVal (nestCap (qE θ₀) 0 (a + b) * U θ₀ * L θ₀ * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) *
      nestCup (qE θ₀) 0 (a + b)) = 0 := by
  unfold qAdm Lightlike.Pentagon.Tri at hout
  have hW := Wop_zero_eq_Qab_of_zero (qE θ₀) h0 (fun t ht => hθ₀.chebD_ne hr (by omega))
  have hkill : Wop (qE θ₀) c d 0 * L θ₀ * Vop (qE θ₀) a b i = 0 :=
    Wop_mul_word_mul_Vop_ne (qE θ₀) hδ hia hib (Nat.zero_le _) (Nat.zero_le _) (by omega) (hL θ₀)
      (fun t ht => hθ₀.chebD_ne hr (by omega))
  rw [hW, hQ] at hkill
  rw [show nestCap (qE θ₀) 0 (a + b) * U θ₀ * L θ₀ * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) *
      nestCup (qE θ₀) 0 (a + b) = nestCap (qE θ₀) 0 (a + b) * U θ₀ * (L θ₀ * Vop (qE θ₀) a b i) *
        (Wop (qE θ₀) a b i * nestCup (qE θ₀) 0 (a + b)) by simp only [mul_assoc], hkill]
  simp [closedVal]

/-- **A channel which is not admissible with the legs of a cut vanishes at the root of unity.** Let
`L θ : a + b → c + d` and `U θ : c + d → a + b` be words, the band `(c, d)` carrying the projectors `Q(c, d) L = L`,
`c, d ≤ r - 2`, and the product `L V_i W_i U` with continuous entries. If the channel `x = a + b - 2i` is within the
level for `(a, b)` (`a + b - i ≤ r - 2`) but `(c, d, x)` is not admissible at the level (`¬ qAdm r c d x`: a triangle
inequality or the level bound fails), then at `q = e^{±iπ/r}` the closure of `U L V_i W_i` vanishes. -/
theorem closedVal_word_cut_not_qAdm_root {r a b c d i : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hc' : c ≤ r - 2) (hd' : d ≤ r - 2) (hia : i ≤ a) (hib : i ≤ b)
    (hx : a + b - i ≤ r - 2) (hout : ¬ qAdm r c d (a + b - 2 * i))
    {U L : ℝ → Module.End ℂ (ModelSpace ℂ)} (hU : ∀ θ, IsTLWord (qE θ) (c + d) (a + b) (U θ))
    (hL : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (L θ)) (hQ : Qab (qE θ₀) c d * L θ₀ = L θ₀)
    (hYn : EntryCont (c + d) (c + d)
      (fun θ => L θ * (Vop (qE θ) a b i * Wop (qE θ) a b i) * U θ) θ₀)
    (hY2 : EntryCont (2 * (c + d)) (2 * (c + d))
      (fun θ => L θ * (Vop (qE θ) a b i * Wop (qE θ) a b i) * U θ) θ₀) :
    closedVal (nestCap (qE θ₀) 0 (a + b) * U θ₀ * L θ₀ * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) *
      nestCup (qE θ₀) 0 (a + b)) = 0 := by
  have hout' := hout
  unfold qAdm Lightlike.Pentagon.Tri at hout'
  have hr3 : 3 ≤ r := by
    by_contra h
    exact hout' ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  set q₀ := qE θ₀
  have hδ : loopVal q₀ ≠ 0 := by simpa [chebD] using hθ₀.chebD_ne hr (n := 1) (by omega)
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · exact closedVal_word_cut_zero_leg hθ₀ hr hδ hc' hd' hia hib hx hout (Or.inl hc0) hL hQ
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · exact closedVal_word_cut_zero_leg hθ₀ hr hδ hc' hd' hia hib hx hout (Or.inr hd0) hL hQ
  have hVW : ∀ θ, IsTLWord (qE θ) (a + b) (a + b) (Vop (qE θ) a b i * Wop (qE θ) a b i) := fun θ => by
    have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i) hia hib
      (by omega)
    have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i) hia hib
      (by omega)
    rw [sh_zero_left] at hV hW
    exact (hV.cast_counts rfl (by omega)).mul (hW.cast_counts (by omega) rfl)
  have hY : ∀ θ, IsTLWord (qE θ) (c + d) (c + d) (L θ * (Vop (qE θ) a b i * Wop (qE θ) a b i) * U θ) :=
    fun θ => ((hL θ).mul (hVW θ)).mul (hU θ)
  -- turn the trace to the band
  have e1 : closedVal (nestCap q₀ 0 (a + b) * U θ₀ * L θ₀ * (Vop q₀ a b i * Wop q₀ a b i) * nestCup q₀ 0 (a + b)) =
      closedVal (nestCap q₀ 0 (c + d) * (fun _ => (1 : Module.End ℂ (ModelSpace ℂ))) θ₀ * Qab q₀ c d *
        (fun θ => L θ * (Vop (qE θ) a b i * Wop (qE θ) a b i) * U θ) θ₀ * nestCup q₀ 0 (c + d)) := by
    have h := mtr_mul_comm_word q₀ (hU θ₀) ((hL θ₀).mul (hVW θ₀))
    unfold mtr at h
    simp only [mul_one, ← mul_assoc] at h ⊢
    rw [h, mul_assoc (nestCap q₀ 0 (c + d)) (Qab q₀ c d) (L θ₀), hQ]

  rw [e1, closedVal_Qab_root hθ₀ hr hc hd hc' hd' (fun _ => Subalgebra.one_mem _)
    (fun θ => (hY θ).mem_CSub) (EntryCont.one _ _) hYn (EntryCont.one _ _) hY2]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
  have hj1 := Finset.mem_range.mp hj1
  have hkill : Wop q₀ c d j * L θ₀ * Vop q₀ a b i = 0 :=
    Wop_mul_word_mul_Vop_ne q₀ hδ hia hib (by omega) (by omega) (by omega) (hL θ₀)
      (fun t ht => hθ₀.chebD_ne hr (by omega))
  have hkill' : Wop (qE θ₀) c d j * L θ₀ * Vop (qE θ₀) a b i = 0 := hkill
  rw [show nestCap (qE θ₀) 0 (c + d) * 1 * (Vop (qE θ₀) c d j * Wop (qE θ₀) c d j) *
      (L θ₀ * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * U θ₀) * nestCup (qE θ₀) 0 (c + d) =
      nestCap (qE θ₀) 0 (c + d) * Vop (qE θ₀) c d j * (Wop (qE θ₀) c d j * L θ₀ * Vop (qE θ₀) a b i) *
        (Wop (qE θ₀) a b i * U θ₀ * nestCup (qE θ₀) 0 (c + d)) by simp only [one_mul, mul_assoc], hkill']
  simp [closedVal]

end Lightlike.TV
