import Mathlib
import Lightlike.TuraevViro.Star33Words
import Lightlike.TemperleyLieb.CrossingPushPlanar
import Lightlike.TemperleyLieb.MirrorTree
import Lightlike.TemperleyLieb.GramVanish

/-!
# The rotation of the 15j network over the point at infinity

* **Sphericality for a band with a projector.** Take a closed network whose band of `n` strands runs down the left
  side, closed by an outer arc. Its closed value equals the closed value with the arc taken over the point at infinity
  to the right side, when the operator on the band is a Temperley–Lieb element that the Jones–Wenzl projector absorbs
  (`closedVal_left_eq_mtr`).
* **The reason is the mirror symmetry of the projector:** its left trace is its Markov trace, `Δ_n`
  (`closedVal_ltr_jwAt`, from `jwAt_mirror` and the mirror of the rainbows `reflect_nestCap`, `reflect_nestCup`).
* **For the 15j network:**
  - the network is the left closure of the operator `net15jArc` on the band of the face `024` (`net15j_eq_left`);
  - the network rotated over infinity is its right closure (`net15jRot_eq_right`);
  - the projector of the top vertex of `3̂` absorbs that operator (`jwAt_mul_net15jArc`).

  Hence the closed values agree (`closedVal_net15j_eq_rot`), given that `net15jArc` is a Temperley–Lieb element of
  `f024` strands.
-/

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

lemma reflectOp_zero : reflectOp k 0 = 1 := by
  refine model_ext fun σ => ?_
  have : reflect 0 σ = σ := by funext j; simp [reflect]
  simp [this]

/-- The mirror of a rainbow of caps. -/
theorem reflect_nestCap (q : kˣ) {l n : ℕ} (hl : l ≤ n) : ∀ i,
    reflectOp k n * nestCap q l i = nestCap q (n - l) i * reflectOp k (n + 2 * i)
  | 0 => by simp [nestCap]
  | i + 1 => by
    have hc := reflect_capOp (k := k) q (l + i) (n - l + i)
    rw [show l + i + (n - l + i) = n + 2 * i by omega, show n + 2 * i + 2 = n + 2 * (i + 1) by omega] at hc
    simp only [nestCap]
    rw [← mul_assoc, reflect_nestCap q hl i, mul_assoc, hc, ← mul_assoc]

/-- **The left trace of the Jones–Wenzl projector** is `Δ_n`, as its Markov trace. -/
theorem closedVal_ltr_jwAt (q : kˣ) {n : ℕ} (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    closedVal (nestCap q 0 n * jwAt q n n * nestCup q 0 n) = chebD (loopVal q) n := by
  have h1 := reflect_nestCap (k := k) q (le_refl 0) n
  have h2 := reflect_nestCup (k := k) q (le_refl 0) n
  have h3 := reflect_jwAt (k := k) q n 0 n hd
  simp only [Nat.sub_self, reflectOp_zero, one_mul, mul_one, zero_add] at h1 h2
  rw [show n + 0 + n = 2 * n by ring] at h3
  calc closedVal (nestCap q 0 n * jwAt q n n * nestCup q 0 n)
      = closedVal (nestCap q 0 n * reflectOp k (2 * n) * jwAt q n n * nestCup q 0 n) := by rw [← h1]
    _ = closedVal (nestCap q 0 n * (reflectOp k (2 * n) * jwAt q n n) * nestCup q 0 n) := by simp only [mul_assoc]
    _ = closedVal (nestCap q 0 n * jwAt q 0 n * (reflectOp k (2 * n) * nestCup q 0 n)) := by
        rw [h3]; simp only [mul_assoc]
    _ = chebD (loopVal q) n := by rw [h2]; exact closedVal_trace_jw q n hd n le_rfl

/-- **An outer arc over the point at infinity**: the left closure of an operator on `n` strands that the projector
`p_n` absorbs on the left is its Markov trace. -/
theorem closedVal_left_eq_mtr (q : kˣ) {n : ℕ} (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0)
    {O : Module.End k (ModelSpace k)} (hO : O ∈ CSub q (n - 1)) (hp : jwAt q 0 n * O = O) :
    closedVal (nestCap q 0 n * sh n O * nestCup q 0 n) = mtr q n O := by
  obtain ⟨ε, -, h2⟩ := proj_absorb q hd hO
  rw [hp] at h2
  rw [h2, sh_smul, sh_jwAt, zero_add, mul_smul_comm, smul_mul_assoc, closedVal_smul, closedVal_ltr_jwAt q hd,
    mtr_smul, mtr_jwAt q hd]

lemma sh_zero_left (T : Module.End k (ModelSpace k)) : sh 0 T = T := by
  refine model_ext fun σ => ?_
  have h1 : pre 0 σ = id := by funext ρ j; simp [pre]
  have h2 : tl 0 σ = σ := by funext j; simp [tl]
  rw [sh_single, h1, h2, Finsupp.lmapDomain_id, one_smul]; rfl

section arc

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the 15j network above the cap of the face `024`: the caps of `012`, `023`, `013`, `034`, the
vertices of `4̂` and `2̂`, the cup of `013` and the two crossings. -/
noncomputable def net15jUpper : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134

/-- The part of the 15j network below the cap of the face `024`, on the right of the left legs of its arc: the
vertices of `1̂`, `0̂`, `3̂` and the cups of `014`, `234`, `124`; its input is the right legs of the arc. -/
noncomputable def net15jLower : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4; let f234 := j 2 3 4; let f124 := j 1 2 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh 0 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh 0 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q f124 f014 * nestCup q (2 * f124) f234 * nestCup q 0 f124

/-- **The 15j network opened at the arc of the face `024`**: the operator on the `f024` strands of that band. -/
noncomputable def net15jArc : Module.End k (ModelSpace k) :=
  sh (J {0, 2, 4}) (net15jUpper a J I) * net15jLower a J I

/-- The 15j network is the left closure of the operator on the band of `024`. -/
theorem net15j_eq_left (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15j a J I : Module.End k (ModelSpace k)) =
      nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (net15jArc a J I) * nestCup (a ^ 2) 0 (J {0, 2, 4}) := by
  have hc := nestCap_comm_sh (k := k) (a ^ 2) (le_refl 0) (net15jUpper a J I) (J {0, 2, 4})
  rw [sh_zero_left, zero_add] at hc
  rw [net15jArc, sh_mul, sh_sh, ← two_mul, ← mul_assoc, hc]
  simp only [net15j, net15jUpper, net15jLower, sh_mul, sh_sh, sh_nestCup, bandCross,
    mul_assoc]
  simp only [zero_add]
  simp only [two_mul, zero_add, add_assoc, add_comm, add_left_comm]

/-- The rotated 15j network is the right closure of the operator on the band of `024`. -/
theorem net15jRot_eq_right (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15jRot a J I : Module.End k (ModelSpace k)) =
      nestCap (a ^ 2) 0 (J {0, 2, 4}) * net15jArc a J I * nestCup (a ^ 2) 0 (J {0, 2, 4}) := by
  rw [← mul_one (net15jRot a J I), ← mul_one (nestCup (a ^ 2) 0 (J {0, 2, 4}))]
  simp only [net15jRot, net15jRotTop, net15jRotBase, net15jArc, net15jUpper, net15jLower, sh_mul, sh_sh,
    sh_nestCap, sh_nestCup, bandCross, sh_bundleX_add, mul_assoc, zero_add, sh_zero_left]
  simp (disch := omega) only [order_cup_cup]
  simp (disch := omega) only [Nat.sub_eq_zero_of_le]
  simp only [two_mul, add_assoc, add_comm, add_left_comm, mul_one]

/-- The projector of the band of `024` absorbs the operator on that band (it is the projector of the top vertex
of `3̂`). -/
theorem jwAt_mul_net15jArc (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hd : ∀ j, j < J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    jwAt (a ^ 2) 0 (J {0, 2, 4}) * net15jArc a J I = (net15jArc a J I : Module.End k (ModelSpace k)) := by
  set f := J {0, 2, 4} with hf
  rcases Nat.eq_zero_or_pos f with h0 | hpos
  · rw [h0]; exact one_mul _
  have hmem : (jwAt (a ^ 2) 0 f : Module.End k (ModelSpace k)) ∈ CSub (a ^ 2) (f - 1) := by
    simpa using jwAt_mem (k := k) (a ^ 2) 0 f
  have comm : ∀ s, f ≤ s → ∀ Y : Module.End k (ModelSpace k),
      jwAt (a ^ 2) 0 f * sh s Y = sh s Y * jwAt (a ^ 2) 0 f :=
    fun s hs Y => CSub_comm_sh (a ^ 2) (by omega) hmem Y
  have idem := jwAt_idem (k := k) (a ^ 2) (le_refl f) hd
  have hV : ∀ y i, jwAt (a ^ 2) 0 f * Vop (a ^ 2) f y i = (Vop (a ^ 2) f y i : Module.End k (ModelSpace k)) :=
    fun y i => by simp only [Vop, Qab, ← mul_assoc, idem]
  simp only [net15jArc, net15jLower, ← hf, mul_assoc]
  rw [← mul_assoc, comm f le_rfl, mul_assoc, ← mul_assoc (jwAt _ 0 f), comm _ (by omega), mul_assoc,
    ← mul_assoc (jwAt _ 0 f), comm _ (by omega), mul_assoc, ← mul_assoc (jwAt _ 0 f), sh_zero_left, hV]

/-- **(i-a) The rotation of the 15j network over the point at infinity**: the arc of the face `024` taken from the
left side to the right side keeps the closed value, given that the operator on its band is a Temperley–Lieb element
of `f024` strands. -/
theorem closedVal_net15j_eq_rot (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hd : ∀ j, j < J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hO : net15jArc a J I ∈ CSub (k := k) (a ^ 2) (J {0, 2, 4} - 1)) :
    closedVal (net15j a J I : Module.End k (ModelSpace k)) = closedVal (net15jRot a J I) := by
  rw [net15j_eq_left, closedVal_left_eq_mtr _ hd hO (jwAt_mul_net15jArc a J I hd), net15jRot_eq_right, mtr]

end arc

end Lightlike.TV
