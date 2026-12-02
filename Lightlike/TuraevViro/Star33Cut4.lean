import Lightlike.TuraevViro.Star33Cut
import Lightlike.TuraevViro.CraneYetterNet15jMove

/-!
# The 15j network cut at the dumbbell of `4̂`

The two vertices of the tetrahedron `4̂` in the 15j network, `W(013, 123)` below and `V(012, 023)` above, are separated
only by the top vertex of `2̂`, which acts on other strands and carries the dumbbell through (`Vop_comm_sh`). So the
network is exactly the host `net15jCut4` with the dumbbell `V W` in its cut (`net15j_eq_net15jCut4`), and with the
channel idempotent `V_e W_e` in the cut it is the 15j network with the colour `e` on `4̂` (`net15jCut4_Vop_mul_Wop`).
The closed value is linear in the operator of the cut (`closedValCut4`), which gives the gluing along `4̂` by the
4-band cut at generic `q` (`closedVal_net15jCut4_glue`).
-/

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

section words4

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The caps of the 15j network above its dumbbell of `4̂`. -/
noncomputable def net15jCutTop4 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f023 := j 0 2 3; let f034 := j 0 3 4
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034

/-- The 15j network below its dumbbell of `4̂`: the top vertex of `2̂` and everything under it. -/
noncomputable def net15jCutBot4 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- **The 15j network with its dumbbell of `4̂` cut out** and an operator `X` from the lower legs `(013, 123)` to the
upper legs `(012, 023)` in its place. -/
noncomputable def net15jCut4 (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop4 a J * sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) X * net15jCutBot4 a J I

/-- The closed value of the network cut at `4̂`, as a linear functional of the operator in the cut. -/
noncomputable def closedValCut4 : Module.End k (ModelSpace k) →ₗ[k] k where
  toFun X := closedVal (net15jCut4 a J I X)
  map_add' X Y := by simp only [net15jCut4, sh_add, mul_add, add_mul, closedVal_add]
  map_smul' c X := by
    simp only [net15jCut4, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul, RingHom.id_apply, smul_eq_mul]

/-- **The 15j network is its host at `4̂` with the dumbbell of `4̂` in the cut**: the top vertex of `2̂` carries the
bottom vertex of `4̂` through. -/
theorem net15j_eq_net15jCut4 (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jCut4 a J I
      (Vop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) *
        Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h2t
  set g := (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 with hg
  have hcomm : ∀ Y : Module.End k (ModelSpace k),
      sh (J {0, 1, 2}) (Vop (a ^ 2) (J {0, 1, 3}) (J {0, 3, 4}) g) *
        sh (J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3}) Y =
      sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) Y *
        sh (J {0, 1, 2}) (Vop (a ^ 2) (J {0, 1, 3}) (J {0, 3, 4}) g) := fun Y => by
    have h := Vop_comm_sh (a ^ 2) (a := J {0, 1, 3}) (b := J {0, 3, 4}) (e := g) (by omega) (by omega)
      (sh (J {0, 3, 4} + J {0, 1, 3}) Y)
    have h' := congrArg (sh (J {0, 1, 2})) h
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh, sh_sh] at h'
    rw [show J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3} =
        J {0, 1, 2} + (J {0, 1, 3} + J {0, 3, 4} - 2 * g) + (J {0, 3, 4} + J {0, 1, 3}) by omega,
      show J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} =
        J {0, 1, 2} + (J {0, 1, 3} + J {0, 3, 4}) + (J {0, 3, 4} + J {0, 1, 3}) by omega]
    exact h'
  unfold net15j net15jCut4 net15jCutTop4 net15jCutBot4
  simp only []
  rw [sh_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (sh (J {0, 1, 2}) _) (sh (J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3}) _), hcomm]
  simp only [mul_assoc, hg]

/-- **With the channel idempotent of colour `e` in its cut, the host at `4̂` is the 15j network with `I 4 = e`.** -/
theorem net15jCut4_Vop_mul_Wop (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) (e : ℕ) :
    (net15jCut4 a J I (Vop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - e) / 2) *
        Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - e) / 2)) :
      Module.End k (ModelSpace k)) = net15j a J (Function.update I 4 e) := by
  have h2t' : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (Function.update I 4 e 2) := by
    rwa [Function.update_of_ne (by decide)]
  rw [net15j_eq_net15jCut4 a J (Function.update I 4 e) h2t', Function.update_self]
  rfl

end words4

/-- **Gluing along the tetrahedron `4̂` by the 4-band cut (generic `q`)**: as `closedVal_net15jCut3_glue`, for the
dumbbell of `4̂` (legs `(013, 123)` below and `(012, 023)` above). -/
theorem closedVal_net15jCut4_glue [CharZero k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hab : ∀ j, j ≤ J {0, 1, 3} + J {1, 2, 3} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hab2 : ∀ j, 1 ≤ j → j ≤ J {0, 1, 3} + J {1, 2, 3} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ J {0, 1, 2} + J {0, 2, 3} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hcd2 : ∀ j, 1 ≤ j → j ≤ J {0, 1, 2} + J {0, 2, 3} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1),
      ∀ j ∈ Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1),
      Wop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) j * X * Vop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) i =
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          x i • jwAt (a ^ 2) 0 (J {0, 1, 3} + J {1, 2, 3} - 2 * i) else 0) :
    closedVal (net15jCut4 a J I (Qab (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) * X *
        Qab (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1),
        ∑ j ∈ Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1),
          if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
            (kapRec (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ *
              x i * closedVal (net15jCut4 a J I (Vop (a ^ 2) (J {0, 1, 2}) (J {0, 2, 3}) j *
                Wop (a ^ 2) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 :=
  linear_cut (a ^ 2) _ _ _ _ hab hab2 hcd hcd2 (closedValCut4 a J I) X x hS

end Lightlike.TV
