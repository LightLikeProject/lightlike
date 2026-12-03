import Lightlike.TuraevViro.Star33BeforeStandin

/-!
# Towards the face sum of the glued host before the 3-3 move: the band of the face `234`

First reductions for joining the two guests of the stand-in word `star33BeforeWordS` along the band of the face `234`
(rev labels; the global face `012`).

* In the host cut at `0̂` and `1̂`, the band `234` is a single cup of the base, joining the second lower leg of the slot
  `0̂` to the first lower leg of the slot `1̂`. Taken out of the base (`net15jCutBot0_eq_cup`), it joins the two slots
  into one operator on the strands `124, 024` (`net15jCut01_eq_slots_cup`); the top `net15jCutTop01`, the rest of the
  base `net15jCutBot0F` and the position of the joined slot do not read the colour `234`.
* In the cut word at `1̂`, the vertex of `0̂` with its leg `234` capped against the slot leg `234` is a dual vertex
  (`net15jCut1RQ_eq_bend`): the band `234` enters it as an input, next to the band `I 0`.
* In the cut word at `1̂`, the cup `N(n + p₁, n)` with the caps of `024` and `234` is a snake (`net15jCut1RQ_eq_snake`):
  the output `234` of the vertex of `0̂` and the band `024` run straight into the outer arc `N*(0, n)`.
* The cut word at `1̂` is a bent state `N*(0, n) · sh_n G` (`net15jCut1RQ_eq_bentState`), `G` a creation operator
  (`isCreation_cut1RState`) whose only factor reading `234` is the vertex of `0̂`; between the mirrors of its windows it
  is the mirrored bent state `N*(M, n) · R(n + M) G` (`reflect_net15jCut1RQ_bent`, from `reflectOp_bentState`), with no
  projector condition.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section host

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The base of the host cut at `0̂` and `1̂` without its cup of `234`. -/
noncomputable def net15jCutBot0F : Module.End k (ModelSpace k) :=
  sh (J {0, 2, 4}) (Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
    nestCup (a ^ 2) (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) * nestCup (a ^ 2) (J {0, 2, 4}) (J {1, 2, 4}) *
    nestCup (a ^ 2) 0 (J {0, 2, 4})

/-- **The cup of `234` out of the base**: it is created last, between the strands `124` and `234 + 024` of the slots. -/
theorem net15jCutBot0_eq_cup (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) :
    (net15jCutBot0 a J I : Module.End k (ModelSpace k)) =
      nestCup (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4}) (J {2, 3, 4}) * net15jCutBot0F a J I := by
  obtain ⟨_, _, _⟩ := h3.arms
  have c1 : nestCup (a ^ 2) (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) *
      nestCup (a ^ 2) (J {0, 2, 4} + 2 * J {1, 2, 4}) (J {2, 3, 4}) =
      (nestCup (a ^ 2) (J {0, 2, 4} + 2 * J {1, 2, 4} + 2 * J {0, 1, 4}) (J {2, 3, 4}) *
        nestCup (a ^ 2) (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) : Module.End k (ModelSpace k)) := by
    have := nestCup_comm_sh (k := k) (a ^ 2) (l := J {0, 2, 4} + J {1, 2, 4}) (s := J {0, 2, 4} + 2 * J {1, 2, 4})
      (by omega) (nestCup (a ^ 2) 0 (J {2, 3, 4})) (J {0, 1, 4})
    rwa [sh_nestCup, sh_nestCup, zero_add, zero_add] at this
  have c2 := pass_Wop (k := k) (a ^ 2) (p := J {0, 2, 4}) (x := J {1, 2, 4}) (y := J {0, 1, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (s := J {0, 2, 4} + 2 * J {1, 2, 4} + 2 * J {0, 1, 4})
    (by omega) (by omega) (by omega) (nestCup (a ^ 2) 0 (J {2, 3, 4})) 1
  rw [sh_nestCup, sh_nestCup, zero_add, zero_add, mul_one, mul_one,
    show J {0, 2, 4} + 2 * J {1, 2, 4} + 2 * J {0, 1, 4} - 2 * ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) =
      J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4} by omega] at c2
  unfold net15jCutBot0 net15jCutBot0F
  simp only [mul_assoc]
  rw [← mul_assoc (nestCup _ (J {0, 2, 4} + J {1, 2, 4}) _), c1, mul_assoc, ← mul_assoc (sh _ _), c2]
  simp only [mul_assoc]

/-- **The two slots of the host cut at `0̂` and `1̂` joined by the cup of `234`**: the host is its top, the joined slot
`sh (123 + 134) X₁ · X₀ · N(124, 234)` on the strands `124, 024` at `024 + I3 + 014`, and the rest of its base; only
the joined slot reads the colour `234`. -/
theorem net15jCut01_eq_slots_cup (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (X₀ X₁ : Module.End k (ModelSpace k)) :
    (net15jCut01 a J I X₀ X₁ : Module.End k (ModelSpace k)) =
      net15jCutTop01 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
        (sh (J {1, 2, 3} + J {1, 3, 4}) X₁ * X₀ * nestCup (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4})) *
      net15jCutBot0F a J I := by
  unfold net15jCut01
  rw [net15jCutBot0_eq_cup a J I h3, sh_mul, sh_mul, sh_sh, sh_nestCup,
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) =
      J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by ring,
    show J {1, 2, 4} + (J {0, 2, 4} + I 3 + J {0, 1, 4}) = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4} by ring]
  simp only [mul_assoc]

end host

section guest

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The vertex of `0̂` of a cut word at `1̂` with its leg `234` capped against the slot leg `234`: past the vertex of
`3̂`, it is the dual vertex `W(I0, 234; 234 - i₀)`, which takes the band `234` as an input. -/
theorem cap_vertex0_bend (q : kˣ) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (hd : ∀ j, j < J {2, 3, 4} → chebD (loopVal q) j ≠ 0)
    (X : ℕ) (Z : Module.End k (ModelSpace k)) :
    nestCap q (X + 2 * J {1, 2, 4}) (J {2, 3, 4}) * (nestCap q (X + J {1, 2, 4}) (J {0, 1, 4}) *
      (sh X (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
        (sh (X + I 3 + J {0, 1, 4}) (Vop q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
          Z))) =
    nestCap q (X + J {1, 2, 4}) (J {0, 1, 4}) *
      (sh X (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
        (sh (X + I 3 + J {0, 1, 4})
          (Wop q (I 0) (J {2, 3, 4}) (J {2, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * Z)) := by
  obtain ⟨a1, a2, a3⟩ := h0.arms
  obtain ⟨b1, b2, b3⟩ := h3.arms
  have k1 : ∀ Z' : Module.End k (ModelSpace k),
      nestCap q (X + 2 * J {1, 2, 4}) (J {2, 3, 4}) * (nestCap q (X + J {1, 2, 4}) (J {0, 1, 4}) * Z') =
        nestCap q (X + J {1, 2, 4}) (J {0, 1, 4}) *
          (nestCap q (X + 2 * J {1, 2, 4} + 2 * J {0, 1, 4}) (J {2, 3, 4}) * Z') := fun Z' => by
    have := nestCap_comm_sh (k := k) q (l := X + J {1, 2, 4}) (s := X + 2 * J {1, 2, 4}) (by omega)
      (nestCap q 0 (J {2, 3, 4})) (J {0, 1, 4})
    rw [sh_nestCap, sh_nestCap, zero_add, zero_add] at this
    exact (push_aux this Z').symm
  have k2 : ∀ Z' : Module.End k (ModelSpace k),
      nestCap q (X + 2 * J {1, 2, 4} + 2 * J {0, 1, 4}) (J {2, 3, 4}) *
        (sh X (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) * Z') =
      sh X (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
        (nestCap q (X + I 3 + J {0, 1, 4} + J {1, 2, 4}) (J {2, 3, 4}) * Z') := fun Z' => by
    have := pass_Vop (k := k) q (p := X) (x := J {1, 2, 4}) (y := J {0, 1, 4})
      (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (s := X + I 3 + J {0, 1, 4} + J {1, 2, 4}) (by omega) (by omega)
      (by omega) (nestCap q 0 (J {2, 3, 4})) Z'
    rw [sh_nestCap, sh_nestCap, zero_add, zero_add,
      show X + I 3 + J {0, 1, 4} + J {1, 2, 4} + 2 * ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) =
        X + 2 * J {1, 2, 4} + 2 * J {0, 1, 4} by omega] at this
    exact this.symm
  have k3 : ∀ Z' : Module.End k (ModelSpace k),
      nestCap q (X + I 3 + J {0, 1, 4} + J {1, 2, 4}) (J {2, 3, 4}) *
        (sh (X + I 3 + J {0, 1, 4}) (Vop q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * Z') =
      sh (X + I 3 + J {0, 1, 4})
        (Wop q (I 0) (J {2, 3, 4}) (J {2, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * Z' := fun Z' => by
    have hb := nestCap_Vop_right (k := k) q (a := J {1, 2, 4}) (b := J {2, 3, 4})
      (f := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) (by omega) (by omega) hd
    rw [show J {1, 2, 4} + J {2, 3, 4} - 2 * ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) = I 0 by omega] at hb
    have := congrArg (sh (X + I 3 + J {0, 1, 4})) hb
    rw [sh_mul, sh_nestCap, show J {1, 2, 4} + (X + I 3 + J {0, 1, 4}) = X + I 3 + J {0, 1, 4} + J {1, 2, 4} by ring]
      at this
    rw [← mul_assoc, this]
  rw [k1, k2, k3]

/-- **The cut word at `1̂` with its vertex of `0̂` bent**: the cap of `234` and the vertex `V(124, 234)` of `0̂` are
the dual vertex `W(I0, 234; 234 - i₀)`, whose input `234` is the first slot leg (through the cup `N(n + p₁, n)`). -/
theorem net15jCut1RQ_eq_bend (q : kˣ) (c : k) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (hd : ∀ j, j < J {2, 3, 4} → chebD (loopVal q) j ≠ 0) :
    (net15jCut1RQ q c J I : Module.End k (ModelSpace k)) =
      let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
      let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
      let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
      let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
      let n := f234 + f024
      let p1 := f024 + I 3 + f014 + I 0
      nestCap q 0 n *
      nestCap q n f024 * nestCap q (n + f024) f124 * nestCap q (n + f024 + f124) f014 *
      sh (n + f024) (Vop q f124 f014 (arms f124 f014 (I 3))) *
      sh (n + f024 + I 3 + f014) (Wop q (I 0) f234 (f234 - arms f124 f234 (I 0))) *
      nestCup q (n + p1) n *
      sh (n + f024) (Wop q f024 f012 (arms f024 f012 (I 3))) *
      sh (n + 2 * f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
      nestCup q n f024 *
      bundleX c (modelE q) (n + f012 + f014) f134 f123 * bundleX c (modelE q) (n + f012 + f014 + f134) f034 f123 *
      nestCap q (n + f012 + f014 + f134 + f034) f013 *
      sh (n + f012) (Vop q f014 f134 (arms f014 f134 (I 2))) *
      sh (n + f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
      sh (n + f012) (Wop q f013 f034 (arms f013 f034 (I 2))) *
      sh (n + f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
      nestCup q (n + f012 + f013) f034 * nestCup q (n + f012) f013 * nestCup q (n + 2 * f012) f023 *
      nestCup q n f012 := by
  unfold net15jCut1RQ
  simp only [mul_assoc]
  rw [cap_vertex0_bend J I q h0 h3 hd]

/-- The bottom part of the host at `1̂` without its cup of `234` and its vertex of `0̂`. -/
noncomputable def host1BotF (a : kˣ) : Module.End k (ModelSpace k) :=
  sh (J {0, 2, 4}) (Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
    nestCup (a ^ 2) (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) * nestCup (a ^ 2) (J {0, 2, 4}) (J {1, 2, 4}) *
    nestCup (a ^ 2) 0 (J {0, 2, 4})

/-- **In the host form of a guest, its vertex of `0̂` feeds the slot leg `234` directly**: the bottom part of the host
at `1̂` is the vertex `V(I0, 234; 234 - i₀)` on the band `124` at `024 + I3 + 014` (the leg `234` bent up from the
dual vertex of `0̂` through its cup), above the rest `host1BotF`, which does not read the colour `234`. -/
theorem evalWordQ_host1BotWord_bend (a : kˣ) (c : k) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hd : ∀ j, j < J {2, 3, 4} → chebD (loopVal (a ^ 2)) j ≠ 0) :
    evalWordQ (k := k) a c (host1BotWord J I) =
      sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
        (Vop (a ^ 2) (I 0) (J {2, 3, 4}) (J {2, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
      host1BotF J I a := by
  obtain ⟨a1, a2, a3⟩ := h0.arms
  obtain ⟨b1, b2, b3⟩ := h3.arms
  have c1 : nestCup (a ^ 2) (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) *
      nestCup (a ^ 2) (J {0, 2, 4} + 2 * J {1, 2, 4}) (J {2, 3, 4}) =
      (nestCup (a ^ 2) (J {0, 2, 4} + 2 * J {1, 2, 4} + 2 * J {0, 1, 4}) (J {2, 3, 4}) *
        nestCup (a ^ 2) (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) : Module.End k (ModelSpace k)) := by
    have := nestCup_comm_sh (k := k) (a ^ 2) (l := J {0, 2, 4} + J {1, 2, 4}) (s := J {0, 2, 4} + 2 * J {1, 2, 4})
      (by omega) (nestCup (a ^ 2) 0 (J {2, 3, 4})) (J {0, 1, 4})
    rwa [sh_nestCup, sh_nestCup, zero_add, zero_add] at this
  have c2 := pass_Wop (k := k) (a ^ 2) (p := J {0, 2, 4}) (x := J {1, 2, 4}) (y := J {0, 1, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (s := J {0, 2, 4} + 2 * J {1, 2, 4} + 2 * J {0, 1, 4})
    (by omega) (by omega) (by omega) (nestCup (a ^ 2) 0 (J {2, 3, 4})) 1
  rw [sh_nestCup, sh_nestCup, zero_add, zero_add, mul_one, mul_one,
    show J {0, 2, 4} + 2 * J {1, 2, 4} + 2 * J {0, 1, 4} - 2 * ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) =
      J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4} by omega] at c2
  have hb := Wop_nestCup_right (k := k) (a ^ 2) (a := J {1, 2, 4}) (b := J {2, 3, 4})
    (f := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) (by omega) (by omega) hd
  rw [show J {1, 2, 4} + J {2, 3, 4} - 2 * ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) = I 0 by omega] at hb
  have hb' := congrArg (sh (J {0, 2, 4} + I 3 + J {0, 1, 4})) hb
  rw [sh_mul, sh_nestCup, show J {1, 2, 4} + (J {0, 2, 4} + I 3 + J {0, 1, 4}) =
    J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4} by ring] at hb'
  simp only [host1BotWord, host1BotF, evalWordQ, List.map, List.prod_cons, List.prod_nil, Gen.evalQ, mul_one,
    mul_assoc]
  rw [← mul_assoc (nestCup _ (J {0, 2, 4} + J {1, 2, 4}) _), c1, mul_assoc, ← mul_assoc (sh (J {0, 2, 4}) _), c2,
    ← mul_assoc, ← mul_assoc, ← hb']
  simp only [mul_assoc]

/-- **The left input of a dual vertex turned up**: `W(a, b; m)` at `y` is `V(a, c; a - m)` at `y + a`, with
`c = a + b - 2m`, which takes the right input `b` and gives `a` as an output, whose band then turns over to the left
and down into the old input by the rainbow of caps `N*(y, a)` (a snake and the bend `Wop_nestCup_left`). -/
theorem sh_Wop_eq_nestCap_Vop (q : kˣ) {a b m : ℕ} (hka : m ≤ a) (hkb : m ≤ b)
    (hd : ∀ j, j < a → chebD (loopVal q) j ≠ 0) (y : ℕ) :
    (sh y (Wop q a b m) : Module.End k (ModelSpace k)) =
      nestCap q y a * sh (y + a) (Vop q a (a + b - 2 * m) (a - m)) := by
  have s1 : (nestCap q y a * nestCup q (y + a) a : Module.End k (ModelSpace k)) = 1 := by
    have := snake_right (k := k) q (l := y) (n := a) (p := y + a) rfl 1
    rwa [mul_one] at this
  have c1 : nestCap q y a * sh (y + 2 * a) (Wop q a b m) = (sh y (Wop q a b m) * nestCap q y a :
      Module.End k (ModelSpace k)) := nestCap_comm_sh (k := k) q (le_refl y) _ a
  have hb := congrArg (sh (y + a)) (Wop_nestCup_left (k := k) q (a := a) (b := b) (f := m) hka hkb hd)
  rw [sh_mul, sh_sh, sh_nestCup, zero_add, show y + a + a = y + 2 * a by ring] at hb
  calc (sh y (Wop q a b m) : Module.End k (ModelSpace k))
      = sh y (Wop q a b m) * (nestCap q y a * nestCup q (y + a) a) := by rw [s1, mul_one]
    _ = nestCap q y a * (sh (y + 2 * a) (Wop q a b m) * nestCup q (y + a) a) := by
        rw [← mul_assoc, ← c1, mul_assoc]
    _ = _ := by rw [hb]

/-- **The vertex of `0̂` of a cut word at `1̂` turned**: after `net15jCut1RQ_eq_bend`, the dual vertex
`W(I0, 234; 234 - i₀)` is the vertex `V(I0, 124; I0 - (234 - i₀))`, which takes the band `234` from below and gives
`I0` and `124` as outputs; its output `I0` turns over to the left into the band `I0` coming from below. -/
theorem vertex0_turn (q : kˣ) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (hd : ∀ j, j < I 0 → chebD (loopVal q) j ≠ 0) (y : ℕ) :
    (sh y (Wop q (I 0) (J {2, 3, 4}) (J {2, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) :
        Module.End k (ModelSpace k)) =
      nestCap q y (I 0) *
        sh (y + I 0) (Vop q (I 0) (J {1, 2, 4}) (I 0 - (J {2, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2))) := by
  obtain ⟨a1, a2, a3⟩ := h0.arms
  rw [sh_Wop_eq_nestCap_Vop q (by omega) (by omega) hd y,
    show I 0 + J {2, 3, 4} - 2 * (J {2, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) = J {1, 2, 4} by omega]

/-- **The snake of a slot leg**: below the caps `N*(n, u)` and `N*(n + u + 2w, t)`, a nest of `n = t + u` cups at the
far end of the vertices `V(w, v; f₃)` at `n + u` and `V(w, t; f₀)` at `n + u + i₃ + v` is a snake: the output `t` of the
second vertex and the band `u` at `n` run straight on, and the two caps with the cups are gone. -/
theorem nestCap_vertices_nestCup_snake (q : kˣ) {n u w v t i3 i0 f3 f0 : ℕ} (hn : n = t + u)
    (h3 : 2 * f3 + i3 = w + v) (hf3w : f3 ≤ w) (hf3v : f3 ≤ v)
    (h0 : 2 * f0 + i0 = w + t) (hf0w : f0 ≤ w) (hf0t : f0 ≤ t) (Z : Module.End k (ModelSpace k)) :
    nestCap q n u * (nestCap q (n + u) w * (nestCap q (n + u + 2 * w) t * (nestCap q (n + u + w) v *
      (sh (n + u) (Vop q w v f3) * (sh (n + u + i3 + v) (Vop q w t f0) *
        (nestCup q (n + (u + i3 + v + i0)) n * Z)))))) =
    nestCap q (n + u) w * (nestCap q (n + u + w) v * (sh (n + u) (Vop q w v f3) *
      (sh (n + u + i3 + v) (Vop q w t f0) * Z))) := by
  have hY : ∀ s, (nestCup q s n : Module.End k (ModelSpace k)) = sh s (nestCup q 0 n) := fun s => by
    rw [sh_nestCup, zero_add]
  have hc := nestCap_comm_sh (k := k) q (l := n + u) (s := n + u) le_rfl (nestCap q 0 t) w
  rw [sh_nestCap, sh_nestCap, zero_add, zero_add] at hc
  have ha : (nestCap q n n : Module.End k (ModelSpace k)) = nestCap q n u * nestCap q (n + u) t := by
    have := nestCap_add (k := k) q n u t
    rwa [show u + t = n by omega] at this
  have key : ∀ (S : ℕ) (W : Module.End k (ModelSpace k)), S = n + n →
      sh S (nestCup q 0 n) * W = (sh (n + n) (nestCup q 0 n) * W : Module.End k (ModelSpace k)) := by
    rintro S W rfl; rfl
  rw [push_aux hc, ← mul_assoc (nestCap q n u), ← ha, hY,
    pass_Vop q (p := n + u + i3 + v) hf0w hf0t (by omega), pass_Vop q (p := n + u) hf3w hf3v (by omega),
    pass_cap q (l := n + u + w) (i := v) (by omega), pass_cap q (l := n + u) (i := w) (by omega),
    key _ _ (by omega), ← hY]
  exact snake_right q (by omega) _

/-- **The cut word at `1̂` with the snake of its slot leg `234` pulled straight**: the output `234` of the vertex of
`0̂` and the band `024` run directly into the outer arc `N*(0, n)`; the cup `N(n + p₁, n)` and the caps `N*(n, 024)`,
`N*(n + 024 + 2·124, 234)` are gone. An operator equality. -/
theorem net15jCut1RQ_eq_snake (q : kˣ) (c : k) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) :
    (net15jCut1RQ q c J I : Module.End k (ModelSpace k)) =
      let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
      let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
      let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
      let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
      let n := f234 + f024
      nestCap q 0 n *
      nestCap q (n + f024) f124 * nestCap q (n + f024 + f124) f014 *
      sh (n + f024) (Vop q f124 f014 (arms f124 f014 (I 3))) *
      sh (n + f024 + I 3 + f014) (Vop q f124 f234 (arms f124 f234 (I 0))) *
      sh (n + f024) (Wop q f024 f012 (arms f024 f012 (I 3))) *
      sh (n + 2 * f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
      nestCup q n f024 *
      bundleX c (modelE q) (n + f012 + f014) f134 f123 * bundleX c (modelE q) (n + f012 + f014 + f134) f034 f123 *
      nestCap q (n + f012 + f014 + f134 + f034) f013 *
      sh (n + f012) (Vop q f014 f134 (arms f014 f134 (I 2))) *
      sh (n + f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
      sh (n + f012) (Wop q f013 f034 (arms f013 f034 (I 2))) *
      sh (n + f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
      nestCup q (n + f012 + f013) f034 * nestCup q (n + f012) f013 * nestCup q (n + 2 * f012) f023 *
      nestCup q n f012 := by
  obtain ⟨a1, a2, a3⟩ := h0.arms
  obtain ⟨b1, b2, b3⟩ := h3.arms
  unfold net15jCut1RQ
  simp only [mul_assoc]
  rw [nestCap_vertices_nestCup_snake q rfl (by omega) b2 b3 (by omega) a2 a3]

lemma sh_cross_modelE (q : kˣ) (c : k) (t j : ℕ) :
    sh t (cross c (modelE q) j : Module.End k (ModelSpace k)) = cross c (modelE q) (j + t) := by
  unfold cross; rw [sh_add, sh_smul, sh_smul, sh_one, sh_modelE]

lemma sh_strandT_modelE (q : kˣ) (c : k) (t s : ℕ) :
    ∀ m, sh t (strandT c (modelE q) s m : Module.End k (ModelSpace k)) = strandT c (modelE q) (s + t) m
  | 0 => by simp [strandT, sh_one]
  | m + 1 => by
    simp only [strandT]
    rw [sh_mul, sh_strandT_modelE q c t s m, sh_cross_modelE, show s + m + t = s + t + m by ring]

/-- The translate of a bundle crossing of the model at any `q` and any crossing coefficient. -/
lemma sh_bundleX_modelE (q : kˣ) (c : k) (t s m : ℕ) :
    ∀ n, sh t (bundleX c (modelE q) s m n : Module.End k (ModelSpace k)) = bundleX c (modelE q) (s + t) m n
  | 0 => by simp [bundleX, sh_one]
  | n + 1 => by
    simp only [bundleX]
    rw [sh_mul, sh_bundleX_modelE q c t s m n, sh_strandT_modelE, show s + n + t = s + t + n by ring]

/-- The top of the bent state of a cut word at `1̂`: the vertex of `3̂` and the caps of `014` and `124` (the latter
against the output `124` of the vertex of `0̂`). It does not read the colour `234`. -/
noncomputable def cut1RStateTop (q : kˣ) : Module.End k (ModelSpace k) :=
  nestCap q (J {0, 2, 4}) (J {1, 2, 4}) * nestCap q (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) *
    sh (J {0, 2, 4}) (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2))

/-- The bottom of the bent state of a cut word at `1̂`: everything below the vertex of `0̂`, a state on
`024 + I3 + 014 + I0 + 034 + 023` strands. It does not read the colour `234`. -/
noncomputable def cut1RStateBot (q : kˣ) (c : k) : Module.End k (ModelSpace k) :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh f024 (Wop q f024 f012 (arms f024 f012 (I 3))) *
  sh (2 * f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
  nestCup q 0 f024 *
  bundleX c (modelE q) (f012 + f014) f134 f123 * bundleX c (modelE q) (f012 + f014 + f134) f034 f123 *
  nestCap q (f012 + f014 + f134 + f034) f013 *
  sh f012 (Vop q f014 f134 (arms f014 f134 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
  nestCup q (f012 + f013) f034 * nestCup q f012 f013 * nestCup q (2 * f012) f023 * nestCup q 0 f012

/-- **The cut word at `1̂` is a bent state**: the lower legs `(234, 024)` capped by the rainbow `N*(0, n)` against the
first outputs `(024, 234)` of the state `top · V(124, 234; i₀) · bot`, whose only factor reading the colour `234` is
the vertex of `0̂`. An operator equality. -/
theorem net15jCut1RQ_eq_bentState (q : kˣ) (c : k) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) :
    (net15jCut1RQ q c J I : Module.End k (ModelSpace k)) =
      nestCap q 0 (J {2, 3, 4} + J {0, 2, 4}) * sh (J {2, 3, 4} + J {0, 2, 4})
        (cut1RStateTop J I q * sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
          (Vop q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * cut1RStateBot J I q c) := by
  rw [net15jCut1RQ_eq_snake J I q c h0 h3]
  simp only [cut1RStateTop, cut1RStateBot, sh_mul, sh_sh, sh_nestCap, sh_nestCup, sh_bundleX_modelE, mul_assoc]
  generalize J {0, 1, 2} = x012; generalize J {0, 1, 3} = x013; generalize J {0, 1, 4} = x014
  generalize J {0, 2, 3} = x023; generalize J {0, 2, 4} = x024; generalize J {0, 3, 4} = x034
  generalize J {1, 2, 3} = x123; generalize J {1, 2, 4} = x124; generalize J {1, 3, 4} = x134
  generalize J {2, 3, 4} = x234; generalize I 0 = i0; generalize I 2 = i2; generalize I 3 = i3; generalize I 4 = i4
  simp only [add_zero, add_assoc, add_comm, add_left_comm]

lemma cross_modelE_comm_sh (q : kˣ) (c : k) {j t : ℕ} (hj : j + 1 < t) (Y : Module.End k (ModelSpace k)) :
    cross c (modelE q) j * sh t Y = sh t Y * cross c (modelE q) j := by
  unfold cross
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
    modelE_comm_sh q hj]

lemma strandT_modelE_comm_sh (q : kˣ) (c : k) {s t : ℕ} (Y : Module.End k (ModelSpace k)) :
    ∀ m, s + m < t → strandT c (modelE q) s m * sh t Y = sh t Y * strandT c (modelE q) s m
  | 0, _ => by simp [strandT]
  | m + 1, h => by
    simp only [strandT]
    rw [mul_assoc, cross_modelE_comm_sh q c (by omega), ← mul_assoc, strandT_modelE_comm_sh q c Y m (by omega),
      mul_assoc]

/-- A bundle crossing of the model at any `q` and crossing coefficient passes an operator on the strands after it. -/
lemma bundleX_modelE_comm_sh (q : kˣ) (c : k) {s m t : ℕ} (Y : Module.End k (ModelSpace k)) :
    ∀ n, s + m + n ≤ t → bundleX c (modelE q) s m n * sh t Y = sh t Y * bundleX c (modelE q) s m n
  | 0, _ => by simp [bundleX]
  | n + 1, h => by
    simp only [bundleX]
    rw [mul_assoc, bundleX_modelE_comm_sh q c Y n (by omega), ← mul_assoc,
      strandT_modelE_comm_sh q c Y m (by omega), mul_assoc]

set_option maxHeartbeats 1000000 in
/-- **The bent state of a cut word at `1̂` creates its strands at the left end**: `024 + 234` strands for the legs, then
the outputs `034 + 023`. -/
theorem isCreation_cut1RState (q : kˣ) (c : k) (hT : Net15jAdmissible J I) :
    IsCreation (J {2, 3, 4} + J {0, 2, 4} + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RStateTop J I q * sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
          (Vop q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
        cut1RStateBot J I q c : Module.End k (ModelSpace k)) := by
  intro Y
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t5.arms; obtain ⟨_, _, _⟩ := t6.arms
  obtain ⟨_, _, _⟩ := t7.arms; obtain ⟨_, _, _⟩ := t8.arms; obtain ⟨_, _, _⟩ := t9.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have pU : ∀ {l i s : ℕ}, l ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCup q l i * (sh s Y * Z) = sh (s + 2 * i) Y * (nestCup q l i * Z) :=
    fun h Z => pass_cup _ h Y Z
  have pC : ∀ {l i s : ℕ}, l + 2 * i ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCap q l i * (sh s Y * Z) = sh (s - 2 * i) Y * (nestCap q l i * Z) :=
    fun h Z => pass_cap _ h Y Z
  have pV : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y - 2 * f) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Vop q x y f) * (sh s Y * Z) = sh (s + 2 * f) Y * (sh p (Vop q x y f) * Z) :=
    fun hx hy h Z => pass_Vop _ hx hy h Y Z
  have pW : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Wop q x y f) * (sh s Y * Z) = sh (s - 2 * f) Y * (sh p (Wop q x y f) * Z) :=
    fun hx hy h Z => pass_Wop _ hx hy h Y Z
  have pX : ∀ {s₀ m n s : ℕ}, s₀ + m + n ≤ s → ∀ Z : Module.End k (ModelSpace k),
      bundleX c (modelE q) s₀ m n * (sh s Y * Z) = sh s Y * (bundleX c (modelE q) s₀ m n * Z) :=
    fun h Z => push_aux (bundleX_modelE_comm_sh q c Y _ h) Z
  conv_lhs => rw [← sh_zero_left Y, ← mul_one (sh 0 Y)]
  simp only [cut1RStateTop, cut1RStateBot, mul_assoc]
  simp (disch := omega) only [pU, pC, pV, pW, pX]
  simp only [mul_one]
  congr 2
  omega

end guest

section mirror

variable {k : Type*} [Field k]

/-- **The mirror of a state inserted after `n` strands**: for a creation operator `G` of `w` strands,
`R(n + w) · sh_n G = R(w) · G · R(n)`: the mirrored state is created at the left end, the mirrored first `n` strands
after it. No projector condition. -/
theorem reflectOp_sh_creation {w : ℕ} {G : Module.End k (ModelSpace k)} (hG : IsCreation w G) (n : ℕ) :
    reflectOp k (n + w) * sh n G = reflectOp k w * G * reflectOp k n := by
  refine model_ext fun σ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, sh_single, one_smul, reflectOp_single,
    hG.apply_single, hG.apply_single]
  generalize G (vac k) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single ρ c =>
    rw [sh_single, sh_single, rkOp_apply, rkOp_apply]
    simp only [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, reflectOp_single]
    congr 3
    funext j
    simp only [reflect, pre, tl]
    split_ifs <;> first | (congr 1; omega) | (congr 2; omega)

/-- **The mirror of a bent state**: `R(M) · N*(0, n) · sh_n G · R(n) = N*(M, n) · (R(n + M) · G)` for a creation
operator `G` of `n + M` strands; the legs, mirrored, enter from the right and are capped against the last `n` outputs of
the mirrored state. No projector condition. -/
theorem reflectOp_bentState (q : kˣ) {n M : ℕ} {G : Module.End k (ModelSpace k)} (hG : IsCreation (n + M) G) :
    reflectOp k M * (nestCap q 0 n * sh n G) * reflectOp k n = nestCap q M n * (reflectOp k (n + M) * G) := by
  have h1 := reflect_nestCap (k := k) q (n := M) (l := 0) (Nat.zero_le _) n
  have h2 := reflectOp_sh_creation hG n
  rw [show n + (n + M) = M + 2 * n by ring] at h2
  rw [← mul_assoc, h1, Nat.sub_zero, mul_assoc (nestCap q M n), h2, mul_assoc, mul_assoc, reflectOp_mul_self,
    mul_one]

end mirror

section guestMirror

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The mirrored cut word at `1̂` is a mirrored bent state**: between the mirrors of its windows, the cut word is the
mirror `R(n + M) · G` of its bent state (created at the left end), whose last `n = 234 + 024` outputs `(234, 024)`
mirrored are capped by `N*(M, n)` against the mirrored legs `(024, 234)` entering from the right. No projector
condition. -/
theorem reflect_net15jCut1RQ_bent (q : kˣ) (c : k) (hT : Net15jAdmissible J I) :
    reflectOp k (J {0, 3, 4} + J {0, 2, 3}) * net15jCut1RQ q c J I * reflectOp k (J {2, 3, 4} + J {0, 2, 4}) =
      nestCap q (J {0, 3, 4} + J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4}) *
        (reflectOp k (J {2, 3, 4} + J {0, 2, 4} + (J {0, 3, 4} + J {0, 2, 3})) *
          (cut1RStateTop J I q * sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
              (Vop q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
            cut1RStateBot J I q c)) := by
  have h0 := hT.2.2.2.2.2.2.2.2.1
  have h3 := hT.2.2.2.2.2.2.2.2.2
  rw [net15jCut1RQ_eq_bentState J I q c h0 h3]
  exact reflectOp_bentState q (isCreation_cut1RState J I q c hT)

end guestMirror

end Lightlike.TV
