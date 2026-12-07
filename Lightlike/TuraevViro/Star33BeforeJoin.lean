import Lightlike.TuraevViro.Star33BeforeStandin
import Lightlike.TuraevViro.GlobalJoinOpen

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
* **The band `024` unwrapped** (`wrap_band_snake`, generic; `net15jCut01_wrap` on the host): with a bent state
  `Q₁ · N*(0, 234 + 024) · sh G` in the slot `1̂`, the outer cup `024` of the host base and the inner cap of the bent
  state are a snake, and so are the cup `234` of the joined slot and the outer cap: `G` is created first, its band `024`
  runs up the far left in place of the outer cup, its band `234` enters the slot `0̂` directly. A planar operator
  identity (the guest state sits at the right end of the closed word), no rotation and no projector condition. On the
  stand-in word: `star33BeforeWordS_wrap`, with the projector pair of the slot moved into the state (`slot1_bent`).
* **The face `012` as a dumbbell** (`star33BeforeWordS_dumbbell`, closed: `closedVal_star33BeforeWord_dumbbell`): the
  vertices of `0̂` of both guests, joined by the band `234` of the host (the face `012`, colour `f`), are the dumbbell
  `V(g, e; i) · W(g, e; i)` at `024` on the bundle `(g, e) = (c₁ {0, 2, 3}, c₁ {0, 1, 2, 3})`, `i = (g + e - f)/2`,
  between the costate `star33DumbT` and the state `cut1RState0` of `01235`, which do not read `f`
  (`star33Dumb_update`). Three vertex bends, no rotation, an operator identity: the vertex of `0̂` of each guest bent
  into a dual vertex `W(124, I0; i)` by its cap of `124` (`cut1RState_eq_bend`); in the slot `0̂` the mirrored one
  (`reflect_sh_Wop'`) under the rainbow of the slot turned into `V(124, I0; i)` on the second lower leg
  (`nestCap_Wop_eq_nestCap_Vop`, `slot0_mirror_vertex`), then carried down past the base onto the output `234` of the
  other (`cut01_dumbbell`); the slot projectors on `234` are absorbed by the vertex (`sh_Vop_mul_Qab`).
* **The face sum over `012`**: the costate and the state of the dumbbell are words with continuous entries in the angle
  (`isTLWord_cut01DumbT`, `entryCont_cut01DumbT`, `isTLWord_cut1RState0`, `entryCont_cut1RState0`), so the fusion at the
  root (`closedVal_mid_band_Qab_root`) fuses the bundle `(g, e)`: `closedVal_star33Dumb_Qab` (channels `i`, weights
  `κ_i⁻¹`); each channel is the glued host recoloured at `012` (`closedVal_star33Dumb_term`), giving the face sum
  `closedVal_star33Before_face_sum_kap` and, with `κ_i⁻¹ = Δ_f / θ(g, e, f)`, `closedVal_star33Before_face_sum`, under
  the admissibility of every recoloured host.
* **The vertices `W(123, 134; I0)` as a dumbbell on the band `I0`** (`star33Dumb_I0_vertex`, generic
  `cut01_I0_vertex`): in the f-summed word `star33DumbT · sh_024 Q(g, e) · cut1RState0` the vertex `W(x, y; j)` of the
  guest `01235` (`x, y = c₁ {1, 2, 3}, c₁ {0, 1, 3}`, `j = (x + y - e)/2`) is pulled out of its state past three far
  operators (`cut1RState0_eq_W`), and the mirrored one of the guest `01234` is turned onto the band `e`
  (`slot0_I0_vertex`: `reflect_sh_Wop'`, then `nestCap_Wop_eq_nestCap_Vop`, the one bend) and carried down past the base
  of the host, its input absorbing the projector on `e`: `T' · sh_(024 + g) (V(x, y; j) · W(x, y; j)) · B'` with
  `T' = star33DumbTW`, `B' = star33DumbBW`, which do not read `e` (`star33DumbI0_update`). One vertex bend, no rotation.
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

section wrap

variable {k : Type*} [Field k]

theorem _root_.Lightlike.TemperleyLieb.IsTLWord.passesAt {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) :
    PassesAt n m X := by
  induction hX with
  | one => intro Y; simp
  | csub _ hZ ih => intro Y; rw [mul_assoc, ih, ← mul_assoc, CSub_comm_sh_pred _ hZ, mul_assoc]
  | cup j _ hj ih => intro Y; rw [mul_assoc, ih, ← mul_assoc, cupOp_comm_sh _ hj, mul_assoc]
  | cap j _ hj ih => intro Y; rw [mul_assoc, ih, ← mul_assoc, capOp_comm_sh _ hj, mul_assoc]

/-- The colours met by the vertices of `0̂` of both guests in the reversed labels: `I0 = c(0123)`, the leg `124` is
`c(023)`, the leg `234` is the face `c(012)`, which is also the band `234` of the host. -/
lemma star33_I0_shared (c : Finset (Fin 6) → ℕ) :
    revI (locTet v01235 c) 0 = c {0, 1, 2, 3} ∧ revI (locTet v01234 c) 0 = c {0, 1, 2, 3} ∧
    revJ (locCol v01235 c) {1, 2, 4} = c {0, 2, 3} ∧ revJ (locCol v01234 c) {1, 2, 4} = c {0, 2, 3} ∧
    revJ (locCol v01235 c) {2, 3, 4} = c {0, 1, 2} ∧ revJ (locCol v01234 c) {2, 3, 4} = c {0, 1, 2} ∧
    revJ (locCol v01245 c) {2, 3, 4} = c {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [revI, revJ, locTet, locCol] <;> congr 1 <;> decide

lemma passesAt_cast {n m n' m' : ℕ} {Z : Module.End k (ModelSpace k)} (h : PassesAt n m Z) (h1 : n = n')
    (h2 : m = m') : PassesAt n' m' Z := h1 ▸ h2 ▸ h

/-- **A band wrapped round a state and capped against a bent state at the right end is a snake.** Below: the outer cup
`N(0, L)` around a state `E` (`K + h` strands), the cup `N(h, F)` after it, a slot `X₀` on `(h, F)` with `P` outputs;
above: a bent state `N*(0, F + L) · sh G` on the last `F + L` strands. The cup `L` with the inner cap and the cup `F`
with the outer cap are snakes: `G` is created first, its first `L` outputs take the place of the outer cup, its next `F`
outputs enter `X₀`. Operators, any `G`; no rotation. -/
theorem wrap_band_snake (q : kˣ) {L K h F P : ℕ} {E X₀ Q₁ G : Module.End k (ModelSpace k)}
    (hE : IsCreation (K + h) E) (hX : PassesAt (h + F) P X₀) :
    sh (L + K) (sh P (Q₁ * nestCap q 0 (F + L) * sh (F + L) G) * X₀ * nestCup q h F) * (sh L E * nestCup q 0 L) =
      sh (L + K) (sh P Q₁ * X₀) * sh L E * G := by
  have pV'' : PassesAt 0 (K + P + F) (sh K X₀ * (nestCup q (K + h) F * E)) := by
    have p1 : PassesAt 0 (K + h) E := passesAt_zero_iff.mpr hE
    have p2 : PassesAt (K + h) (K + h + 2 * F) (nestCup q (K + h) F : Module.End k (ModelSpace k)) :=
      passesAt_nestCup q _ _
    have p3 : PassesAt (K + h + 2 * F) (K + P + F) (sh K X₀) := passesAt_cast ((hX.sh K).add F) (by omega) (by omega)
    exact (p1.mul p2).mul p3
  generalize hVdef : sh K X₀ * (nestCup q (K + h) F * E) = V at pV''
  have hV : IsCreation (K + P + F) V := passesAt_zero_iff.mp pV''
  have pW : PassesAt 0 (L + K + P + F + L) (sh L V * nestCup q 0 L) := by
    have p1 : PassesAt 0 (2 * L) (nestCup q 0 L : Module.End k (ModelSpace k)) :=
      passesAt_cast (passesAt_nestCup q 0 L) rfl (by omega)
    have p2 : PassesAt (2 * L) (L + K + P + F + L) (sh L V) := passesAt_cast ((pV''.sh L).add L) (by omega) (by omega)
    exact p1.mul p2
  have hW : IsCreation (L + K + P + F + L) (sh L V * nestCup q 0 L) := passesAt_zero_iff.mp pW
  -- the left side with the state `V` below the caps of the bent state
  have eL : sh (L + K) (sh P (Q₁ * nestCap q 0 (F + L) * sh (F + L) G) * X₀ * nestCup q h F) *
      (sh L E * nestCup q 0 L) = sh (L + K + P) Q₁ * (nestCap q (L + K + P) F * (nestCap q (L + K + P + F) L *
        (sh (L + K + P + F + L) G * (sh L V * nestCup q 0 L)))) := by
    rw [← hVdef]
    simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, nestCap_add, mul_assoc, zero_add]
    simp only [add_comm, add_left_comm]
  -- the inner cap of the bent state against the outer cup: a snake
  have c1 : nestCap q (L + K + P + F) L * sh L V = (sh L V * nestCap q L L : Module.End k (ModelSpace k)) := by
    have := congrArg (sh L) (hV (nestCap q 0 L))
    rw [sh_mul, sh_mul, sh_sh, sh_nestCap, sh_nestCap, zero_add, zero_add,
      show L + (K + P + F) = L + K + P + F by ring] at this
    exact this.symm
  -- the outer cap of the bent state past the guest slot `X₀`, against the cup of `F`: a snake
  have c2 : nestCap q (L + K + P) F * sh (L + K) X₀ =
      (sh (L + K) X₀ * nestCap q (L + K + h + F) F : Module.End k (ModelSpace k)) := by
    have := congrArg (sh (L + K)) (hX (nestCap q 0 F))
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_nestCap, sh_nestCap, zero_add, zero_add,
      show L + K + (h + F) = L + K + h + F by ring, show L + K + P = L + K + P by rfl] at this
    exact this.symm
  have eV : sh L V = sh (L + K) X₀ * (nestCup q (L + K + h) F * sh L E) := by
    rw [← hVdef, sh_mul, sh_mul, sh_sh, sh_nestCup, show K + h + L = L + K + h by ring]
  rw [eL, ← hW G, mul_assoc (sh L V), ← mul_assoc (nestCap q _ L), c1, mul_assoc,
    snake_left q (l := 0) (n := L) (p := L) (by ring), eV, mul_assoc (sh (L + K) X₀), ← mul_assoc (nestCap q _ F), c2,
    mul_assoc]
  simp only [mul_assoc]
  rw [snake_left q (l := L + K + h) (n := F) (p := L + K + h + F) rfl, sh_mul, sh_sh]
  simp only [mul_assoc]

end wrap

section hostWrap

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The base of the host cut at `0̂` and `1̂` inside its outermost cup of `024`: the vertex of `3̂` and the cups of
`014`, `124`, a state on `I3 + 014 + 124` strands. -/
noncomputable def host0E : Module.End k (ModelSpace k) :=
  Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) *
    nestCup (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) * nestCup (a ^ 2) 0 (J {1, 2, 4})

lemma net15jCutBot0F_eq_wrap :
    (net15jCutBot0F a J I : Module.End k (ModelSpace k)) =
      sh (J {0, 2, 4}) (host0E a J I) * nestCup (a ^ 2) 0 (J {0, 2, 4}) := by
  unfold net15jCutBot0F host0E
  rw [sh_mul, sh_mul, sh_nestCup, sh_nestCup, zero_add, add_comm (J {1, 2, 4}) (J {0, 2, 4})]

lemma isCreation_wop_cups (q : kˣ) {x y i : ℕ} (h : IsTriad x y i) :
    IsCreation (i + y + x) (Wop q x y ((x + y - i) / 2) * nestCup q x y * nestCup q 0 x :
      Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _⟩ := h.arms
  have p1 : PassesAt 0 (2 * x) (nestCup q 0 x : Module.End k (ModelSpace k)) :=
    passesAt_cast (passesAt_nestCup _ 0 _) rfl (by omega)
  have p2 : PassesAt (2 * x) (2 * x + 2 * y) (nestCup q x y : Module.End k (ModelSpace k)) :=
    passesAt_cast ((passesAt_nestCup _ _ _).add x) (by omega) (by omega)
  have p3 : PassesAt (2 * x + 2 * y) (i + y + x) (Wop q x y ((x + y - i) / 2) : Module.End k (ModelSpace k)) := by
    have := (passesAt_sh_Wop (k := k) q 0 (a := x) (b := y) (e := (x + y - i) / 2) (by omega) (by omega)).add (y + x)
    rw [sh_zero_left] at this
    exact passesAt_cast this (by omega) (by omega)
  rw [mul_assoc]
  exact passesAt_zero_iff.mp ((p1.mul p2).mul p3)

lemma isCreation_host0E (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) :
    IsCreation (I 3 + J {0, 1, 4} + J {1, 2, 4}) (host0E a J I : Module.End k (ModelSpace k)) :=
  isCreation_wop_cups (a ^ 2) h3

/-- **The host cut at `0̂` and `1̂` with a bent state in the slot `1̂`, its band `024` unwrapped**: when the slot `1̂`
holds `Q₁ · N*(0, 234 + 024) · sh G` (a bent state `G` whose first outputs `(024, 234)` are capped against the lower
legs), the outermost cup `024` of the base and the cap of `024` are a snake, and so are the cup `234` of the joined slot
and the cap of `234`: the state `G` is created first, its band `024` takes the place of the outer cup of the base, and
its band `234` enters the slot `0̂` directly as its second lower leg. No rotation, no projector condition. -/
theorem net15jCut01_wrap (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (X₀ Q₁ G : Module.End k (ModelSpace k))
    (hX : PassesAt (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) X₀) :
    (net15jCut01 a J I X₀ (Q₁ * nestCap (a ^ 2) 0 (J {2, 3, 4} + J {0, 2, 4}) * sh (J {2, 3, 4} + J {0, 2, 4}) G) :
        Module.End k (ModelSpace k)) =
      net15jCutTop01 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) (sh (J {1, 2, 3} + J {1, 3, 4}) Q₁ * X₀) *
        sh (J {0, 2, 4}) (host0E a J I) * G := by
  rw [net15jCut01_eq_slots_cup a J I h3, net15jCutBot0F_eq_wrap, mul_assoc (net15jCutTop01 a J I),
    add_assoc (J {0, 2, 4}) (I 3) (J {0, 1, 4}), wrap_band_snake (a ^ 2) (isCreation_host0E a J I h3) hX]
  simp only [mul_assoc]

end hostWrap

section guestB

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The bent state of a cut word at `1̂` (`net15jCut1RQ_eq_bentState`): outputs `(024, 234, 034, 023)`. -/
noncomputable def cut1RState (q : kˣ) (c : k) : Module.End k (ModelSpace k) :=
  cut1RStateTop J I q * sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
    (Vop q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * cut1RStateBot J I q c

/-- **The guest of the slot `1̂` as a bent state, its projectors moved into the state**: between the projector pairs of
the slot, the cut word at `1̂` is `Q · N*(0, 234 + 024) · sh (Qab(024, 234) · G)` with `G` its bent state. -/
theorem slot1_bent (q : kˣ) (c : k) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hd : ∀ j, j < max (J {0, 2, 4}) (J {2, 3, 4}) → chebD (loopVal q) j ≠ 0) :
    (Qab q (J {0, 3, 4}) (J {0, 2, 3}) * net15jCut1RQ q c J I * Qab q (J {2, 3, 4}) (J {0, 2, 4}) :
        Module.End k (ModelSpace k)) =
      Qab q (J {0, 3, 4}) (J {0, 2, 3}) * nestCap q 0 (J {2, 3, 4} + J {0, 2, 4}) *
        sh (J {2, 3, 4} + J {0, 2, 4}) (Qab q (J {0, 2, 4}) (J {2, 3, 4}) * cut1RState J I q c) := by
  have hs := nestCap_mul_Qab_slide (k := k) q hd 0
  rw [zero_add, sh_zero_left, add_comm (J {0, 2, 4}) (J {2, 3, 4})] at hs
  have hc := Qab_comm_sh (k := k) q (x := J {2, 3, 4}) (y := J {0, 2, 4}) le_rfl (cut1RState J I q c)
  rw [net15jCut1RQ_eq_bentState J I q c h0 h3, ← cut1RState]
  simp only [mul_assoc]
  rw [← hc, ← mul_assoc (nestCap q 0 _), ← hs, mul_assoc, ← sh_mul]

end guestB

section star

variable {r : ℕ}

/-- **The stand-in glued host before the move with its band `024` unwrapped**: the guest `01235` of the slot `1̂` is
its bent state `G_B` (with the projector pair `Qab(024, 234)` of the slot), created first; its band `024` replaces the
outer cup of the host base, its band `234` (the face `012`) enters the slot `0̂` directly as the second lower leg of the
mirrored guest `01234`. An operator equality; no rotation. -/
theorem star33BeforeWordS_wrap (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) :
    star33BeforeWordS r c₁ =
      net15jCutTop01 (aHalf (-(Real.pi / r))) (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) *
        sh (revJ (locCol v01245 c₁) {0, 2, 4} + revI (locTet v01245 c₁) 3 + revJ (locCol v01245 c₁) {0, 1, 4})
          (sh (revJ (locCol v01245 c₁) {1, 2, 3} + revJ (locCol v01245 c₁) {1, 3, 4})
              (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {0, 3, 4}) (revJ (locCol v01245 c₁) {0, 2, 3})) *
            (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {1, 2, 3}) (revJ (locCol v01245 c₁) {1, 3, 4}) *
              (reflectOp ℂ (revJ (locCol v01245 c₁) {1, 2, 3} + revJ (locCol v01245 c₁) {1, 3, 4}) *
                net15jCut1RQ (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ) (revJ (locCol v01234 c₁))
                  (revI (locTet v01234 c₁)) *
                reflectOp ℂ (revJ (locCol v01245 c₁) {1, 2, 4} + revJ (locCol v01245 c₁) {2, 3, 4})) *
              Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {2, 3, 4}))) *
        sh (revJ (locCol v01245 c₁) {0, 2, 4})
          (host0E (aHalf (-(Real.pi / r))) (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁))) *
        (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {0, 2, 4}) (revJ (locCol v01245 c₁) {2, 3, 4}) *
          cut1RState (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
            ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hTA := net15jAdmissible_of_qAdm (net15jQAdm_rev hNA)
  have hTB := net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)
  have hTC := net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)
  rw [hIA] at hTA
  rw [hIB] at hTB
  rw [hIC] at hTC
  have h3A : IsTriad (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {0, 1, 4})
      (revI (locTet v01245 c₁) 3) := by
    have := hTA.2.2.2.2.2.2.2.2.2
    rwa [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0)]
      at this
  have h0B : IsTriad (revJ (locCol v01235 c₁) {1, 2, 4}) (revJ (locCol v01235 c₁) {2, 3, 4})
      (revI (locTet v01235 c₁) 0) := by
    have := hTB.2.2.2.2.2.2.2.2.1
    rwa [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)] at this
  have h3B : IsTriad (revJ (locCol v01235 c₁) {1, 2, 4}) (revJ (locCol v01235 c₁) {0, 1, 4})
      (revI (locTet v01235 c₁) 3) := by
    have := hTB.2.2.2.2.2.2.2.2.2
    rwa [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1)] at this
  have hd : ∀ t, t ≤ r - 2 → chebD (loopVal (qE (-(Real.pi / r)))) t ≠ 0 := fun t ht =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) ht
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
  have hB := slot1_bent (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
    ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ h0B h3B (fun j hj => hd j (by
      have h1 : revJ (locCol v01235 c₁) {0, 2, 4} ≤ r - 2 := hc₁ _
      have h2 : revJ (locCol v01235 c₁) {2, 3, 4} ≤ r - 2 := hc₁ _
      have := max_le h1 h2
      omega))
  rw [f₁, f₂, f₃, f₄] at hB
  have hM := isTLWord_net15jCut1RQ (revJ (locCol v01234 c₁)) _ (qE (-(Real.pi / r)))
    ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ) hTC
  rw [net15jCut1RQ_update1, e₁, e₂, e₃, e₄] at hM
  have hR := (hM.cast_counts rfl (add_comm _ _)).reflect
  have hQ : ∀ x y : ℕ, IsTLWord (qE (-(Real.pi / r))) (x + y) (x + y)
      (Qab (qE (-(Real.pi / r))) x y : Module.End ℂ (ModelSpace ℂ)) := fun x y => by
    unfold Qab; exact (isTLWord_jwAt _ (by omega)).mul (isTLWord_jwAt _ (by omega))
  have hX := (((hQ _ _).mul hR).mul (hQ _ _)).passesAt
  have hw := net15jCut01_wrap (aHalf (-(Real.pi / r))) (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) h3A _
    (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {0, 3, 4}) (revJ (locCol v01245 c₁) {0, 2, 3}))
    (Qab (qE (-(Real.pi / r))) (revJ (locCol v01245 c₁) {0, 2, 4}) (revJ (locCol v01245 c₁) {2, 3, 4}) *
      cut1RState (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
        ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) hX
  rw [aHalf_sq] at hw
  unfold star33BeforeWordS
  rw [hB]
  exact hw

end star

section dumbbellLocal

variable {k : Type*} [Field k]

/-- The mirror of the first `N` strands commutes with an operator on the strands after them. -/
lemma reflectOp_comm_sh (N : ℕ) (Y : Module.End k (ModelSpace k)) :
    reflectOp k N * sh N Y = sh N Y * reflectOp k N := by
  refine model_ext fun σ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, sh_single, one_smul, reflectOp_single, sh_single, one_smul]
  have h1 : tl N (reflect N σ) = tl N σ := by
    funext j; simp only [tl, reflect]; split_ifs with h
    · omega
    · rfl
  have h2 : ∀ ρ, reflect N (pre N σ ρ) = pre N (reflect N σ) ρ := by
    intro ρ; funext j; simp only [reflect, pre]
    split_ifs <;> first | rfl | omega
  rw [h1]
  generalize Y (Finsupp.single (tl N σ) 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single ρ c => simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, reflectOp_single, h2]

/-- The mirror of a state of `w` strands is a state of `w` strands. -/
lemma isCreation_reflectOp {w : ℕ} {G : Module.End k (ModelSpace k)} (hG : IsCreation w G) :
    IsCreation w (reflectOp k w * G) := fun Y => by
  rw [mul_assoc, hG Y, ← mul_assoc, reflectOp_comm_sh, mul_assoc]

/-- **The mirror of a translated dual vertex**, with the conditions on the legs and the channel only. -/
theorem reflect_sh_Wop' (q : kˣ) {n s x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : s + (x + y) ≤ n + 2 * f)
    (hdx : ∀ j, j < x → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < y → chebD (loopVal q) j ≠ 0)
    (hdc : ∀ j, j < x + y - 2 * f → chebD (loopVal q) j ≠ 0) :
    reflectOp k n * sh s (Wop q x y f) =
      sh (n + 2 * f - s - (x + y)) (Wop q y x f) * reflectOp k (n + 2 * f) := by
  set P := n + 2 * f - s - (x + y) with hP
  have r1 := reflect_jwAt (k := k) q s P (x + y - 2 * f) hdc
  rw [show s + P + (x + y - 2 * f) = n by omega] at r1
  have r2 := Lightlike.TV.reflect_nestCap (k := k) q (n := n) (l := x - f + s) (by omega) f
  rw [show n - (x - f + s) = y - f + P by omega] at r2
  have r3 := reflect_jwAt (k := k) q s (y + P) x hdx
  rw [show s + (y + P) + x = n + 2 * f by omega] at r3
  have r4 := reflect_jwAt (k := k) q (x + s) P y hdy
  rw [show x + s + P + y = n + 2 * f by omega] at r4
  have hc := jwAt_comm_far (k := k) q (s := P) (n := y) (s' := y + P) (n' := x) (by omega)
  rw [sh_Wop, sh_Wop, show y + x - 2 * f = x + y - 2 * f by omega]
  simp only [mul_assoc]
  rw [← mul_assoc (reflectOp k _) (jwAt q s _), r1, mul_assoc, ← mul_assoc (reflectOp k _) (nestCap q _ f), r2,
    mul_assoc, ← mul_assoc (reflectOp k _) (jwAt q s x), r3, mul_assoc, r4, ← mul_assoc (jwAt q (y + P) x), ← hc]
  simp only [mul_assoc]

/-- **A dual vertex under a rainbow turned into a vertex on its far partner**: under `N*(l, f + h)` the dual vertex
`W(e, g; i)` at `l` (channel `f = e + g - 2i`, its output capped against the last `f` strands, over the inner band `h`)
is the vertex `V(g, e; i)` on those last `f` strands, its outputs capped by `N*(l, e + g + h)` against the legs `e, g`.
One whole-vertex bend (`nestCap_mul_sh_Vop_bend`) and far commutations. -/
theorem nestCap_Wop_eq_nestCap_Vop (q : kˣ) {e g i : ℕ} (hie : i ≤ e) (hig : i ≤ g)
    (hd : ∀ j, j < max g e → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < g + e - 2 * i → chebD (loopVal q) j ≠ 0) (l h : ℕ) :
    nestCap q l (e + g - 2 * i + h) * sh l (Wop q e g i) =
      (nestCap q l (e + g + h) * sh (l + e + g + 2 * h) (Vop q g e i) : Module.End k (ModelSpace k)) := by
  have hb := congrArg (sh l) (nestCap_mul_sh_Vop_bend (k := k) q (a := g) (b := e) (i := i) hig hie hd hde)
  rw [sh_mul, sh_mul, sh_nestCap, sh_nestCap, sh_sh, zero_add] at hb
  have hc1 : nestCap q (l + e + g) h * sh (l + e + g + 2 * h) (Vop q g e i) =
      (sh (l + e + g) (Vop q g e i) * nestCap q (l + e + g) h : Module.End k (ModelSpace k)) :=
    nestCap_comm_sh (k := k) q (le_refl _) _ h
  have hc2 : sh l (Wop q e g i) * nestCap q (l + e + g) h =
      (nestCap q (l + (e + g - 2 * i)) h * sh l (Wop q e g i) : Module.End k (ModelSpace k)) := by
    have := congrArg (sh l) (Wop_comm_sh (k := k) q hie hig (nestCap q 0 h))
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_nestCap, sh_nestCap, zero_add, zero_add,
      show l + (e + g) = l + e + g by omega, add_comm l (e + g - 2 * i)] at this
    rw [this, add_comm l]
  rw [show g + e = e + g by omega, show l + (e + g) = l + e + g by omega] at hb
  calc nestCap q l (e + g - 2 * i + h) * sh l (Wop q e g i)
      = nestCap q l (e + g - 2 * i) * (nestCap q (l + (e + g - 2 * i)) h * sh l (Wop q e g i)) := by
        rw [nestCap_add, mul_assoc]
    _ = nestCap q l (e + g - 2 * i) * sh l (Wop q e g i) * nestCap q (l + e + g) h := by
        rw [← hc2, mul_assoc]
    _ = nestCap q l (e + g) * (nestCap q (l + e + g) h * sh (l + e + g + 2 * h) (Vop q g e i)) := by
        rw [← hb, hc1, mul_assoc]
    _ = _ := by rw [← mul_assoc, nestCap_add q l (e + g) h, show l + (e + g) = l + e + g by omega]

/-- A vertex on the strands after `h` absorbs the projector on its input band, past the projector on the first `h`. -/
lemma sh_Vop_mul_Qab (q : kˣ) {a b i : ℕ} (hd : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0) (h : ℕ) :
    sh h (Vop q a b i) * Qab q h (a + b - 2 * i) = (jwAt q 0 h * sh h (Vop q a b i) : Module.End k (ModelSpace k)) := by
  have hid := jwAt_idem (k := k) q (c := a + b - 2 * i) (N := a + b - 2 * i) le_rfl hd
  have hV : Vop q a b i * jwAt q 0 (a + b - 2 * i) = (Vop q a b i : Module.End k (ModelSpace k)) := by
    unfold Vop; rw [mul_assoc, hid]
  have hc : jwAt q 0 h * sh h (Vop q a b i) = (sh h (Vop q a b i) * jwAt q 0 h : Module.End k (ModelSpace k)) :=
    jwAt_comm_sh q (by omega) _
  have hj : (jwAt q h (a + b - 2 * i) : Module.End k (ModelSpace k)) = sh h (jwAt q 0 (a + b - 2 * i)) := by
    rw [sh_jwAt, zero_add]
  unfold Qab
  rw [← mul_assoc, ← hc, mul_assoc, hj, ← sh_mul, hV]

end dumbbellLocal

section dumbbellGuest

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The bent state of a cut word at `1̂` without its vertex of `0̂` and the cap of `124`: the vertex of `3̂`, the cap of
`014` and the bottom, a state on `024 + 124 + I0 + 034 + 023` strands. It does not read the colour `234`. -/
noncomputable def cut1RState0 (q : kˣ) (c : k) : Module.End k (ModelSpace k) :=
  nestCap q (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) *
    sh (J {0, 2, 4}) (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
    cut1RStateBot J I q c

/-- **The vertex of `0̂` of the bent state bent into a dual vertex**: its output `124`, capped against the output `124`
of the vertex of `3̂`, bent down (`nestCap_Vop_left`): the bent state is `W(124, I0; i)` at `024`, with
`i = (124 + I0 - 234)/2`, on the state `cut1RState0`; the output of `W` is the band `234`. -/
theorem cut1RState_eq_bend (q : kˣ) (c : k) (h0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (hd : ∀ j, j < J {1, 2, 4} → chebD (loopVal q) j ≠ 0) :
    cut1RState J I q c =
      sh (J {0, 2, 4}) (Wop q (J {1, 2, 4}) (I 0) ((J {1, 2, 4} + I 0 - J {2, 3, 4}) / 2)) * cut1RState0 J I q c := by
  obtain ⟨a1, a2, a3⟩ := h0.arms
  obtain ⟨b1, b2, b3⟩ := h3.arms
  have hb := congrArg (sh (J {0, 2, 4})) (nestCap_Vop_left (k := k) q (a := J {1, 2, 4}) (b := J {2, 3, 4})
    (f := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) (by omega) (by omega) hd)
  rw [sh_mul, sh_nestCap, sh_sh, zero_add,
    show J {1, 2, 4} + J {2, 3, 4} - 2 * ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) = I 0 by omega,
    show J {1, 2, 4} - (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = (J {1, 2, 4} + I 0 - J {2, 3, 4}) / 2 by omega] at hb
  unfold cut1RState cut1RStateTop cut1RState0
  simp only [mul_assoc]
  rw [pass_Vop q (p := J {0, 2, 4}) b2 b3 (by omega),
    pass_cap q (l := J {0, 2, 4} + J {1, 2, 4}) (i := J {0, 1, 4}) (by omega),
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + 2 * ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) - 2 * J {0, 1, 4} =
      J {0, 2, 4} + J {1, 2, 4} by omega,
    ← mul_assoc (nestCap q (J {0, 2, 4}) (J {1, 2, 4})), ← hb]

set_option maxHeartbeats 1000000 in
/-- The state `cut1RState0` creates its `024 + 124 + I0 + 034 + 023` strands at the left end. -/
theorem isCreation_cut1RState0 (q : kˣ) (c : k) (hT : Net15jAdmissible J I) :
    IsCreation (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0 J I q c : Module.End k (ModelSpace k)) := by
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
  simp only [cut1RState0, cut1RStateBot, mul_assoc]
  simp (disch := omega) only [pU, pC, pV, pW, pX]
  simp only [mul_one]
  congr 2
  omega

end dumbbellGuest

section dumbbellSlot

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The mirrored guest of the slot `0̂` with its vertex of `0̂` pulled out onto the second lower leg**: between its
projector pairs, the mirrored cut word at `1̂` is the vertex `V(124, I0; i)` on the second lower leg `234`
(`i = (124 + I0 - 234)/2`, its input projector absorbing the slot projector on `234`), below the mirrored state
`cut1RState0` capped by the rainbow `N*(034 + 023, I0 + 124 + 024)` against the first lower leg `024` and the outputs
`(124, I0)` of the vertex. Two vertex bends (`cut1RState_eq_bend`, `nestCap_Wop_eq_nestCap_Vop`), no rotation. -/
theorem slot0_mirror_vertex (q : kˣ) (c : k) (hT : Net15jAdmissible J I)
    (hd124 : ∀ j, j < J {1, 2, 4} → chebD (loopVal q) j ≠ 0) (hd0 : ∀ j, j < I 0 → chebD (loopVal q) j ≠ 0)
    (hd234 : ∀ j, j < J {2, 3, 4} → chebD (loopVal q) j ≠ 0) :
    Qab q (J {0, 2, 3}) (J {0, 3, 4}) * (reflectOp k (J {0, 2, 3} + J {0, 3, 4}) * net15jCut1RQ q c J I *
        reflectOp k (J {0, 2, 4} + J {2, 3, 4})) * Qab q (J {0, 2, 4}) (J {2, 3, 4}) =
      Qab q (J {0, 2, 3}) (J {0, 3, 4}) * nestCap q (J {0, 3, 4} + J {0, 2, 3}) (I 0 + J {1, 2, 4} + J {0, 2, 4}) *
        (reflectOp k (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3})) * cut1RState0 J I q c) *
        jwAt q 0 (J {0, 2, 4}) *
        sh (J {0, 2, 4}) (Vop q (J {1, 2, 4}) (I 0) ((J {1, 2, 4} + I 0 - J {2, 3, 4}) / 2)) := by
  have h0 := hT.2.2.2.2.2.2.2.2.1
  have h3 := hT.2.2.2.2.2.2.2.2.2
  obtain ⟨a1, a2, a3⟩ := h0.arms
  have hR : reflectOp k (J {0, 3, 4} + J {0, 2, 3}) * net15jCut1RQ q c J I *
      reflectOp k (J {2, 3, 4} + J {0, 2, 4}) =
      nestCap q (J {0, 3, 4} + J {0, 2, 3}) (J {2, 3, 4} + J {0, 2, 4}) *
        (reflectOp k (J {2, 3, 4} + J {0, 2, 4} + (J {0, 3, 4} + J {0, 2, 3})) * cut1RState J I q c) :=
    reflect_net15jCut1RQ_bent J I q c hT
  have hB := cut1RState_eq_bend J I q c h0 h3 hd124
  set i := (J {1, 2, 4} + I 0 - J {2, 3, 4}) / 2 with hi
  have hW := reflect_sh_Wop' (k := k) q (n := J {2, 3, 4} + J {0, 2, 4} + (J {0, 3, 4} + J {0, 2, 3}))
    (s := J {0, 2, 4}) (x := J {1, 2, 4}) (y := I 0) (f := i) (by omega) (by omega) (by omega) hd124 hd0
    (fun j hj => hd234 j (by omega))
  rw [show J {2, 3, 4} + J {0, 2, 4} + (J {0, 3, 4} + J {0, 2, 3}) + 2 * i - J {0, 2, 4} - (J {1, 2, 4} + I 0) =
      J {0, 3, 4} + J {0, 2, 3} by omega,
    show J {2, 3, 4} + J {0, 2, 4} + (J {0, 3, 4} + J {0, 2, 3}) + 2 * i =
      J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) by omega] at hW
  have hC := nestCap_Wop_eq_nestCap_Vop (k := k) q (e := I 0) (g := J {1, 2, 4}) (i := i) (by omega) (by omega)
    (fun j hj => (lt_max_iff.mp hj).elim (hd124 j) (hd0 j)) (fun j hj => hd234 j (by omega))
    (J {0, 3, 4} + J {0, 2, 3}) (J {0, 2, 4})
  rw [show I 0 + J {1, 2, 4} - 2 * i + J {0, 2, 4} = J {2, 3, 4} + J {0, 2, 4} by omega] at hC
  have hcV := isCreation_reflectOp (isCreation_cut1RState0 J I q c hT) (sh (J {0, 2, 4}) (Vop q (J {1, 2, 4}) (I 0) i))
  rw [sh_sh, show J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + J {0, 2, 4} =
    J {0, 3, 4} + J {0, 2, 3} + I 0 + J {1, 2, 4} + 2 * J {0, 2, 4} by omega] at hcV
  have hQ := sh_Vop_mul_Qab (k := k) q (a := J {1, 2, 4}) (b := I 0) (i := i) (fun j hj => hd234 j (by omega))
    (J {0, 2, 4})
  rw [show J {1, 2, 4} + I 0 - 2 * i = J {2, 3, 4} by omega] at hQ
  rw [add_comm (J {0, 2, 3}) (J {0, 3, 4}), add_comm (J {0, 2, 4}) (J {2, 3, 4}), hR, hB]
  simp only [mul_assoc]
  rw [← mul_assoc (reflectOp k _) (sh _ _), hW, mul_assoc, ← mul_assoc (nestCap q _ _), hC, mul_assoc,
    ← mul_assoc (reflectOp k _) (cut1RState0 J I q c), ← mul_assoc (sh _ (Vop _ _ _ _)), ← hcV, mul_assoc, hQ]
  simp only [mul_assoc]

end dumbbellSlot

section dumbbellHost

variable {k : Type*} [Field k]

/-- The host cut at `0̂` and `1̂` with the guest `01234` mirrored in its slot `0̂` and the dumbbell of the band `234`
taken out: the top of the host, the slot `0̂` with the mirrored state `cut1RState0` of the guest capped against the
legs of the dumbbell, the base `host0E`, and the projector on the band `024` of the slot `1̂`. It does not read the
colour `234` of the host. -/
noncomputable def cut01DumbT (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  net15jCutTop01 a J I *
    sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
      (sh (J {1, 2, 3} + J {1, 3, 4}) (Qab q (J {0, 3, 4}) (J {0, 2, 3})) *
        (Qab q (J {1, 2, 3}) (J {1, 3, 4}) *
          nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) *
          (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c) *
          jwAt q 0 (J {1, 2, 4}))) *
    sh (J {0, 2, 4}) (host0E a J I) * jwAt q 0 (J {0, 2, 4})

/-- **The band `234` of the glued host as a dumbbell**: in the host cut at `0̂` and `1̂` with the mirrored cut word of a
guest `C` in the slot `0̂` and the bent state of a guest `B` (`cut1RState`) in the slot `1̂`, the vertices of `0̂` of
both guests, joined by the band `234`, are the dumbbell `V(g, e; i) · W(g, e; i)` at `024` on the bundle `(g, e)`
(`g` the legs `124`, `e` the bands `I0`, channel `234`, `i = (g + e - 234)/2`), between the costate `cut01DumbT` and
the state `cut1RState0` of `B`, neither of which reads the colour `234` of the host. Three vertex bends, no rotation;
an operator identity. -/
theorem cut01_dumbbell (a q : kˣ) (cC cB : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (JB : Finset (Fin 5) → ℕ) (IB : Fin 5 → ℕ) (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hTC : Net15jAdmissible JC IC) (h0B : IsTriad (JB {1, 2, 4}) (JB {2, 3, 4}) (IB 0))
    (h3B : IsTriad (JB {1, 2, 4}) (JB {0, 1, 4}) (IB 3))
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₂ : JC {2, 3, 4} = J {2, 3, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3})
    (e₄ : JC {0, 3, 4} = J {1, 3, 4}) (f₁ : JB {2, 3, 4} = J {2, 3, 4}) (f₂ : JB {0, 2, 4} = J {0, 2, 4})
    (hg : JB {1, 2, 4} = JC {1, 2, 4}) (he : IB 0 = IC 0)
    (hd124 : ∀ j, j < JC {1, 2, 4} → chebD (loopVal q) j ≠ 0) (hd0 : ∀ j, j < IC 0 → chebD (loopVal q) j ≠ 0)
    (hd234 : ∀ j, j < J {2, 3, 4} → chebD (loopVal q) j ≠ 0) :
    net15jCutTop01 a J I *
        sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
          (sh (J {1, 2, 3} + J {1, 3, 4}) (Qab q (J {0, 3, 4}) (J {0, 2, 3})) *
            (Qab q (J {1, 2, 3}) (J {1, 3, 4}) *
              (reflectOp k (J {1, 2, 3} + J {1, 3, 4}) * net15jCut1RQ q cC JC IC *
                reflectOp k (J {1, 2, 4} + J {2, 3, 4})) *
              Qab q (J {1, 2, 4}) (J {2, 3, 4}))) *
        sh (J {0, 2, 4}) (host0E a J I) *
        (Qab q (J {0, 2, 4}) (J {2, 3, 4}) * cut1RState JB IB q cB) =
      cut01DumbT a q cC J I JC IC *
        sh (J {0, 2, 4})
          (Vop q (JC {1, 2, 4}) (IC 0) ((JC {1, 2, 4} + IC 0 - J {2, 3, 4}) / 2) *
            Wop q (JC {1, 2, 4}) (IC 0) ((JC {1, 2, 4} + IC 0 - J {2, 3, 4}) / 2)) *
        cut1RState0 JB IB q cB := by
  have h0C := hTC.2.2.2.2.2.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := h0C.arms
  have hS := slot0_mirror_vertex JC IC q cC hTC hd124 hd0 (fun j hj => hd234 j (by omega))
  rw [e₁, e₂, e₃, e₄] at hS
  have hB := cut1RState_eq_bend JB IB q cB h0B h3B (fun j hj => hd124 j (by omega))
  rw [f₁, f₂, hg, he] at hB
  rw [e₂] at a1 a2 a3
  set i := (JC {1, 2, 4} + IC 0 - J {2, 3, 4}) / 2 with hi
  have hQ := sh_Vop_mul_Qab (k := k) q (a := JC {1, 2, 4}) (b := IC 0) (i := i) (fun j hj => hd234 j (by omega))
    (J {0, 2, 4})
  rw [show JC {1, 2, 4} + IC 0 - 2 * i = J {2, 3, 4} by omega] at hQ
  have hE := congrArg (sh (J {0, 2, 4})) (isCreation_host0E a J I h3 (Vop q (JC {1, 2, 4}) (IC 0) i))
  rw [sh_mul, sh_mul, sh_sh, show J {0, 2, 4} + (I 3 + J {0, 1, 4} + J {1, 2, 4}) =
    J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4} by omega] at hE
  rw [hS, ← mul_assoc (sh (J {1, 2, 3} + J {1, 3, 4}) _), sh_mul _ _ (sh (J {1, 2, 4}) _), sh_sh, hB]
  simp only [mul_assoc]
  rw [← mul_assoc (sh _ (Vop _ _ _ _)) (sh _ (host0E a J I)), ← hE, mul_assoc,
    ← mul_assoc (sh _ (Vop _ _ _ _)) (Qab _ _ _), hQ, mul_assoc, ← mul_assoc (sh _ (Vop _ _ _ _)) (sh _ (Wop _ _ _ _)),
    ← sh_mul]
  unfold cut01DumbT
  simp only [mul_assoc]

end dumbbellHost

section dumbbellUpdate

variable {k : Type*} [Field k]

lemma cut1RState0_update1 (q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (x : ℕ) :
    (cut1RState0 J (Function.update I 1 x) q c : Module.End k (ModelSpace k)) = cut1RState0 J I q c := rfl

lemma cut01DumbT_update1 (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (x : ℕ) :
    (cut01DumbT a q c J I JC (Function.update IC 1 x) : Module.End k (ModelSpace k)) = cut01DumbT a q c J I JC IC :=
  rfl

end dumbbellUpdate

section starDumbbell

variable {r : ℕ}

/-- The costate of the dumbbell of the face `012` in the stand-in glued host before the move (`cut01DumbT` on the host
`01245` with the guest `01234` mirrored in its slot `0̂`). It does not read the colour `c₁ {0, 1, 2}`. -/
noncomputable def star33DumbT (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  cut01DumbT (aHalf (-(Real.pi / r))) (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ)
    (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) (revJ (locCol v01234 c₁)) (revI (locTet v01234 c₁))

/-- **The face `012` of the stand-in glued host before the move as a dumbbell**: the vertices of `0̂` of the guests
`01234` and `01235`, joined by the band of the face `012` (`f = c₁ {0, 1, 2}`), are the dumbbell
`V(g, e; i) · W(g, e; i)` on the bundle `(g, e) = (c₁ {0, 2, 3}, c₁ {0, 1, 2, 3})`, `i = (g + e - f)/2`, at
`024` of the host, between the costate `star33DumbT` and the state `cut1RState0` of the guest `01235`, neither of
which reads `f`. An operator identity: three vertex bends, no rotation. -/
theorem star33BeforeWordS_dumbbell (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) :
    star33BeforeWordS r c₁ =
      star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4})
          (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
              ((c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - c₁ {0, 1, 2}) / 2) *
            Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
              ((c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - c₁ {0, 1, 2}) / 2)) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ := by
  have hWr := star33BeforeWordS_wrap hr3 c₁ hc₁ hA
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hTA := net15jAdmissible_of_qAdm (net15jQAdm_rev hNA)
  have hTB := net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)
  have hTC := net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)
  rw [hIA] at hTA
  rw [hIB] at hTB
  rw [hIC] at hTC
  have h3A : IsTriad (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {0, 1, 4})
      (revI (locTet v01245 c₁) 3) := by
    have := hTA.2.2.2.2.2.2.2.2.2
    rwa [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0)]
      at this
  have h0B : IsTriad (revJ (locCol v01235 c₁) {1, 2, 4}) (revJ (locCol v01235 c₁) {2, 3, 4})
      (revI (locTet v01235 c₁) 0) := by
    have := hTB.2.2.2.2.2.2.2.2.1
    rwa [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)] at this
  have h3B : IsTriad (revJ (locCol v01235 c₁) {1, 2, 4}) (revJ (locCol v01235 c₁) {0, 1, 4})
      (revI (locTet v01235 c₁) 3) := by
    have := hTB.2.2.2.2.2.2.2.2.2
    rwa [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1)] at this
  have hd : ∀ t, t ≤ r - 2 → chebD (loopVal (qE (-(Real.pi / r)))) t ≠ 0 := fun t ht =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) ht
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, -, -⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, s7⟩ := star33_I0_shared c₁
  have key := cut01_dumbbell (aHalf (-(Real.pi / r))) (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ)
    ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) (revJ (locCol v01234 c₁))
    (Function.update (revI (locTet v01234 c₁)) 1 y0) (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) h3A hTC
    h0B h3B e₁ e₂ e₃ e₄ f₁ f₂ (s3.trans s4.symm)
    (by rw [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s1.trans s2.symm)
    (fun j hj => hd j (by have := hc₁ {0, 2, 3}; rw [s4] at hj; omega))
    (fun j hj => hd j (by
      have := hc₁ {0, 1, 2, 3}
      rw [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1), s2] at hj; omega))
    (fun j hj => hd j (by have := hc₁ {0, 1, 2}; rw [s7] at hj; omega))
  rw [net15jCut1RQ_update1, cut01DumbT_update1, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)] at key
  rw [hWr, key, s4, s2, s7]
  rfl

/-- **The glued host before the move with the face `012` as a dumbbell**, closed: the closed value of the glued host
`01245` (guests `01234`, `01235` glued) is that of the dumbbell `V(g, e; i) · W(g, e; i)` of the face `012` between
`star33DumbT` and the state `cut1RState0` of `01235`. -/
theorem closedVal_star33BeforeWord_dumbbell (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) :
    closedVal (star33BeforeWord r c₁) =
      closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4})
          (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
              ((c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - c₁ {0, 1, 2}) / 2) *
            Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
              ((c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - c₁ {0, 1, 2}) / 2)) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  rw [closedVal_star33BeforeWord_eq_S hr3 c₁ hc₁ hA, star33BeforeWordS_dumbbell hr3 c₁ hc₁ hA]

end starDumbbell

section dumbbellFree

variable {k : Type*} [Field k]

lemma cut1RState0_update234 (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (q : kˣ) (c : k) (x : ℕ) :
    (cut1RState0 (Function.update J {2, 3, 4} x) I q c : Module.End k (ModelSpace k)) = cut1RState0 J I q c := by
  unfold cut1RState0 cut1RStateBot
  simp (disch := decide) only [Function.update_of_ne]

lemma cut01DumbT_update234 (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (x y : ℕ) :
    (cut01DumbT a q c (Function.update J {2, 3, 4} x) I (Function.update JC {2, 3, 4} y) IC :
        Module.End k (ModelSpace k)) = cut01DumbT a q c J I JC IC := by
  unfold cut01DumbT net15jCutTop01 net15jCutTop3Up host0E cut1RState0 cut1RStateBot
  simp (disch := decide) only [Function.update_of_ne]

/-- Changing the colour of the global face `012` changes the reversed local colouring only at the local face `234`,
for a 4-simplex whose local face `234` (reversed `012`) is the global `012`. -/
lemma revJ_locCol_update {v : Fin 5 → Fin 6} (hv : Function.Injective v)
    (h : (({2, 3, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding).image v = {0, 1, 2})
    (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    revJ (locCol v (Function.update c {0, 1, 2} x)) = Function.update (revJ (locCol v c)) {2, 3, 4} x := by
  funext F
  simp only [revJ, locCol, Function.update_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Finset.map_injective _ (Finset.image_injective hv (h1.trans h.symm))) h2
  · exact absurd (by rw [h2]; exact h) h1
  · rfl

/-- The tetrahedron colours do not see the colour of a face. -/
lemma revI_locTet_update {v : Fin 5 → Fin 6} (hv : Function.Injective v) (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    revI (locTet v (Function.update c {0, 1, 2} x)) = revI (locTet v c) := by
  funext m
  simp only [revI, locTet]
  rw [Function.update_of_ne]
  intro h
  have := congrArg Finset.card h
  rw [Finset.card_image_of_injective _ hv, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at this
  simp at this

/-- **The costate, the state and the position of the dumbbell do not read the face `012`**: they are unchanged when
the colour `c₁ {0, 1, 2}` (the channel of the dumbbell) is changed. -/
theorem star33Dumb_update (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (x : ℕ) :
    star33DumbT r (Function.update c₁ {0, 1, 2} x) = star33DumbT r c₁ ∧
    (cut1RState0 (revJ (locCol v01235 (Function.update c₁ {0, 1, 2} x)))
        (revI (locTet v01235 (Function.update c₁ {0, 1, 2} x))) (qE (-(Real.pi / r)))
        ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ : Module.End ℂ (ModelSpace ℂ)) =
      cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
        ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ ∧
    revJ (locCol v01245 (Function.update c₁ {0, 1, 2} x)) {0, 2, 4} = revJ (locCol v01245 c₁) {0, 2, 4} := by
  rw [revJ_locCol_update (v := v01245) (by decide) (by decide),
    revJ_locCol_update (v := v01235) (by decide) (by decide), revI_locTet_update (v := v01235) (by decide),
    Function.update_of_ne (by decide), cut1RState0_update234]
  refine ⟨?_, rfl, rfl⟩
  unfold star33DumbT
  rw [revJ_locCol_update (v := v01245) (by decide) (by decide),
    revJ_locCol_update (v := v01234) (by decide) (by decide), revI_locTet_update (v := v01245) (by decide),
    revI_locTet_update (v := v01234) (by decide), cut01DumbT_update234]

end dumbbellFree


section dumbCont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The state `cut1RState0` is a word from `w` strands to `024 + 124 + I0 + 034 + 023 + w`. -/
theorem isTLWord_cut1RState0 {k : Type*} [Field k] (q : kˣ) (x : k) (hT : Net15jAdmissible J I) (w : ℕ) :
    IsTLWord q w (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (cut1RState0 J I q x : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t6.arms; obtain ⟨_, _, _⟩ := t7.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  unfold cut1RState0 cut1RStateBot
  dsimp only
  have g1 := (isTLWord_nestCup q (l := 0) (m := w) (by omega) A).cast_counts rfl (show _ = 2 * A + w by omega)
  have g2 := (isTLWord_nestCup q (l := 2 * A) (m := 2 * A + w) (by omega) G).cast_counts rfl
    (show _ = 2 * A + 2 * G + w by omega)
  have g3 := (isTLWord_nestCup q (l := A) (m := 2 * A + 2 * G + w) (by omega) B).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * G + w by omega)
  have g4 := (isTLWord_nestCup q (l := A + B) (m := 2 * A + 2 * B + 2 * G + w) (by omega) D).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega)
  have g5 := (isTLWord_sh_Wop q (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := (A + G - I4) / 2)
    (m := A + 2 * B + 2 * D + G + I4 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega) rfl
  have g6 := (isTLWord_sh_Wop q (p := A) (x := B) (y := D) (f := (B + D - I2) / 2)
    (m := A + B + D + G + I2 + I4 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + 2 * B + 2 * D + G + I4 + w by omega) rfl
  have g7 := (isTLWord_sh_Vop q (p := A + I2 + D + B) (x := B) (y := E) (f := (B + E - I4) / 2)
    (m := A + B + D + G + I2 + I4 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = A + 2 * B + D + E + G + I2 + w by omega)
  have g8 := (isTLWord_sh_Vop q (p := A) (x := c) (y := F) (f := (c + F - I2) / 2)
    (m := A + 2 * B + D + E + G + I2 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = A + 2 * B + D + E + F + G + c + w by omega)
  have g9 := (isTLWord_nestCap q (l := A + c + F + D) (m := A + D + E + F + G + c + w) (by omega) B).cast_counts
    (show _ = A + 2 * B + D + E + F + G + c + w by omega) rfl
  have g10 := isTLWord_bundleX_coef q x (s := A + c + F) (m' := D) (n' := E) (m := A + D + E + F + G + c + w)
    (by omega)
  have g11 := isTLWord_bundleX_coef q x (s := A + c) (m' := F) (n' := E) (m := A + D + E + F + G + c + w)
    (by omega)
  have g12 := (isTLWord_nestCup q (l := 0) (m := A + D + E + F + G + c + w) (by omega) h).cast_counts rfl
    (show _ = A + D + E + F + G + c + 2 * h + w by omega)
  have g13 := (isTLWord_sh_Wop q (p := 2 * h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
    (m := A + D + G + c + 2 * h + I0 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g14 := (isTLWord_sh_Wop q (p := h) (x := h) (y := A) (f := (h + A - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) (by omega) (by omega) (by omega)).cast_counts
    (show _ = A + D + G + c + 2 * h + I0 + w by omega) rfl
  have g15 := (isTLWord_sh_Vop q (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) (by omega) (by omega) (by omega)).cast_counts rfl
    (show _ = D + G + 2 * c + h + i + I0 + w by omega)
  have g16 := (isTLWord_nestCap q (l := h + i) (m := h + i + I0 + (D + G) + w) (by omega) c).cast_counts
    (show _ = D + G + 2 * c + h + i + I0 + w by omega) rfl
  exact (((((((((((((((g16.mul g15).mul g14).mul g13).mul g12).mul g11).mul g10).mul g9).mul g8).mul g7).mul
    g6).mul g5).mul g4).mul g3).mul g2).mul g1)

/-- **Continuity in the angle of the state `cut1RState0`**, for a family of crossing coefficients whose bundle
crossings have continuous entries. -/
theorem entryCont_cut1RState0 {N : ℕ} (θ₀ : ℝ) (cf : ℝ → ℂ)
    (hX : ∀ s m n M, s + m + n ≤ M → EntryCont M M (fun θ => bundleX (cf θ) (modelE (qE θ)) s m n) θ₀)
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hT : Net15jAdmissible J I) (w : ℕ) :
    EntryCont w (J {0, 2, 4} + J {1, 2, 4} + I 0 + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => (cut1RState0 J I (qE θ) (cf θ) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t1.arms; obtain ⟨_, _, _⟩ := t2.arms; obtain ⟨_, _, _⟩ := t3.arms
  obtain ⟨_, _, _⟩ := t4.arms; obtain ⟨_, _, _⟩ := t6.arms; obtain ⟨_, _, _⟩ := t7.arms
  obtain ⟨_, _, _⟩ := t10.arms
  clear t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have hh := hJ {0, 2, 4}; have hA := hJ {0, 1, 2}; have hB := hJ {0, 1, 3}; have hc := hJ {0, 1, 4}
  have hD := hJ {0, 3, 4}; have hE := hJ {1, 2, 3}; have hF := hJ {1, 3, 4}; have hG := hJ {0, 2, 3}
  have hi := hJ {1, 2, 4}
  have hI0 := hI 0; have hI2 := hI 2; have hI3 := hI 3; have hI4 := hI 4
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}
  set I0 := I 0; set I2 := I 2; set I3 := I 3; set I4 := I 4
  have g1 := (entryCont_nestCup (l := 0) (c := w) (by omega) θ₀ A).cast_counts rfl (show _ = 2 * A + w by omega)
  have g2 := (entryCont_nestCup (l := 2 * A) (c := 2 * A + w) (by omega) θ₀ G).cast_counts rfl
    (show _ = 2 * A + 2 * G + w by omega)
  have g3 := (entryCont_nestCup (l := A) (c := 2 * A + 2 * G + w) (by omega) θ₀ B).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * G + w by omega)
  have g4 := (entryCont_nestCup (l := A + B) (c := 2 * A + 2 * B + 2 * G + w) (by omega) θ₀ D).cast_counts rfl
    (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega)
  have g5 := (entryCont_sh_Wop (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := (A + G - I4) / 2)
    (m := A + 2 * B + 2 * D + G + I4 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = 2 * A + 2 * B + 2 * D + 2 * G + w by omega) rfl
  have g6 := (entryCont_sh_Wop (p := A) (x := B) (y := D) (f := (B + D - I2) / 2)
    (m := A + B + D + G + I2 + I4 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + 2 * B + 2 * D + G + I4 + w by omega) rfl
  have g7 := (entryCont_sh_Vop (p := A + I2 + D + B) (x := B) (y := E) (f := (B + E - I4) / 2)
    (m := A + B + D + G + I2 + I4 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = A + 2 * B + D + E + G + I2 + w by omega)
  have g8 := (entryCont_sh_Vop (p := A) (x := c) (y := F) (f := (c + F - I2) / 2)
    (m := A + 2 * B + D + E + G + I2 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = A + 2 * B + D + E + F + G + c + w by omega)
  have g9 := (entryCont_nestCap' (l := A + c + F + D) (m := A + D + E + F + G + c + w) (by omega) θ₀ B).cast_counts
    (show _ = A + 2 * B + D + E + F + G + c + w by omega) rfl
  have g10 := hX (A + c + F) D E (A + D + E + F + G + c + w) (by omega)
  have g11 := hX (A + c) F E (A + D + E + F + G + c + w) (by omega)
  have g12 := (entryCont_nestCup (l := 0) (c := A + D + E + F + G + c + w) (by omega) θ₀ h).cast_counts rfl
    (show _ = A + D + E + F + G + c + 2 * h + w by omega)
  have g13 := (entryCont_sh_Wop (p := 2 * h + A + c) (x := E) (y := F) (f := (E + F - I0) / 2)
    (m := A + D + G + c + 2 * h + I0 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + D + E + F + G + c + 2 * h + w by omega) rfl
  have g14 := (entryCont_sh_Wop (p := h) (x := h) (y := A) (f := (h + A - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts (show _ = A + D + G + c + 2 * h + I0 + w by omega) rfl
  have g15 := (entryCont_sh_Vop (p := h) (x := i) (y := c) (f := (i + c - I3) / 2)
    (m := D + G + c + h + I0 + I3 + w) θ₀ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hd).cast_counts rfl (show _ = D + G + 2 * c + h + i + I0 + w by omega)
  have g16 := (entryCont_nestCap' (l := h + i) (m := h + i + I0 + (D + G) + w) (by omega) θ₀ c).cast_counts
    (show _ = D + G + 2 * c + h + i + I0 + w by omega) rfl
  refine (((((((((((((((g16.mul g15).mul g14).mul g13).mul g12).mul g11).mul g10).mul g9).mul g8).mul g7).mul
    g6).mul g5).mul g4).mul g3).mul g2).mul g1).congr (fun θ => ?_)
  simp only [cut1RState0, cut1RStateBot, mul_assoc]
  rfl

lemma isTLWord_Qab_le {k : Type*} [Field k] (q : kˣ) {x y m : ℕ} (h : x + y ≤ m) :
    IsTLWord q m m (Qab q x y : Module.End k (ModelSpace k)) := by
  unfold Qab; exact (isTLWord_jwAt _ (by omega)).mul (isTLWord_jwAt _ (by omega))

lemma entryCont_sh_Qab (θ₀ : ℝ) {u x y m : ℕ} (h : u + x + y ≤ m) (hdx : ∀ j, j < x → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hdy : ∀ j, j < y → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont m m (fun θ => sh u (Qab (qE θ) x y : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  refine ((entryCont_jwAt (n := m) (s := u) θ₀ x (by omega) hdx).mul
    (entryCont_jwAt (n := m) (s := x + u) θ₀ y (by omega) hdy)).congr (fun θ => ?_)
  unfold Qab; rw [sh_mul, sh_jwAt, sh_jwAt, zero_add]

lemma isTLWord_host0E {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (w : ℕ) :
    IsTLWord (a ^ 2) w (I 3 + J {0, 1, 4} + J {1, 2, 4} + w) (host0E a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _⟩ := h3.arms
  have g1 := (isTLWord_nestCup (a ^ 2) (l := 0) (m := w) (by omega) (J {1, 2, 4})).cast_counts rfl
    (show _ = 2 * J {1, 2, 4} + w by omega)
  have g2 := (isTLWord_nestCup (a ^ 2) (l := J {1, 2, 4}) (m := 2 * J {1, 2, 4} + w) (by omega)
    (J {0, 1, 4})).cast_counts rfl (show _ = 2 * J {1, 2, 4} + 2 * J {0, 1, 4} + w by omega)
  have g3 := (isTLWord_sh_Wop (a ^ 2) (p := 0) (x := J {1, 2, 4}) (y := J {0, 1, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (m := I 3 + J {0, 1, 4} + J {1, 2, 4} + w) (by omega) (by omega)
    (by omega)).cast_counts (show _ = 2 * J {1, 2, 4} + 2 * J {0, 1, 4} + w by omega) rfl
  rw [sh_zero_left] at g3
  exact (g3.mul g2).mul g1

lemma entryCont_host0E (θ₀ : ℝ) {N : ℕ} (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N) (w : ℕ) :
    EntryCont w (I 3 + J {0, 1, 4} + J {1, 2, 4} + w)
      (fun θ => (host0E (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨_, _, _⟩ := h3.arms
  have := hJ {1, 2, 4}; have := hJ {0, 1, 4}; have := hI 3
  have g1 := (entryCont_nestCup (l := 0) (c := w) (by omega) θ₀ (J {1, 2, 4})).cast_counts rfl
    (show _ = 2 * J {1, 2, 4} + w by omega)
  have g2 := (entryCont_nestCup (l := J {1, 2, 4}) (c := 2 * J {1, 2, 4} + w) (by omega) θ₀
    (J {0, 1, 4})).cast_counts rfl (show _ = 2 * J {1, 2, 4} + 2 * J {0, 1, 4} + w by omega)
  have g3 := (entryCont_sh_Wop (p := 0) (x := J {1, 2, 4}) (y := J {0, 1, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (m := I 3 + J {0, 1, 4} + J {1, 2, 4} + w) θ₀ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hd).cast_counts
    (show _ = 2 * J {1, 2, 4} + 2 * J {0, 1, 4} + w by omega) rfl
  refine ((g3.mul g2).mul g1).congr (fun θ => ?_)
  simp only [host0E, aHalf_sq, sh_zero_left]

/-- The costate `cut01DumbT` is a word from `024 + (g + e) + 034 + 023` strands to none. -/
theorem isTLWord_cut01DumbT (θ : ℝ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (hTC : Net15jAdmissible JC IC)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4}) :
    IsTLWord (qE θ) (J {0, 2, 4} + (JC {1, 2, 4} + IC 0) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J I JC IC) := by
  have h3 := hT.2.2.2.2.2.2.2.2.2
  set P0 := J {0, 2, 4} + I 3 + J {0, 1, 4}
  set U := J {1, 2, 3} + J {1, 3, 4}
  set t := J {0, 3, 4} + J {0, 2, 3}
  set hh := J {1, 2, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  have hS := isTLWord_cut1RState0 JC IC (qE θ) (aHalf θ : ℂ) hTC 0
  rw [e₁, e₃, e₄] at hS
  have hR := (hS.cast_counts rfl (add_zero _)).reflect
  rw [reflectOp_zero, mul_one] at hR
  have x1 := isTLWord_jwAt (qE θ) (s := 0) (n := hh) (m := hh + g + e) (by omega)
  have x2 := (hR.widen (hh + g + e)).cast_counts (zero_add _)
    (show _ = J {1, 3, 4} + J {1, 2, 3} + 2 * (e + g + hh) by omega)
  have x3 := isTLWord_nestCap (qE θ) (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3}) le_rfl
    (e + g + hh)
  have x4 := isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {1, 2, 3}) (y := J {1, 3, 4}) (m := J {1, 3, 4} + J {1, 2, 3})
    (by omega)
  have hX := (((x4.mul x3).mul x2).mul x1).widen t
  have hA := ((isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := t) le_rfl).sh U).widen 0
  have f3 := (((hA.cast_counts (show t + U + 0 = J {1, 3, 4} + J {1, 2, 3} + t by omega)
    (show t + U + 0 = J {1, 3, 4} + J {1, 2, 3} + t by omega)).mul hX).sh P0).cast_counts
    (show _ = P0 + hh + (g + e) + t by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by omega)
  have f4 := isTLWord_net15jCutTop01 (k := ℂ) (aHalf θ) J I hT
  rw [aHalf_sq] at f4
  have f2 := ((isTLWord_host0E (k := ℂ) (aHalf θ) J I h3 (g + e + t)).sh (J {0, 2, 4})).cast_counts
    (show _ = J {0, 2, 4} + (g + e) + t by omega) (show _ = P0 + hh + (g + e) + t by omega)
  rw [aHalf_sq] at f2
  have f1 := isTLWord_jwAt (qE θ) (s := 0) (n := J {0, 2, 4}) (m := J {0, 2, 4} + (g + e) + t) (by omega)
  have := (((f4.mul f3).mul f2).mul f1)
  unfold cut01DumbT
  simpa only [mul_assoc] using this

/-- The bundle crossings with the coefficient `a = aHalf θ` have continuous entries. -/
lemma entryCont_bundleX_aHalf (θ₀ : ℝ) (s m n M : ℕ) (h : s + m + n ≤ M) :
    EntryCont M M (fun θ => (bundleX ((aHalf θ : ℂˣ) : ℂ) (modelE (qE θ)) s m n : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
  (entryCont_bundleX θ₀ s m n h).congr (fun θ => by
    have : (eA (aHalf θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) = modelE (qE θ) := by
      funext j; simp only [eA, aHalf_sq]
    rw [this])

/-- **Continuity in the angle of the costate `cut01DumbT`**, on every window. -/
theorem entryCont_cut01DumbT (θ₀ : ℝ) {N : ℕ} (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (hT : Net15jAdmissible J I) (hTC : Net15jAdmissible JC IC)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (hJC : ∀ s, JC s ≤ N) (hIC : ∀ m, IC m ≤ N) (w : ℕ) :
    EntryCont (J {0, 2, 4} + (JC {1, 2, 4} + IC 0) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J I JC IC) θ₀ := by
  have h3 := hT.2.2.2.2.2.2.2.2.2
  have b1 := hJ {0, 2, 4}; have b2 := hJ {1, 2, 4}; have b3 := hJ {1, 2, 3}; have b4 := hJ {1, 3, 4}
  have b5 := hJ {0, 3, 4}; have b6 := hJ {0, 2, 3}
  set P0 := J {0, 2, 4} + I 3 + J {0, 1, 4}
  set U := J {1, 2, 3} + J {1, 3, 4}
  set t := J {0, 3, 4} + J {0, 2, 3}
  set hh := J {1, 2, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  set M := J {1, 3, 4} + J {1, 2, 3}
  have x1 := entryCont_jwAt (n := hh + g + e + (t + w)) (s := 0) θ₀ hh (by omega) (fun j hj => hd j (by omega))
  have x2 := (entryCont_reflectOp _ (hh + g + e + (t + w)) θ₀).mul
    (entryCont_cut1RState0 JC IC θ₀ (fun θ => ((aHalf θ : ℂˣ) : ℂ)) (entryCont_bundleX_aHalf θ₀) hd hJC hIC hTC
      (hh + g + e + (t + w)))
  rw [e₁, e₃, e₄] at x2
  have x3 := entryCont_nestCap' (l := M) (m := M + (t + w)) (by omega) θ₀ (e + g + hh)
  have x4 := entryCont_sh_Qab θ₀ (u := 0) (x := J {1, 2, 3}) (y := J {1, 3, 4}) (m := M + (t + w)) (by omega)
    (fun j hj => hd j (by omega)) (fun j hj => hd j (by omega))
  have hX := (((x4.mul x3).cast_counts (show _ = hh + g + e + M + hh + g + e + (t + w) by omega) rfl).mul
    (x2.cast_counts rfl (show _ = hh + g + e + M + hh + g + e + (t + w) by omega))).mul x1
  have hA := entryCont_sh_Qab θ₀ (u := U) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := U + t + w) (by omega)
    (fun j hj => hd j (by omega)) (fun j hj => hd j (by omega))
  have f3 := ((hA.mul (hX.cast_counts rfl (show _ = U + t + w by omega))).sh P0).cast_counts
    (show _ = P0 + hh + (g + e) + t + w by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w by omega)
  have f4 := entryCont_net15jCutTop01 J I θ₀ hd hJ hI hT w
  have f2 := ((entryCont_host0E θ₀ J I h3 hd hJ hI (g + e + t + w)).sh (J {0, 2, 4})).cast_counts
    (show _ = J {0, 2, 4} + (g + e) + t + w by omega) (show _ = P0 + hh + (g + e) + t + w by omega)
  have f1 := entryCont_jwAt (n := J {0, 2, 4} + (g + e) + t + w) (s := 0) θ₀ (J {0, 2, 4}) (by omega)
    (fun j hj => hd j (by omega))
  refine (((f4.mul f3).mul f2).mul f1).congr (fun θ => ?_)
  simp only [cut01DumbT, sh_zero_left, mul_assoc]
  rfl

end dumbCont

section starSum

variable {r : ℕ}

/-- **The fusion of the bundle `(g, e)` in the glued host before the move**, in the channels `i` of the dumbbell:
`⟨T · sh_024 Q(g, e) · B⟩ = Σ_i κ_i⁻¹ ⟨T · sh_024 (V_i W_i) · B⟩` with `T = star33DumbT`, `B` the state `cut1RState0`
of `01235`, `g = c₁ {0, 2, 3}`, `e = c₁ {0, 1, 2, 3}`, over the channels with `g + e - i ≤ r - 2`. -/
theorem closedVal_star33Dumb_Qab (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) (hg : 1 ≤ c₁ {0, 2, 3}) (he : 1 ≤ c₁ {0, 1, 2, 3}) :
    closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) =
      ∑ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
          (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
        (kapRec (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i)⁻¹ *
          closedVal (star33DumbT r c₁ *
            sh (revJ (locCol v01245 c₁) {0, 2, 4})
              (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
                Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
            cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
              ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hz0' : z0 ≤ r - 2 := by have := hz0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hy0' : y0 ≤ r - 2 := by have := hy0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hTA := net15jAdmissible_of_qAdm (net15jQAdm_rev hNA)
  have hTB := net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)
  have hTC := net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)
  rw [hIA] at hTA
  rw [hIB] at hTB
  rw [hIC] at hTC
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE (-(Real.pi / r)))) j ≠ 0 := fun j hj =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (by omega)
  have hJ : ∀ v : Fin 5 → Fin 6, ∀ s, revJ (locCol v c₁) s ≤ r - 1 := fun v s => le_trans (hc₁ _) (by omega)
  have hIv : ∀ v : Fin 5 → Fin 6, ∀ m, revI (locTet v c₁) m ≤ r - 1 := fun v m => le_trans (hc₁ _) (by omega)
  have hIA' : ∀ m, Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · omega
    · exact hIv _ m
  have hIB' : ∀ m, Function.update (revI (locTet v01235 c₁)) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  have hIC' : ∀ m, Function.update (revI (locTet v01234 c₁)) 1 y0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := star33_I0_shared c₁
  set J := revJ (locCol v01245 c₁)
  set IA := Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0
  set JC := revJ (locCol v01234 c₁)
  set IC := Function.update (revI (locTet v01234 c₁)) 1 y0
  set JB := revJ (locCol v01235 c₁)
  set IB := Function.update (revI (locTet v01235 c₁)) 1 z0
  have hIC0 : IC 0 = c₁ {0, 1, 2, 3} := by
    simp only [IC, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s2
  have hIB0 : IB 0 = c₁ {0, 1, 2, 3} := by
    simp only [IB, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s1
  have hTθ : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) := fun θ => by
    have := isTLWord_cut01DumbT θ J IA JC IC hTA hTC e₁ e₃ e₄
    rwa [s4, hIC0] at this
  have hBθ : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) := fun θ => by
    have := isTLWord_cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) hTB 0
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut01DumbT (-(Real.pi / r)) J IA JC IC hTA hTC e₁ e₃ e₄ hd (hJ _) hIA' (hJ _) hIC' w
    rwa [s4, hIC0] at this
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut1RState0 JB IB (-(Real.pi / r)) (fun θ => (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (fun s m n M h => entryCont_bundleX_inv (-(Real.pi / r)) s m n h) hd (hJ _) hIB' hTB w
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have key := closedVal_mid_band_Qab_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) hg he (hc₁ _) (hc₁ _)
    hTθ hBθ hTc hBc
  simp only [Units.val_inv_eq_inv_val] at key
  exact key

/-- **A channel of the fusion is the glued host with the face `012` recoloured**: for a channel `i` within the level,
the dumbbell term `⟨T · sh_024 (V_i W_i) · B⟩` of the colouring `c₁` is the closed glued host before the move of the
colouring with `c₁ {0, 1, 2} := g + e - 2i`, when that colouring admits it. -/
theorem closedVal_star33Dumb_term (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2) {i : ℕ}
    (hig : i ≤ c₁ {0, 2, 3}) (hie : i ≤ c₁ {0, 1, 2, 3}) (hle : c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2)
    (hA' : star33BeforeAdm r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i))) :
    closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4})
          (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
            Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) =
      closedVal (star33BeforeWord r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i))) := by
  set f := c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i with hf
  have hc' : ∀ F, Function.update c₁ {0, 1, 2} f F ≤ r - 2 := by
    intro F; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hc₁ F
  obtain ⟨hT, hB, hs⟩ := star33Dumb_update r c₁ f
  rw [closedVal_star33BeforeWord_dumbbell hr3 _ hc' hA', hT, hB, hs,
    Function.update_of_ne (by decide : ({0, 2, 3} : Finset (Fin 6)) ≠ {0, 1, 2}),
    Function.update_of_ne (by decide : ({0, 1, 2, 3} : Finset (Fin 6)) ≠ {0, 1, 2}), Function.update_self,
    show (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - f) / 2 = i by omega]

/-- **The face sum of the glued host before the move, in the channels of the dumbbell**: when every channel within the
level gives an admissible colouring,
`Σ_i κ_i⁻¹ ⟨glued host with c₁ {0, 1, 2} := g + e - 2i⟩ = ⟨T · sh_024 Q(g, e) · B⟩`. -/
theorem closedVal_star33Before_face_sum_kap (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) (hg : 1 ≤ c₁ {0, 2, 3}) (he : 1 ≤ c₁ {0, 1, 2, 3})
    (hAll : ∀ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
        (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
      star33BeforeAdm r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i))) :
    ∑ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
        (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
      (kapRec (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i)⁻¹ *
        closedVal (star33BeforeWord r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i))) =
      closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  rw [closedVal_star33Dumb_Qab hr3 c₁ hc₁ hA hg he]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi'
  have m1 := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
  have m2 := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
  rw [closedVal_star33Dumb_term hr3 c₁ hc₁ (by omega) (by omega) hi'.2 (hAll i hi)]

/-- **The face sum with the Kauffman–Lins weights**: `κ_i⁻¹ = Δ_f / θ(g, e, f)` at the root (`kapRec_root`),
`f = g + e - 2i`. -/
theorem closedVal_star33Before_face_sum (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) (hg : 1 ≤ c₁ {0, 2, 3}) (he : 1 ≤ c₁ {0, 1, 2, 3})
    (hAll : ∀ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
        (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
      star33BeforeAdm r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i))) :
    ∑ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
        (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
      deltaKL (qE (-(Real.pi / r))) (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) /
          thetaKL (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) *
        closedVal (star33BeforeWord r (Function.update c₁ {0, 1, 2} (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i))) =
      closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  rw [← closedVal_star33Before_face_sum_kap hr3 c₁ hc₁ hA hg he hAll]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have m1 := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
  have m2 := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
  have h1 := hc₁ {0, 2, 3}; have h2 := hc₁ {0, 1, 2, 3}
  rw [kapRec_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (by omega) (by omega)
    (by unfold qAdm Lightlike.Pentagon.Tri; omega), inv_div]

end starSum

section I0Vertex

variable {k : Type*} [Field k] (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The bottom of the bent state of a cut word at `1̂` without the vertex `W(123, 134; I0)` of `0̂`. -/
noncomputable def cut1RStateBotW (q : kˣ) (c : k) : Module.End k (ModelSpace k) :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh f024 (Wop q f024 f012 (arms f024 f012 (I 3))) *
  nestCup q 0 f024 *
  bundleX c (modelE q) (f012 + f014) f134 f123 * bundleX c (modelE q) (f012 + f014 + f134) f034 f123 *
  nestCap q (f012 + f014 + f134 + f034) f013 *
  sh f012 (Vop q f014 f134 (arms f014 f134 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
  nestCup q (f012 + f013) f034 * nestCup q f012 f013 * nestCup q (2 * f012) f023 * nestCup q 0 f012

/-- The state `cut1RState0` without its vertex `W(123, 134; I0)`: a state on `024 + 124 + 123 + 134 + 034 + 023`
strands. It does not read the colour `I0`. -/
noncomputable def cut1RState0W (q : kˣ) (c : k) : Module.End k (ModelSpace k) :=
  nestCap q (J {0, 2, 4} + J {1, 2, 4}) (J {0, 1, 4}) *
    sh (J {0, 2, 4}) (Vop q (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2)) *
    cut1RStateBotW J I q c

/-- **The vertex `W(123, 134; I0)` out of the state `cut1RState0`**: past the vertex of `3̂` of the bottom, the vertex
of `3̂` of the top and the cap of `014`, it sits on the strands after `024 + 124`, its output the band `I0`. -/
theorem cut1RState0_eq_W (q : kˣ) (c : k) (hT : Net15jAdmissible J I) :
    (cut1RState0 J I q c : Module.End k (ModelSpace k)) =
      sh (J {0, 2, 4} + J {1, 2, 4}) (Wop q (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) *
        cut1RState0W J I q c := by
  have t3 := hT.2.2.2.2.2.2.1
  have t3' := hT.2.2.2.2.2.2.2.2.2
  obtain ⟨a1, a2, a3⟩ := t3.arms
  obtain ⟨b1, b2, b3⟩ := t3'.arms
  unfold cut1RState0 cut1RStateBot cut1RState0W cut1RStateBotW
  simp only [mul_assoc]
  rw [pass_Wop q (p := J {0, 2, 4}) a2 a3 (by omega), pass_Vop q (p := J {0, 2, 4}) b2 b3 (by omega),
    pass_cap q (l := J {0, 2, 4} + J {1, 2, 4}) (by omega)]
  congr 2
  omega

set_option maxHeartbeats 4000000 in
/-- The state `cut1RState0W` creates its `024 + 124 + 123 + 134 + 034 + 023` strands at the left end. -/
theorem isCreation_cut1RState0W (q : kˣ) (c : k) (hT : Net15jAdmissible J I) :
    IsCreation (J {0, 2, 4} + J {1, 2, 4} + J {1, 2, 3} + J {1, 3, 4} + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0W J I q c : Module.End k (ModelSpace k)) := by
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
  simp only [cut1RState0W, cut1RStateBotW, mul_assoc]
  simp (disch := omega) only [pU, pC, pV, pW, pX]
  simp only [mul_one]
  congr 2
  omega

lemma cut1RState0W_update0 (q : kˣ) (c : k) (x : ℕ) :
    (cut1RState0W J (Function.update I 0 x) q c : Module.End k (ModelSpace k)) = cut1RState0W J I q c := by
  unfold cut1RState0W cut1RStateBotW
  simp (disch := decide) only [Function.update_of_ne]

lemma cut1RState0W_update1 (q : kˣ) (c : k) (x : ℕ) :
    (cut1RState0W J (Function.update I 1 x) q c : Module.End k (ModelSpace k)) = cut1RState0W J I q c := by
  unfold cut1RState0W cut1RStateBotW
  simp (disch := decide) only [Function.update_of_ne]

end I0Vertex

section I0Host

variable {k : Type*} [Field k]

/-- The costate `cut01DumbT` with the vertex `W(123, 134; I0)` of its mirrored guest taken out (turned onto the band
`I0` of the dumbbell), and the projector on the legs `124` of the guests: it does not read the colour `I0` of either
guest. -/
noncomputable def cut01DumbTW (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  net15jCutTop01 a J I *
    sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
      (sh (J {1, 2, 3} + J {1, 3, 4}) (Qab q (J {0, 3, 4}) (J {0, 2, 3})) *
        (Qab q (J {1, 2, 3}) (J {1, 3, 4}) *
          nestCap q (J {1, 3, 4} + J {1, 2, 3}) (JC {1, 3, 4} + JC {1, 2, 3} + (JC {1, 2, 4} + J {1, 2, 4})) *
          (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + JC {1, 2, 3} + JC {1, 3, 4} + (J {1, 3, 4} + J {1, 2, 3})) *
            cut1RState0W JC IC q c) *
          jwAt q 0 (J {1, 2, 4}))) *
    sh (J {0, 2, 4}) (host0E a J I) * jwAt q 0 (J {0, 2, 4}) * jwAt q (J {0, 2, 4}) (JC {1, 2, 4})

/-- **The mirrored vertex `W(123, 134; I0)` of the guest of the slot `0̂` turned onto the band `I0`**: in the slot,
the mirror of the vertex (`reflect_sh_Wop'`) under the rainbow is the vertex `V(123, 134; j)` on the input band `I0`
(`nestCap_Wop_eq_nestCap_Vop`, the one bend), which leaves the slot on the right past the mirrored state and the
projector on `124`. -/
theorem slot0_I0_vertex (q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ)
    (hTC : Net15jAdmissible JC IC) (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3})
    (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (hdx : ∀ j, j < JC {1, 2, 3} → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < JC {1, 3, 4} → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < IC 0 → chebD (loopVal q) j ≠ 0) :
    nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) *
        (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c) *
        jwAt q 0 (J {1, 2, 4}) =
      nestCap q (J {1, 3, 4} + J {1, 2, 3}) (JC {1, 3, 4} + JC {1, 2, 3} + (JC {1, 2, 4} + J {1, 2, 4})) *
        (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + JC {1, 2, 3} + JC {1, 3, 4} + (J {1, 3, 4} + J {1, 2, 3})) *
          cut1RState0W JC IC q c) *
        jwAt q 0 (J {1, 2, 4}) *
        sh (JC {1, 2, 4} + J {1, 2, 4})
          (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2)) := by
  have t0 := hTC.2.2.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := t0.arms
  have hC := cut1RState0_eq_W JC IC q c hTC
  rw [e₁] at hC
  have hcr := isCreation_reflectOp (isCreation_cut1RState0W JC IC q c hTC)
    (sh (JC {1, 2, 4} + J {1, 2, 4}) (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2)))
  have hjw := jwAt_comm_sh (k := k) q (u := 0) (n := J {1, 2, 4}) (s := JC {1, 2, 4} + J {1, 2, 4}) (by omega)
    (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2))
  set x := JC {1, 2, 3}
  set y := JC {1, 3, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  set j := (x + y - e) / 2 with hj
  rw [e₁, e₃, e₄, sh_sh, show J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3}) + (g + J {1, 2, 4}) =
    J {1, 3, 4} + J {1, 2, 3} + y + x + 2 * (g + J {1, 2, 4}) by omega] at hcr
  have hW := reflect_sh_Wop' (k := k) q (n := J {1, 2, 4} + g + e + (J {1, 3, 4} + J {1, 2, 3}))
    (s := J {1, 2, 4} + g) (x := x) (y := y) (f := j) a2 a3 (by omega) hdx hdy (fun i hi => hde i (by omega))
  rw [show J {1, 2, 4} + g + e + (J {1, 3, 4} + J {1, 2, 3}) + 2 * j - (J {1, 2, 4} + g) - (x + y) =
      J {1, 3, 4} + J {1, 2, 3} by omega,
    show J {1, 2, 4} + g + e + (J {1, 3, 4} + J {1, 2, 3}) + 2 * j =
      J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3}) by omega] at hW
  have hT := nestCap_Wop_eq_nestCap_Vop (k := k) q (e := y) (g := x) (i := j) a3 a2
    (fun i hi => (lt_max_iff.mp hi).elim (hdx i) (hdy i)) (fun i hi => hde i (by omega))
    (J {1, 3, 4} + J {1, 2, 3}) (g + J {1, 2, 4})
  rw [show y + x - 2 * j + (g + J {1, 2, 4}) = e + g + J {1, 2, 4} by omega] at hT
  rw [hC, ← mul_assoc (reflectOp k _), hW]
  simp only [mul_assoc]
  have hcr' : ∀ Z : Module.End k (ModelSpace k),
      reflectOp k (J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3})) *
        (cut1RState0W JC IC q c * (sh (g + J {1, 2, 4}) (Vop q x y j) * Z)) =
      sh (J {1, 3, 4} + J {1, 2, 3} + y + x + 2 * (g + J {1, 2, 4})) (Vop q x y j) *
        (reflectOp k (J {1, 2, 4} + g + x + y + (J {1, 3, 4} + J {1, 2, 3})) * (cut1RState0W JC IC q c * Z)) :=
    fun Z => by
      rw [← mul_assoc (cut1RState0W JC IC q c), ← mul_assoc (reflectOp k _), ← mul_assoc (reflectOp k _), hcr]
      simp only [mul_assoc]
  rw [← mul_assoc (nestCap q _ _) (sh _ (Wop _ _ _ _)), hT, hjw, hcr']
  simp only [mul_assoc]

/-- **The vertices `W(123, 134; I0)` of both guests on the band `I0` of the dumbbell**: in the f-summed word
`cut01DumbT · sh_024 Q(g, e) · cut1RState0` (bundle `(g, e)` of the legs `124` and the bands `I0`), the vertex of the
guest `B` passes the vertex of `3̂` of its bottom, the vertex of `3̂` of its top and the cap of `014` to sit on the
band `e`; the mirrored vertex of the guest `C` is turned onto the band `e` (`slot0_I0_vertex`, one bend) and carried
down past the base of the host, its input absorbing the projector on `e` (`sh_Vop_mul_Qab`); the projector on `g`
joins the costate. The result is the dumbbell `V(x, y; j) · W(x, y; j)` on the band `e`, `x, y` the faces `123, 134`,
between `cut01DumbTW` and `cut1RState0W`, neither of which reads `e`. One vertex bend, no rotation. -/
theorem cut01_I0_vertex (a q : kˣ) (cC cB : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (JB : Finset (Fin 5) → ℕ) (IB : Fin 5 → ℕ) (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hTC : Net15jAdmissible JC IC) (hTB : Net15jAdmissible JB IB)
    (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3}) (e₄ : JC {0, 3, 4} = J {1, 3, 4})
    (f₂ : JB {0, 2, 4} = J {0, 2, 4}) (hg : JB {1, 2, 4} = JC {1, 2, 4}) (he : IB 0 = IC 0)
    (hx : JB {1, 2, 3} = JC {1, 2, 3}) (hy : JB {1, 3, 4} = JC {1, 3, 4})
    (hdx : ∀ j, j < JC {1, 2, 3} → chebD (loopVal q) j ≠ 0) (hdy : ∀ j, j < JC {1, 3, 4} → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < IC 0 → chebD (loopVal q) j ≠ 0) :
    cut01DumbT a q cC J I JC IC * sh (J {0, 2, 4}) (Qab q (JC {1, 2, 4}) (IC 0)) * cut1RState0 JB IB q cB =
      cut01DumbTW a q cC J I JC IC *
        sh (J {0, 2, 4} + JC {1, 2, 4})
          (Vop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2) *
            Wop q (JC {1, 2, 3}) (JC {1, 3, 4}) ((JC {1, 2, 3} + JC {1, 3, 4} - IC 0) / 2)) *
        cut1RState0W JB IB q cB := by
  have t0 := hTC.2.2.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := t0.arms
  have hS := slot0_I0_vertex q cC J JC IC hTC e₁ e₃ e₄ hdx hdy hde
  have hB := cut1RState0_eq_W JB IB q cB hTB
  rw [f₂, hg, hx, hy, he] at hB
  set x := JC {1, 2, 3}
  set y := JC {1, 3, 4}
  set g := JC {1, 2, 4}
  set e := IC 0
  set j := (x + y - e) / 2 with hj
  have hE := congrArg (sh (J {0, 2, 4})) (isCreation_host0E a J I h3 (sh g (Vop q x y j)))
  simp only [sh_mul, sh_sh] at hE
  rw [show J {0, 2, 4} + (I 3 + J {0, 1, 4} + J {1, 2, 4} + g) =
    J {0, 2, 4} + I 3 + J {0, 1, 4} + (g + J {1, 2, 4}) by omega] at hE
  have hjw := jwAt_comm_sh (k := k) q (u := 0) (n := J {0, 2, 4}) (s := J {0, 2, 4} + g) (by omega) (Vop q x y j)
  have hQ := congrArg (sh (J {0, 2, 4}))
    (sh_Vop_mul_Qab (k := k) q (a := x) (b := y) (i := j) (fun i hi => hde i (by omega)) g)
  rw [show x + y - 2 * j = e by omega, sh_mul, sh_mul, sh_sh, sh_jwAt, zero_add] at hQ
  unfold cut01DumbT cut01DumbTW
  rw [mul_assoc (Qab q _ _) (nestCap q _ _), mul_assoc (Qab q _ _), hS, ← mul_assoc (Qab q _ _) _ (sh _ (Vop _ _ _ _)),
    ← mul_assoc (sh _ (Qab _ _ _)) _ (sh _ (Vop _ _ _ _)), sh_mul (J {0, 2, 4} + I 3 + J {0, 1, 4}), sh_sh, hB,
    sh_mul (J {0, 2, 4} + g)]
  simp only [mul_assoc]
  rw [← mul_assoc (sh _ (Vop _ _ _ _)) (sh _ (host0E a J I)), ← hE, mul_assoc, ← mul_assoc (sh _ (Vop _ _ _ _)),
    ← hjw, mul_assoc, ← mul_assoc (sh _ (Vop _ _ _ _)) (sh _ (Qab _ _ _)), hQ]
  simp only [mul_assoc]
  rfl

lemma cut01DumbTW_update0 (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (x : ℕ) :
    (cut01DumbTW a q c J I JC (Function.update IC 0 x) : Module.End k (ModelSpace k)) = cut01DumbTW a q c J I JC IC := by
  unfold cut01DumbTW; rw [cut1RState0W_update0]

lemma cut01DumbTW_update1 (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (JC : Finset (Fin 5) → ℕ)
    (IC : Fin 5 → ℕ) (x : ℕ) :
    (cut01DumbTW a q c J I JC (Function.update IC 1 x) : Module.End k (ModelSpace k)) = cut01DumbTW a q c J I JC IC := by
  unfold cut01DumbTW; rw [cut1RState0W_update1]

/-- `cut1RState0W` reads its face colouring on triangles only. -/
lemma cut1RState0W_congr (q : kˣ) (c : k) {J J' : Finset (Fin 5) → ℕ} (I : Fin 5 → ℕ)
    (hJ : ∀ F : Finset (Fin 5), F.card = 3 → J F = J' F) :
    (cut1RState0W J I q c : Module.End k (ModelSpace k)) = cut1RState0W J' I q c := by
  unfold cut1RState0W cut1RStateBotW
  simp (disch := decide) only [hJ]

/-- `cut01DumbTW` reads the face colourings of the host and the guest on triangles only. -/
lemma cut01DumbTW_congr (a q : kˣ) (c : k) {J J' : Finset (Fin 5) → ℕ} (I : Fin 5 → ℕ) {JC JC' : Finset (Fin 5) → ℕ}
    (IC : Fin 5 → ℕ) (hJ : ∀ F : Finset (Fin 5), F.card = 3 → J F = J' F)
    (hJC : ∀ F : Finset (Fin 5), F.card = 3 → JC F = JC' F) :
    (cut01DumbTW a q c J I JC IC : Module.End k (ModelSpace k)) = cut01DumbTW a q c J' I JC' IC := by
  unfold cut01DumbTW net15jCutTop01 net15jCutTop3Up host0E
  rw [cut1RState0W_congr q c IC hJC]
  simp (disch := decide) only [hJ, hJC]

end I0Host

section starI0

variable {r : ℕ}

/-- The costate of the dumbbell of the face `012` with the vertex `W(123, 134; I0)` of the guest `01234` taken out
(`cut01DumbTW` on the host `01245` and the guest `01234`). It does not read the colour `c₁ {0, 1, 2, 3}`. -/
noncomputable def star33DumbTW (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  cut01DumbTW (aHalf (-(Real.pi / r))) (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ)
    (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) (revJ (locCol v01234 c₁)) (revI (locTet v01234 c₁))

/-- The state `cut1RState0` of the guest `01235` with its vertex `W(123, 134; I0)` taken out. It does not read the
colour `c₁ {0, 1, 2, 3}`. -/
noncomputable def star33DumbBW (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  cut1RState0W (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
    ((aHalf (-(Real.pi / r)) : ℂ))⁻¹

/-- The legs of the vertices `W(123, 134; I0)` of both guests in the reversed labels: `123 = c(123)`, `134 = c(013)`. -/
lemma star33_I0_legs (c : Finset (Fin 6) → ℕ) :
    revJ (locCol v01235 c) {1, 2, 3} = c {1, 2, 3} ∧ revJ (locCol v01234 c) {1, 2, 3} = c {1, 2, 3} ∧
    revJ (locCol v01235 c) {1, 3, 4} = c {0, 1, 3} ∧ revJ (locCol v01234 c) {1, 3, 4} = c {0, 1, 3} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [revJ, locCol] <;> congr 1 <;> decide

/-- **The vertices `W(123, 134; I0)` of both guests as a dumbbell on the band `I0`** in the f-summed word of the glued
host before the 3-3 move: `T · sh_024 Q(g, e) · B = T' · sh_(024 + g) (V(x, y; j) · W(x, y; j)) · B'` with
`T = star33DumbT`, `B` the state `cut1RState0` of `01235`, `g = c₁ {0, 2, 3}`, `e = c₁ {0, 1, 2, 3}`,
`x = c₁ {1, 2, 3}`, `y = c₁ {0, 1, 3}`, `j = (x + y - e)/2`, and `T' = star33DumbTW`, `B' = star33DumbBW`, which do not
read `e` (`star33DumbI0_update`). An operator identity: one vertex bend, no rotation. -/
theorem star33Dumb_I0_vertex (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) :
    star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ =
      star33DumbTW r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4} + c₁ {0, 2, 3})
          (Vop (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3})
              ((c₁ {1, 2, 3} + c₁ {0, 1, 3} - c₁ {0, 1, 2, 3}) / 2) *
            Wop (qE (-(Real.pi / r))) (c₁ {1, 2, 3}) (c₁ {0, 1, 3})
              ((c₁ {1, 2, 3} + c₁ {0, 1, 3} - c₁ {0, 1, 2, 3}) / 2)) *
        star33DumbBW r c₁ := by
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hTA := net15jAdmissible_of_qAdm (net15jQAdm_rev hNA)
  have hTB := net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)
  have hTC := net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)
  rw [hIA] at hTA
  rw [hIB] at hTB
  rw [hIC] at hTC
  have h3A : IsTriad (revJ (locCol v01245 c₁) {1, 2, 4}) (revJ (locCol v01245 c₁) {0, 1, 4})
      (revI (locTet v01245 c₁) 3) := by
    have := hTA.2.2.2.2.2.2.2.2.2
    rwa [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0)]
      at this
  have hd : ∀ t, t ≤ r - 2 → chebD (loopVal (qE (-(Real.pi / r)))) t ≠ 0 := fun t ht =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) ht
  obtain ⟨e₁, -, e₃, e₄, -, f₂, -, -⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := star33_I0_shared c₁
  obtain ⟨l1, l2, l3, l4⟩ := star33_I0_legs c₁
  have u0 : ∀ x : Fin 5 → ℕ, ∀ t, Function.update x 1 t 0 = x 0 := fun x t =>
    Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1) _ _
  have key := cut01_I0_vertex (aHalf (-(Real.pi / r))) (qE (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂˣ) : ℂ)
    ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (revJ (locCol v01245 c₁)) (revI (locTet v01245 c₁)) (revJ (locCol v01234 c₁))
    (Function.update (revI (locTet v01234 c₁)) 1 y0) (revJ (locCol v01235 c₁))
    (Function.update (revI (locTet v01235 c₁)) 1 z0) h3A hTC hTB e₁ e₃ e₄ f₂ (s3.trans s4.symm)
    (by rw [u0, u0]; exact s1.trans s2.symm) (l1.trans l2.symm) (l3.trans l4.symm)
    (fun j hj => hd j (by have := hc₁ {1, 2, 3}; rw [l2] at hj; omega))
    (fun j hj => hd j (by have := hc₁ {0, 1, 3}; rw [l4] at hj; omega))
    (fun j hj => hd j (by have := hc₁ {0, 1, 2, 3}; rw [u0, s2] at hj; omega))
  rw [cut01DumbT_update1, cut01DumbTW_update1, cut1RState0_update1, cut1RState0W_update1, u0, s4, s2, l2, l4] at key
  exact key

/-- The tetrahedron colours of the host `01245` do not see the colour of the tetrahedron `0123`. -/
lemma locTet_01245_0123 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01245 (Function.update c {0, 1, 2, 3} x) = locTet v01245 c := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01245]

lemma locTet_01235_0123 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01235 (Function.update c {0, 1, 2, 3} x) = Function.update (locTet v01235 c) 4 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01235]

lemma locTet_01234_0123 (c : Finset (Fin 6) → ℕ) (x : ℕ) :
    locTet v01234 (Function.update c {0, 1, 2, 3} x) = Function.update (locTet v01234 c) 4 x := by
  funext m; simp only [locTet, Function.update_apply]; fin_cases m <;> simp (config := {decide := true}) [v01234]

/-- On triangles, the reversed face colouring does not see a tetrahedron colour. -/
lemma revJ_locCol_update_tet {v : Fin 5 → Fin 6} (hv : Function.Injective v) (c : Finset (Fin 6) → ℕ)
    {T : Finset (Fin 6)} (hT : T.card = 4) (x : ℕ) (F : Finset (Fin 5)) (hF : F.card = 3) :
    revJ (locCol v (Function.update c T x)) F = revJ (locCol v c) F := by
  simp only [revJ]
  exact locCol_update_tet v hv c hT x _ (by rw [Finset.card_map, hF])

/-- **The costate and the state of the dumbbell on the band `I0` do not read `e = c₁ {0, 1, 2, 3}`**, nor does its
position: they are unchanged when `c₁ {0, 1, 2, 3}` is changed. -/
theorem star33DumbI0_update (r : ℕ) (c₁ : Finset (Fin 6) → ℕ) (x : ℕ) :
    star33DumbTW r (Function.update c₁ {0, 1, 2, 3} x) = star33DumbTW r c₁ ∧
    star33DumbBW r (Function.update c₁ {0, 1, 2, 3} x) = star33DumbBW r c₁ ∧
    revJ (locCol v01245 (Function.update c₁ {0, 1, 2, 3} x)) {0, 2, 4} + (Function.update c₁ {0, 1, 2, 3} x) {0, 2, 3} =
      revJ (locCol v01245 c₁) {0, 2, 4} + c₁ {0, 2, 3} := by
  refine ⟨?_, ?_, ?_⟩
  · unfold star33DumbTW
    rw [locTet_01245_0123, locTet_01234_0123, revI_update_four, cut01DumbTW_update0]
    exact cut01DumbTW_congr _ _ _ _ _ (revJ_locCol_update_tet (by decide) c₁ (by decide) x)
      (revJ_locCol_update_tet (by decide) c₁ (by decide) x)
  · unfold star33DumbBW
    rw [locTet_01235_0123, revI_update_four, cut1RState0W_update0]
    exact cut1RState0W_congr _ _ _ (revJ_locCol_update_tet (by decide) c₁ (by decide) x)
  · rw [revJ_locCol_update_tet (by decide) c₁ (by decide) x _ (by decide),
      Function.update_of_ne (by decide : ({0, 2, 3} : Finset (Fin 6)) ≠ {0, 1, 2, 3})]

end starI0

end Lightlike.TV
