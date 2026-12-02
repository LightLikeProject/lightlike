import Lightlike.TuraevViro.Star33Glued012
import Lightlike.TuraevViro.Star33Glue01245
import Lightlike.TuraevViro.Star33Cut0Root

/-!
# The 15j network with its dumbbells of `0̂` and `1̂` both cut

The 15j network is the host `net15jCut01` with the dumbbells of `0̂` and `1̂` in its two slots
(`net15j_eq_net15jCut01`): the top vertex of `3̂` moves past the top vertices of `1̂` and `0̂`, and the top vertex of
`0̂` past the bottom vertex of `1̂`; both are far commutations (`Vop_comm_sh`, `net15j_tail_eq_slots`). With the
channel idempotents of colours `e₀`, `e₁` in the slots, the host is the 15j network with `I 0 = e₀`, `I 1 = e₁`
(`net15jCut01_dumbbells`).

Split around each slot (`net15jCut01Top`, `net15jCut01Bot`, with word and continuity lemmas), the host takes the
gluing in a slot of any closed word (`closedVal_slot_glue_root_schur`) twice: `closedVal_net15jCut01_glue2` glues in
both slots at the root of unity, the outer sum over the channels of `1̂` and the inner over those of `0̂`, with the
Schur coefficients of the two inserted words. This is the host `01345` of the star after the 3-3 move around `σ = 012`
(`0345` at `1̂`, `1345` at `0̂`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The vertices of `1̂`, `0̂`, `3̂` of the 15j network, rearranged into the two slots: the top vertex of `3̂` past the top
vertices of `1̂` and `0̂`, and the top vertex of `0̂` past the bottom vertex of `1̂` (far commutations). -/
theorem net15j_tail_eq_slots (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (R : Module.End k (ModelSpace k)) :
    sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
        (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) *
      (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
        (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) *
      (sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) *
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
        (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) *
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
        (Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * R)))) =
    sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) *
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
        (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) *
          Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) *
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
        (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) *
          Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * R)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h3t
  obtain ⟨u1, u2, u3, u4⟩ := h0t
  -- the top vertex of `3̂` past the top vertices of `1̂` and `0̂`
  have c1 := Vop_comm_sh (a ^ 2) (a := J {0, 2, 4}) (b := J {0, 1, 2}) (e := (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)
    (by omega) (by omega)
    (sh (J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
        (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) *
      sh (J {0, 1, 4}) (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)))
  have c1' := congrArg (sh (J {0, 2, 4})) c1
  simp only [sh_mul, sh_sh] at c1'
  rw [show J {0, 2, 4} + J {0, 1, 2} - 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) = I 3 by omega] at c1'
  -- the top vertex of `0̂` past the bottom vertex of `1̂`
  have c2 := Vop_comm_sh (a ^ 2) (a := J {1, 2, 3}) (b := J {1, 3, 4}) (e := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)
    (by omega) (by omega) (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2))
  have c2' := congrArg (sh (J {0, 2, 4} + I 3 + J {0, 1, 4})) c2
  simp only [sh_mul, sh_sh] at c2'
  rw [show J {1, 2, 3} + J {1, 3, 4} - 2 * ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) = I 0 by omega] at c2'
  rw [sh_mul, sh_mul]
  -- normalize the translation amounts of the two commutations to those of the network
  rw [show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2} + (J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})) =
      2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by ring,
    show J {0, 2, 4} + (J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4}) = 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} by ring,
    show J {0, 2, 4} + (I 3 + (J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})) =
      J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by ring,
    show J {0, 2, 4} + (I 3 + J {0, 1, 4}) = J {0, 2, 4} + I 3 + J {0, 1, 4} by ring] at c1'
  rw [show J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 = J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 from rfl,
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) =
      J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by ring] at c2'
  calc _ = (sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})
          (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2)) *
        sh (2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
          (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)) *
        sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2))) *
        (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)
          (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) *
        (sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
          (Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) * R)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [← c1']
        simp only [mul_assoc]
        rw [← mul_assoc (sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) _) (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) _), c2']
        simp only [mul_assoc]

/-- **The 15j network is its host at `0̂` and `1̂` with the two dumbbells in the slots.** -/
theorem net15j_eq_net15jCut01 (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jCut01 a J I
      (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2))
      (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) *
        Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - I 1) / 2)) := by
  have shX : ∀ p s m n : ℕ, sh p (bundleX (a : k) (eA a) s m n) = bundleX (a : k) (eA a) (s + p) m n :=
    fun p s m n => by rw [← sh_bundleX a s m n, sh_sh, ← sh_bundleX a (s + p) m n, add_comm]
  unfold net15j net15jCut01 net15jCutTop01 net15jCutBot0
  simp only [mul_assoc]
  rw [net15j_tail_eq_slots a J I h3t h0t]
  unfold net15jCutTop3Up
  simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, bandCross, shX, mul_assoc, sh_zero_left]
  simp only [two_mul, zero_add, add_comm, add_left_comm, add_assoc]

/-- The host cut at `0̂` and `1̂` does not see the colours of `0̂` and `1̂`. -/
lemma net15jCut01_update (X₀ X₁ : Module.End k (ModelSpace k)) (e₀ e₁ : ℕ) :
    (net15jCut01 a J (Function.update (Function.update I 0 e₀) 1 e₁) X₀ X₁ : Module.End k (ModelSpace k)) =
      net15jCut01 a J I X₀ X₁ := by
  unfold net15jCut01 net15jCutTop01 net15jCutTop3Up net15jCutBot0
  simp only [Function.update_of_ne (show (3 : Fin 5) ≠ 1 by decide), Function.update_of_ne (show (3 : Fin 5) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 5) ≠ 1 by decide), Function.update_of_ne (show (2 : Fin 5) ≠ 0 by decide),
    Function.update_of_ne (show (4 : Fin 5) ≠ 1 by decide), Function.update_of_ne (show (4 : Fin 5) ≠ 0 by decide)]

/-- **With the channel idempotents of colours `e₀`, `e₁` in its slots, the host at `0̂` and `1̂` is the 15j network
with `I 0 = e₀` and `I 1 = e₁`.** -/
theorem net15jCut01_dumbbells (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3)) {e₀ e₁ : ℕ}
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) e₀) :
    (net15jCut01 a J I
      (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - e₀) / 2) *
        Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - e₀) / 2))
      (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - e₁) / 2) *
        Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) ((J {2, 3, 4} + J {0, 2, 4} - e₁) / 2)) :
      Module.End k (ModelSpace k)) = net15j a J (Function.update (Function.update I 0 e₀) 1 e₁) := by
  set I' := Function.update (Function.update I 0 e₀) 1 e₁ with hI'
  have h0 : I' 0 = e₀ := by simp [hI']
  have h1 : I' 1 = e₁ := by simp [hI']
  have h3 : I' 3 = I 3 := by simp [hI']
  rw [net15j_eq_net15jCut01 a J I' (by rwa [h3]) (by rwa [h0]), h0, h1, hI', net15jCut01_update]

/-! ### The halves around each slot -/

/-- The host cut at `0̂` and `1̂` above the slot of `0̂`, with `Y` in the slot of `1̂`. -/
noncomputable def net15jCut01Top (Y : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop01 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4}) Y

/-- The host cut at `0̂` and `1̂` below the slot of `1̂`, with `X` in the slot of `0̂`. -/
noncomputable def net15jCut01Bot (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) X * net15jCutBot0 a J I

theorem net15jCut01_eq_top (X Y : Module.End k (ModelSpace k)) :
    net15jCut01 a J I X Y = net15jCut01Top a J I Y * sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) X * net15jCutBot0 a J I := by
  simp only [net15jCut01, net15jCut01Top, mul_assoc]

theorem net15jCut01_eq_bot (X Y : Module.End k (ModelSpace k)) :
    net15jCut01 a J I X Y =
      net15jCutTop01 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4}) Y *
        net15jCut01Bot a J I X := by
  simp only [net15jCut01, net15jCut01Bot, mul_assoc]

theorem isTLWord_net15jCut01Top (hT : Net15jAdmissible J I) {Y : Module.End k (ModelSpace k)}
    (hY : IsTLWord (a ^ 2) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) Y) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4})) 0
      (net15jCut01Top a J I Y) := by
  have hTop := isTLWord_net15jCutTop01 (k := k) a J I hT
  have y : IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}))
      (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3})
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4}) Y) :=
    (hY.sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})).cast_counts (by omega) (by omega)
  exact hTop.mul y

theorem isTLWord_net15jCut01Bot (hT : Net15jAdmissible J I) {X : Module.End k (ModelSpace k)}
    (hX : IsTLWord (a ^ 2) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) X) :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + (J {2, 3, 4} + J {0, 2, 4}) + 0)
      (net15jCut01Bot a J I X) := by
  have hB := isTLWord_net15jCutBot0 (k := k) a J I hT
  have x : IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}))
      (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + (J {2, 3, 4} + J {0, 2, 4}) + 0)
      (sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) X) :=
    ((hX.sh (J {0, 2, 4} + I 3 + J {0, 1, 4})).widen (J {2, 3, 4} + J {0, 2, 4})).cast_counts (by omega) (by omega)
  exact x.mul hB

end Lightlike.TV

namespace Lightlike.TV

open Lightlike.TemperleyLieb

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jCutTop01 (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) (w : ℕ) :
    EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w) w
      (fun θ => (net15jCutTop01 (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hU := entryCont_net15jCutTop3Up J I θ₀ w hd hJ hI hT
  obtain ⟨_, _, _, _, _, _, t3, _, _, _⟩ := hT
  obtain ⟨_, _, _⟩ := t3.arms
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set D := J {0, 3, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set G := J {0, 2, 3}; set I3 := I 3
  have v3 := entryCont_sh_Vop (p := h) (x := h) (y := A) (f := (h + A - I3) / 2) (m := h + I3 + c + E + F + D + G + w)
    (N := N) θ₀ (by omega) (by omega) (by omega) (hJ _) (hJ _) (by have := hI 3; omega) hd
  have c2 := (entryCont_nestCap' (l := 0) (m := A + c + E + F + D + G + w) (by omega) θ₀ h).cast_counts
    (show _ = h + I3 + c + E + F + D + G + w + 2 * ((h + A - I3) / 2) by omega) rfl
  have u := (hU.sh A).cast_counts (show _ = A + c + E + F + D + G + w by omega) (show _ = 2 * A + w by omega)
  have c1 := (entryCont_nestCap' (l := 0) (m := w) (by omega) θ₀ A).cast_counts (show _ = 2 * A + w by omega) rfl
  refine (((c1.mul u).mul c2).mul v3).congr fun θ => ?_
  simp only [net15jCutTop01, aHalf_sq]
  rfl

theorem entryCont_net15jCut01Top (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) {Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hYc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) Y θ₀) (w : ℕ) :
    EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w) w
      (fun θ => net15jCut01Top (aHalf θ) J I (Y θ)) θ₀ := by
  have hTop := entryCont_net15jCutTop01 J I θ₀ hd hJ hI hT w
  have y := ((hYc w).sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4})).cast_counts
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w by omega)
  exact (hTop.mul y).congr fun θ => rfl

theorem entryCont_net15jCut01Bot (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (hT : Net15jAdmissible J I) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) X θ₀) (w : ℕ) :
    EntryCont w (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + (J {2, 3, 4} + J {0, 2, 4}) + 0 + w)
      (fun θ => net15jCut01Bot (aHalf θ) J I (X θ)) θ₀ := by
  have hB := entryCont_net15jCutBot0 J I θ₀ hd hJ hI hT w
  have x := ((hXc (J {2, 3, 4} + J {0, 2, 4} + w)).sh (J {0, 2, 4} + I 3 + J {0, 1, 4})).cast_counts
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 4} + J {2, 3, 4}) + (J {2, 3, 4} + J {0, 2, 4}) + w by omega)
    (show _ = J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + (J {2, 3, 4} + J {0, 2, 4}) + 0 + w by omega)
  exact (x.mul hB).congr fun θ => rfl

end cont

section glue

variable {r : ℕ} {θ₀ : ℝ}

/-- **Gluing in both slots of the host cut at `0̂` and `1̂` at the root of unity**: with `Q X Q` in the slot of `0̂`
(lower legs `(124, 234)`, upper legs `(123, 134)`) and `Q Y Q` in the slot of `1̂` (lower legs `(234, 024)`, upper legs
`(034, 023)`), for continuous families of words `X`, `Y`, the closed host is the sum over the channels `(i, j)` of `1̂`
(outer) and `(i', j')` of `0̂` (inner) with matching colours of the bubble coefficients and the Schur coefficients of
`Y` and `X`, times the host with the channels in the slots. -/
theorem closedVal_net15jCut01_glue2 (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (h234 : 1 ≤ J {2, 3, 4}) (h024 : 1 ≤ J {0, 2, 4}) (h034 : 1 ≤ J {0, 3, 4})
    (h023 : 1 ≤ J {0, 2, 3}) (h124 : 1 ≤ J {1, 2, 4}) (h123 : 1 ≤ J {1, 2, 3}) (h134 : 1 ≤ J {1, 3, 4})
    {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) (X θ))
    (hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w) X θ₀)
    (hY : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) (Y θ))
    (hYc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w) Y θ₀) :
    closedVal (net15jCut01 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) * X θ₀ * Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))
        (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * Y θ₀ * Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter
          (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
          if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
            (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
              schurCoef (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (Y θ₀) i *
              ∑ i' ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
                  (fun i' => J {1, 2, 4} + J {2, 3, 4} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
                  (fun j' => J {1, 2, 3} + J {1, 3, 4} - j' ≤ r - 2),
                  if J {1, 2, 4} + J {2, 3, 4} - 2 * i' = J {1, 2, 3} + J {1, 3, 4} - 2 * j' then
                    (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j')⁻¹ *
                      (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')⁻¹ *
                      schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4}) (X θ₀) i' *
                      closedVal (net15jCut01 (aHalf θ₀) J I
                        (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j' * Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')
                        (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i))
                  else 0
          else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  -- the slot of `1̂`, with `Q X Q` in the state below it
  have hTw : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {0, 3, 4} + J {0, 2, 3}) + 0) 0 (net15jCutTop01 (aHalf θ) J I) := fun θ => by
    have h1 := isTLWord_net15jCutTop01 (k := ℂ) (aHalf θ) J I hT
    rw [aHalf_sq] at h1; exact h1.cast_counts (by omega) rfl
  have hBw : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {2, 3, 4} + J {0, 2, 4}) + 0)
      (net15jCut01Bot (aHalf θ) J I (Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ *
        Qab (qE θ) (J {1, 2, 4}) (J {2, 3, 4}))) := fun θ => by
    have h1 := isTLWord_net15jCut01Bot (k := ℂ) (aHalf θ) J I hT
      (X := Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ * Qab (qE θ) (J {1, 2, 4}) (J {2, 3, 4}))
      (by rw [aHalf_sq]; exact isTLWord_QXQ (qE θ) (hX θ))
    rwa [aHalf_sq] at h1
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {0, 3, 4} + J {0, 2, 3}) + 0 + w) w (fun θ => net15jCutTop01 (aHalf θ) J I) θ₀ := fun w =>
    (entryCont_net15jCutTop01 J I θ₀ hd hJ' hI' hT w).cast_counts (by omega) rfl
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} +
      (J {2, 3, 4} + J {0, 2, 4}) + 0 + w)
      (fun θ => net15jCut01Bot (aHalf θ) J I (Qab (qE θ) (J {1, 2, 3}) (J {1, 3, 4}) * X θ *
        Qab (qE θ) (J {1, 2, 4}) (J {2, 3, 4}))) θ₀ :=
    entryCont_net15jCut01Bot J I θ₀ hd hJ' hI' hT
      (entryCont_QXQ hθ₀ hr (hJ _) (hJ _) (hJ _) (hJ _) hXc)
  have key := closedVal_slot_glue_root_schur hθ₀ hr h234 h024 h034 h023 (hJ _) (hJ _) (hJ _) (hJ _)
    hTw hBw hTc hBc hY hYc
  rw [net15jCut01_eq_bot, key]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split_ifs with hch
  · refine congrArg (fun z : ℂ => (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ *
      (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
      schurCoef (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) (J {0, 3, 4}) (J {0, 2, 3}) (Y θ₀) i * z) ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hia : i ≤ J {2, 3, 4} := by have := min_le_left (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hib : i ≤ J {0, 2, 4} := by have := min_le_right (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hjc : j ≤ J {0, 3, 4} := by have := min_le_left (J {0, 3, 4}) (J {0, 2, 3}); omega
    have hjd : j ≤ J {0, 2, 3} := by have := min_le_right (J {0, 3, 4}) (J {0, 2, 3}); omega
    -- the slot of `0̂`, with the channel of `1̂` inside the costate above it
    have hVW : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
        (Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i) := fun θ => by
      have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (m := J {0, 3, 4} + J {0, 2, 3} - 2 * j) hjc hjd
        (by omega)
      have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (m := J {2, 3, 4} + J {0, 2, 4} - 2 * i) hia hib
        (by omega)
      rw [sh_zero_left] at hV hW
      exact (hV.cast_counts (by omega) (by omega)).mul (hW.cast_counts (by omega) rfl)
    have hVWc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
        (fun θ => Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i) θ₀ :=
      fun w => by
      have hV := entryCont_sh_Vop (p := 0) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (f := j)
        (m := J {0, 3, 4} + J {0, 2, 3} - 2 * j + w) (N := r - 1) θ₀ hjc hjd (by omega) (hJ' _) (hJ' _) (by omega) hd
      have hW := entryCont_sh_Wop (p := 0) (x := J {2, 3, 4}) (y := J {0, 2, 4}) (f := i)
        (m := J {2, 3, 4} + J {0, 2, 4} - 2 * i + w) (N := r - 1) θ₀ hia hib (by omega) (hJ' _) (hJ' _) (by omega)
        hd
      simp only [sh_zero_left] at hV hW
      exact (hV.cast_counts (by omega) (by omega)).mul (hW.cast_counts (by omega) rfl)
    have hTw0 : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) +
        (J {2, 3, 4} + J {0, 2, 4})) 0
        (net15jCut01Top (aHalf θ) J I (Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j *
          Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i)) := fun θ => by
      have h1 := isTLWord_net15jCut01Top (k := ℂ) (aHalf θ) J I hT
        (Y := Vop (qE θ) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ) (J {2, 3, 4}) (J {0, 2, 4}) i)
        (by rw [aHalf_sq]; exact hVW θ)
      rwa [aHalf_sq] at h1
    have hBw0 : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + (J {1, 2, 4} + J {2, 3, 4}) +
        (J {2, 3, 4} + J {0, 2, 4})) (net15jCutBot0 (aHalf θ) J I) := fun θ => by
      have h1 := isTLWord_net15jCutBot0 (k := ℂ) (aHalf θ) J I hT
      rwa [aHalf_sq] at h1
    have hTc0 := entryCont_net15jCut01Top J I θ₀ hd hJ' hI' hT hVWc
    have hBc0 := entryCont_net15jCutBot0 J I θ₀ hd hJ' hI' hT
    have key0 := closedVal_slot_glue_root_schur hθ₀ hr h124 h234 h123 h134 (hJ _) (hJ _) (hJ _) (hJ _)
      hTw0 hBw0 hTc0 hBc0 hX hXc
    rw [← net15jCut01_eq_bot, net15jCut01_eq_top, key0]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [← net15jCut01_eq_top]
    · rfl
  · rfl

end glue

end Lightlike.TV

