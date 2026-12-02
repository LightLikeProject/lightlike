import Lightlike.TuraevViro.Star33Glued012
import Lightlike.TuraevViro.Star33Glue01245
import Lightlike.TuraevViro.Star33Cut0Root
import Lightlike.TuraevViro.Star33Flip0124
import Lightlike.TuraevViro.Star33MidX1QCont
import Lightlike.TuraevViro.Star33GlueCut1Inv
import Lightlike.TuraevViro.CraneYetterPrefactorTwist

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
(`0345` at `1̂`, `1345` at `0̂`). With the two guests in place (`closedVal_net15jCut01_glue_root_star`): `12345`
flipped at `0̂` (`schurCoef_flip1345_root`) and `02345` with its crossings inverted at `1̂` (`schurCoef_midX1Q_inv`), the
Schur coefficients become the two 15j networks over the quantum dimensions.

The same host is the star before the move in the reversed labels of the Crane–Yetter vertex (`revJ`, `revI`), with the
host `01245`, the tetrahedron `0124` at `0̂` and `0125` at `1̂`: `closedVal_net15jCut01_glue_root_rev` glues `01234`
flipped into `0̂` and `01235` with its crossings inverted into `1̂`, each cut at its own `1̂`. The leg orders follow from
the shared faces (`revJ_locCol_star33_shared`).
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

section star

variable {r : ℕ} {θ₀ : ℝ}

/-- The Schur coefficient of the flipped band operator of `12345` at its `1̂`, in the labels of the slot `0̂` of `01345`:
the 15j network of `12345` with the channel on the shared tetrahedron, over the quantum dimension. -/
theorem schurCoef_flip1345_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ)
    (hJ : ∀ s, J s ≤ r - 2) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I')
    (e₁ : J' {0, 2, 4} = J {1, 2, 4}) (e₂ : J' {2, 3, 4} = J {2, 3, 4}) (e₃ : J' {0, 2, 3} = J {1, 2, 3})
    (e₄ : J' {0, 3, 4} = J {1, 3, 4}) (hc : 1 ≤ J {1, 2, 3}) (hb : 1 ≤ J {2, 3, 4}) {i j : ℕ}
    (hia : i ≤ J {1, 2, 4}) (hib : i ≤ J {2, 3, 4}) (hjc : j ≤ J {1, 2, 3}) (hjd : j ≤ J {1, 3, 4})
    (hch : J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j)
    (hle : J {1, 2, 4} + J {2, 3, 4} - i ≤ r - 2) :
    schurCoef (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) (J {1, 2, 3}) (J {1, 3, 4})
        (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
          reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) i =
      closedVal (net15j (aHalf θ₀) J' (Function.update I' 1 (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) :
          Module.End ℂ (ModelSpace ℂ)) /
        chebD (loopVal (qE θ₀)) (J {1, 2, 4} + J {2, 3, 4} - 2 * i) := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hM : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hXc0 : ∀ w, EntryCont (J {2, 3, 4} + J {1, 2, 4} + w) (J {1, 3, 4} + J {1, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_self J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hJa := hJ {1, 2, 4}; have hJb := hJ {2, 3, 4}; have hJc := hJ {1, 2, 3}; have hJd := hJ {1, 3, 4}
  unfold schurCoef
  have hf := mtr_flip_root hθ₀ hr (a := J {2, 3, 4}) (b := J {1, 2, 4}) (c := J {1, 3, 4}) (d := J {1, 2, 3})
    (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hM hXc0
  rw [show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by ring_nf] at hf
  rw [show (J {1, 2, 3} + J {1, 3, 4} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega, hf, ← aHalf_sq θ₀]
  have hs := schurCoef_midX1Q_self (k := ℂ) (aHalf θ₀) J' I' hT' (i := i)
    (by rw [e₂, e₁, e₃, e₄]; unfold IsTriad; omega) (by rw [e₂, e₁]; unfold IsTriad; omega)
    (by rw [e₃, e₄]; omega) (by rw [e₂, e₁]; omega) (by rw [e₂, e₁]; omega)
  unfold schurCoef at hs
  rw [e₂, e₁, e₃, e₄, show J {2, 3, 4} + J {1, 2, 4} - 2 * i = J {1, 2, 4} + J {2, 3, 4} - 2 * i by ring_nf,
    show (J {1, 3, 4} + J {1, 2, 3} - (J {1, 2, 4} + J {2, 3, 4} - 2 * i)) / 2 = j by omega] at hs
  rw [hs]

/-- **The host `01345` of the star after the 3-3 move around `σ = 012`, both guests glued, at a root of unity.** The
host is in the labels `J, I` of `01345`. The guest `12345` (labels `J', I'`) is glued along `1345` into the slot `0̂`,
its band operator at `1̂` (`midX1Q` with crossing coefficient `a`) flipped. The guest `02345` (labels `J'', I''`) is
glued along `0345` into the slot `1̂` with the same leg order and all crossings inverted (`midX1Q` with coefficient
`a⁻¹`), its orientation status being opposite to the host's. The closed glued network is the double channel sum, outer
over the channels of `1̂` and inner over those of `0̂`, of the host closed with the two channels, weighted by the bubble
coefficients and by the 15j networks of `02345` (at `a⁻¹`) and of `12345` (at `a`) with the channel on the shared
tetrahedron, over the quantum dimensions. -/
theorem closedVal_net15jCut01_glue_root_star (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (h234 : 1 ≤ J {2, 3, 4}) (h024 : 1 ≤ J {0, 2, 4}) (h034 : 1 ≤ J {0, 3, 4})
    (h023 : 1 ≤ J {0, 2, 3}) (h124 : 1 ≤ J {1, 2, 4}) (h123 : 1 ≤ J {1, 2, 3}) (h134 : 1 ≤ J {1, 3, 4})
    (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2) (hI' : ∀ m, I' m ≤ r - 2)
    (hT' : Net15jAdmissible J' I') (e₁ : J' {0, 2, 4} = J {1, 2, 4}) (e₂ : J' {2, 3, 4} = J {2, 3, 4})
    (e₃ : J' {0, 2, 3} = J {1, 2, 3}) (e₄ : J' {0, 3, 4} = J {1, 3, 4})
    (J'' : Finset (Fin 5) → ℕ) (I'' : Fin 5 → ℕ) (hJ'' : ∀ s, J'' s ≤ r - 2) (hI'' : ∀ m, I'' m ≤ r - 2)
    (hT'' : Net15jAdmissible J'' I'') (f₁ : J'' {2, 3, 4} = J {2, 3, 4}) (f₂ : J'' {0, 2, 4} = J {0, 2, 4})
    (f₃ : J'' {0, 3, 4} = J {0, 3, 4}) (f₄ : J'' {0, 2, 3} = J {0, 2, 3}) :
    closedVal (net15jCut01 (aHalf θ₀) J I
        (Qab (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) *
          (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) J' I' *
            reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) *
          Qab (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}))
        (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂ))⁻¹ J'' I'' *
          Qab (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1)).filter
          (fun i => J {2, 3, 4} + J {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 3, 4} + J {0, 2, 3} - j ≤ r - 2),
          if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
            (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
              (closedVal (net15j (aHalf θ₀)⁻¹ J'' (Function.update I'' 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
                  Module.End ℂ (ModelSpace ℂ)) /
                chebD (loopVal (qE θ₀)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) *
              ∑ i' ∈ (Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1)).filter
                  (fun i' => J {1, 2, 4} + J {2, 3, 4} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1)).filter
                  (fun j' => J {1, 2, 3} + J {1, 3, 4} - j' ≤ r - 2),
                  if J {1, 2, 4} + J {2, 3, 4} - 2 * i' = J {1, 2, 3} + J {1, 3, 4} - 2 * j' then
                    (kapRec (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j')⁻¹ *
                      (kapRec (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')⁻¹ *
                      (closedVal (net15j (aHalf θ₀) J' (Function.update I' 1 (J {1, 2, 4} + J {2, 3, 4} - 2 * i')) :
                          Module.End ℂ (ModelSpace ℂ)) /
                        chebD (loopVal (qE θ₀)) (J {1, 2, 4} + J {2, 3, 4} - 2 * i')) *
                      closedVal (net15jCut01 (aHalf θ₀) J I
                        (Vop (qE θ₀) (J {1, 2, 3}) (J {1, 3, 4}) j' * Wop (qE θ₀) (J {1, 2, 4}) (J {2, 3, 4}) i')
                        (Vop (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j * Wop (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i))
                  else 0
          else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr' : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr' : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hJr'' : ∀ s, J'' s ≤ r - 1 := fun s => (hJ'' s).trans (by omega)
  have hIr'' : ∀ m, I'' m ≤ r - 1 := fun m => (hI'' m).trans (by omega)
  -- the flipped guest `12345` at `0̂`
  have hM : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {1, 2, 4}) (J {1, 3, 4} + J {1, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hX : ∀ θ, IsTLWord (qE θ) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4})
      (reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) := fun θ =>
    ((hM θ).cast_counts (n' := J {1, 2, 4} + J {2, 3, 4}) (m' := J {1, 2, 3} + J {1, 3, 4}) (by ring) (by ring)).reflect
  have hXc : ∀ w, EntryCont (J {1, 2, 4} + J {2, 3, 4} + w) (J {1, 2, 3} + J {1, 3, 4} + w)
      (fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
        reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4})) θ₀ := fun w =>
    ((entryCont_reflectOp _ w θ₀).mul ((entryCont_midX1Q_self J' I' hT' hJr' hIr' hd w).cast_counts
      (n' := J {1, 2, 4} + J {2, 3, 4} + w) (m' := J {1, 2, 3} + J {1, 3, 4} + w)
      (by rw [e₂, e₁]; ring) (by rw [e₄, e₃]; ring))).mul (entryCont_reflectOp _ w θ₀)
  -- the inverted guest `02345` at `1̂`
  have hY : ∀ θ, IsTLWord (qE θ) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'') := by
    intro θ
    have h := isTLWord_midX1Q (k := ℂ) (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'' hT''
    rwa [f₁, f₂, f₃, f₄, aHalf_sq] at h
  have hYc : ∀ w, EntryCont (J {2, 3, 4} + J {0, 2, 4} + w) (J {0, 3, 4} + J {0, 2, 3} + w)
      (fun θ => (midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX1Q_inv J'' I'' hT'' hJr'' hIr'' hd w).cast_counts (by rw [f₁, f₂]) (by rw [f₃, f₄])
  rw [closedVal_net15jCut01_glue2 hθ₀ hr J I hJ hI hT h234 h024 h034 h023 h124 h123 h134
    (X := fun θ => reflectOp ℂ (J {1, 2, 3} + J {1, 3, 4}) * midX1Q (aHalf θ) ((aHalf θ : ℂˣ) : ℂ) J' I' *
      reflectOp ℂ (J {1, 2, 4} + J {2, 3, 4}))
    (Y := fun θ => midX1Q (aHalf θ) ((aHalf θ : ℂ))⁻¹ J'' I'') hX hXc hY hYc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · have hia : i ≤ J {2, 3, 4} := by have := min_le_left (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hib : i ≤ J {0, 2, 4} := by have := min_le_right (J {2, 3, 4}) (J {0, 2, 4}); omega
    have hs := schurCoef_midX1Q_inv (k := ℂ) (aHalf θ₀) J'' I'' hT'' (i := i)
      (by rw [f₁, f₂, f₃, f₄]; unfold IsTriad; omega) (by rw [f₁, f₂]; unfold IsTriad; omega)
      (by rw [f₃, f₄]; omega) (by rw [f₁, f₂]; omega) (by rw [f₁, f₂]; omega)
    rw [f₁, f₂, f₃, f₄, aHalf_sq] at hs
    rw [hs]
    refine congrArg (fun z : ℂ => (kapRec (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ *
      (kapRec (qE θ₀) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
      (closedVal (net15j (aHalf θ₀)⁻¹ J'' (Function.update I'' 1 (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) :
          Module.End ℂ (ModelSpace ℂ)) /
        chebD (loopVal (qE θ₀)) (J {2, 3, 4} + J {0, 2, 4} - 2 * i)) * z) ?_
    refine Finset.sum_congr rfl fun i' hi' => Finset.sum_congr rfl fun j' hj' => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi' hj'
    split_ifs with hch'
    · rw [schurCoef_flip1345_root hθ₀ hr J hJ J' I' hJ' hI' hT' e₁ e₂ e₃ e₄ h123 h234
        (by have := min_le_left (J {1, 2, 4}) (J {2, 3, 4}); omega)
        (by have := min_le_right (J {1, 2, 4}) (J {2, 3, 4}); omega)
        (by have := min_le_left (J {1, 2, 3}) (J {1, 3, 4}); omega)
        (by have := min_le_right (J {1, 2, 3}) (J {1, 3, 4}); omega) hch' hi'.2]
    · rfl
  · rfl

/-- **A colouring where the gluing of the host `01345` with both guests applies**: level `r = 5`, `θ₀ = π/5`, every face
and tetrahedron colour `2` on the three 4-simplices (all hypotheses hold, so the statement is not vacuous). -/
example : True :=
  (fun _ => trivial) <|
  closedVal_net15jCut01_glue_root_star (r := 5) (Or.inl rfl) (by norm_num) (fun _ => 2) (fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (by unfold Net15jAdmissible IsTriad; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 2) (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (by unfold Net15jAdmissible IsTriad; norm_num) rfl rfl rfl rfl
    (fun _ => 2) (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (by unfold Net15jAdmissible IsTriad; norm_num) (θ₀ := Real.pi / (5 : ℕ)) rfl rfl rfl rfl

/-! ### The star before the 3-3 move in the reversed labels -/

/-- The faces shared by the host `01245` and its guests in the reversed labels (`0 ↔ 4`, `1 ↔ 3` of each 4-simplex):
`01234` meets the slot `0̂` (the tetrahedron `0124`) with both leg pairs reversed, `01235` meets the slot `1̂` (the
tetrahedron `0125`) with the leg order of the slot. -/
lemma revJ_locCol_star33_shared (c : Finset (Fin 6) → ℕ) :
    revJ (locCol v01234 c) {0, 2, 4} = revJ (locCol v01245 c) {1, 2, 4} ∧
    revJ (locCol v01234 c) {2, 3, 4} = revJ (locCol v01245 c) {2, 3, 4} ∧
    revJ (locCol v01234 c) {0, 2, 3} = revJ (locCol v01245 c) {1, 2, 3} ∧
    revJ (locCol v01234 c) {0, 3, 4} = revJ (locCol v01245 c) {1, 3, 4} ∧
    revJ (locCol v01235 c) {2, 3, 4} = revJ (locCol v01245 c) {2, 3, 4} ∧
    revJ (locCol v01235 c) {0, 2, 4} = revJ (locCol v01245 c) {0, 2, 4} ∧
    revJ (locCol v01235 c) {0, 3, 4} = revJ (locCol v01245 c) {0, 3, 4} ∧
    revJ (locCol v01235 c) {0, 2, 3} = revJ (locCol v01245 c) {0, 2, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [revJ, locCol] <;> congr 1

/-- **The star of `σ = 012` before the 3-3 move, in the reversed labels, both guests glued at a root of unity.** The
host `01245` and the guests `01234`, `01235` are coloured by the reversed local colourings (`revJ`, `revI`) of a global
colouring `c`, the labels of the Crane–Yetter vertex. In these labels the tetrahedron `0124` is the slot `0̂` of the
host and `0125` the slot `1̂`, and each guest is cut at its own `1̂`. The guest `01234` is glued into `0̂` with its band
operator (`midX1Q`, crossing coefficient `a`) flipped: its legs meet the slot reversed (`revJ_locCol_star33_shared`).
The guest `01235` is glued into `1̂` with the leg order of the slot and all crossings inverted (`midX1Q` with
coefficient `a⁻¹`). The closed glued network is the double channel sum of the host closed with the two channels,
weighted by the bubble coefficients and by the 15j networks of `01235` (at `a⁻¹`) and of `01234` (at `a`) with the
channel on the shared tetrahedron, over the quantum dimensions. The flips are forced by the shared faces; the crossing
coefficients are not (the statement holds for either choice). The choice made here, `a` at `0̂` and `a⁻¹` at `1̂`, is the
one under which the glued network agrees with the Crane–Yetter vertex `cyVertexLoc` in a numerical evaluation over 20
colourings and 16 held-out ones (to about `10⁻¹⁴`; the other conjugation patterns differ by about 2): numerical evidence,
not a proof. -/
theorem closedVal_net15jCut01_glue_root_rev (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ)
    (hc : ∀ s, c s ≤ r - 2) (hT : Net15jAdmissible (revJ (locCol v01245 c)) (revI (locTet v01245 c)))
    (hT' : Net15jAdmissible (revJ (locCol v01234 c)) (revI (locTet v01234 c)))
    (hT'' : Net15jAdmissible (revJ (locCol v01235 c)) (revI (locTet v01235 c)))
    (h234 : 1 ≤ (revJ (locCol v01245 c)) {2, 3, 4}) (h024 : 1 ≤ (revJ (locCol v01245 c)) {0, 2, 4})
    (h034 : 1 ≤ (revJ (locCol v01245 c)) {0, 3, 4}) (h023 : 1 ≤ (revJ (locCol v01245 c)) {0, 2, 3})
    (h124 : 1 ≤ (revJ (locCol v01245 c)) {1, 2, 4}) (h123 : 1 ≤ (revJ (locCol v01245 c)) {1, 2, 3})
    (h134 : 1 ≤ (revJ (locCol v01245 c)) {1, 3, 4}) :
    closedVal (net15jCut01 (aHalf θ₀) (revJ (locCol v01245 c)) (revI (locTet v01245 c))
        (Qab (qE θ₀) (revJ (locCol v01245 c) {1, 2, 3}) (revJ (locCol v01245 c) {1, 3, 4}) *
          (reflectOp ℂ (revJ (locCol v01245 c) {1, 2, 3} + (revJ (locCol v01245 c)) {1, 3, 4}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂˣ) : ℂ) (revJ (locCol v01234 c)) (revI (locTet v01234 c)) *
            reflectOp ℂ (revJ (locCol v01245 c) {1, 2, 4} + (revJ (locCol v01245 c)) {2, 3, 4})) *
          Qab (qE θ₀) (revJ (locCol v01245 c) {1, 2, 4}) (revJ (locCol v01245 c) {2, 3, 4}))
        (Qab (qE θ₀) (revJ (locCol v01245 c) {0, 3, 4}) (revJ (locCol v01245 c) {0, 2, 3}) * midX1Q (aHalf θ₀) ((aHalf θ₀ : ℂ))⁻¹ (revJ (locCol v01235 c)) (revI (locTet v01235 c)) *
          Qab (qE θ₀) (revJ (locCol v01245 c) {2, 3, 4}) (revJ (locCol v01245 c) {0, 2, 4}))) =
      ∑ i ∈ (Finset.range (min (revJ (locCol v01245 c) {2, 3, 4}) (revJ (locCol v01245 c) {0, 2, 4}) + 1)).filter
          (fun i => (revJ (locCol v01245 c)) {2, 3, 4} + (revJ (locCol v01245 c)) {0, 2, 4} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (revJ (locCol v01245 c) {0, 3, 4}) (revJ (locCol v01245 c) {0, 2, 3}) + 1)).filter
          (fun j => (revJ (locCol v01245 c)) {0, 3, 4} + (revJ (locCol v01245 c)) {0, 2, 3} - j ≤ r - 2),
          if (revJ (locCol v01245 c)) {2, 3, 4} + (revJ (locCol v01245 c)) {0, 2, 4} - 2 * i = (revJ (locCol v01245 c)) {0, 3, 4} + (revJ (locCol v01245 c)) {0, 2, 3} - 2 * j then
            (kapRec (qE θ₀) (revJ (locCol v01245 c) {0, 3, 4}) (revJ (locCol v01245 c) {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (revJ (locCol v01245 c) {2, 3, 4}) (revJ (locCol v01245 c) {0, 2, 4}) i)⁻¹ *
              (closedVal (net15j (aHalf θ₀)⁻¹ (revJ (locCol v01235 c)) (Function.update (revI (locTet v01235 c)) 1 (revJ (locCol v01245 c) {2, 3, 4} + (revJ (locCol v01245 c)) {0, 2, 4} - 2 * i)) :
                  Module.End ℂ (ModelSpace ℂ)) /
                chebD (loopVal (qE θ₀)) (revJ (locCol v01245 c) {2, 3, 4} + (revJ (locCol v01245 c)) {0, 2, 4} - 2 * i)) *
              ∑ i' ∈ (Finset.range (min (revJ (locCol v01245 c) {1, 2, 4}) (revJ (locCol v01245 c) {2, 3, 4}) + 1)).filter
                  (fun i' => (revJ (locCol v01245 c)) {1, 2, 4} + (revJ (locCol v01245 c)) {2, 3, 4} - i' ≤ r - 2),
                ∑ j' ∈ (Finset.range (min (revJ (locCol v01245 c) {1, 2, 3}) (revJ (locCol v01245 c) {1, 3, 4}) + 1)).filter
                  (fun j' => (revJ (locCol v01245 c)) {1, 2, 3} + (revJ (locCol v01245 c)) {1, 3, 4} - j' ≤ r - 2),
                  if (revJ (locCol v01245 c)) {1, 2, 4} + (revJ (locCol v01245 c)) {2, 3, 4} - 2 * i' = (revJ (locCol v01245 c)) {1, 2, 3} + (revJ (locCol v01245 c)) {1, 3, 4} - 2 * j' then
                    (kapRec (qE θ₀) (revJ (locCol v01245 c) {1, 2, 3}) (revJ (locCol v01245 c) {1, 3, 4}) j')⁻¹ *
                      (kapRec (qE θ₀) (revJ (locCol v01245 c) {1, 2, 4}) (revJ (locCol v01245 c) {2, 3, 4}) i')⁻¹ *
                      (closedVal (net15j (aHalf θ₀) (revJ (locCol v01234 c)) (Function.update (revI (locTet v01234 c)) 1 (revJ (locCol v01245 c) {1, 2, 4} + (revJ (locCol v01245 c)) {2, 3, 4} - 2 * i')) :
                          Module.End ℂ (ModelSpace ℂ)) /
                        chebD (loopVal (qE θ₀)) (revJ (locCol v01245 c) {1, 2, 4} + (revJ (locCol v01245 c)) {2, 3, 4} - 2 * i')) *
                      closedVal (net15jCut01 (aHalf θ₀) (revJ (locCol v01245 c)) (revI (locTet v01245 c))
                        (Vop (qE θ₀) (revJ (locCol v01245 c) {1, 2, 3}) (revJ (locCol v01245 c) {1, 3, 4}) j' * Wop (qE θ₀) (revJ (locCol v01245 c) {1, 2, 4}) (revJ (locCol v01245 c) {2, 3, 4}) i')
                        (Vop (qE θ₀) (revJ (locCol v01245 c) {0, 3, 4}) (revJ (locCol v01245 c) {0, 2, 3}) j * Wop (qE θ₀) (revJ (locCol v01245 c) {2, 3, 4}) (revJ (locCol v01245 c) {0, 2, 4}) i))
                  else 0
          else 0 := by
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c
  exact closedVal_net15jCut01_glue_root_star hθ₀ hr _ _ (fun _ => hc _) (fun _ => hc _) hT h234 h024 h034 h023 h124
    h123 h134 _ _ (fun _ => hc _) (fun _ => hc _) hT' e₁ e₂ e₃ e₄ _ _ (fun _ => hc _) (fun _ => hc _) hT'' f₁ f₂ f₃ f₄

/-- **Non-vacuity of the reversed instance**: level `r = 5`, `θ₀ = π/5`, every face and tetrahedron colour `2`. -/
example : True :=
  (fun _ => trivial) <|
  closedVal_net15jCut01_glue_root_rev (r := 5) (θ₀ := Real.pi / (5 : ℕ)) (Or.inl rfl) (by norm_num) (fun _ => 2)
    (fun _ => by norm_num)
    (by unfold Net15jAdmissible IsTriad revJ revI locCol locTet; norm_num)
    (by unfold Net15jAdmissible IsTriad revJ revI locCol locTet; norm_num)
    (by unfold Net15jAdmissible IsTriad revJ revI locCol locTet; norm_num)
    (by unfold revJ locCol; norm_num) (by unfold revJ locCol; norm_num) (by unfold revJ locCol; norm_num)
    (by unfold revJ locCol; norm_num) (by unfold revJ locCol; norm_num) (by unfold revJ locCol; norm_num)
    (by unfold revJ locCol; norm_num)

end star

end Lightlike.TV

