import Mathlib
import Lightlike.TuraevViro.KLContinuityRoot
import Lightlike.TuraevViro.Star33GlueRoot
import Lightlike.TuraevViro.CraneYetterNet15jCont

/-!
# A channel of the 15j network at the root of unity, from its value at a generic angle

The channel term of `net15j₅` fused at the pair `(012, I 1)` (the summand of `closedVal_net15j₅_root`),
`T_x(θ) = ⟨N*(0, n) · net15j₅Open · V_x W_x · N(0, n)⟩`, is continuous in the angle (`continuousAt_net15j₅Channel`). At
a generic angle it is `κ_x` times the product of the ladder coefficients (`ladderCoef`: `Δ_x`, the inverse twist of the
closure, and per rung the Kauffman–Lins coefficient times the bubble coefficient of the rung). When every triad of the
ladder is within the level, that product is continuous at the root (`continuousAt_ladderCoef`), so the identity at a
generic angle passes to the root (`net15j₅Channel_root`).

The rails and rungs are those of the ladder rotated to the level pair `(012, I 1)`: rails
`a = [012, I3, 014, I2, 034, I1]`, `b = [I1, 234, I0, 123, I4, 012]`, rungs `c = [024, 124, 134, 013, 023]`.
-/

open Complex Finset Filter Topology Lightlike.Pentagon

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- Two functions continuous at `θ₀` that agree on a punctured neighbourhood agree at `θ₀`. -/
theorem eq_of_eventually_punctured {T F : ℝ → ℂ} {θ₀ : ℝ} (hT : ContinuousAt T θ₀) (hF : ContinuousAt F θ₀)
    (h : ∀ᶠ θ in 𝓝[≠] θ₀, T θ = F θ) : T θ₀ = F θ₀ :=
  tendsto_nhds_unique (hT.tendsto.mono_left nhdsWithin_le_nhds)
    ((hF.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ e => e.symm))

section ladder

variable {k : Type*} [Field k]

/-- **The coefficient of a channel along a ladder** with rails `A, B` (six labels each, `(A 5, B 5)` the closing pair)
and rungs `C`, for the total channel `x`: `Δ_x` times the inverse twist of the closure times, per rung `t`, the
Kauffman–Lins coefficient of the rung times the bubble coefficient of the rung on the rail `b`. -/
noncomputable def ladderCoef (a : kˣ) (A B : Fin 6 → ℕ) (C : Fin 5 → ℕ) (x : ℕ) : k :=
  deltaKL (a ^ 2) x * (twistEig a (B 5) (A 5) ((A 5 + B 5 - x) / 2))⁻¹ *
    ∏ t : Fin 5, klCoef (a ^ 2) (B t.castSucc) (C t) (A t.succ) ((C t + B t.castSucc - B t.succ) / 2)
        ((A t.succ + B t.succ - x) / 2) ((A t.succ + C t - A t.castSucc) / 2) ((A t.castSucc + B t.castSucc - x) / 2) *
      kapRec (a ^ 2) (C t) (B t.castSucc) ((C t + B t.castSucc - B t.succ) / 2)

end ladder

/-- The rails `a` of the ladder rotated to the level pair `(012, I 1)`. -/
def rotRailA (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Fin 6 → ℕ :=
  ![J {0, 1, 2}, I 3, J {0, 1, 4}, I 2, J {0, 3, 4}, I 1]

/-- The rails `b` of the ladder rotated to the level pair `(012, I 1)`. -/
def rotRailB (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Fin 6 → ℕ :=
  ![I 1, J {2, 3, 4}, I 0, J {1, 2, 3}, I 4, J {0, 1, 2}]

/-- The rungs of the ladder rotated to the level pair `(012, I 1)`. -/
def rotRung (J : Finset (Fin 5) → ℕ) : Fin 5 → ℕ :=
  ![J {0, 2, 4}, J {1, 2, 4}, J {1, 3, 4}, J {0, 1, 3}, J {0, 2, 3}]

/-- **The ladder coefficient is continuous at the root of unity** when all labels are at most `r - 2` and every
triad of the ladder (the vertices of the rungs on both rails and the rails with the channel) is within the level. -/
theorem continuousAt_ladderCoef {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {A B : Fin 6 → ℕ}
    {C : Fin 5 → ℕ} {x : ℕ} (hB : ∀ t, B t ≤ r - 2) (hC : ∀ t, C t ≤ r - 2)
    (hv : ∀ t : Fin 5, qAdm r (B t.castSucc) (C t) (B t.succ))
    (hw : ∀ t : Fin 5, qAdm r (A t.succ) (C t) (A t.castSucc)) (hl : ∀ t : Fin 6, qAdm r (A t) (B t) x) :
    ContinuousAt (fun θ => ladderCoef (aHalf θ) A B C x) θ₀ := by
  have hx : x ≤ r - 2 := by have := hl 0; unfold qAdm Tri at this; omega
  simp only [ladderCoef, aHalf_sq]
  refine ((continuousAt_deltaKL_root hθ₀ hr x).mul ((continuous_twistEig_qE _ _ _).continuousAt.inv₀ ?_)).mul
    (tendsto_finsetProd _ fun t _ => ?_)
  · have ha : ((qE (θ₀ / 2) : ℂˣ) : ℂ) ≠ 0 := (qE (θ₀ / 2)).ne_zero
    unfold twistEig
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero ha))))
      (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (inv_ne_zero ha))))
  · have v := hv t; have w := hw t; have l0 := hl t.castSucc; have l1 := hl t.succ
    unfold qAdm Tri at v w l0 l1
    have e1 : B t.castSucc + C t - 2 * ((C t + B t.castSucc - B t.succ) / 2) = B t.succ := by omega
    have e2 : B t.succ + A t.succ - 2 * ((A t.succ + B t.succ - x) / 2) = x := by omega
    have e3 : C t + A t.succ - 2 * ((A t.succ + C t - A t.castSucc) / 2) = A t.castSucc := by omega
    have h1 : qAdm r (B t.castSucc) (C t) (B t.castSucc + C t - 2 * ((C t + B t.castSucc - B t.succ) / 2)) := by
      rw [e1]; exact hv t
    have h2 : qAdm r (B t.castSucc + C t - 2 * ((C t + B t.castSucc - B t.succ) / 2)) (A t.succ)
        (B t.castSucc + C t - 2 * ((C t + B t.castSucc - B t.succ) / 2) + A t.succ -
          2 * ((A t.succ + B t.succ - x) / 2)) := by
      rw [e1, e2]; exact qAdm_swap12 (hl t.succ)
    have h3 : qAdm r (C t) (A t.succ) (C t + A t.succ - 2 * ((A t.succ + C t - A t.castSucc) / 2)) := by
      rw [e3]; exact qAdm_swap12 (hw t)
    have h4 : qAdm r (B t.castSucc) (C t + A t.succ - 2 * ((A t.succ + C t - A t.castSucc) / 2))
        (B t.castSucc + C t - 2 * ((C t + B t.castSucc - B t.succ) / 2) + A t.succ -
          2 * ((A t.succ + B t.succ - x) / 2)) := by
      rw [e3, e1, e2]; exact qAdm_swap12 (hl t.castSucc)
    exact (continuousAt_klCoef_root hθ₀ hr h1 h2 h3 h4).mul (continuousAt_kapRec θ₀ _ _ _ fun j hj =>
      hθ₀.chebD_ne hr (le_trans hj (max_le (hC t) (hB _))))

section channel

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The channel term of `net15j₅` fused at `(012, I 1)`, as a function of the angle. -/
noncomputable def net15j₅Channel (i : ℕ) (θ : ℝ) : ℂ :=
  closedVal (nestCap (qE θ) 0 (J {0, 1, 2} + I 1) * net15j₅Open (aHalf θ) J I *
    (Vop (qE θ) (J {0, 1, 2}) (I 1) i * Wop (qE θ) (J {0, 1, 2}) (I 1) i) * nestCup (qE θ) 0 (J {0, 1, 2} + I 1))

/-- **The channel term is continuous in the angle** at any `θ₀` where the quantum integers below `N` do not vanish,
`N` bounding all colours. -/
theorem continuousAt_net15j₅Channel {θ₀ : ℝ} {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i : ℕ} (hia : i ≤ J {0, 1, 2}) (hib : i ≤ I 1) (hx : J {0, 1, 2} + I 1 - 2 * i ≤ N) :
    ContinuousAt (net15j₅Channel J I i) θ₀ := by
  set n := J {0, 1, 2} + I 1
  have cup := (entryCont_nestCup (l := 0) (c := 0) le_rfl θ₀ n).cast_counts rfl (show 0 + 2 * n = n + n by omega)
  have vw := entryCont_Vop_mul_Wop θ₀ (N := N) hia hib (hJ _) (hI 1) hx hd n
  have op := entryCont_net15j₅Open J I θ₀ n hd hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
  have cap := (entryCont_nestCap' (l := 0) (m := 0) le_rfl θ₀ n).cast_counts (show 0 + 2 * n = n + n by omega) rfl
  exact ((((cap.mul op).mul vw).mul cup).congr fun θ => rfl).continuousAt_closedVal

/-- **A channel of the 15j network at the root of unity**: if at the generic angles near `θ₀` the channel term is
`κ_x` times the ladder coefficient (the rung recoupling of the ladder), and every triad of the ladder is within the
level, then the same holds at `θ₀`. -/
theorem net15j₅Channel_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i : ℕ} (hia : i ≤ J {0, 1, 2}) (hib : i ≤ I 1)
    (hv : ∀ t : Fin 5, qAdm r (rotRailB J I t.castSucc) (rotRung J t) (rotRailB J I t.succ))
    (hw : ∀ t : Fin 5, qAdm r (rotRailA J I t.succ) (rotRung J t) (rotRailA J I t.castSucc))
    (hl : ∀ t : Fin 6, qAdm r (rotRailA J I t) (rotRailB J I t) (J {0, 1, 2} + I 1 - 2 * i))
    (hgen : ∀ᶠ θ in 𝓝[≠] θ₀, net15j₅Channel J I i θ = kapRec (qE θ) (J {0, 1, 2}) (I 1) i *
      ladderCoef (aHalf θ) (rotRailA J I) (rotRailB J I) (rotRung J) (J {0, 1, 2} + I 1 - 2 * i)) :
    net15j₅Channel J I i θ₀ = kapRec (qE θ₀) (J {0, 1, 2}) (I 1) i *
      ladderCoef (aHalf θ₀) (rotRailA J I) (rotRailB J I) (rotRung J) (J {0, 1, 2} + I 1 - 2 * i) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hB : ∀ t, rotRailB J I t ≤ r - 2 := fun t => by
    fin_cases t <;> simp [rotRailB, hJ, hI]
  have hC : ∀ t, rotRung J t ≤ r - 2 := fun t => by
    fin_cases t <;> simp [rotRung, hJ]
  have hx : J {0, 1, 2} + I 1 - 2 * i ≤ r - 1 := by
    have := hl 0; simp only [rotRailA, rotRailB] at this; unfold qAdm Tri at this; simp at this; omega
  have hT := continuousAt_net15j₅Channel J I hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx
  have hκ := continuousAt_kapRec θ₀ i (J {0, 1, 2}) (I 1) fun j hj =>
    hθ₀.chebD_ne hr (le_trans hj (max_le (hJ _) (hI 1)))
  exact eq_of_eventually_punctured hT (hκ.mul (continuousAt_ladderCoef hθ₀ hr hB hC hv hw hl)) hgen

end channel

end Lightlike.TV
