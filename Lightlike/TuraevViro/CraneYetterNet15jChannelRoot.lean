import Mathlib
import Lightlike.TuraevViro.KLContinuityRoot
import Lightlike.TuraevViro.Star33GlueRoot
import Lightlike.TuraevViro.CraneYetterNet15jCont
import Lightlike.TuraevViro.CraneYetterNet15jTheta

/-!
# A channel of the 15j network at the root of unity, from its value at a generic angle

The channel term of `net15j₅` fused at the pair `(012, I 1)` (the summand of `closedVal_net15j₅_root`),
`T_x(θ) = ⟨N*(0, n) · net15j₅Open · V_x W_x · N(0, n)⟩`, is continuous in the angle (`continuousAt_net15j₅Channel`).
At a generic angle it is the ladder coefficient times the inverse twist of the closure, the bubble coefficient and the
loop value of the channel (`closedVal_net15j₅_channel`, with the recoupling coefficients `Fc`). Its Kauffman–Lins
form `net15jLadderKL` (`Fc` replaced by `klCoef`) is continuous at the root when every vertex triad and every triad
of a rail pair with the channel is within the level (`continuousAt_net15jLadderKL`), so the identity at the generic
angles near the root passes to the root (`net15j₅Channel_root`).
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

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The ladder coefficient of a channel** in the Kauffman–Lins form: `net15jLadderCoef` with every recoupling
coefficient `Fc` replaced by its value `klCoef` (`Fc_eq_klCoef`); rungs 0, 1, 3 in the first orientation, rungs 2, 4
mirrored. -/
noncomputable def net15jLadderKL (i d₀ d₁ d₂ d₃ : ℕ) : k :=
  let q := a ^ 2
  (klCoef q (I 1) (J {0, 2, 4}) (I 3) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) d₀ ((I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) i * kapRec q (J {0, 2, 4}) (I 1) ((J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2)) *
    (klCoef q (J {2, 3, 4}) (J {1, 2, 4}) (J {0, 1, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2) d₁ ((J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) d₀ * kapRec q (J {1, 2, 4}) (J {2, 3, 4}) ((J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)) *
    (klCoef q (J {0, 1, 4}) (J {1, 3, 4}) (J {1, 2, 3}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) d₂ ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) d₁ * kapRec q (J {0, 1, 4}) (J {1, 3, 4}) ((J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)) *
    (klCoef q (J {1, 2, 3}) (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2) d₃ ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) d₂ * kapRec q (J {0, 1, 3}) (J {1, 2, 3}) ((J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)) *
    (klCoef q (J {0, 3, 4}) (J {0, 2, 3}) (J {0, 1, 2}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) i ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2) d₃ * kapRec q (J {0, 3, 4}) (J {0, 2, 3}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2))

end ladder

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

end channel

/-- A recoupling coefficient is continuous at the root when its four triads, named by their colours, are within the
level. -/
lemma continuousAt_klCoef_rung {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c e d f d' A₁ X A₃ : ℕ}
    (e1 : a + b - 2 * e = A₁) (e2 : A₁ + c - 2 * d = X) (e3 : b + c - 2 * f = A₃) (h1 : qAdm r a b A₁)
    (h2 : qAdm r A₁ c X) (h3 : qAdm r b c A₃) (h4 : qAdm r a A₃ X) :
    ContinuousAt (fun θ : ℝ => klCoef (qE θ) a b c e d f d') θ₀ := by
  subst e1 e2 e3
  exact continuousAt_klCoef_root hθ₀ hr h1 h2 h3 h4

/-- **The ladder coefficient is continuous at the root of unity** when every vertex triad and every triad of a rail
pair with the channel is within the level. -/
theorem continuousAt_net15jLadderKL {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ}
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃)
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i))
    (l2 : qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i))
    (l4 : qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i)) :
    ContinuousAt (fun θ => net15jLadderKL (aHalf θ) J I i d₀ d₁ d₂ d₃) θ₀ := by
  have hdm : ∀ {u v : ℕ}, u ≤ r - 2 → v ≤ r - 2 → ∀ j, j ≤ max u v → chebD (loopVal (qE θ₀)) j ≠ 0 :=
    fun hu hv j hj => hθ₀.chebD_ne hr (le_trans hj (max_le hu hv))
  simp only [net15jLadderKL, aHalf_sq]
  exact ((((((continuousAt_klCoef_rung hθ₀ hr (by have := q1b; unfold qAdm Tri at this; omega) (by omega) (by have := q3t; unfold qAdm Tri at this; omega)
      (qAdm_perm_321 q1b) (qAdm_swap12 l1) (qAdm_perm_132 q3t) (qAdm_swap12 l0)).mul
      (continuousAt_kapRec θ₀ _ _ _ (hdm (hJ _) (hI _)))).mul
    ((continuousAt_klCoef_rung hθ₀ hr (by have := q0b; unfold qAdm Tri at this; omega) (by omega) (by have := q3b; unfold qAdm Tri at this; omega)
      (qAdm_swap12 q0b) (qAdm_swap12 l2) (q3b) (qAdm_swap12 l1)).mul
      (continuousAt_kapRec θ₀ _ _ _ (hdm (hJ _) (hJ _))))).mul
    ((continuousAt_klCoef_rung hθ₀ hr (by have := q2b; unfold qAdm Tri at this; omega) (by omega) (by have := q0t; unfold qAdm Tri at this; omega)
      (q2b) (l3) (qAdm_swap12 q0t) (l2)).mul
      (continuousAt_kapRec θ₀ _ _ _ (hdm (hJ _) (hJ _))))).mul
    ((continuousAt_klCoef_rung hθ₀ hr (by have := q4b; unfold qAdm Tri at this; omega) (by omega) (by have := q2t; unfold qAdm Tri at this; omega)
      (qAdm_swap12 q4b) (qAdm_swap12 l4) (q2t) (qAdm_swap12 l3)).mul
      (continuousAt_kapRec θ₀ _ _ _ (hdm (hJ _) (hJ _))))).mul
    ((continuousAt_klCoef_rung hθ₀ hr (by have := q1t; unfold qAdm Tri at this; omega) (by omega) (by have := q4t; unfold qAdm Tri at this; omega)
      (q1t) (qAdm_swap12 l0) (qAdm_swap12 q4t) (l4)).mul
      (continuousAt_kapRec θ₀ _ _ _ (hdm (hJ _) (hJ _)))))


/-- **A channel of the 15j network at the root of unity**: if at the generic angles near `θ₀` the channel term is
the Kauffman–Lins ladder coefficient times the inverse twist of the closure, the bubble coefficient and the loop value
of the channel (the rung recoupling of the ladder), and every vertex triad and every rail–channel triad is within the
level, then the same holds at `θ₀`. -/
theorem net15j₅Channel_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (q3b : qAdm r (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (q0b : qAdm r (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (q1b : qAdm r (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (q3t : qAdm r (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (q0t : qAdm r (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (q1t : qAdm r (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (q2b : qAdm r (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (q2t : qAdm r (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (q4b : qAdm r (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (q4t : qAdm r (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {i d₀ d₁ d₂ d₃ : ℕ}
    (t0 : J {2, 3, 4} + I 3 - 2 * d₀ = J {0, 1, 2} + I 1 - 2 * i)
    (t1 : I 0 + J {0, 1, 4} - 2 * d₁ = I 3 + J {2, 3, 4} - 2 * d₀)
    (t2 : I 2 + J {1, 2, 3} - 2 * d₂ = J {0, 1, 4} + I 0 - 2 * d₁)
    (t3 : I 4 + J {0, 3, 4} - 2 * d₃ = I 2 + J {1, 2, 3} - 2 * d₂)
    (t4 : I 1 + J {0, 1, 2} - 2 * i = J {0, 3, 4} + I 4 - 2 * d₃)
    (l0 : qAdm r (J {0, 1, 2}) (I 1) (J {0, 1, 2} + I 1 - 2 * i)) (l1 : qAdm r (I 3) (J {2, 3, 4}) (J {0, 1, 2} + I 1 - 2 * i))
    (l2 : qAdm r (J {0, 1, 4}) (I 0) (J {0, 1, 2} + I 1 - 2 * i)) (l3 : qAdm r (I 2) (J {1, 2, 3}) (J {0, 1, 2} + I 1 - 2 * i))
    (l4 : qAdm r (J {0, 3, 4}) (I 4) (J {0, 1, 2} + I 1 - 2 * i))
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (hia : i ≤ J {0, 1, 2}) (hib : i ≤ I 1)
    (hgen : ∀ᶠ θ in 𝓝[≠] θ₀, net15j₅Channel J I i θ = net15jLadderKL (aHalf θ) J I i d₀ d₁ d₂ d₃ *
      (twistEig (aHalf θ) (J {0, 1, 2}) (I 1) i)⁻¹ * kapRec (qE θ) (J {0, 1, 2}) (I 1) i * deltaKL (qE θ) (J {0, 1, 2} + I 1 - 2 * i)) :
    net15j₅Channel J I i θ₀ = net15jLadderKL (aHalf θ₀) J I i d₀ d₁ d₂ d₃ *
      (twistEig (aHalf θ₀) (J {0, 1, 2}) (I 1) i)⁻¹ * kapRec (qE θ₀) (J {0, 1, 2}) (I 1) i *
        deltaKL (qE θ₀) (J {0, 1, 2} + I 1 - 2 * i) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hx : J {0, 1, 2} + I 1 - 2 * i ≤ r - 2 := by have := l0; unfold qAdm Tri at this; omega
  have hT := continuousAt_net15j₅Channel J I hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib
    (by omega)
  have hL := continuousAt_net15jLadderKL hθ₀ hr J I hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t t0 t1 t2 t3 t4
    l0 l1 l2 l3 l4
  have hne : twistEig (aHalf θ₀) (J {0, 1, 2}) (I 1) i ≠ 0 := by
    have ha : ((aHalf θ₀ : ℂˣ) : ℂ) ≠ 0 := (aHalf θ₀).ne_zero
    unfold twistEig
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero ha))))
      (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (inv_ne_zero ha))))
  have hw : ContinuousAt (fun θ => (twistEig (aHalf θ) (J {0, 1, 2}) (I 1) i)⁻¹) θ₀ :=
    (continuous_twistEig_qE _ _ _).continuousAt.inv₀ hne
  have hκ := continuousAt_kapRec θ₀ i (J {0, 1, 2}) (I 1) fun j hj =>
    hθ₀.chebD_ne hr (le_trans hj (max_le (hJ _) (hI 1)))
  exact eq_of_eventually_punctured hT (((hL.mul hw).mul hκ).mul (continuousAt_deltaKL_root hθ₀ hr _)) hgen

end Lightlike.TV
