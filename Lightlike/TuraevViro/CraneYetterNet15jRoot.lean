import Lightlike.TuraevViro.CraneYetterNet15jCont
import Lightlike.TuraevViro.FusionRootGlue

/-!
# The 15j network at the root of unity: the fusion of the level pair `(012, I 1)`

At a root angle `θ₀ = ±π/r` (`IsRootAngle`), with `q = e^{iθ₀}` and the crossing parameter `a = e^{iθ₀/2}`, the closed
value of `net15j₅` is the sum over the channels `i` of the pair `(f₀₁₂, I 1)` within the level of
`κ_i⁻¹ · closedVal (N* · net15j₅Open · V_i W_i · N)` (`closedVal_net15j₅_root`).

The gluing at the root (`closedVal_Qab_root`) takes a family of Temperley–Lieb elements with continuous entries on
the windows `n` and `2n`; `closedVal_Qab_root_left` is its form with nothing on the right of the projectors, for any
such family. For `net15j₅` the family is `θ ↦ net15j₅Open (aHalf θ) J I`: a Temperley–Lieb element at every angle
(`net15j₅Open_mem`), continuous on every window (`entryCont_net15j₅Open`), and its Markov closure against the projectors
is the closed value (`closedVal_net15j₅_eq_markov`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- **The gluing at the root with one family**: for a family `X` of Temperley–Lieb elements of `a + b` strands with
continuous entries on the windows `a + b` and `2(a + b)`, the rainbow closure of `X Q(a, b)` at a root angle is the sum
over the channels within the level of `κ_i⁻¹` times the closure of `X V_i W_i`. -/
theorem closedVal_Qab_root_left {r a b : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, X θ ∈ CSub (qE θ) (a + b - 1)) (hXn : EntryCont (a + b) (a + b) X θ₀)
    (hX2 : EntryCont (2 * (a + b)) (2 * (a + b)) X θ₀) :
    closedVal (nestCap (qE θ₀) 0 (a + b) * X θ₀ * Qab (qE θ₀) a b * nestCup (qE θ₀) 0 (a + b)) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (nestCap (qE θ₀) 0 (a + b) * X θ₀ *
          (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * nestCup (qE θ₀) 0 (a + b)) := by
  have h := closedVal_Qab_root hθ₀ hr ha hb ha' hb' (X := X) (Y := fun _ => 1) hX
    (fun _ => Subalgebra.one_mem _) hXn (EntryCont.one _ _) hX2 (EntryCont.one _ _)
  simpa only [mul_one] using h

/-- **The 15j network at the root of unity, fused at the level pair `(012, I 1)`.** -/
theorem closedVal_net15j₅_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hA : 1 ≤ J {0, 1, 2}) (hI1 : 1 ≤ I 1)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    closedVal (net15j₅ (aHalf θ₀) J I : Module.End ℂ (ModelSpace ℂ)) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 2}) (I 1) + 1)).filter (fun i => J {0, 1, 2} + I 1 - i ≤ r - 2),
        (kapRec (qE θ₀) (J {0, 1, 2}) (I 1) i)⁻¹ * closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) *
          net15j₅Open (aHalf θ₀) J I * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
            nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hdA : ∀ j, j < J {0, 1, 2} → chebD (loopVal (aHalf θ₀ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hd j (by have := hJ {0, 1, 2}; omega)
  have hdI : ∀ j, j < I 1 → chebD (loopVal (aHalf θ₀ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hd j (by have := hI 1; omega)
  have hmk := closedVal_net15j₅_eq_markov (k := ℂ) (aHalf θ₀) J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hdA hdI
  rw [aHalf_sq] at hmk
  have hX : ∀ θ, net15j₅Open (aHalf θ) J I ∈ CSub (qE θ) (J {0, 1, 2} + I 1 - 1) := fun θ => by
    have := net15j₅Open_mem (k := ℂ) (aHalf θ) J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
    rwa [aHalf_sq] at this
  have hXn := (entryCont_net15j₅Open J I θ₀ 0 hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t).cast_counts
    (add_zero _) (add_zero _)
  have hX2 := (entryCont_net15j₅Open J I θ₀ (J {0, 1, 2} + I 1) hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b
    h4t).cast_counts (two_mul _).symm (two_mul _).symm
  rw [hmk]
  exact closedVal_Qab_root_left (X := fun θ => net15j₅Open (aHalf θ) J I) hθ₀ hr hA hI1 (hJ _) (hI 1) hX hXn hX2

end Lightlike.TV
