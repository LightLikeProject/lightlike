import Lightlike.TuraevViro.CraneYetterNet15j
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.BraidTrees

/-!
# The 15j network: removing the first crossing

In `net15j` the bands `123` and `134` leave the top vertex of the tetrahedron `0̂` side by side, and the band `134` then
crosses the band `123`. The crossing of two legs of one vertex is the twist eigenvalue (`twist_Vop_sh`): the network
is `twistEig a f₁₂₃ f₁₃₄ i₀` times the network `net15j₁` in which the vertex of `0̂` emits `(134, 123)` and that crossing
is gone (`net15j_eq_twist`). The crossing first commutes past the cap of `024` (`nestCap_comm_sh`) and past the top
vertex of `1̂` (`bundleX_comm_sh`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The 15j network with its first crossing removed**: as `net15j`, but the top vertex of `0̂` emits `134` to the
left of `123`, and the band `134` does not cross `123`. -/
noncomputable def net15j₁ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f134 f123 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- The crossing of the two legs of the vertex of `0̂`, moved down to the vertex: past the cap of `024`, past the top
vertex of `1̂`, then the twist. -/
theorem cross_step (a : kˣ) (h p m n i t u : ℕ) (ht : t = 2 * h + p + m + n) (hu : u = 2 * h + p)
    (W Z : Module.End k (ModelSpace k)) (him : i ≤ m) (hin : i ≤ n)
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + n + 2 ≤ N) :
    bandCross a p m n * (nestCap (a ^ 2) 0 h * (sh t W * (sh u (Vop (a ^ 2) m n i) * Z))) =
      twistEig a m n i • (nestCap (a ^ 2) 0 h * (sh t W * (sh u (Vop (a ^ 2) n m i) * Z))) := by
  subst ht hu
  have h1 : bandCross a p m n * nestCap (a ^ 2) 0 h = nestCap (a ^ 2) 0 h * bandCross a (2 * h + p) m n := by
    unfold bandCross
    rw [← sh_bundleX a p m n, ← nestCap_comm_sh (a ^ 2) (Nat.zero_le p) (bundleX (a : k) (eA a) 0 m n) h, sh_bundleX,
      show p + 2 * h = 2 * h + p by ring]
  have h2 : bandCross a (2 * h + p) m n * sh (2 * h + p + m + n) W =
      sh (2 * h + p + m + n) W * bandCross a (2 * h + p) m n :=
    bundleX_comm_sh a _ m n (le_refl _) W
  have h3 : bandCross a (2 * h + p) m n * sh (2 * h + p) (Vop (a ^ 2) m n i) =
      twistEig a m n i • sh (2 * h + p) (Vop (a ^ 2) n m i) :=
    twist_Vop_sh a _ him hin hd hN
  rw [ra h1, ra h2, ras h3]
  simp only [mul_smul_comm]

/-- **The first crossing of the 15j network is a twist eigenvalue**: `net15j = twistEig · net15j₁`, the eigenvalue of
the vertex `(123, 134; I 0)` of `0̂`. -/
theorem net15j_eq_twist (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h1 : (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 ≤ J {1, 2, 3}) (h2 : (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 ≤ J {1, 3, 4})
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : J {1, 2, 3} + J {1, 3, 4} + 2 ≤ N) :
    (net15j a J I : Module.End k (ModelSpace k)) =
      twistEig a (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) • net15j₁ a J I := by
  unfold net15j net15j₁
  simp only [mul_assoc]
  rw [cross_step a (J {0, 2, 4}) (J {0, 1, 2} + J {0, 1, 4}) (J {1, 2, 3}) (J {1, 3, 4}) _ _ _ (by ring) (by ring) _ _
    h1 h2 hd hN]
  simp only [mul_smul_comm]

end Lightlike.TV
