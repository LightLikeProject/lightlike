import Lightlike.TuraevViro.Star33Cut4
import Lightlike.TuraevViro.CraneYetterArcWord
import Lightlike.TuraevViro.Star33Isotopy
import Lightlike.TuraevViro.Star33Opening

/-!
# The pieces of the host at `4̂` are words

The network below the slot of `4̂` is the middle part `net15jCutMid4` (the vertices of `2̂`, the cup of `013`, the two
band crossings) on the left closure of the lower part `net15jLower` of the 15j network (`net15jCutBot4_eq`). It is a
state (`isTLWord_net15jCutBot4`); the caps above the slot are a costate (`isTLWord_net15jCutTop4`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section words

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the host at `4̂` between its slot and the cap of `024`: the top vertex of `2̂`, its bottom vertex, the
cup of `013` and the two band crossings. -/
noncomputable def net15jCutMid4 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f034 := j 0 3 4; let f123 := j 1 2 3
  let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134

/-- The network below the slot of `4̂` is the middle part on the left closure of the lower part of the 15j network. -/
theorem net15jCutBot4_eq :
    (net15jCutBot4 a J I : Module.End k (ModelSpace k)) =
      net15jCutMid4 a J I * (nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (net15jLower a J I) *
        nestCup (a ^ 2) 0 (J {0, 2, 4})) := by
  simp only [net15jCutBot4, net15jCutMid4, net15jLower, sh_mul, sh_sh, sh_nestCup, sh_zero_left, mul_assoc]
  simp only [two_mul, zero_add, add_assoc, add_comm, add_left_comm]

theorem isTLWord_net15jCutMid4 (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) :
    IsTLWord (a ^ 2) (J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3})
      (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
      (net15jCutMid4 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _, _⟩ := h2b; obtain ⟨_, _, _, _⟩ := h2t
  set q := a ^ 2
  set A := J {0, 1, 2}; set c := J {0, 1, 4}; set E := J {1, 2, 3}; set F := J {1, 3, 4}; set D := J {0, 3, 4}
  set G := J {0, 2, 3}; set B := J {0, 1, 3}
  set I2 := I 2
  set K := A + c + E + F + D + G with hK
  unfold net15jCutMid4 bandCross
  simp only []
  have x1 : IsTLWord q K K (bundleX (a : k) (eA a) (A + c) E F) := isTLWord_bundleX a (by omega)
  have x2 : IsTLWord q K K (bundleX (a : k) (eA a) (A + c + F) E D) := isTLWord_bundleX a (by omega)
  have u : IsTLWord q K (K + 2 * B) (nestCup q (A + c + F + D) B) := isTLWord_nestCup q (by omega) B
  have w2 : IsTLWord q (K + 2 * B) (A + I2 + D + 2 * B + E + G) (sh A (Wop q c F ((c + F - I2) / 2))) :=
    (isTLWord_sh_Wop q (p := A) (x := c) (y := F) (f := (c + F - I2) / 2) (m := A + I2 + D + 2 * B + E + G)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  have v2 : IsTLWord q (A + I2 + D + 2 * B + E + G) (A + 2 * B + 2 * D + (B + E) + G)
      (sh A (Vop q B D ((B + D - I2) / 2))) :=
    (isTLWord_sh_Vop q (p := A) (x := B) (y := D) (f := (B + D - I2) / 2) (m := A + I2 + D + 2 * B + E + G)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  exact (((v2.mul w2).mul u).mul x2).mul x1

/-- **The network below the slot of `4̂` is a state** on `P + (013 + 123) + 023` strands. -/
theorem isTLWord_net15jCutBot4 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) 0 (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 3} + J {1, 2, 3}) + J {0, 2, 3})
      (net15jCutBot4 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨h4t, h2t, h4b, h2b, h1t, h0t, h3t, h1b, h0b, h3b⟩ := hT
  have hM := isTLWord_net15jCutMid4 (k := k) a J I h2b h2t
  have hL := (isTLWord_net15jLower (k := k) a J I h3b h0b h1b h3t h0t h1t).sh (J {0, 2, 4})
  have cu := isTLWord_nestCup (k := k) (a ^ 2) (l := 0) (m := 0) le_rfl (J {0, 2, 4})
  have ca := isTLWord_nestCap (k := k) (a ^ 2) (l := 0)
    (m := J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3}) (by omega) (J {0, 2, 4})
  have hL' : IsTLWord (a ^ 2) (2 * J {0, 2, 4})
      (J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + 2 * J {0, 2, 4})
      (sh (J {0, 2, 4}) (net15jLower a J I) : Module.End k (ModelSpace k)) :=
    hL.cast_counts (by omega) (by omega)
  have cu' : IsTLWord (a ^ 2) 0 (2 * J {0, 2, 4}) (nestCup (a ^ 2) 0 (J {0, 2, 4}) : Module.End k (ModelSpace k)) :=
    cu.cast_counts rfl (by omega)
  rw [net15jCutBot4_eq]
  exact hM.mul ((ca.mul hL').mul cu')

/-- **The caps above the slot of `4̂` are a costate** on `P + (012 + 023) + 023` strands. -/
theorem isTLWord_net15jCutTop4 :
    IsTLWord (a ^ 2) (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} + (J {0, 1, 2} + J {0, 2, 3}) + J {0, 2, 3}) 0
      (net15jCutTop4 a J : Module.End k (ModelSpace k)) := by
  set q := a ^ 2
  set A := J {0, 1, 2}; set B := J {0, 1, 3}; set D := J {0, 3, 4}; set G := J {0, 2, 3}
  unfold net15jCutTop4
  simp only []
  have c1 : IsTLWord q (2 * A + 2 * B + 2 * D + 2 * G) (2 * A + 2 * B + 2 * G) (nestCap q (A + B) D) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * B + 2 * G) (by omega) D).cast_counts (by omega) rfl
  have c2 : IsTLWord q (2 * A + 2 * B + 2 * G) (2 * A + 2 * G) (nestCap q A B) :=
    (isTLWord_nestCap q (m := 2 * A + 2 * G) (by omega) B).cast_counts (by omega) rfl
  have c3 : IsTLWord q (2 * A + 2 * G) (2 * A) (nestCap q (2 * A) G) := isTLWord_nestCap q (m := 2 * A) (by omega) G
  have c4 : IsTLWord q (2 * A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) (by omega) A).cast_counts (by omega) rfl
  exact ((((c4.mul c3).mul c2).mul c1)).cast_counts (by omega) rfl

end words

end Lightlike.TV
