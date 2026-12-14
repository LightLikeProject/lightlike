import Lightlike.TuraevViro.CraneYetterNet15j
import Lightlike.TemperleyLieb.LegSlide

/-!
# Bands of the 15j word in standard position, in place

In the slotted 15j word (`net15jD`, GlobalJoinSlots.lean, written out here as `net15jWord`) the band of a triangle
`f = Fin 5 \ {i, j}` joins the slots `i` and `j`. Seven bands cross nothing. Three bands cross other bands:
* `c134` (slots 0, 2) crosses `c123`;
* `c034` (slots 1, 2) crosses `c123`;
* `c123` (slots 0, 4) crosses `c134` (the twist of the top vertex of slot 0) and `c034`.

Each normal form below rewrites the word **in place** by the slides of LegSlide.lean, so that the band crosses nothing.
In the result the band is touched only by its two end vertices, plus one cap for `c034`.
* `net15jWord_nf02` (band `c134`): the bottom vertex of slot 2 slides down through the crossing (`legSlide_Wop`).
* `net15jWord_nf12` (band `c034`): the top vertex of slot 1 slides up through the crossing (`legSlide_Vop`).
* `net15jWord_nf04` (band `c123`): the twist of the top vertex of slot 0 comes off as its eigenvalue, and the vertex
  slides through the second crossing (`twistSlide_Vop`).

The other slot of each band and the other slots are arbitrary operators. Only the vertex that slides is fixed.
The bounds on `g` are the arm bounds of the sliding vertex. In the 15j network `g = arms15 x y (I m)`, and for an
admissible colouring (`Net15jAdmissible`) `g ≤ x` and `g ≤ y` are the `.arms` bounds of that vertex, the same ones that
`net15j_eq_net15jD` uses.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The slotted 15j word `net15jD`, written out (the same term). -/
noncomputable def net15jWord (a : kˣ) (J : Finset (Fin 5) → ℕ) (D : Fin 5 → Module.End k (ModelSpace k)) :
    Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (D 4) * sh f012 (D 2) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (D 1) * sh (2 * f024 + f012 + f014) (D 0) * sh f024 (D 3) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- Three factors of a product replaced by a multiple of one. -/
private lemma ra3 {M : Type*} [Monoid M] {R : Type*} [Monoid R] [MulAction R M] [IsScalarTower R M M]
    {A B C T : M} {c : R} (h : A * (B * C) = c • T) (X : M) : A * (B * (C * X)) = c • (T * X) := by
  rw [← mul_assoc B, ← mul_assoc A, h, smul_mul_assoc]

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (D : Fin 5 → Module.End k (ModelSpace k))

/-- **The band `c134` in standard position** (slots 0 and 2): the bottom vertex `W(c014, c134; g)` of slot 2 slides
down through the crossing of `c134` with `c123`. Then `c123` crosses the channel of slot 2, after crossing `c014`
back. -/
theorem net15jWord_nf02 (V : Module.End k (ModelSpace k)) {g : ℕ} (hg4 : g ≤ J {0, 1, 4}) (hg3 : g ≤ J {1, 3, 4})
    (hD : D 2 = V * Wop (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) g) :
    net15jWord a J D =
      let q := a ^ 2
      let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
      let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
      let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
      let e := f014 + f134 - 2 * g
      nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
      sh (f012 + 2 * f013 + 2 * f034) (D 4) * sh f012 V *
      nestCup q (f012 + e + f034) f013 *
      bandCross a (f012 + e) f123 f034 *
      bandCross a f012 f123 e *
      sh (f012 + f123) (Wop q f014 f134 g) *
      bundleX ((a : k)⁻¹) (eA a) f012 f014 f123 *
      nestCap q 0 f024 *
      sh (2 * f024 + f012 + f014 + f123 + f134) (D 1) * sh (2 * f024 + f012 + f014) (D 0) * sh f024 (D 3) *
      nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024 := by
  unfold net15jWord
  dsimp only
  rw [hD, sh_mul]
  generalize J {0, 1, 2} = f012 at *; generalize J {0, 1, 3} = f013 at *; generalize J {0, 1, 4} = f014 at *
  generalize J {0, 2, 3} = f023 at *; generalize J {0, 2, 4} = f024 at *; generalize J {0, 3, 4} = f034 at *
  generalize J {1, 2, 3} = f123 at *; generalize J {1, 2, 4} = f124 at *; generalize J {1, 3, 4} = f134 at *
  generalize J {2, 3, 4} = f234 at *
  simp only [bandCross, mul_assoc]
  have h1 : sh f012 (Wop (a ^ 2) f014 f134 g) * nestCup (a ^ 2) (f012 + f014 + f134 + f034) f013 =
      nestCup (a ^ 2) (f012 + (f014 + f134 - 2 * g) + f034) f013 * sh f012 (Wop (a ^ 2) f014 f134 g) := by
    have := sh_Wop_comm_sh (a ^ 2) f012 hg4 hg3 (nestCup (a ^ 2) f034 f013 : Module.End k (ModelSpace k))
    rwa [sh_nestCup, sh_nestCup, show f034 + (f012 + (f014 + f134)) = f012 + f014 + f134 + f034 by ring,
      show f034 + (f012 + (f014 + f134 - 2 * g)) = f012 + (f014 + f134 - 2 * g) + f034 by ring] at this
  have h2 : sh f012 (Wop (a ^ 2) f014 f134 g) * bundleX (a : k) (eA a) (f012 + f014 + f134) f123 f034 =
      bundleX (a : k) (eA a) (f012 + (f014 + f134 - 2 * g)) f123 f034 * sh f012 (Wop (a ^ 2) f014 f134 g) := by
    have := sh_Wop_comm_sh (a ^ 2) f012 hg4 hg3 (bundleX (a : k) (eA a) 0 f123 f034)
    rwa [sh_bundleX, sh_bundleX, show f012 + (f014 + f134) = f012 + f014 + f134 by ring] at this
  rw [ra h1, ra h2, ra (legSlide_Wop a f012 f123 hg4 hg3)]
  simp only [mul_assoc]

/-- **The band `c034` in standard position** (slots 1 and 2): the top vertex `V(c034, c023; g)` of slot 1 slides up
through the crossing of `c034` with `c123`. Then `c123` crosses the channel of slot 1, and `c023` crosses `c123`
back. -/
theorem net15jWord_nf12 (W : Module.End k (ModelSpace k)) {g : ℕ} (hg4 : g ≤ J {0, 3, 4}) (hg3 : g ≤ J {0, 2, 3})
    (hD : D 1 = Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) g * W) :
    net15jWord a J D =
      let q := a ^ 2
      let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
      let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
      let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
      let e := f034 + f023 - 2 * g
      nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
      sh (f012 + 2 * f013 + 2 * f034) (D 4) * sh f012 (D 2) *
      nestCup q (f012 + f014 + f134 + f034) f013 *
      bundleX ((a : k)⁻¹) (eA a) (f012 + f014 + f134 + f034) f023 f123 *
      sh (f012 + f014 + f134) (Vop q f034 f023 g) *
      bandCross a (f012 + f014 + f134) f123 e *
      bandCross a (f012 + f014) f123 f134 *
      nestCap q 0 f024 *
      sh (2 * f024 + f012 + f014 + f123 + f134) W * sh (2 * f024 + f012 + f014) (D 0) * sh f024 (D 3) *
      nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024 := by
  unfold net15jWord
  dsimp only
  rw [hD, sh_mul]
  generalize J {0, 1, 2} = f012 at *; generalize J {0, 1, 3} = f013 at *; generalize J {0, 1, 4} = f014 at *
  generalize J {0, 2, 3} = f023 at *; generalize J {0, 2, 4} = f024 at *; generalize J {0, 3, 4} = f034 at *
  generalize J {1, 2, 3} = f123 at *; generalize J {1, 2, 4} = f124 at *; generalize J {1, 3, 4} = f134 at *
  generalize J {2, 3, 4} = f234 at *
  simp only [bandCross, mul_assoc]
  rw [show 2 * f024 + f012 + f014 + f123 + f134 = f012 + f014 + f123 + f134 + 2 * f024 by ring,
    ra (nestCap_comm_sh (a ^ 2) (s := f012 + f014 + f123 + f134) (Nat.zero_le _) (Vop (a ^ 2) f034 f023 g) f024),
    ra (bundleX_comm_sh a (f012 + f014) f123 f134 (t := f012 + f014 + f123 + f134) le_rfl (Vop (a ^ 2) f034 f023 g)),
    show f012 + f014 + f123 + f134 = f012 + f014 + f134 + f123 by ring,
    ra (legSlide_Vop a (f012 + f014 + f134) f123 hg4 hg3)]
  simp only [mul_assoc]

/-- **The band `c123` in standard position** (slots 0 and 4): the crossing of the legs `c123, c134` of the top vertex
of slot 0 is its twist eigenvalue. The vertex then slides through the crossing of `c123` with `c034`: `c034` crosses the
channel of slot 0, and `c134` crosses it back. The top vertex of slot 0 is applied after slot 1. -/
theorem net15jWord_nf04 (W : Module.End k (ModelSpace k)) {g : ℕ} (hg3 : g ≤ J {1, 2, 3}) (hg4 : g ≤ J {1, 3, 4})
    (hD : D 0 = Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) g * W) {N : ℕ}
    (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : J {1, 2, 3} + J {1, 3, 4} + 2 ≤ N) :
    net15jWord a J D =
      let q := a ^ 2
      let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
      let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
      let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
      let e := f123 + f134 - 2 * g
      twistEig a f123 f134 g •
      (nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
      sh (f012 + 2 * f013 + 2 * f034) (D 4) * sh f012 (D 2) *
      nestCup q (f012 + f014 + f134 + f034) f013 *
      bundleX ((a : k)⁻¹) (eA a) (f012 + f014) f034 f134 *
      sh (f012 + f014 + f034) (Vop q f134 f123 g) *
      bandCross a (f012 + f014) e f034 *
      nestCap q 0 f024 *
      sh (2 * f024 + f012 + f014 + e) (D 1) * sh (2 * f024 + f012 + f014) W * sh f024 (D 3) *
      nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024) := by
  unfold net15jWord
  dsimp only
  rw [hD, sh_mul]
  generalize J {0, 1, 2} = f012 at *; generalize J {0, 1, 3} = f013 at *; generalize J {0, 1, 4} = f014 at *
  generalize J {0, 2, 3} = f023 at *; generalize J {0, 2, 4} = f024 at *; generalize J {0, 3, 4} = f034 at *
  generalize J {1, 2, 3} = f123 at *; generalize J {1, 2, 4} = f124 at *; generalize J {1, 3, 4} = f134 at *
  generalize J {2, 3, 4} = f234 at *
  simp only [bandCross, mul_assoc]
  rw [show 2 * f024 + f012 + f014 + f123 + f134 = 2 * f024 + f012 + f014 + (f123 + f134) by ring,
    ← ra (Lightlike.TemperleyLieb.sh_Vop_comm_sh (a ^ 2) (2 * f024 + f012 + f014) hg3 hg4 (D 1)),
    show 2 * f024 + f012 + f014 = f012 + f014 + 2 * f024 by ring,
    ra (nestCap_comm_sh (a ^ 2) (s := f012 + f014) (Nat.zero_le _) (Vop (a ^ 2) f123 f134 g) f024),
    ra3 (twistSlide_Vop a (f012 + f014) f034 hg3 hg4 hd hN)]
  simp only [mul_smul_comm, mul_assoc]

end Lightlike.TV
