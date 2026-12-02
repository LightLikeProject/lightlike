import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two printed formulas of Adamo's twistor lectures, checked in components

T. Adamo, *Lectures on twistor theory*, arXiv:1712.02196, with its 2-spinor conventions (1.5)–(1.7):
`ε_{αβ} = ε^{αβ} = [[0, 1], [−1, 0]]` for undotted and dotted indices, and "lower to the right, raise to
the left", `a_α = a^β ε_{βα}`, `b^α = ε^{αβ} b_β`. Spinor indices take the values `0, 1` (`Fin 2`).

## (3.2) carries an overall sign relative to (3.4)

Eq. (3.2), p. 24, as printed (index heights read from the glyph positions of the PDF):
`F_{αα̇ββ̇} = ½ ε_{αβ} F^γ{}_{α̇γβ̇} + ½ ε_{α̇β̇} F_α{}^{γ̇}{}_{βγ̇}`, for a field strength `F` antisymmetric under
`(αα̇) ↔ (ββ̇)`. With (1.5)–(1.7) the right side is `−F`, not `F`
(`adamoRHS32_eq_neg`), and it differs from `F` for a nonzero `F` (`adamoRHS32_ne_self`). Raising
to the right instead gives `+F` (`adamoRHS32Right_eq`), so the sign comes from the raising convention
(1.7). The decomposition (3.4) with the parts of the library holds (`maxwell_decomposition`,
`Lightlike/GR/ZeroRestMass.lean`); the zero-rest-mass equations are linear, so the sign does not affect
them.

## The scalar bracket of (3.12)

Eq. (3.12), p. 25, writes the Ricci-scalar part of the Riemann tensor `R_{abcd}`, `a = αα̇` and so on, as
`R/12` times `ε_{αγ}ε_{βδ}ε_{α̇β̇}ε_{γ̇δ̇} + ε_{αβ}ε_{γδ}ε_{α̇γ̇}ε_{β̇δ̇}` (`printedBracket`). With
`g_{ab} = ε_{αβ}ε_{α̇β̇}`, this bracket is `g_{ac}g_{bd} − g_{ad}g_{bc} + g_{ab}g_{cd}`
(`printedBracket_eq`): the pure-trace tensor plus an extra `g_{ab}g_{cd}`. It is not antisymmetric in
`a, b` (`printedBracket_not_antisymm`) and violates the first Bianchi identity
(`printedBracket_not_bianchi`). The bracket with the dotted indices of the second term interchanged,
`ε_{αγ}ε_{βδ}ε_{α̇β̇}ε_{γ̇δ̇} + ε_{αβ}ε_{γδ}ε_{α̇δ̇}ε_{β̇γ̇}` (`correctedBracket`), is the pure-trace tensor
(`correctedBracket_eq`). Flipping the sign between the two printed terms is not the fix: that bracket
also violates the Bianchi identity (`minusBracket_not_bianchi`).

All statements about (3.12) are integer identities on the 256 components, checked by `decide`.
-/

namespace Lightlike.Errata.Adamo

open Finset

/-- The Levi-Civita symbol of (1.5), `ε_{01} = 1`, `ε_{10} = −1`, `ε_{00} = ε_{11} = 0`, valued in any ring.
Over `ℂ` it is the `eps` of `Lightlike/GR/ZeroRestMass.lean` (Physlib's `Fermion.metricRaw`). It is defined
again here, over any ring, so that the statements about (3.12) are integer identities that `decide` checks. -/
def eps {R : Type*} [Ring R] (i j : Fin 2) : R :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-! ### (3.2) -/

/-- **The right side of Adamo's (3.2) as printed**, with (1.5)–(1.7) spelled out: for
`F a a' b b' = F_{αα̇ββ̇}`,
`½ ε_{αβ} Σ_{γδ} ε^{γδ} F_{δα̇γβ̇} + ½ ε_{α̇β̇} Σ_{γ̇δ̇} ε^{γ̇δ̇} F_{αδ̇βγ̇}`
(`F^γ{}_{α̇γβ̇}`: the first index raised to the left, `b^γ = ε^{γδ} b_δ`, then contracted with the third;
`F_α{}^{γ̇}{}_{βγ̇}`: the second index raised and contracted with the fourth). -/
noncomputable def adamoRHS32 (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a a' b b' =>
    (1 / 2 : ℂ) * eps a b * ∑ g : Fin 2, ∑ d : Fin 2, eps g d * F d a' g b' +
      (1 / 2 : ℂ) * eps a' b' * ∑ g : Fin 2, ∑ d : Fin 2, eps g d * F a d b g

/-- The same right side with indices raised to the right, `b^γ = b_δ ε^{δγ}`: the opposite of the
convention (1.7), for comparison. -/
noncomputable def adamoRHS32Right (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a a' b b' =>
    (1 / 2 : ℂ) * eps a b * ∑ g : Fin 2, ∑ d : Fin 2, eps d g * F d a' g b' +
      (1 / 2 : ℂ) * eps a' b' * ∑ g : Fin 2, ∑ d : Fin 2, eps d g * F a d b g

/-- The antisymmetrisation `G_{αα̇ββ̇} − G_{ββ̇αα̇}` of any `G`; every pair-antisymmetric `F` is of this
form (`antisymm_half`). -/
def antisymm (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a a' b b' => G a a' b b' - G b b' a a'

lemma antisymm_half {F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ}
    (hF : ∀ a a' b b', F a a' b b' = -F b b' a a') : antisymm (fun a a' b b' => F a a' b b' / 2) = F := by
  funext a a' b b'
  simp only [antisymm, hF a a' b b']
  ring

lemma adamoRHS32_antisymm (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    adamoRHS32 (antisymm G) = -antisymm G := by
  funext a a' b b'
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [adamoRHS32, antisymm, eps, Fin.sum_univ_two] <;> ring

lemma adamoRHS32Right_antisymm (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    adamoRHS32Right (antisymm G) = antisymm G := by
  funext a a' b b'
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [adamoRHS32Right, antisymm, eps, Fin.sum_univ_two] <;> ring

/-- **Adamo's (3.2) as printed gives `−F`**: for every `F_{αα̇ββ̇}` antisymmetric under `(αα̇) ↔ (ββ̇)`,
the right side of (3.2) under the conventions (1.5)–(1.7) is `−F`. -/
theorem adamoRHS32_eq_neg (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hF : ∀ a a' b b', F a a' b b' = -F b b' a a') : adamoRHS32 F = -F := by
  rw [← antisymm_half hF, adamoRHS32_antisymm]

/-- **Control**: raising to the right instead of to the left, the right side of (3.2) is `+F`. -/
theorem adamoRHS32Right_eq (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hF : ∀ a a' b b', F a a' b b' = -F b b' a a') : adamoRHS32Right F = F := by
  rw [← antisymm_half hF, adamoRHS32Right_antisymm]

/-- A nonzero pair-antisymmetric `F`: `F_{0011} = 1 = −F_{1100}`, all other components `0`. -/
def Fex : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  antisymm fun a a' b b' => if a = 0 ∧ a' = 0 ∧ b = 1 ∧ b' = 1 then 1 else 0

lemma Fex_antisymm : ∀ a a' b b', Fex a a' b b' = -Fex b b' a a' := by
  intro a a' b b'
  simp only [Fex, antisymm]
  ring

/-- **Non-vacuity**: for this `F` the right side of (3.2) is not `F`, so (3.2) as printed fails. -/
theorem adamoRHS32_ne_self : adamoRHS32 Fex ≠ Fex := by
  rw [adamoRHS32_eq_neg Fex Fex_antisymm]
  intro h
  have h1 := congrFun (congrFun (congrFun (congrFun h 0) 0) 1) 1
  simp [Fex, antisymm] at h1
  norm_num at h1

/-! ### (3.12) -/

/-- A vector index `a = αα̇` of the 2-spinor calculus. -/
abbrev Idx := Fin 2 × Fin 2

/-- `g_{ab} = ε_{αβ} ε_{α̇β̇}`. -/
def g (a b : Idx) : ℤ := eps a.1 b.1 * eps a.2 b.2

/-- **The scalar bracket of Adamo's (3.12) as printed**:
`ε_{αγ}ε_{βδ}ε_{α̇β̇}ε_{γ̇δ̇} + ε_{αβ}ε_{γδ}ε_{α̇γ̇}ε_{β̇δ̇}` for `R_{abcd}`, `a = αα̇`, `b = ββ̇`, `c = γγ̇`,
`d = δδ̇`. -/
def printedBracket (a b c d : Idx) : ℤ :=
  eps a.1 c.1 * eps b.1 d.1 * eps a.2 b.2 * eps c.2 d.2 +
    eps a.1 b.1 * eps c.1 d.1 * eps a.2 c.2 * eps b.2 d.2

/-- The bracket with the dotted indices `γ̇`, `δ̇` of the second term interchanged:
`ε_{αγ}ε_{βδ}ε_{α̇β̇}ε_{γ̇δ̇} + ε_{αβ}ε_{γδ}ε_{α̇δ̇}ε_{β̇γ̇}`. -/
def correctedBracket (a b c d : Idx) : ℤ :=
  eps a.1 c.1 * eps b.1 d.1 * eps a.2 b.2 * eps c.2 d.2 +
    eps a.1 b.1 * eps c.1 d.1 * eps a.2 d.2 * eps b.2 c.2

/-- The printed bracket with `−` between its two terms. -/
def minusBracket (a b c d : Idx) : ℤ :=
  eps a.1 c.1 * eps b.1 d.1 * eps a.2 b.2 * eps c.2 d.2 -
    eps a.1 b.1 * eps c.1 d.1 * eps a.2 c.2 * eps b.2 d.2

/-- The pure-trace tensor `g_{ac} g_{bd} − g_{ad} g_{bc}`. -/
def traceTensor (a b c d : Idx) : ℤ := g a c * g b d - g a d * g b c

/-- **The printed bracket is the pure-trace tensor plus `g_{ab} g_{cd}`**, on all 256 components. -/
theorem printedBracket_eq : ∀ a b c d : Idx, printedBracket a b c d = traceTensor a b c d + g a b * g c d := by
  decide

/-- **The printed bracket is not antisymmetric in `a, b`**: `R_{bacd} = −R_{abcd}` fails for some components. -/
theorem printedBracket_not_antisymm : ¬ ∀ a b c d : Idx, printedBracket b a c d = -printedBracket a b c d := by
  decide

/-- **The printed bracket violates the first Bianchi identity**
`R_{abcd} + R_{acdb} + R_{adbc} = 0`. -/
theorem printedBracket_not_bianchi :
    ¬ ∀ a b c d : Idx, printedBracket a b c d + printedBracket a c d b + printedBracket a d b c = 0 := by
  decide

/-- **The corrected bracket is the pure-trace tensor** `g_{ac} g_{bd} − g_{ad} g_{bc}`, on all 256 components. -/
theorem correctedBracket_eq : ∀ a b c d : Idx, correctedBracket a b c d = traceTensor a b c d := by
  decide

/-- The pure-trace tensor has the symmetries of a curvature tensor: antisymmetry in `a, b` and the first
Bianchi identity. -/
theorem traceTensor_symm : (∀ a b c d : Idx, traceTensor b a c d = -traceTensor a b c d) ∧
    ∀ a b c d : Idx, traceTensor a b c d + traceTensor a c d b + traceTensor a d b c = 0 := by
  constructor <;> decide

/-- **Changing the sign between the printed terms is not the fix**: that bracket violates the first Bianchi
identity too. -/
theorem minusBracket_not_bianchi :
    ¬ ∀ a b c d : Idx, minusBracket a b c d + minusBracket a c d b + minusBracket a d b c = 0 := by
  decide

end Lightlike.Errata.Adamo
