import Mathlib
import Lightlike.TuraevViro.CraneYetterBd7ThreeSum

/-!
# The Crane–Yetter invariant of `S⁴` in the closed form of Crane–Kauffman–Yetter

Crane, Kauffman and Yetter (J. Knot Theory Ramifications 6 (1997) 177, arXiv:hep-th/9409167, §5, after Fig. 32)
evaluate the Crane–Yetter invariant at `q = e^{iπ/r}` with the normalisation `N^{n₀ - n₁}` of `craneYetter`
(their `≪λ≫`, §4) in closed form: `CY(W) = N^{χ(W)/2} κ^{σ(W)}`, with `N` the sum of the squares of the quantum
dimensions (`cyN`), `χ` the Euler characteristic, `σ` the signature and `κ = exp(iπ(-3 - r²)/(2r) - iπ/4)`
(`ckyKappa`). `ckyValue r χ σ` is this closed form, with `N^{χ/2} = (√N)^χ`.

For `S⁴`, triangulated as the boundary of the 5-simplex (`bd7`, Euler characteristic `2`, signature `0`), the state
sum at `r = 3` agrees with it: `craneYetter 3 bd7 (relSign {0, …, 5}) = ckyValue 3 2 0 = N = 2`
(`craneYetter_three_bd7_cky`), and likewise after one 1-5 move (`craneYetter_three_sub7_cky`). The signature enters
only through `σ = 0`, stated as an argument: the signature of a 4-manifold is not formalized here.
-/

open Finset Lightlike.FourD

noncomputable section

namespace Lightlike.TV

/-- **The constant `κ` of Crane–Kauffman–Yetter** at `q = e^{iπ/r}`: `κ = exp(iπ(-3 - r²)/(2r) - iπ/4)` (§5, after
Fig. 31), with `CY(W) = N^{χ(W)/2} κ^{σ(W)}`. -/
def ckyKappa (r : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (-3 - (r : ℂ) ^ 2) / (2 * r) - Complex.I * Real.pi / 4)

/-- **The closed form of the Crane–Yetter invariant** of Crane–Kauffman–Yetter, `N^{χ/2} κ^{σ}` with `N^{χ/2} = (√N)^χ`,
for a 4-manifold of Euler characteristic `χ` and signature `σ` at `q = e^{iπ/r}`. -/
def ckyValue (r : ℕ) (χ σ : ℤ) : ℂ := ((Real.sqrt (cyN r) : ℝ) : ℂ) ^ χ * ckyKappa r ^ σ

lemma euler4_bd7 : bd7.euler4 = 2 := by
  unfold Complex4.euler4 Complex4.faces
  rw [simps_bd7]
  decide +kernel

lemma euler4_sub7 : sub7.euler4 = 2 := by
  unfold Complex4.euler4 Complex4.faces
  rw [simps_sub7]
  decide +kernel

lemma ckyValue_three_S4 : ckyValue 3 2 0 = 2 := by
  unfold ckyValue
  rw [cyN_three, zpow_zero, mul_one, zpow_two, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **The Crane–Yetter invariant of `S⁴` at `r = 3` is the value of Crane–Kauffman–Yetter**: for the boundary of the
5-simplex (Euler characteristic `2`, signature `0` of `S⁴`), `craneYetter 3 = N^{χ/2} κ^{σ} = N = 2`. -/
theorem craneYetter_three_bd7_cky :
    craneYetter 3 bd7 (relSign S6in7) = ckyValue 3 bd7.euler4 0 := by
  rw [craneYetter_three_bd7, euler4_bd7, ckyValue_three_S4]

/-- **The same for the 1-5 subdivision of the boundary of the 5-simplex**, another triangulation of `S⁴`. -/
theorem craneYetter_three_sub7_cky : craneYetter 3 sub7 o7 = ckyValue 3 sub7.euler4 0 := by
  rw [craneYetter_three_sub7, euler4_sub7, ckyValue_three_S4]

end Lightlike.TV
