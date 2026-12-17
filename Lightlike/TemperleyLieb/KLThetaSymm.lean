import Mathlib
import Lightlike.TemperleyLieb.KLCoef

/-!
# The theta net is symmetric in its three colours

The Kauffman–Lins theta net `θ(a, b, c)` (`thetaKL`) depends on its colours only through the half-sum
`s = (a + b + c) / 2`, the three differences `s - a`, `s - b`, `s - c` and the factorials `[a]! [b]! [c]!`, so it is
invariant under every permutation of `a, b, c`. The swap of the first two colours is `thetaKL_comm12`
(`LadderCoefRoot.lean`); this file adds the swap of the outer two and of the last two.

Use: the coefficient of a fusion channel in a closed network is `κ⁻¹ = Δ_d / θ(a, b, d)` (`kapRec_root`). The weight
`Δ_a` of a dimension-weighted sum over `a` times that coefficient is then `Δ_a Δ_d / θ(a, b, d)`, symmetric in `a` and
`d` (`deltaKL_div_theta_div_comm`). This is the coefficient step of the handle slide (Crane–Kauffman–Yetter,
hep-th/9409167, Prop. 4.1, the reindexing of its proof by Lemma 2.17): the sum over `a` of `Δ_a` times the channel
`d` of `b ⊗ a` and the sum over `d` of `Δ_d` times the channel `a` of `b ⊗ d` carry the same coefficient on every
triad `(a, b, d)`.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The theta net is unchanged when the first and the third colour are swapped. -/
lemma thetaKL_comm13 (q : kˣ) (a b c : ℕ) : thetaKL q a b c = thetaKL q c b a := by
  unfold thetaKL
  rw [show c + b + a = a + b + c by ring]
  ring

/-- The theta net is unchanged when the second and the third colour are swapped. -/
lemma thetaKL_comm23 (q : kˣ) (a b c : ℕ) : thetaKL q a b c = thetaKL q a c b := by
  unfold thetaKL
  rw [show a + c + b = a + b + c by ring]
  ring

/-- **The handle-slide coefficient is symmetric**: `Δ_a / (θ(a, b, d) / Δ_d) = Δ_d / (θ(d, b, a) / Δ_a)`, both being
`Δ_a Δ_d / θ(a, b, d)`. No hypothesis on `q`: a vanishing theta net gives `0` on both sides. -/
lemma deltaKL_div_theta_div_comm (q : kˣ) (a b d : ℕ) :
    deltaKL q a / (thetaKL q a b d / deltaKL q d) = deltaKL q d / (thetaKL q d b a / deltaKL q a) := by
  rw [← thetaKL_comm13 q a b d, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]

end Lightlike.TemperleyLieb
