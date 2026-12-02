import Lightlike.TemperleyLieb.BraidTrees
import Lightlike.TemperleyLieb.Reflection
import Lightlike.TemperleyLieb.Rotation

/-!
# The twist of the dual vertex

`twist_Vop'` (BraidTrees.lean) crosses the two legs of a vertex: `X(0; m, b) V(m, b; i) = λ(m, b; i) V(b, m; i)`.
The dual vertex `W` is the transpose of `V` up to `(-q)^i` (`adj_sh_Vop`) and the crossing `X(0; m, b)` is the transpose
of `X(0; b, m)` (`adj_bundleX`), so transposing the twist gives the twist of the dual vertex,
`W(m, b; i) X(0; b, m) = λ(m, b; i) W(b, m; i)` (`twist_Wop'`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The transpose is unique**: two transposes of the same operator for the same nonzero scalar agree. -/
lemma Adj.unique {T T' T'' : Module.End k (ModelSpace k)} {c : k} (h : Adj T T' c) (h' : Adj T T'' c) (hc : c ≠ 0) :
    T' = T'' :=
  eq_of_pairB fun x y => mul_left_cancel₀ hc ((h x y).symm.trans (h' x y))

lemma Adj.smul {T T' : Module.End k (ModelSpace k)} {c : k} (h : Adj T T' c) (r : k) : Adj (r • T) (r • T') c := by
  intro x y
  simp only [LinearMap.smul_apply, pairB_smul_left, pairB_smul_right, h x y]
  ring

/-- **The twist of the dual vertex**: `W(m, b; i) X(0; b, m) = λ(m, b; i) W(b, m; i)`. -/
theorem twist_Wop' (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) {N : ℕ}
    (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    Wop (a ^ 2) m b i * bundleX (a : k) (eA a) 0 b m = twistEig a m b i • Wop (a ^ 2) b m i := by
  have hc : ((-(((a ^ 2 : kˣ) : k))) ^ i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (Units.ne_zero _))
  have h1 := (adj_bundleX a 0 m b).mul (adj_sh_Vop (a ^ 2) 0 m b i)
  have h2 := (adj_sh_Vop (k := k) (a ^ 2) 0 b m i).smul (twistEig a m b i)
  simp only [sh_zero_left, one_mul] at h1 h2
  rw [twist_Vop' a him hib hd hN] at h1
  exact h1.unique h2 hc

end Lightlike.TemperleyLieb
