import Lightlike.TemperleyLieb.Reflection
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# Reflection of words with another crossing coefficient

The words of the 15j networks evaluated at `q = a²` with the crossings `c + c⁻¹ e` of a coefficient `c` for which the
model generators form a Temperley–Lieb family with loop value `-(c² + c⁻²)` (`Gen.evalQ`, `evalWordQ`). This holds for
`c = a` (`evalWordQ a a = evalWord a`) and for `c = a⁻¹`, the network with all crossings inverted (`isTL_eA_inv`).
Every elementary crossing is self-adjoint whatever its coefficient, and the block crossings satisfy the same splitting
(`bundleX_split_last`). So the transpose of a word is its reflection up to `(-q)^w` as before (`adj_evalWordQ`), and a
closed word has the closed value of its reflection (`closedVal_evalWordQ_refl`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

lemma isSelfAdj_cross_coef (a : kˣ) (c : k) (m : ℕ) :
    IsSelfAdj (cross c (eA a) m : Module.End k (ModelSpace k)) := by
  unfold cross eA
  exact (IsSelfAdj.one.smul _).add ((isSelfAdj_modelE _ m).smul _)

/-- The elementary crossings of a strand crossing a block, in the reversed order, with coefficient `c`. -/
noncomputable def strandRQ (a : kˣ) (c : k) (s : ℕ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | m + 1 => cross c (eA a) (s + m) * strandRQ a c s m

lemma adj_strandT_coef (a : kˣ) (c : k) (s : ℕ) :
    ∀ m, Adj (strandT c (eA a) s m : Module.End k (ModelSpace k)) (strandRQ a c s m) 1
  | 0 => by simpa [strandT, strandRQ] using Adj.one
  | m + 1 => by
    simpa [strandT, strandRQ] using (adj_strandT_coef a c s m).mul (isSelfAdj_cross_coef a c (s + m)).adj

lemma bundleX_one_left_coef (a : kˣ) (c : k) (t : ℕ) :
    ∀ m, (bundleX c (eA a) t 1 m : Module.End k (ModelSpace k)) = strandRQ a c t m
  | 0 => by simp [bundleX, strandRQ]
  | m + 1 => by simp [bundleX, strandRQ, strandT, bundleX_one_left_coef a c t m]

/-- The splitting of the crossed block, for a coefficient of a Temperley–Lieb family. -/
lemma bundleX_split_at_coef (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s x n : ℕ) :
    ∀ y, (bundleX c (eA a) s (x + y) n : Module.End k (ModelSpace k)) =
      bundleX c (eA a) s x n * bundleX c (eA a) (s + x) y n
  | 0 => by simp [bundleX_zero_block_gen]
  | y + 1 => by
    rw [← add_assoc, bundleX_split_last hTL s (x + y) n, bundleX_split_at_coef a hTL s x n y,
      bundleX_split_last hTL (s + x) y n, mul_assoc, add_assoc]

/-- **The transpose of a bundle crossing is the crossing of the exchanged blocks**, for a coefficient of a
Temperley–Lieb family. -/
theorem adj_bundleX_coef (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s m : ℕ) :
    ∀ n, Adj (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) (bundleX c (eA a) s n m) 1
  | 0 => by simpa [bundleX, bundleX_zero_block_gen] using Adj.one
  | n + 1 => by
    have h := (adj_strandT_coef a c (s + n) m).mul (adj_bundleX_coef a hTL s m n)
    rw [one_mul, ← bundleX_one_left_coef, ← bundleX_split_at_coef a hTL] at h
    simpa [bundleX] using h

namespace Gen

/-- The operator of a generator at `q = a²`, with crossing coefficient `c`. -/
noncomputable def evalQ (a : kˣ) (c : k) : Gen → Module.End k (ModelSpace k)
  | cup l i => nestCup (a ^ 2) l i
  | cap l i => nestCap (a ^ 2) l i
  | V p x y f => sh p (Vop (a ^ 2) x y f)
  | W p x y f => sh p (Wop (a ^ 2) x y f)
  | X s m n => bundleX c (eA a) s m n

lemma evalQ_self (a : kˣ) (g : Gen) : g.evalQ (k := k) a (a : k) = g.eval a := by cases g <;> rfl

end Gen

/-- The operator of a word at `q = a²` with crossing coefficient `c`. -/
noncomputable def evalWordQ (a : kˣ) (c : k) (L : List Gen) : Module.End k (ModelSpace k) := (L.map (Gen.evalQ a c)).prod

lemma evalWordQ_self (a : kˣ) (L : List Gen) : evalWordQ (k := k) a (a : k) L = evalWord a L := by
  have h : Gen.evalQ (k := k) a (a : k) = Gen.eval a := funext (Gen.evalQ_self a)
  simp only [evalWordQ, evalWord, h]

lemma Gen.adjQ (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (g : Gen) :
    Adj (g.evalQ (k := k) a c) (g.refl.evalQ a c) ((-(((a ^ 2 : kˣ) : k))) ^ g.wt) := by
  cases g with
  | X s m n =>
    simp only [Gen.evalQ, Gen.refl, Gen.wt, zpow_zero]
    exact adj_bundleX_coef (k := k) a hTL s m n
  | cup l i => exact Gen.adj (k := k) a (Gen.cup l i)
  | cap l i => exact Gen.adj (k := k) a (Gen.cap l i)
  | V p x y f => exact Gen.adj (k := k) a (Gen.V p x y f)
  | W p x y f => exact Gen.adj (k := k) a (Gen.W p x y f)

/-- **The reflected word is the transpose of the word**, up to `(-q)^w`, with any crossing coefficient of a
Temperley–Lieb family. -/
theorem adj_evalWordQ (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) :
    ∀ L : List Gen,
      Adj (evalWordQ (k := k) a c L) (evalWordQ a c (wordRefl L)) ((-(((a ^ 2 : kˣ) : k))) ^ wordWt L)
  | [] => by simpa [evalWordQ, wordRefl, wordWt] using Adj.one
  | g :: L => by
    have h := (g.adjQ (k := k) a hTL).mul (adj_evalWordQ a hTL L)
    rw [← zpow_add₀ (neg_q_ne_zero a)] at h
    simpa [evalWordQ, wordRefl, wordWt, List.prod_append] using h

/-- **Reflection invariance of a closed word** with any crossing coefficient of a Temperley–Lieb family. -/
theorem closedVal_evalWordQ_refl (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) {L : List Gen}
    (hL : wordWt L = 0) :
    closedVal (evalWordQ (k := k) a c (wordRefl L)) = closedVal (evalWordQ (k := k) a c L) := by
  simp only [closedVal]
  rw [← pairB_vac, ← pairB_vac, adj_evalWordQ a hTL L (vac k) (vac k), hL, zpow_zero, one_mul,
    pairB_comm (vac k)]

end Lightlike.TemperleyLieb
