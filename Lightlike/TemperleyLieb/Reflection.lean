import Mathlib
import Lightlike.TemperleyLieb.Adjoint
import Lightlike.TemperleyLieb.Naturality
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.TemperleyLieb.Closed

/-!
# Reflection invariance of closed words

The *reflection* of a word in the generators `nestCup q l i`, `nestCap q l i`, `sh p (Vop q x y f)`,
`sh p (Wop q x y f)` and the bundle crossing `bundleX s m n` (at `q = a²`) reverses the word and exchanges
`nestCup ↔ nestCap` and `Vop ↔ Wop` at the same positions and legs, and `bundleX s m n ↦ bundleX s n m` with the same
`a` (`Gen.refl`, `wordRefl`). The reflection of the word is its transpose for the pairing `pairB`, up to the factor
`(-q)^w`, where `w` is half the change of the number of strands (`pairB_evalWord`). A closed word changes nothing, so
the reflected closed word has the same closed value (`closedVal_evalWord_refl`). The rainbow closure is its own
reflection (`closedVal_rainbow_refl`).

The bundle crossing is its own transpose with the blocks exchanged (`adj_bundleX`): the reversed product of its
elementary crossings is the crossing of the exchanged blocks, by the splitting of a block (`bundleX_split`). No
braid relation enters.
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-- `T'` is the transpose of `T` up to the factor `c`. -/
def Adj (T T' : Module.End k (ModelSpace k)) (c : k) : Prop := ∀ x y, pairB (T x) y = c * pairB x (T' y)

lemma Adj.mul {A A' B B' : Module.End k (ModelSpace k)} {c d : k} (hA : Adj A A' c) (hB : Adj B B' d) :
    Adj (A * B) (B' * A') (c * d) := by
  intro x y
  simp only [Module.End.mul_apply]
  rw [hA, hB]; ring

lemma Adj.symm {T T' : Module.End k (ModelSpace k)} {c : k} (h : Adj T T' c) (hc : c ≠ 0) : Adj T' T c⁻¹ := by
  intro x y
  rw [pairB_comm x (T y), h y x, pairB_comm y (T' x)]; field_simp

lemma Adj.one : Adj (1 : Module.End k (ModelSpace k)) 1 1 := fun x y => by simp

lemma IsSelfAdj.adj {T : Module.End k (ModelSpace k)} (h : IsSelfAdj T) : Adj T T 1 := fun x y => by
  rw [h, one_mul]

lemma IsSelfAdj.add {S T : Module.End k (ModelSpace k)} (hS : IsSelfAdj S) (hT : IsSelfAdj T) :
    IsSelfAdj (S + T) := by
  intro x y
  simp only [LinearMap.add_apply, pairB_add_left, pairB_add_right, hS x y, hT x y]

lemma isSelfAdj_crossA (a : kˣ) (m : ℕ) : IsSelfAdj (crossA a m : Module.End k (ModelSpace k)) := by
  unfold crossA cross eA
  exact (IsSelfAdj.one.smul _).add ((isSelfAdj_modelE _ m).smul _)

/-- The elementary crossings of a strand crossing a block, in the reversed order. -/
noncomputable def strandR (a : kˣ) (s : ℕ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | m + 1 => crossA a (s + m) * strandR a s m

lemma adj_strandT (a : kˣ) (s : ℕ) :
    ∀ m, Adj (strandT (a : k) (eA a) s m : Module.End k (ModelSpace k)) (strandR a s m) 1
  | 0 => by simpa [strandT, strandR] using Adj.one
  | m + 1 => by
    simpa [strandT, strandR] using (adj_strandT a s m).mul (isSelfAdj_crossA a (s + m)).adj

lemma bundleX_one_left (a : kˣ) (t : ℕ) :
    ∀ m, (bundleX (a : k) (eA a) t 1 m : Module.End k (ModelSpace k)) = strandR a t m
  | 0 => by simp [bundleX, strandR]
  | m + 1 => by simp [bundleX, strandR, strandT, bundleX_one_left a t m]

lemma bundleX_zero_left (a : kˣ) (t : ℕ) :
    ∀ m, (bundleX (a : k) (eA a) t 0 m : Module.End k (ModelSpace k)) = 1
  | 0 => by simp [bundleX]
  | m + 1 => by simp [bundleX, strandT, bundleX_zero_left a t m]

/-- The splitting of the crossed block, translated. -/
lemma bundleX_split_at (a : kˣ) (s x y c : ℕ) :
    (bundleX (a : k) (eA a) s (x + y) c : Module.End k (ModelSpace k)) =
      bundleX (a : k) (eA a) s x c * bundleX (a : k) (eA a) (s + x) y c := by
  have e := congrArg (sh s) (bundleX_split a x y c)
  rwa [sh_mul, sh_bundleX, sh_bundleX, sh_bundleX_add] at e

/-- **The transpose of a bundle crossing is the crossing of the exchanged blocks.** -/
theorem adj_bundleX (a : kˣ) (s m : ℕ) :
    ∀ n, Adj (bundleX (a : k) (eA a) s m n : Module.End k (ModelSpace k)) (bundleX (a : k) (eA a) s n m) 1
  | 0 => by simpa [bundleX, bundleX_zero_left] using Adj.one
  | n + 1 => by
    have h := (adj_strandT a (s + n) m).mul (adj_bundleX a s m n)
    rw [one_mul, ← bundleX_one_left, ← bundleX_split_at] at h
    simpa [bundleX] using h

/-- The translated vertex is the transpose of the translated dual vertex, up to `(-q)^f`. -/
theorem adj_sh_Vop (q : kˣ) (p x y f : ℕ) :
    Adj (sh p (Vop q x y f) : Module.End k (ModelSpace k)) (sh p (Wop q x y f)) ((-(q : k)) ^ f) := by
  intro u v
  unfold Vop Wop Qab
  simp only [sh_mul, sh_jwAt, sh_nestCup, sh_nestCap, Module.End.mul_apply]
  have hQ : IsSelfAdj (jwAt q (0 + p) x * jwAt q (x + p) y : Module.End k (ModelSpace k)) :=
    (isSelfAdj_jwAt q _ x).mul_comm (isSelfAdj_jwAt q _ y) (jwAt_comm_far q (by omega))
  have := hQ (nestCup q (x - f + p) f (jwAt q (0 + p) (x + y - 2 * f) u)) v
  simp only [Module.End.mul_apply] at this
  rw [this, pairB_nestCup, isSelfAdj_jwAt]

/-- The generators of the words of the 15j networks. -/
inductive Gen
  | cup (l i : ℕ)
  | cap (l i : ℕ)
  | V (p x y f : ℕ)
  | W (p x y f : ℕ)
  | X (s m n : ℕ)

namespace Gen

/-- The operator of a generator, at `q = a²`. -/
noncomputable def eval (a : kˣ) : Gen → Module.End k (ModelSpace k)
  | cup l i => nestCup (a ^ 2) l i
  | cap l i => nestCap (a ^ 2) l i
  | V p x y f => sh p (Vop (a ^ 2) x y f)
  | W p x y f => sh p (Wop (a ^ 2) x y f)
  | X s m n => bundleX (a : k) (eA a) s m n

/-- The reflection of a generator. -/
def refl : Gen → Gen
  | cup l i => cap l i
  | cap l i => cup l i
  | V p x y f => W p x y f
  | W p x y f => V p x y f
  | X s m n => X s n m

/-- Half the change of the number of strands. -/
def wt : Gen → ℤ
  | cup _ i => i
  | cap _ i => -i
  | V _ _ _ f => f
  | W _ _ _ f => -f
  | X _ _ _ => 0

end Gen

/-- The operator of a word (the first generator is applied last). -/
noncomputable def evalWord (a : kˣ) (L : List Gen) : Module.End k (ModelSpace k) := (L.map (Gen.eval a)).prod

/-- **The reflection of a word**: reversed, `nestCup ↔ nestCap`, `Vop ↔ Wop`, `bundleX s m n ↦ bundleX s n m`. -/
def wordRefl (L : List Gen) : List Gen := (L.map Gen.refl).reverse

/-- Half the change of the number of strands along a word. -/
def wordWt (L : List Gen) : ℤ := (L.map Gen.wt).sum

lemma neg_q_ne_zero (a : kˣ) : (-(((a ^ 2 : kˣ) : k))) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)

lemma Gen.adj (a : kˣ) (g : Gen) :
    Adj (g.eval (k := k) a) (g.refl.eval a) ((-(((a ^ 2 : kˣ) : k))) ^ g.wt) := by
  cases g with
  | cup l i =>
    simp only [Gen.eval, Gen.refl, Gen.wt, zpow_natCast]
    exact pairB_nestCup (k := k) (a ^ 2) l i
  | cap l i =>
    have h : Adj (nestCup (a ^ 2) l i : Module.End k (ModelSpace k)) (nestCap (a ^ 2) l i)
        ((-(((a ^ 2 : kˣ) : k))) ^ i) := pairB_nestCup (k := k) (a ^ 2) l i
    simp only [Gen.eval, Gen.refl, Gen.wt, zpow_neg, zpow_natCast]
    exact h.symm (pow_ne_zero _ (neg_q_ne_zero a))
  | V p x y f =>
    simp only [Gen.eval, Gen.refl, Gen.wt, zpow_natCast]
    exact adj_sh_Vop (k := k) (a ^ 2) p x y f
  | W p x y f =>
    simp only [Gen.eval, Gen.refl, Gen.wt, zpow_neg, zpow_natCast]
    exact (adj_sh_Vop (k := k) (a ^ 2) p x y f).symm (pow_ne_zero _ (neg_q_ne_zero a))
  | X s m n =>
    simp only [Gen.eval, Gen.refl, Gen.wt, zpow_zero]
    exact adj_bundleX (k := k) a s m n

/-- **The reflected word is the transpose of the word**, up to `(-q)^w`. -/
theorem adj_evalWord (a : kˣ) :
    ∀ L : List Gen, Adj (evalWord (k := k) a L) (evalWord a (wordRefl L)) ((-(((a ^ 2 : kˣ) : k))) ^ wordWt L)
  | [] => by simpa [evalWord, wordRefl, wordWt] using Adj.one
  | g :: L => by
    have h := (g.adj (k := k) a).mul (adj_evalWord a L)
    rw [← zpow_add₀ (neg_q_ne_zero a)] at h
    simpa [evalWord, wordRefl, wordWt, List.prod_append] using h

lemma pairB_vac (x : ModelSpace k) : pairB x (vac k) = x vacSeq := by
  rw [pairB_comm, vac, pairB_single_left, one_mul]

/-- **Reflection invariance of a closed word**: a word that keeps the number of strands has the closed value of its
reflection. -/
theorem closedVal_evalWord_refl (a : kˣ) {L : List Gen} (hL : wordWt L = 0) :
    closedVal (evalWord (k := k) a (wordRefl L)) = closedVal (evalWord (k := k) a L) := by
  simp only [closedVal]
  rw [← pairB_vac, ← pairB_vac, adj_evalWord a L (vac k) (vac k), hL, zpow_zero, one_mul, pairB_comm (vac k)]

/-- **Reflection invariance of a rainbow-closed word.** -/
theorem closedVal_rainbow_refl (a : kˣ) (e : ℕ) {L : List Gen} (hL : wordWt L = 0) :
    closedVal (nestCap (a ^ 2) 0 e * evalWord (k := k) a (wordRefl L) * nestCup (a ^ 2) 0 e) =
      closedVal (nestCap (a ^ 2) 0 e * evalWord (k := k) a L * nestCup (a ^ 2) 0 e) := by
  have h := closedVal_evalWord_refl (k := k) a (L := Gen.cap 0 e :: (L ++ [Gen.cup 0 e]))
    (by simp [wordWt, Gen.wt] at hL ⊢; omega)
  simpa [evalWord, wordRefl, Gen.refl, Gen.eval, List.prod_append, mul_assoc] using h

end Lightlike.TemperleyLieb
