import Lightlike.TuraevViro.ModelFlipCut
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TemperleyLieb.CrossingRotate

/-!
# The cut word at `1̂` as a word of generators

The cut word `net15jCut1RQ (a²) c J I` at `1̂` (`ModelFlipCut.lean`) is the evaluation of a list of generators
(`cut1RWord`, `net15jCut1RQ_eq_evalWordQ`), so that the reflection invariance of closed words
(`closedVal_evalWordQ_refl`) applies to it.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The generators of the cut word at `1̂`, in the order of the product. -/
def cut1RWord (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : List Gen :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  let n := f234 + f024
  let p1 := f024 + I 3 + f014 + I 0
  [Gen.cap 0 n, Gen.cap n f024, Gen.cap (n + f024) f124, Gen.cap (n + f024 + 2 * f124) f234,
    Gen.cap (n + f024 + f124) f014,
    Gen.V (n + f024) f124 f014 (arms f124 f014 (I 3)), Gen.V (n + f024 + I 3 + f014) f124 f234 (arms f124 f234 (I 0)),
    Gen.cup (n + p1) n,
    Gen.W (n + f024) f024 f012 (arms f024 f012 (I 3)), Gen.W (n + 2 * f024 + f012 + f014) f123 f134 (arms f123 f134 (I 0)),
    Gen.cup n f024,
    Gen.X (n + f012 + f014) f134 f123, Gen.X (n + f012 + f014 + f134) f034 f123,
    Gen.cap (n + f012 + f014 + f134 + f034) f013,
    Gen.V (n + f012) f014 f134 (arms f014 f134 (I 2)), Gen.V (n + f012 + I 2 + f034 + f013) f013 f123 (arms f013 f123 (I 4)),
    Gen.W (n + f012) f013 f034 (arms f013 f034 (I 2)),
    Gen.W (n + f012 + 2 * f013 + 2 * f034) f012 f023 (arms f012 f023 (I 4)),
    Gen.cup (n + f012 + f013) f034, Gen.cup (n + f012) f013, Gen.cup (n + 2 * f012) f023, Gen.cup n f012]

/-- **The cut word at `1̂` is the evaluation of its generators.** -/
theorem net15jCut1RQ_eq_evalWordQ (a : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15jCut1RQ (a ^ 2) c J I : Module.End k (ModelSpace k)) = evalWordQ a c (cut1RWord J I) := by
  simp only [net15jCut1RQ, cut1RWord, evalWordQ, List.map, List.prod_cons, List.prod_nil, mul_one, Gen.evalQ,
    mul_assoc]
  rfl

/-- A generator translated by `t` strands. -/
def genShift (t : ℕ) : Gen → Gen
  | Gen.cup l i => Gen.cup (l + t) i
  | Gen.cap l i => Gen.cap (l + t) i
  | Gen.V p x y f => Gen.V (p + t) x y f
  | Gen.W p x y f => Gen.W (p + t) x y f
  | Gen.X s m n => Gen.X (s + t) m n

lemma sh_bundleX_at (a : kˣ) (c : k) (t s m n : ℕ) :
    sh t (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) = bundleX c (eA a) (s + t) m n := by
  rw [← sh_bundleX_gen a c s m n, sh_sh, sh_bundleX_gen, add_comm t s]

lemma evalQ_shift (a : kˣ) (c : k) (t : ℕ) (g : Gen) :
    Gen.evalQ (k := k) a c (genShift t g) = sh t (Gen.evalQ a c g) := by
  cases g with
  | cup l i => simp only [genShift, Gen.evalQ, sh_nestCup]
  | cap l i => simp only [genShift, Gen.evalQ, sh_nestCap]
  | V p x y f => simp only [genShift, Gen.evalQ, sh_sh, add_comm t p]
  | W p x y f => simp only [genShift, Gen.evalQ, sh_sh, add_comm t p]
  | X s m n => simp only [genShift, Gen.evalQ, sh_bundleX_at]

/-- **A translated word is the translate of its evaluation.** -/
theorem evalWordQ_shift (a : kˣ) (c : k) (t : ℕ) : ∀ L : List Gen,
    evalWordQ (k := k) a c (L.map (genShift t)) = sh t (evalWordQ a c L)
  | [] => by simp [evalWordQ, sh_one]
  | g :: L => by
    have ih := evalWordQ_shift a c t L
    simp only [evalWordQ] at ih ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [evalQ_shift, ih, sh_mul]

end Lightlike.TV
