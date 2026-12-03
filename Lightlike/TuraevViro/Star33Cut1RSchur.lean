import Lightlike.TuraevViro.ModelFlipCut
import Lightlike.TemperleyLieb.ReflectionQ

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

end Lightlike.TV
