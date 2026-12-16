import Lightlike.Engine.Bridges
import Lightlike.TemperleyLieb.CrossingRotate

/-!
# The crossing generator of the engine is the library's bundle crossing

Statement card `docs/cards/string-diagram-engine.md`, (f): the crossing generator `X ℓ m σ` evaluates to the bundle
crossing `bundleX` of the library, with the coefficient `a` for the sense `pos` and `a⁻¹` for `neg`
(`Gen.op_X`), and a crossing slice placed after the strands `X.take k` is the bundle crossing at the colour sum of
those strands (`Word.evalFrom_sl_X`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.Engine

variable {k : Type*} [Field k] {L : Type} [DecidableEq L] {S : Sig L}

/-- **The crossing generator is the bundle crossing** with the coefficient of its sense. -/
theorem Gen.op_X (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (ℓ m : L) (σ : Sense) :
    (Gen.X ℓ m σ : Gen L S).op a ν D = bundleX (σ.coef a) (eA a) 0 (ν ℓ) (ν m) := by
  cases σ <;> rfl

/-- **A crossing slice** placed after the strands `X.take k` is the bundle crossing at their colour sum. -/
theorem Word.evalFrom_sl_X (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (X : List L) (j : ℕ)
    (ℓ m : L) (σ : Sense) :
    Word.evalFrom a ν D X (sl j (Gen.X ℓ m σ : Gen L S)) =
      bundleX (σ.coef a) (eA a) (colSum ν (X.take j)) (ν ℓ) (ν m) := by
  simp only [sl, Word.evalFrom, one_mul, Gen.op_X]
  exact sh_bundleX_gen a _ _ _ _

end Lightlike.Engine
