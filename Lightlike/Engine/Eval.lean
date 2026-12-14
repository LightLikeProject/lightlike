import Lightlike.Engine.FreeRibbon
import Lightlike.TemperleyLieb.CrossingCup

/-!
# The evaluation of the free ribbon category into the Temperley–Lieb model

Statement card `docs/cards/string-diagram-engine.md`, (a)2. The evaluation of a typed word (`Word.eval`,
projected: `evalFrom X w · P_X`) extends linearly to combinations of words and is well defined on the quotient
(`FreeRibbon.eval_congr`: every rule instance is sound under its side condition, `Rule.sound`, and so is the mirror
relation, `mirror_sound`). It satisfies `eval_id` (the projectors of the strands), `eval_comp` (the operator product,
in the reverse order of the diagrammatic composition), `eval_tensor` (the product with `sh`), and agrees on each
generator with its model operator (`eval_gen`; the crossing is `bundleX`, `eval_X`).

**Hypotheses.**
* `hlev : ∀ ℓ, Level a (ν ℓ)`: the projectors of all strands exist (the card's level condition).
* `hD : ∀ c, CouponLocal ν (D c)`: a coupon acts on its own strands only (the strands to its right pass through),
  which the interchange rule `swap` needs for coupons. The built-in generators are local (`Gen.op_local`).
-/

open CategoryTheory MonoidalCategory Lightlike.TemperleyLieb

namespace Lightlike.Engine

universe u

variable {k : Type u} [Field k] {L : Type} [DecidableEq L] {S : Sig L} {a : kˣ} {ν : L → ℕ}

/-- **An operator local to the first `n` model strands**, taking them to `m` strands: the strands after them pass
through, `T * sh n Y = sh m Y * T` for every `Y`. -/
def IsLocal (n m : ℕ) (T : Module.End k (ModelSpace k)) : Prop :=
  ∀ Y : Module.End k (ModelSpace k), T * sh n Y = sh m Y * T

/-- A coupon's operator is local to its strands. -/
def CouponLocal (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) : Prop :=
  ∀ c, IsLocal (colSum ν (S.src c)) (colSum ν (S.tgt c)) (D c)

/-- **Why a non-admissible vertex evaluates to `0`.** Without the convention, the vertex `V x y e` with
`ν x = ν y = 0` and `ν e = 2` would act as `Vop q 0 0 ((0 + 0 - 2) / 2) = Vop q 0 0 0`, which is not local to its
two model strands: it is the identity, and a translate by two strands is not the operator itself. -/
theorem not_isLocal_Vop_inadmissible (q : kˣ) : ¬ IsLocal 2 0 (Vop q 0 0 ((0 + 0 - 2) / 2)) := by
  intro h
  have hV : Vop q 0 0 ((0 + 0 - 2) / 2) = (1 : Module.End k (ModelSpace k)) := by
    simp [Vop, Qab, nestCup, jwAt, jw_zero]
  rw [hV] at h
  let Y : Module.End k (ModelSpace k) := Finsupp.lmapDomain k k (fun σ : ℕ → Bool => Function.update σ 0 true)
  have e := congrArg (fun T : Module.End k (ModelSpace k) => T (Finsupp.single (fun _ => false) 1)) (h Y)
  simp only [one_mul, mul_one, sh_single, one_smul, Y, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at e
  have := congrFun ((Finsupp.single_left_inj one_ne_zero).1 e) 0
  simp [pre, tl] at this

/-- **The built-in generators are local** to their strands. -/
theorem Gen.op_local (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D)
    (g : Gen L S) : IsLocal (colSum ν g.src) (colSum ν g.tgt) (g.op a ν D) := by
  sorry

/-- **Local soundness of the rules**: on strands `X` where the left side and every word of the right side are typed
`X → Y`, the left side evaluates as the combination of the right side, under the rule's side condition. -/
theorem Rule.sound (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    (r : Rule L S) (hc : r.Cond a ν) (X Y : List L) (h : Word.Typed r.lhs X Y)
    (h' : ∀ p ∈ r.rhs a ν, Word.Typed p.2 X Y) :
    Word.eval a ν D X r.lhs = ((r.rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  sorry

/-- **Soundness of the mirror relation**: a closed word without coupons evaluates as its mirror image. -/
theorem mirror_sound (D : S.C → Module.End k (ModelSpace k)) (hlev : ∀ ℓ, Level a (ν ℓ)) (w w' : Word L S)
    (hw : Word.Typed w [] []) (hm : Word.mirrorFrom [] w = some w') :
    Word.eval a ν D [] w = Word.eval a ν D [] w' := by
  sorry

namespace FreeRibbon

/-- The evaluation of combinations of typed words. -/
noncomputable def evalF (D : S.C → Module.End k (ModelSpace k)) (X Y : List L) :
    (TW L S X Y →₀ k) →ₗ[k] Module.End k (ModelSpace k) :=
  Finsupp.linearCombination k fun w => Word.eval a ν D X w.1

/-- **The evaluation is well defined on the quotient**: it vanishes on the congruence. -/
theorem eval_congr (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    (X Y : List L) : relSub k a ν X Y ≤ LinearMap.ker (evalF (S := S) (a := a) (ν := ν) D X Y) := by
  sorry

/-- **The evaluation** of a morphism of `FreeRibbon` in the Temperley–Lieb model. -/
noncomputable def evalM (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    {X Y : FreeRibbon k a L ν S} (f : X ⟶ Y) : Module.End k (ModelSpace k) :=
  Quotient.lift (s := (relSub k a ν X.as Y.as).quotientRel) (fun x => evalF D X.as Y.as x)
    (fun x y hxy => by
      have h := eval_congr D hD hlev X.as Y.as ((Submodule.quotientRel_def _).1 hxy)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
      exact h)
    (show HomQ k a ν S X.as Y.as from f)

variable (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))

/-- The evaluation of a word. -/
theorem eval_ofWord {X Y : FreeRibbon k a L ν S} (w : Word L S) (h : Word.Typed w X.as Y.as) :
    evalM D hD hlev (FreeRibbon.ofWord w h : X ⟶ Y) = Word.eval a ν D X.as w := by
  sorry

/-- **The identity** evaluates to the projectors of its strands, not to `1`: this is the projected convention of
`Word.eval` (the zigzag rules make the identity word equal to a cup followed by a cap, whose value carries the
projector). -/
theorem eval_id (X : FreeRibbon k a L ν S) : evalM D hD hlev (𝟙 X) = projOn a ν X.as := by
  sorry

/-- **Composition** evaluates to the operator product, in the reverse (operator) order. -/
theorem eval_comp {X Y Z : FreeRibbon k a L ν S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    evalM D hD hlev (f ≫ g) = evalM D hD hlev g * evalM D hD hlev f := by
  sorry

/-- **The tensor product** evaluates to the product with the second factor translated past the strands of the
first factor's target. -/
theorem eval_tensor {X Y X' Y' : FreeRibbon k a L ν S} (f : X ⟶ Y) (g : X' ⟶ Y') :
    evalM D hD hlev (f ⊗ₘ g) = sh (colSum ν Y.as) (evalM D hD hlev g) * evalM D hD hlev f := by
  sorry

/-- **A generator** evaluates to its model operator after the projectors of its source strands (`cup` to
`jwAt · nestCup`, `cap` to `nestCap`, `V` to `Vop`, `W` to `Wop`, `jw` to `jwAt`, a coupon to its sandwiched
operator). -/
theorem eval_gen (g : Gen L S) (h : Word.Typed (sl 0 g) g.src g.tgt) :
    evalM D hD hlev (FreeRibbon.ofWord (sl 0 g) h : (⟨g.src⟩ : FreeRibbon k a L ν S) ⟶ ⟨g.tgt⟩) =
      g.op a ν D * projOn a ν g.src := by
  sorry

/-- **The crossing** evaluates to the bundle crossing `bundleX` (after the projectors); stated where the braiding
exists (`FreeRibbon.Good`, no coupons). For any signature, `eval_gen` gives the same value for the generator
`X ℓ m pos`. -/
theorem eval_X [IsEmpty S.C] [FreeRibbon.Good a ν] (ℓ m : L) :
    evalM D hD hlev (β_ (FreeRibbon.strand ℓ) (FreeRibbon.strand m : FreeRibbon k a L ν S)).hom =
      bundleX (a : k) (eA a) 0 (ν ℓ) (ν m) * projOn a ν [ℓ, m] := by
  sorry

/-- **The cup** (coevaluation of the self-duality of `[ℓ]`) evaluates to `jwAt · nestCup`. -/
theorem eval_cup [FreeRibbon.Rigid a ν] (ℓ : L) :
    evalM D hD hlev (η_ (FreeRibbon.strand ℓ) (FreeRibbon.strand ℓ : FreeRibbon k a L ν S)) =
      jwAt (a ^ 2) 0 (ν ℓ) * nestCup (a ^ 2) 0 (ν ℓ) := by
  sorry

/-- **The cap** (evaluation of the self-duality of `[ℓ]`) evaluates to `nestCap` after the projectors. -/
theorem eval_cap [FreeRibbon.Rigid a ν] (ℓ : L) :
    evalM D hD hlev (ε_ (FreeRibbon.strand ℓ) (FreeRibbon.strand ℓ : FreeRibbon k a L ν S)) =
      nestCap (a ^ 2) 0 (ν ℓ) * projOn a ν [ℓ, ℓ] := by
  sorry

end FreeRibbon

end Lightlike.Engine
