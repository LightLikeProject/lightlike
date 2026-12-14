import Lightlike.Engine.FreeRibbon
import Lightlike.TemperleyLieb.CrossingCup
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.RainbowCross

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

/-- The translation by no strands is the identity. -/
lemma sh_zero_left' (T : Module.End k (ModelSpace k)) : sh 0 T = T := by
  refine model_ext fun σ => ?_
  have h1 : pre 0 σ = id := by funext ρ j; simp [pre]
  have h2 : tl 0 σ = σ := by funext j; simp [tl]
  rw [sh_single, h1, h2, Finsupp.lmapDomain_id, one_smul]; rfl

/-- A crossing with any scalar lies in the subalgebra of the strands it touches. -/
theorem cross_mem_CSub (a : kˣ) (c : k) {m N : ℕ} (hm : m < N) : cross c (eA a) m ∈ CSub (a ^ 2) N := by
  unfold cross eA
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) (Subalgebra.smul_mem _ ?_ _)
  exact Algebra.subset_adjoin ⟨m, hm, rfl⟩

/-- A strand crossing with any scalar lies in the subalgebra of the strands it touches. -/
theorem strandT_mem_CSub (a : kˣ) (c : k) (s : ℕ) {N : ℕ} :
    ∀ n, s + n ≤ N → strandT c (eA a) s n ∈ CSub (a ^ 2) N
  | 0, _ => by simp [strandT]
  | n + 1, h => Subalgebra.mul_mem _ (strandT_mem_CSub a c s n (by omega)) (cross_mem_CSub a c (by omega))

/-- A bundle crossing with any scalar lies in the subalgebra of the strands it touches. -/
theorem bundleX_mem_CSub (a : kˣ) (c : k) (s m : ℕ) {N : ℕ} : ∀ n, s + m + n ≤ N + 1 → 0 < m →
    bundleX c (eA a) s m n ∈ CSub (a ^ 2) N
  | 0, _, _ => by simp [bundleX]
  | n + 1, h, hm => Subalgebra.mul_mem _ (strandT_mem_CSub a c (s + n) m (by omega))
      (bundleX_mem_CSub a c s m n (by omega) hm)

/-- **A bundle crossing with any scalar commutes with the operators translated beyond its strands** (main's
`bundleX_comm_sh` is the scalar `a`; the inverse crossing uses `a⁻¹` with the generators at `q = a²`). -/
theorem bundleX_comm_sh_any (a : kˣ) (c : k) (s m n : ℕ) {t : ℕ} (ht : s + m + n ≤ t)
    (Y : Module.End k (ModelSpace k)) :
    bundleX c (eA a) s m n * sh t Y = sh t Y * bundleX c (eA a) s m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · induction n with
    | zero => simp [bundleX]
    | succ n ih => simp only [bundleX, strandT, one_mul]; exact ih (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bundleX]
  exact CSub_comm_sh (a ^ 2) (N := s + m + n - 1) (by omega) (bundleX_mem_CSub a c s m n (by omega) hm) Y

/-- The colour sum of a cons. -/
lemma colSum_cons (ν : L → ℕ) (ℓ : L) (X : List L) : colSum ν (ℓ :: X) = ν ℓ + colSum ν X := by
  simp [colSum]

/-- **The projectors of the strands `X` are local** to their model strands. -/
theorem projOn_local (a : kˣ) (ν : L → ℕ) :
    ∀ X : List L, IsLocal (colSum ν X) (colSum ν X) (projOn (k := k) a ν X)
  | [] => fun Y => by simp [projOn, colSum]
  | ℓ :: X => fun Y => by
    rw [colSum_cons, projOn, mul_assoc, jwAt_comm_sh (a ^ 2) (u := 0) (by omega) Y, ← mul_assoc,
      ← sh_sh, ← sh_mul, projOn_local a ν X, sh_mul, sh_sh, mul_assoc]

/-- **The built-in generators are local** to their strands. -/
theorem Gen.op_local (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D)
    (g : Gen L S) : IsLocal (colSum ν g.src) (colSum ν g.tgt) (g.op a ν D) := by
  intro Y
  cases g with
  | cup ℓ =>
    simp only [Gen.src, Gen.tgt, Gen.op, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    rw [mul_assoc, nestCup_comm_sh (a ^ 2) (s := 0) (l := 0) le_rfl Y,
      show 0 + 2 * ν ℓ = ν ℓ + ν ℓ by ring, ← mul_assoc, jwAt_comm_sh (a ^ 2) (u := 0) (by omega) Y, mul_assoc]
  | cap ℓ =>
    simp only [Gen.src, Gen.tgt, Gen.op, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    have := nestCap_comm_sh (a ^ 2) (s := 0) (l := 0) le_rfl Y (ν ℓ)
    rwa [show 0 + 2 * ν ℓ = ν ℓ + ν ℓ by ring] at this
  | jw ℓ =>
    simp only [Gen.src, Gen.tgt, Gen.op, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    exact jwAt_comm_sh (a ^ 2) (u := 0) (by omega) Y
  | V x y e =>
    simp only [Gen.src, Gen.tgt, Gen.op, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have := Vop_comm_sh (a ^ 2) (a := ν x) (b := ν y) (e := (ν x + ν y - ν e) / 2) (by omega) (by omega) Y
      rwa [show ν x + ν y - 2 * ((ν x + ν y - ν e) / 2) = ν e by omega] at this
    · simp
  | W x y e =>
    simp only [Gen.src, Gen.tgt, Gen.op, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have := Wop_comm_sh (a ^ 2) (a := ν x) (b := ν y) (e := (ν x + ν y - ν e) / 2) (by omega) (by omega) Y
      rwa [show ν x + ν y - 2 * ((ν x + ν y - ν e) / 2) = ν e by omega] at this
    · simp
  | X ℓ m s =>
    simp only [Gen.src, Gen.tgt, colSum, List.map, List.sum_cons, List.sum_nil, add_zero]
    rw [show ν m + ν ℓ = ν ℓ + ν m by ring]
    cases s with
    | pos => exact bundleX_comm_sh_any a (a : k) 0 (ν ℓ) (ν m) (by omega) Y
    | neg => exact bundleX_comm_sh_any a ((a⁻¹ : kˣ) : k) 0 (ν ℓ) (ν m) (by omega) Y
  | tw ℓ s =>
    cases s <;> simp [Gen.op, Gen.src, Gen.tgt]
  | coupon c =>
    simp only [Gen.src, Gen.tgt, Gen.op]
    rw [mul_assoc, mul_assoc, projOn_local a ν _ Y, ← mul_assoc (D c), hD c Y, mul_assoc, ← mul_assoc,
      projOn_local a ν _ Y]
    simp only [mul_assoc]

/-- The colour sum of a concatenation. -/
lemma colSum_append (ν : L → ℕ) (X Y : List L) : colSum ν (X ++ Y) = colSum ν X + colSum ν Y := by
  simp [colSum]

/-- **The projectors of a concatenation**: those of the second part translated past the first. -/
theorem projOn_append (a : kˣ) (ν : L → ℕ) :
    ∀ X X' : List L, projOn (k := k) a ν (X ++ X') = sh (colSum ν X) (projOn a ν X') * projOn a ν X
  | [], X' => by simp [projOn, colSum, sh_zero_left']
  | ℓ :: X, X' => by
    rw [List.cons_append, projOn, projOn_append a ν X X', projOn, sh_mul, sh_sh, colSum_cons, mul_assoc]

/-- The strands after a typed word are its target. -/
lemma applyAll_of_typed : ∀ (w : Word L S) {X Y : List L}, Word.Typed w X Y → w.applyAll X = Y
  | [], X, Y, h => by unfold Word.Typed Word.cod at h; exact Option.some.inj h
  | s :: w, X, Y, h => by
    unfold Word.Typed Word.cod at h
    split_ifs at h
    exact applyAll_of_typed w h

/-- **A typed word is local**: its evaluation carries the translates past its source strands to the translates past
its target strands. -/
theorem evalFrom_local (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) :
    ∀ (w : Word L S) {X Y : List L}, Word.Typed w X Y →
      IsLocal (colSum ν X) (colSum ν Y) (Word.evalFrom a ν D X w)
  | [], X, Y, h => by
    unfold Word.Typed Word.cod at h
    cases Option.some.inj h
    intro Z; simp [Word.evalFrom]
  | s :: w, X, Y, h => by
    unfold Word.Typed Word.cod at h
    split_ifs at h with hfit
    intro Z
    have hX : X = X.take s.k ++ s.g.src ++ X.drop (s.k + s.g.src.length) := by
      conv_lhs => rw [← List.take_append_drop s.k X, ← List.take_append_drop s.g.src.length (X.drop s.k)]
      rw [hfit.2, List.drop_drop, List.append_assoc, Nat.add_comm]
    have hcX : colSum ν X = colSum ν (X.take s.k) + colSum ν s.g.src +
        colSum ν (X.drop (s.k + s.g.src.length)) := by
      conv_lhs => rw [hX]
      simp only [colSum_append]
    have hcA : colSum ν (s.apply X) = colSum ν (X.take s.k) + colSum ν s.g.tgt +
        colSum ν (X.drop (s.k + s.g.src.length)) := by
      simp only [Slice.apply, colSum_append]
    have hg : sh (colSum ν (X.take s.k)) (s.g.op a ν D) * sh (colSum ν X) Z =
        sh (colSum ν (s.apply X)) Z * sh (colSum ν (X.take s.k)) (s.g.op a ν D) := by
      rw [hcX, hcA, add_assoc, add_assoc, ← sh_sh _ (_ + _), ← sh_sh _ (colSum ν s.g.tgt + _), ← sh_sh (colSum ν s.g.src),
        ← sh_sh (colSum ν s.g.tgt), ← sh_mul, ← sh_mul, Gen.op_local a ν D hD]
    simp only [Word.evalFrom]
    rw [mul_assoc, hg, ← mul_assoc, evalFrom_local D hD w h Z, mul_assoc]

/-- **The evaluation of a tensor product of words**: the second word translated past the target of the first. -/
theorem eval_tensor_word (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) {X Y X' Y' : List L}
    {w w' : Word L S} (hw : Word.Typed w X Y) (hw' : Word.Typed w' X' Y') :
    Word.eval a ν D (X ++ X') (w ++ Word.shiftR Y.length w') =
      sh (colSum ν Y) (Word.eval a ν D X' w') * Word.eval a ν D X w := by
  have hwr : Word.Typed w (X ++ X') (Y ++ X') := FreeRibbon.cod_append_right hw X'
  simp only [Word.eval]
  rw [Word.evalFrom_append, applyAll_of_typed w hwr, Word.evalFrom_shiftR a ν D Y X' w' ⟨_, hw'⟩,
    Word.evalFrom_append_right a ν D X X' w ⟨_, hw⟩, projOn_append, sh_mul, ← mul_assoc, mul_assoc _ _ (sh _ _),
    evalFrom_local D hD w hw]
  simp only [mul_assoc]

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


/-- The evaluation of a class. -/
lemma evalM_mk {X Y : FreeRibbon k a L ν S} (x : TW L S X.as Y.as →₀ k) :
    evalM D hD hlev (show X ⟶ Y from Submodule.Quotient.mk x) = evalF (a := a) (ν := ν) D X.as Y.as x := rfl

/-- The evaluation is additive. -/
lemma evalM_add {X Y : FreeRibbon k a L ν S} (f g : X ⟶ Y) :
    evalM D hD hlev (f + g) = evalM D hD hlev f + evalM D hD hlev g := by
  induction f using Submodule.Quotient.induction_on with | H x =>
  induction g using Submodule.Quotient.induction_on with | H y =>
  exact map_add (evalF (a := a) (ν := ν) D X.as Y.as) x y

/-- The evaluation of a word. -/
theorem eval_ofWord {X Y : FreeRibbon k a L ν S} (w : Word L S) (h : Word.Typed w X.as Y.as) :
    evalM D hD hlev (FreeRibbon.ofWord w h : X ⟶ Y) = Word.eval a ν D X.as w := by
  change evalF D X.as Y.as (Finsupp.single ⟨w, h⟩ 1) = _
  simp [evalF]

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
  induction f using Submodule.Quotient.induction_on with | H x =>
  induction g using Submodule.Quotient.induction_on with | H y =>
  change evalF (a := a) (ν := ν) D (X.as ++ X'.as) (Y.as ++ Y'.as) (FreeRibbon.tensorF _ _ _ _ x y) =
    sh (colSum ν Y.as) (evalF (a := a) (ν := ν) D X'.as Y'.as y) * evalF (a := a) (ν := ν) D X.as Y.as x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add, mul_add]
  | single w c =>
    induction y using Finsupp.induction_linear with
    | zero => simp [sh_zero]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, sh_add, add_mul]
    | single w' c' =>
      rw [FreeRibbon.tensorF_single]
      simp only [evalF, Finsupp.linearCombination_single, sh_smul, smul_mul_smul_comm]
      rw [eval_tensor_word D hD w.2 w'.2, mul_comm c c']

/-- **A generator** evaluates to its model operator after the projectors of its source strands (`cup` to
`jwAt · nestCup`, `cap` to `nestCap`, `V` to `Vop`, `W` to `Wop`, `jw` to `jwAt`, a coupon to its sandwiched
operator). -/
theorem eval_gen (g : Gen L S) (h : Word.Typed (sl 0 g) g.src g.tgt) :
    evalM D hD hlev (FreeRibbon.ofWord (sl 0 g) h : (⟨g.src⟩ : FreeRibbon k a L ν S) ⟶ ⟨g.tgt⟩) =
      g.op a ν D * projOn a ν g.src := by
  rw [eval_ofWord]
  simp only [Word.eval, sl, Word.evalFrom, one_mul, List.take_zero, colSum, List.map_nil, List.sum_nil,
    sh_zero_left']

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
