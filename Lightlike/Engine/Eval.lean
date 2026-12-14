import Lightlike.Engine.FreeRibbon
import Lightlike.TemperleyLieb.CrossingCup
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.TemperleyLieb.BandBoxSymm
import Lightlike.TemperleyLieb.CrossingPushPlanar
import Lightlike.TemperleyLieb.WordMembership
import Lightlike.TemperleyLieb.Closed
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TemperleyLieb.CrossingCapMoving
import Lightlike.TemperleyLieb.CrossingRotateCap
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TemperleyLieb.Twist
import Lightlike.TemperleyLieb.Slide
import Lightlike.TemperleyLieb.FusionIdentity
import Lightlike.TemperleyLieb.Kappa
import Lightlike.TemperleyLieb.ChannelFusion
import Lightlike.TemperleyLieb.Contraction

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
  simp [pre] at this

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

omit [DecidableEq L] in
/-- The colour sum of a cons. -/
lemma colSum_cons (ν : L → ℕ) (ℓ : L) (X : List L) : colSum ν (ℓ :: X) = ν ℓ + colSum ν X := by
  simp [colSum]

omit [DecidableEq L] in
/-- **The projectors of the strands `X` are local** to their model strands. -/
theorem projOn_local (a : kˣ) (ν : L → ℕ) :
    ∀ X : List L, IsLocal (colSum ν X) (colSum ν X) (projOn (k := k) a ν X)
  | [] => fun Y => by simp [projOn, colSum]
  | ℓ :: X => fun Y => by
    rw [colSum_cons, projOn, mul_assoc, jwAt_comm_sh (a ^ 2) (u := 0) (by omega) Y, ← mul_assoc,
      ← sh_sh, ← sh_mul, projOn_local a ν X, sh_mul, sh_sh, mul_assoc]

omit [DecidableEq L] in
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

omit [DecidableEq L] in
/-- The projector of one strand. -/
lemma projOn_single (a : kˣ) (ν : L → ℕ) (ℓ : L) : projOn (k := k) a ν [ℓ] = jwAt (a ^ 2) 0 (ν ℓ) := by
  simp [projOn, sh_one]

omit [DecidableEq L] in
/-- The projectors of two strands. -/
lemma projOn_pair (a : kˣ) (ν : L → ℕ) (ℓ m : L) :
    projOn (k := k) a ν [ℓ, m] = jwAt (a ^ 2) (ν ℓ) (ν m) * jwAt (a ^ 2) 0 (ν ℓ) := by
  rw [projOn, projOn_single, sh_jwAt, Nat.zero_add]

/-- The level of a strand gives the projector of its band. -/
lemma jwAt_idem_of_level {a : kˣ} {n : ℕ} (h : Level a n) :
    jwAt (a ^ 2) 0 n * jwAt (a ^ 2) 0 n = (jwAt (a ^ 2) 0 n : Module.End k (ModelSpace k)) :=
  jwAt_idem (a ^ 2) le_rfl h

omit [DecidableEq L] in
/-- **The projectors of the strands are idempotent** (at the level of every strand). -/
theorem projOn_idem (a : kˣ) (ν : L → ℕ) (hlev : ∀ ℓ, Level a (ν ℓ)) :
    ∀ X : List L, projOn (k := k) a ν X * projOn a ν X = projOn a ν X
  | [] => by simp [projOn]
  | ℓ :: X => by
    have hc := jwAt_comm_sh (a ^ 2) (u := 0) (n := ν ℓ) (s := ν ℓ) (by omega) (projOn (k := k) a ν X)
    calc projOn (k := k) a ν (ℓ :: X) * projOn a ν (ℓ :: X)
        = sh (ν ℓ) (projOn a ν X) * (jwAt (a ^ 2) 0 (ν ℓ) * sh (ν ℓ) (projOn a ν X)) * jwAt (a ^ 2) 0 (ν ℓ) := by
          simp only [projOn, mul_assoc]
      _ = sh (ν ℓ) (projOn a ν X * projOn a ν X) * (jwAt (a ^ 2) 0 (ν ℓ) * jwAt (a ^ 2) 0 (ν ℓ)) := by
          rw [hc, sh_mul]; simp only [mul_assoc]
      _ = projOn a ν (ℓ :: X) := by rw [projOn_idem a ν hlev X, jwAt_idem_of_level (hlev ℓ), projOn]


omit [DecidableEq L] in
/-- **A bundle crossing carries the projectors of its source to those of its target** (either scalar `c` whose
crossing is a Temperley–Lieb crossing for the model generators). -/
lemma bundleX_projOn (a : kˣ) (ν : L → ℕ) (c : k) (hc : c ≠ 0) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (ℓ m : L) : bundleX c (eA a) 0 (ν ℓ) (ν m) * projOn a ν [ℓ, m] =
      projOn a ν [m, ℓ] * bundleX c (eA a) 0 (ν ℓ) (ν m) := by
  have hR : bundleX c (eA a) 0 (ν ℓ) (ν m) * jwAt (a ^ 2) (ν ℓ) (ν m) =
      jwAt (a ^ 2) 0 (ν m) * bundleX c (eA a) 0 (ν ℓ) (ν m) := by
    simpa [jwAt, eA] using bundleX_jw_right hc hTL (loopVal (a ^ 2)) 0 (ν ℓ) (ν m)
  have hL : bundleX c (eA a) 0 (ν ℓ) (ν m) * jwAt (a ^ 2) 0 (ν ℓ) =
      jwAt (a ^ 2) (ν m) (ν ℓ) * bundleX c (eA a) 0 (ν ℓ) (ν m) := by
    simpa [jwAt, eA] using bundleX_jw_left hc hTL (loopVal (a ^ 2)) 0 (ν ℓ) (ν m)
  rw [projOn_pair, projOn_pair, ← mul_assoc, hR, mul_assoc, hL, ← mul_assoc,
    jwAt_comm_far (a ^ 2) (s := 0) (n := ν m) (by omega)]

omit [DecidableEq L] in
/-- **A generator absorbs the projectors of its target** after those of its source. -/
theorem Gen.op_absorb (a : kˣ) (ν : L → ℕ) (D : S.C → Module.End k (ModelSpace k)) (hlev : ∀ ℓ, Level a (ν ℓ))
    (g : Gen L S) : projOn a ν g.tgt * (g.op a ν D * projOn a ν g.src) = g.op a ν D * projOn a ν g.src := by
  cases g with
  | cup ℓ =>
    simp only [Gen.src, Gen.tgt, Gen.op, projOn_pair, projOn, mul_one]
    have hs := jwAt_mul_nestCup_slide (a ^ 2) (l := 0) (i := ν ℓ) (m := ν ℓ) le_rfl (hlev ℓ)
    rw [Nat.zero_add, Nat.sub_self] at hs
    rw [mul_assoc, ← mul_assoc (jwAt _ 0 _) (jwAt _ 0 _), jwAt_idem_of_level (hlev ℓ),
      ← mul_assoc, ← jwAt_comm_far (a ^ 2) (s := 0) (n := ν ℓ) (s' := ν ℓ) (n' := ν ℓ) (by omega), mul_assoc, hs,
      ← mul_assoc, jwAt_idem_of_level (hlev ℓ)]
  | cap ℓ => simp [Gen.tgt, projOn]
  | jw ℓ =>
    simp only [Gen.src, Gen.tgt, Gen.op, projOn_single]
    rw [jwAt_idem_of_level (hlev ℓ), jwAt_idem_of_level (hlev ℓ)]
  | V x y e =>
    simp only [Gen.src, Gen.tgt, Gen.op, projOn_pair]
    split_ifs with h
    · unfold Vop
      have hQ := Qab_idem (a ^ 2) (ν x) (ν y) (fun j hj => by
        rcases le_total (ν x) (ν y) with hxy | hxy
        · exact hlev y j (by rw [max_eq_right hxy] at hj; exact hj)
        · exact hlev x j (by rw [max_eq_left hxy] at hj; exact hj))
      have hP : jwAt (a ^ 2) (ν x) (ν y) * jwAt (a ^ 2) 0 (ν x) = (Qab (a ^ 2) (ν x) (ν y) :
          Module.End k (ModelSpace k)) := by
        rw [Qab, jwAt_comm_far (a ^ 2) (s := 0) (n := ν x) (by omega)]
      rw [hP]
      simp only [← mul_assoc]
      rw [hQ]
    · simp
  | W x y e =>
    simp only [Gen.src, Gen.tgt, Gen.op, projOn_single]
    split_ifs with h
    · unfold Wop
      obtain ⟨h1, h2, h3, h4⟩ := h
      rw [show ν x + ν y - 2 * ((ν x + ν y - ν e) / 2) = ν e by omega]
      simp only [← mul_assoc]
      rw [jwAt_idem_of_level (hlev e)]
    · simp
  | X ℓ m s =>
    have key : ∀ (c : k), c ≠ 0 → IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a) →
        projOn a ν [m, ℓ] * (bundleX c (eA a) 0 (ν ℓ) (ν m) * projOn a ν [ℓ, m]) =
          bundleX c (eA a) 0 (ν ℓ) (ν m) * projOn a ν [ℓ, m] := by
      intro c hc hTL
      rw [bundleX_projOn a ν c hc hTL, ← mul_assoc, projOn_idem a ν hlev]
    cases s with
    | pos => exact key (a : k) a.ne_zero (isTL_eA a)
    | neg =>
      refine key ((a⁻¹ : kˣ) : k) (a⁻¹).ne_zero ?_
      rw [Units.val_inv_eq_inv_val]; exact isTL_eA_inv a
  | tw ℓ s =>
    cases s <;>
    · simp only [Gen.src, Gen.tgt, Gen.op, projOn_single, smul_mul_assoc, one_mul, mul_smul_comm]
      rw [jwAt_idem_of_level (hlev ℓ)]
  | coupon c =>
    simp only [Gen.src, Gen.tgt, Gen.op]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, projOn_idem a ν hlev, mul_assoc _ (projOn a ν _) (projOn a ν _),
      projOn_idem a ν hlev]

omit [DecidableEq L] in
/-- The colour sum of a concatenation. -/
lemma colSum_append (ν : L → ℕ) (X Y : List L) : colSum ν (X ++ Y) = colSum ν X + colSum ν Y := by
  simp [colSum]

omit [DecidableEq L] in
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

omit [DecidableEq L] in
/-- **Absorption at a slice** (in split form): a generator placed after the strands `A`, with the strands `B` after
it, absorbs the projectors of its target strands after those of its source strands. -/
theorem absorb_split (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    (A B : List L) (g : Gen L S) :
    projOn a ν (A ++ (g.tgt ++ B)) * (sh (colSum ν A) (g.op a ν D) * projOn a ν (A ++ (g.src ++ B))) =
      sh (colSum ν A) (g.op a ν D) * projOn a ν (A ++ (g.src ++ B)) := by
  rw [projOn_append a ν A, projOn_append a ν A, projOn_append a ν g.tgt, projOn_append a ν g.src]
  have e1 : sh (colSum ν A) (g.op a ν D) * (sh (colSum ν A) (sh (colSum ν g.src) (projOn a ν B) *
      projOn a ν g.src) * projOn a ν A) = sh (colSum ν A) (sh (colSum ν g.tgt) (projOn a ν B) *
      (g.op a ν D * projOn a ν g.src)) * projOn a ν A := by
    rw [← mul_assoc, ← sh_mul, ← mul_assoc, Gen.op_local a ν D hD, mul_assoc]
  rw [e1, mul_assoc, ← mul_assoc (projOn a ν A), projOn_local a ν A, mul_assoc, projOn_idem a ν hlev A,
    ← mul_assoc, ← sh_mul]
  congr 2
  rw [mul_assoc, ← mul_assoc (projOn a ν g.tgt), projOn_local a ν g.tgt, mul_assoc, Gen.op_absorb a ν D hlev,
    ← mul_assoc, ← sh_mul, projOn_idem a ν hlev B]

omit [DecidableEq L] in
/-- A slice that fits splits its strands into those before it, its source and those after it. -/
lemma slice_split {s : Slice L S} {X : List L}
    (hfit : s.k + s.g.src.length ≤ X.length ∧ (X.drop s.k).take s.g.src.length = s.g.src) :
    X = X.take s.k ++ (s.g.src ++ X.drop (s.k + s.g.src.length)) := by
  conv_lhs => rw [← List.take_append_drop s.k X, ← List.take_append_drop s.g.src.length (X.drop s.k)]
  rw [hfit.2, List.drop_drop, Nat.add_comm]

/-- **A typed word absorbs the projectors of its target** after those of its source. -/
theorem evalFrom_absorb (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D)
    (hlev : ∀ ℓ, Level a (ν ℓ)) :
    ∀ (w : Word L S) {X Y : List L}, Word.Typed w X Y →
      projOn a ν Y * (Word.evalFrom a ν D X w * projOn a ν X) = Word.evalFrom a ν D X w * projOn a ν X
  | [], X, Y, h => by
    unfold Word.Typed Word.cod at h
    cases Option.some.inj h
    simp [Word.evalFrom, projOn_idem a ν hlev]
  | s :: w, X, Y, h => by
    unfold Word.Typed Word.cod at h
    split_ifs at h with hfit
    have hs : projOn a ν (s.apply X) * (sh (colSum ν (X.take s.k)) (s.g.op a ν D) * projOn a ν X) =
        sh (colSum ν (X.take s.k)) (s.g.op a ν D) * projOn a ν X := by
      have := absorb_split D hD hlev (X.take s.k) (X.drop (s.k + s.g.src.length)) s.g
      rwa [← slice_split hfit, show X.take s.k ++ (s.g.tgt ++ X.drop (s.k + s.g.src.length)) = s.apply X by
        simp [Slice.apply, List.append_assoc]] at this
    simp only [Word.evalFrom]
    rw [mul_assoc, ← hs]
    simp only [← mul_assoc]
    rw [mul_assoc (projOn a ν Y) _ (projOn a ν (s.apply X)), evalFrom_absorb D hD hlev w h]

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

/-- **The evaluation of a composite of words** is the operator product, in the reverse order. -/
theorem eval_comp_word (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    {X Y Z : List L} {w w' : Word L S} (hw : Word.Typed w X Y) (_hw' : Word.Typed w' Y Z) :
    Word.eval a ν D X (w ++ w') = Word.eval a ν D Y w' * Word.eval a ν D X w := by
  simp only [Word.eval]
  rw [Word.evalFrom_append, applyAll_of_typed w hw, mul_assoc, mul_assoc, evalFrom_absorb D hD hlev w hw]

/-- **Strands to the right pass a typed word**: on `A ++ R`, a word typed `A → B` evaluates as on `A`, with the
projectors of `R` translated past `B`. -/
theorem eval_split (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) {w : Word L S} {A B : List L}
    (hw : Word.Typed w A B) (R : List L) :
    Word.eval a ν D (A ++ R) w = sh (colSum ν B) (projOn a ν R) * Word.eval a ν D A w := by
  simp only [Word.eval]
  rw [Word.evalFrom_append_right a ν D A R w ⟨_, hw⟩, projOn_append, ← mul_assoc, evalFrom_local D hD w hw,
    mul_assoc]

omit [DecidableEq L] in
/-- Soundness of `twEig`: a twist is its eigenvalue. -/
theorem Rule.sound_twEig (D : S.C → Module.End k (ModelSpace k)) (ℓ : L) (s : Sense) (X : List L) :
    Word.eval a ν D X (Rule.lhs (.twEig ℓ s : Rule L S)) =
      (((Rule.twEig ℓ s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  cases s <;> simp [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, colSum, sh_zero_left', Gen.op]

/-- Soundness of `jwAbs`: a projector on a strand is absorbed by the strand's projector. -/
theorem Rule.sound_jwAbs (D : S.C → Module.End k (ModelSpace k)) (ℓ : L) (hc : Level a (ν ℓ)) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.jwAbs ℓ : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.jwAbs ℓ : Rule L S)) =
      (((Rule.jwAbs ℓ : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, -⟩ := h
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, colSum, List.take_zero, List.map_nil, List.sum_nil,
    sh_zero_left', Gen.op, projOn, one_mul, List.map_cons, List.sum_cons, add_zero, one_smul]
  rw [← mul_assoc, jwAt_comm_sh (a ^ 2) (u := 0) (n := ν x0) (s := ν x0) (by omega), mul_assoc,
    jwAt_idem_of_level hc]

/-- Soundness of `zig`: the zigzag with the cup on the right is the strand. -/
theorem Rule.sound_zig (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (ℓ : L) (hc : Level a (ν ℓ))
    (X Y : List L) (h : Word.Typed (Rule.lhs (.zig ℓ : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.zig ℓ : Rule L S)) =
      (((Rule.zig ℓ : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, -⟩ := h
  have hl : Word.Typed (Rule.lhs (.zig x0 : Rule L S)) [x0] [x0] := by
    simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply]
  simp only [Rule.rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
  rw [show x0 :: R = [x0] ++ R from rfl, eval_split D hD hl, eval_split D hD (FreeRibbon.typed_nil [x0])]
  congr 1
  simp only [Rule.lhs, Word.eval, Word.evalFrom, sl, projOn]
  simp [Word.evalFrom, Slice.apply, colSum, Gen.op, Gen.src, Gen.tgt, sh_one, sh_zero_left', sh_mul, sh_jwAt,
    sh_nestCup]
  have hb := nestCap_jwAt_nestCup_bend_right (k := k) (a ^ 2) 0 (ν x0) hc
  simp only [zero_add] at hb
  rw [← mul_assoc, hb, jwAt_idem_of_level hc]

/-- Soundness of `zag`: the zigzag with the cup on the left is the strand. -/
theorem Rule.sound_zag (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (ℓ : L) (hc : Level a (ν ℓ))
    (X Y : List L) (h : Word.Typed (Rule.lhs (.zag ℓ : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.zag ℓ : Rule L S)) =
      (((Rule.zag ℓ : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, -⟩ := h
  have hl : Word.Typed (Rule.lhs (.zag x0 : Rule L S)) [x0] [x0] := by
    simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply]
  simp only [Rule.rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
  rw [show x0 :: R = [x0] ++ R from rfl, eval_split D hD hl, eval_split D hD (FreeRibbon.typed_nil [x0])]
  congr 1
  simp only [Rule.lhs, Word.eval, Word.evalFrom, sl, projOn]
  simp [Word.evalFrom, Slice.apply, colSum, Gen.op, Gen.src, Gen.tgt, sh_one, sh_zero_left', sh_mul, sh_jwAt]
  rw [← mul_assoc, ← jwAt_comm_sh (a ^ 2) (u := 0) (n := ν x0) (s := ν x0) (by omega), sh_nestCap]
  simp only [mul_assoc]
  rw [← mul_assoc (nestCap _ _ _), nestCap_shift_mul_nestCup, one_mul, jwAt_idem_of_level hc]

/-- **The subalgebra on no strands is the scalars** (as `eq_smul_of_mem_CSub_zero` of
`TuraevViro/FreeLoop.lean`, repeated here to keep the engine free of the Turaev–Viro imports). -/
theorem eq_smul_of_mem_CSub_zero' (q : kˣ) {X : Module.End k (ModelSpace k)} (hX : X ∈ CSub q 0) :
    X = closedVal X • 1 := by
  have he : {x : Module.End k (ModelSpace k) | ∃ j < 0, x = modelE q j} = ∅ := by
    ext x; simp
  simp only [CSub, tlSub, he, Algebra.adjoin_empty] at hX
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hX
  rw [Algebra.algebraMap_eq_smul_one, closedVal_smul, closedVal_one, mul_one]

/-- **A closed loop of a band carrying its projector** is the quantum dimension `Δ_n`. -/
theorem closed_loop (q : kˣ) (n : ℕ) (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    nestCap q 0 n * jwAt q 0 n * nestCup q 0 n = chebD (loopVal q) n • (1 : Module.End k (ModelSpace k)) := by
  have hW : IsTLWord q 0 0 (nestCap q 0 n * jwAt q 0 n * nestCup q 0 n : Module.End k (ModelSpace k)) :=
    ((isTLWord_nestCap q (l := 0) (m := 0) le_rfl n).mul
      (isTLWord_jwAt q (s := 0) (n := n) (m := 0 + 2 * n) (by omega))).mul
      (isTLWord_nestCup q (l := 0) (m := 0) le_rfl n)
  rw [eq_smul_of_mem_CSub_zero' q hW.mem_CSub, closedVal_trace_jw q n hd n le_rfl]

omit [DecidableEq L] in
/-- Soundness of `loop`: a closed loop is the quantum dimension of its colour. -/
theorem Rule.sound_loop (D : S.C → Module.End k (ModelSpace k)) (ℓ : L) (hc : Level a (ν ℓ)) (X : List L) :
    Word.eval a ν D X (Rule.lhs (.loop ℓ : Rule L S)) =
      (((Rule.loop ℓ : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, List.cons_append, List.nil_append, List.take_zero,
    colSum, List.map_nil, List.sum_nil, sh_zero_left', Gen.op, List.map_cons, List.sum_cons, add_zero, one_mul]
  rw [← mul_assoc, closed_loop (a ^ 2) (ν ℓ) hc, smul_mul_assoc, one_mul]

/-- Soundness of `swap`: generators on disjoint strands commute, by locality. -/
theorem Rule.sound_swap (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (g₁ g₂ : Gen L S) (d : ℕ)
    (X Y : List L) (h : Word.Typed (Rule.lhs (.swap g₁ g₂ d : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.swap g₁ g₂ d : Rule L S)) =
      (((Rule.swap g₁ g₂ d : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  unfold Word.Typed Rule.lhs sl at h
  simp only [List.cons_append, List.nil_append, Word.cod] at h
  split_ifs at h with h1
  have hX : X.take g₁.src.length = g₁.src := by simpa using h1.2
  set M := (X.drop g₁.src.length).take d with hM
  have c1 : colSum ν ((Slice.apply ⟨0, g₁⟩ X).take (g₁.tgt.length + d)) = colSum ν g₁.tgt + colSum ν M := by
    simp only [Slice.apply, List.take_zero, List.nil_append, zero_add, List.take_length_add_append, colSum_append]
    rfl
  have c2 : colSum ν (X.take (g₁.src.length + d)) = colSum ν g₁.src + colSum ν M := by
    rw [List.take_add, hX, colSum_append]
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, List.cons_append, List.nil_append, List.take_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
  rw [c1, c2, show colSum ν ([] : List L) = 0 from rfl, sh_zero_left', one_mul, one_mul]
  have hl := Gen.op_local a ν D hD g₁ (sh (colSum ν M) (g₂.op a ν D))
  rw [sh_sh, sh_sh] at hl
  rw [hl]

/-- As main's `bundleX_inv_one_mul_strandT`, for any crossing scalar `c` of the model generators. -/
lemma bundleX_inv_one_mul_strandT_gen (a : kˣ) (c : k) (hc : c ≠ 0) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (t : ℕ) : ∀ m, bundleX c⁻¹ (eA a) t 1 m * strandT c (eA a) t m = 1
  | 0 => by simp [bundleX, strandT]
  | m + 1 => by
    have hinv : cross c⁻¹ (eA a) (t + m) * cross c (eA a) (t + m) = 1 := by
      have := crossInv_mul_cross (a := c) hc hTL (t + m)
      simpa [crossInv, cross, inv_inv] using this
    simp only [bundleX, strandT, one_mul]
    rw [show t + m + 0 = t + m by ring, mul_assoc, ← mul_assoc (bundleX _ _ _ _ _),
      bundleX_inv_one_mul_strandT_gen a c hc hTL t m, one_mul, hinv]

/-- **The inverse bundle crossing undoes the bundle crossing**, for any crossing scalar `c` of the model generators
(main's `bundleX_inv_mul` is `c = a`; the scalar `a⁻¹` gives the other order). -/
theorem bundleX_inv_mul_gen (a : kˣ) (c : k) (hc : c ≠ 0) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (s m : ℕ) : ∀ b, bundleX c⁻¹ (eA a) s b m * bundleX c (eA a) s m b = 1
  | 0 => by simp [bundleX, bundleX_zero_block_gen]
  | b + 1 => by
    have hTL' : IsTL (-(c⁻¹ ^ 2 + c⁻¹⁻¹ ^ 2)) (eA (k := k) a) := by simpa [inv_inv, add_comm] using hTL
    rw [bundleX_split_last hTL' s b m, bundleX]
    calc bundleX c⁻¹ (eA a) s b m * bundleX c⁻¹ (eA a) (s + b) 1 m *
          (strandT c (eA a) (s + b) m * bundleX c (eA a) s m b)
        = bundleX c⁻¹ (eA a) s b m * (bundleX c⁻¹ (eA a) (s + b) 1 m *
            strandT c (eA a) (s + b) m) * bundleX c (eA a) s m b := by simp only [mul_assoc]
      _ = 1 := by rw [bundleX_inv_one_mul_strandT_gen a c hc hTL, mul_one, bundleX_inv_mul_gen a c hc hTL s m b]

omit [DecidableEq L] in
/-- Soundness of `R2`: a crossing followed by the inverse crossing is the identity. -/
theorem Rule.sound_R2 (D : S.C → Module.End k (ModelSpace k)) (ℓ m : L) (s : Sense) (X : List L) :
    Word.eval a ν D X (Rule.lhs (.R2 ℓ m s : Rule L S)) =
      (((Rule.R2 ℓ m s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, List.cons_append, List.nil_append, List.take_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul, one_mul]
  rw [show colSum ν ([] : List L) = 0 from rfl, sh_zero_left', sh_zero_left']
  cases s with
  | pos =>
    simp only [Sense.neg', Gen.op]
    rw [Units.val_inv_eq_inv_val, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl]
    rw [bundleX_inv_mul_gen a (a : k) a.ne_zero (isTL_eA a), one_mul]
  | neg =>
    simp only [Sense.neg', Gen.op]
    rw [Units.val_inv_eq_inv_val, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl]
    have := bundleX_inv_mul_gen a ((a : k)⁻¹) (inv_ne_zero a.ne_zero) (isTL_eA_inv a) 0 (ν ℓ) (ν m)
    rw [inv_inv] at this
    rw [this, one_mul]

omit [DecidableEq L] in
/-- The projector of the first strand is absorbed by the projectors of the strands. -/
lemma jwAt_mul_projOn_cons (hlev : ∀ ℓ, Level a (ν ℓ)) (m : L) (B : List L) :
    jwAt (a ^ 2) 0 (ν m) * projOn a ν (m :: B) = projOn (k := k) a ν (m :: B) := by
  simp only [projOn]
  rw [← mul_assoc, jwAt_comm_sh (a ^ 2) (u := 0) (n := ν m) (s := ν m) (by omega), mul_assoc,
    jwAt_idem_of_level (hlev m)]

/-- **A projector slice evaluates as the projectors of its strands**: it is absorbed by them. -/
theorem eval_jw_slice (D : S.C → Module.End k (ModelSpace k)) (hlev : ∀ ℓ, Level a (ν ℓ)) (j : ℕ) (m : L)
    {X Y : List L} (h : Word.Typed (sl j (Gen.jw m) : Word L S) X Y) :
    Word.eval a ν D X (sl j (Gen.jw m)) = projOn a ν X := by
  simp only [Word.Typed, sl] at h
  unfold Word.cod at h
  split_ifs at h with hfit
  have e := congrArg (projOn (k := k) a ν) (slice_split hfit)
  simp only [Word.eval, Word.evalFrom, sl, one_mul, Gen.op]
  simp only [Gen.src, List.length_singleton] at e
  rw [e, projOn_append, ← mul_assoc, ← sh_mul]
  exact congrArg (· * projOn a ν (X.take j)) (congrArg (sh _) (jwAt_mul_projOn_cons hlev m _))

/-- Soundness of `natJw`: a projector passes a crossing; under the projected evaluation both sides are the crossing
with the projectors of its strands. -/
theorem Rule.sound_natJw (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    (ℓ m : L) (s : Sense) (X Y : List L) (h : Word.Typed (Rule.lhs (.natJw ℓ m s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natJw ℓ m s : Rule L S)) =
      (((Rule.natJw ℓ m s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, R⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, rfl, -⟩ := h
  have h1 : Word.Typed (sl 1 (Gen.jw x1) : Word L S) (x0 :: x1 :: R) (x0 :: x1 :: R) := by
    simp [Word.Typed, Word.cod, sl, Gen.src, Gen.tgt, Slice.apply]
  have h2 : Word.Typed (sl 0 (Gen.X x0 x1 s) : Word L S) (x0 :: x1 :: R) (x1 :: x0 :: R) := by
    simp [Word.Typed, Word.cod, sl, Gen.src, Gen.tgt, Slice.apply]
  have h3 : Word.Typed (sl 0 (Gen.jw x1) : Word L S) (x1 :: x0 :: R) (x1 :: x0 :: R) := by
    simp [Word.Typed, Word.cod, sl, Gen.src, Gen.tgt, Slice.apply]
  simp only [Rule.lhs, Rule.rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
  rw [eval_comp_word D hD hlev h1 h2, eval_comp_word D hD hlev h2 h3, eval_jw_slice D hlev 1 x1 h1,
    eval_jw_slice D hlev 0 x1 h3]
  simp only [Word.eval]
  rw [mul_assoc, projOn_idem a ν hlev, evalFrom_absorb D hD hlev _ h2]

/-- A projector on the moving block passes the bundle crossing, for any crossing scalar of the model generators. -/
lemma bundleX_jwAt_moving (a : kˣ) (c : k) (hc : c ≠ 0) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (l m : ℕ) :
    bundleX c (eA a) 0 l m * jwAt (a ^ 2) l m = jwAt (a ^ 2) 0 m * bundleX c (eA a) 0 l m := by
  simpa [jwAt, eA] using bundleX_jw_right hc hTL (loopVal (a ^ 2)) 0 l m

/-- **A strand crossing over both legs of a band cup slides it** (the over-crossing): the crossings of the two
legs over the moving strands turn the cup on the right of a band into the cup on its left. -/
theorem bundleX_cup_pass_pos (a : kˣ) (l m : ℕ) :
    bundleX (a : k) (eA a) m l m * bundleX (a : k) (eA a) 0 l m * (jwAt (a ^ 2) l m * nestCup (a ^ 2) l m) =
      jwAt (a ^ 2) 0 m * nestCup (a ^ 2) 0 m := by
  have hA := bundleX_add_right a 0 l m m
  have hN := bundleX_nestCup a 0 l 0 (j := 0) le_rfl m
  simp only [zero_add, add_zero] at hA hN
  rw [← two_mul] at hA
  rw [mul_assoc, ← mul_assoc (bundleX _ _ 0 l m), bundleX_jwAt_moving a (a : k) a.ne_zero (isTL_eA a),
    ← mul_assoc, ← sh_bundleX_gen a (a : k) m l m, ← mul_assoc (sh m _), ← jwAt_comm_sh (a ^ 2) (u := 0) (n := m) (s := m) (by omega),
    sh_bundleX_gen, mul_assoc, mul_assoc, ← mul_assoc (bundleX _ _ m l m), ← hA, hN]
  simp [bundleX]

/-- **A strand crossing under both legs of a band cup slides it**, from the over-crossing by the inverse
crossings. -/
theorem bundleX_cup_pass_neg (a : kˣ) (l m : ℕ) :
    bundleX ((a : k)⁻¹) (eA a) m l m * bundleX ((a : k)⁻¹) (eA a) 0 l m * (jwAt (a ^ 2) l m * nestCup (a ^ 2) l m) =
      jwAt (a ^ 2) 0 m * nestCup (a ^ 2) 0 m := by
  have hS := bundleX_split a m m l
  have hN := bundleX_nestCup_crossed a 0 0 l (j := 0) le_rfl m
  simp only [zero_add, add_zero] at hN
  rw [two_mul, hS] at hN
  have i0 := bundleX_inv_mul_gen a (a : k) a.ne_zero (isTL_eA a) 0 m l
  have i1 := bundleX_inv_mul_gen a (a : k) a.ne_zero (isTL_eA a) m m l
  rw [mul_assoc, ← mul_assoc (bundleX _ _ 0 l m),
    bundleX_jwAt_moving a ((a : k)⁻¹) (inv_ne_zero a.ne_zero) (isTL_eA_inv a),
    ← mul_assoc, ← sh_bundleX_gen a ((a : k)⁻¹) m l m, ← mul_assoc (sh m _), ← jwAt_comm_sh (a ^ 2) (u := 0) (n := m) (s := m) (by omega),
    sh_bundleX_gen, mul_assoc, mul_assoc]
  congr 1
  have hb : nestCup (a ^ 2) l m = bundleX (a : k) (eA a) 0 m l * bundleX (a : k) (eA a) m m l *
      (nestCup (a ^ 2) 0 m : Module.End k (ModelSpace k)) := by
    rw [hN, bundleX_zero_block_gen, mul_one]
  rw [hb, ← mul_assoc (bundleX _ _ 0 l m), ← mul_assoc (bundleX _ _ 0 l m), i0, one_mul, ← mul_assoc, i1, one_mul]

/-- Soundness of `natCup`: a cup passes a strand crossing both its legs. -/
theorem Rule.sound_natCup (D : S.C → Module.End k (ModelSpace k)) (ℓ m : L) (s : Sense) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.natCup ℓ m s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natCup ℓ m s : Rule L S)) =
      (((Rule.natCup ℓ m s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, -⟩ := h
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt,
    List.take, List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil,
    List.sum_cons, add_zero, sh_zero_left', one_mul, one_smul]
  congr 1
  cases s <;> simp only [Gen.op, sh_mul, sh_jwAt, sh_nestCup, zero_add, Units.val_inv_eq_inv_val,
    show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl, show (fun i => eA (k := k) a i) = eA a from rfl,
    sh_bundleX_gen]
  · exact bundleX_cup_pass_pos a _ _
  · exact bundleX_cup_pass_neg a _ _

/-- **A band cap passes a strand crossing over both its legs** (the over-crossing). -/
theorem nestCap_bundleX_pass_pos (a : kˣ) (l m : ℕ) :
    nestCap (a ^ 2) l m * bundleX (a : k) (eA a) 0 m l * bundleX (a : k) (eA a) m m l = nestCap (a ^ 2) 0 m := by
  have hN := bundleX_nestCap_crossed a 0 0 l (j := 0) le_rfl m
  simp only [zero_add, add_zero, two_mul, bundleX_split] at hN
  rw [mul_assoc, ← hN, bundleX_zero_block_gen, one_mul]

/-- **A band cap passes a strand crossing under both its legs**, from the rainbow identity by the inverse
crossings. -/
theorem nestCap_bundleX_pass_neg (a : kˣ) (l m : ℕ) :
    nestCap (a ^ 2) l m * bundleX ((a : k)⁻¹) (eA a) 0 m l * bundleX ((a : k)⁻¹) (eA a) m m l =
      nestCap (a ^ 2) 0 m := by
  have hR := nestCap_bundleX_rainbow a 0 l m
  rw [two_mul, bundleX_add_right] at hR
  simp only [zero_add] at hR
  have i0 := bundleX_inv_mul_gen a ((a : k)⁻¹) (inv_ne_zero a.ne_zero) (isTL_eA_inv a) 0 m l
  have i1 := bundleX_inv_mul_gen a ((a : k)⁻¹) (inv_ne_zero a.ne_zero) (isTL_eA_inv a) m m l
  rw [inv_inv] at i0 i1
  rw [← hR]
  simp only [mul_assoc]
  rw [← mul_assoc (bundleX _ _ 0 l m), i0, one_mul, i1, mul_one]

/-- Soundness of `natCap`: a cap passes a strand crossing both its legs. -/
theorem Rule.sound_natCap (D : S.C → Module.End k (ModelSpace k)) (ℓ m : L) (s : Sense) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.natCap ℓ m s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natCap ℓ m s : Rule L S)) =
      (((Rule.natCap ℓ m s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, R⟩⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := h
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt,
    List.take, List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil,
    List.sum_cons, add_zero, sh_zero_left', one_mul, one_smul]
  congr 1
  cases s <;> simp only [Gen.op, sh_nestCap, zero_add, Units.val_inv_eq_inv_val,
    show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl, show (fun i => eA (k := k) a i) = eA a from rfl,
    sh_bundleX_gen]
  · exact nestCap_bundleX_pass_pos a _ _
  · exact nestCap_bundleX_pass_neg a _ _

omit [DecidableEq L] in
/-- The translation keeps the scalars. -/
lemma sh_algebraMap' (s : ℕ) (r : k) : sh s (algebraMap k (Module.End k (ModelSpace k)) r) = algebraMap k _ r := by
  rw [Algebra.algebraMap_eq_smul_one, sh_smul, sh_one]

/-- **Naturality of a bundle crossing in its moving block**: an operator on the moving strands passes the crossing,
from position `l` to position `0`. -/
theorem bundleX_comm_moving (a : kˣ) (c : k) (hc : c ≠ 0) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (l N : ℕ) {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub (a ^ 2) (N - 1)) :
    bundleX c (eA a) 0 l N * sh l Z = Z * bundleX c (eA a) 0 l N := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have := bundleX_e_right hc hTL 0 l N j (by omega)
    simp only [zero_add] at this
    rw [sh_modelE, show j + l = l + j by omega]
    exact this
  | algebraMap r => rw [sh_algebraMap']; exact (Algebra.commutes r _).symm
  | add x y _ _ hx hy => rw [sh_add, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [sh_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- **Naturality of a bundle crossing in its crossed block**: an operator on the crossed strands passes the
crossing, from position `0` to position `n`. -/
theorem bundleX_comm_crossed (a : kˣ) (c : k) (hc : c ≠ 0) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (M n : ℕ) {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub (a ^ 2) (M - 1)) :
    bundleX c (eA a) 0 M n * Z = sh n Z * bundleX c (eA a) 0 M n := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have := bundleX_e_left hc hTL 0 M (j := j) (Nat.zero_le _) (by omega) n
    rw [sh_modelE]
    exact this
  | algebraMap r => rw [sh_algebraMap']; exact (Algebra.commutes r _).symm
  | add x y _ _ hx hy => rw [sh_add, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [sh_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- The moving block splits, for any crossing scalar (main's `bundleX_add_right` is the scalar `a`). -/
theorem bundleX_add_right_gen (c : k) (e : ℕ → Module.End k (ModelSpace k)) (s m n₁ : ℕ) :
    ∀ n₂, bundleX c e s m (n₁ + n₂) = bundleX c e (s + n₁) m n₂ * bundleX c e s m n₁
  | 0 => by simp [bundleX]
  | n₂ + 1 => by
    rw [← add_assoc, bundleX, bundleX_add_right_gen c e s m n₁ n₂, bundleX, mul_assoc,
      show s + (n₁ + n₂) = s + n₁ + n₂ by ring]

/-- The crossed block splits, for any crossing scalar (main's `bundleX_split` is the scalar `a` at `s = 0`). -/
theorem bundleX_split_gen (a : kˣ) (c : k) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s x n : ℕ) :
    ∀ y, bundleX c (eA a) s (x + y) n = bundleX c (eA a) s x n * bundleX c (eA a) (s + x) y n
  | 0 => by simp [bundleX_zero_block_gen]
  | y + 1 => by
    rw [← add_assoc, bundleX_split_last hTL s (x + y) n, bundleX_split_gen a c hTL s x n y, mul_assoc,
      bundleX_split_last hTL (s + x) y n, show s + x + y = s + (x + y) by ring]

/-- **Reidemeister III when the first band crosses both others in one sense**: the crossing of the other two is an
operator on its moving block. -/
theorem bundleX_ybe_moving (a : kˣ) (c₁ c₃ : k) (hc₁ : c₁ ≠ 0) (hTL₁ : IsTL (-(c₁ ^ 2 + c₁⁻¹ ^ 2)) (eA (k := k) a))
    (l m n : ℕ) :
    bundleX c₃ (eA a) 0 m n * bundleX c₁ (eA a) m l n * bundleX c₁ (eA a) 0 l m =
      bundleX c₁ (eA a) n l m * bundleX c₁ (eA a) 0 l n * bundleX c₃ (eA a) l m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bundleX, bundleX_zero_block_gen]
  have h1 := bundleX_add_right_gen c₁ (eA a) 0 l m n
  have h2 := bundleX_add_right_gen c₁ (eA a) 0 l n m
  simp only [zero_add] at h1 h2
  have hZ := bundleX_mem_CSub a c₃ 0 m (N := m + n - 1) n (by omega) hm
  rw [mul_assoc, ← h1, ← h2, Nat.add_comm n m, ← sh_bundleX_gen a c₃ l m n,
    bundleX_comm_moving a c₁ hc₁ hTL₁ l (m + n) (by simpa using hZ)]

/-- **Reidemeister III when the last band is crossed by both others in one sense**: the crossing of the other two is
an operator on its crossed block. -/
theorem bundleX_ybe_crossed (a : kˣ) (c₁ c₂ : k) (hc₂ : c₂ ≠ 0) (hTL₂ : IsTL (-(c₂ ^ 2 + c₂⁻¹ ^ 2)) (eA (k := k) a))
    (l m n : ℕ) :
    bundleX c₂ (eA a) 0 m n * bundleX c₂ (eA a) m l n * bundleX c₁ (eA a) 0 l m =
      bundleX c₁ (eA a) n l m * bundleX c₂ (eA a) 0 l n * bundleX c₂ (eA a) l m n := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [bundleX_zero_block_gen]
  have h1 := bundleX_split_gen a c₂ hTL₂ 0 m n l
  have h2 := bundleX_split_gen a c₂ hTL₂ 0 l n m
  simp only [zero_add] at h1 h2
  have hZ := bundleX_mem_CSub a c₁ 0 l (N := l + m - 1) m (by omega) hl
  rw [← h1, mul_assoc, ← h2, Nat.add_comm m l, ← sh_bundleX_gen a c₁ n l m,
    bundleX_comm_crossed a c₂ hc₂ hTL₂ (l + m) n (by simpa using hZ)]

/-- Soundness of `R3`: for senses that order the three bands by height, one band crosses both others in one
sense, so the move is a naturality of its bundle crossing. -/
theorem Rule.sound_R3 (D : S.C → Module.End k (ModelSpace k)) (ℓ m n : L) (s₁ s₂ s₃ : Sense) (hc : R3Ok s₁ s₂ s₃)
    (X Y : List L) (h : Word.Typed (Rule.lhs (.R3 ℓ m n s₁ s₂ s₃ : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.R3 ℓ m n s₁ s₂ s₃ : Rule L S)) =
      (((Rule.R3 ℓ m n s₁ s₂ s₃ : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, R⟩⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := h
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt,
    List.take, List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil,
    List.sum_cons, add_zero, sh_zero_left', one_mul, one_smul]
  congr 1
  have hp := isTL_eA (k := k) a
  have hn := isTL_eA_inv (k := k) a
  have ap : (a : k) ≠ 0 := a.ne_zero
  have an : (a : k)⁻¹ ≠ 0 := inv_ne_zero a.ne_zero
  cases s₁ <;> cases s₂ <;> cases s₃ <;> simp only [R3Ok] at hc <;>
    simp only [Gen.op, Units.val_inv_eq_inv_val,
      show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl, show (fun i => eA (k := k) a i) = eA a from rfl,
      sh_bundleX_gen] <;>
    first
    | exact bundleX_ybe_moving a _ _ ap hp _ _ _
    | exact bundleX_ybe_moving a _ _ an hn _ _ _
    | exact bundleX_ybe_crossed a _ _ ap hp _ _ _
    | exact bundleX_ybe_crossed a _ _ an hn _ _ _

/-- The twist eigenvalue of a band cup is the inverse of the twist scalar of the engine. -/
lemma twistEig_self' (a : kˣ) (n : ℕ) : twistEig a n n n = (twistScal a n)⁻¹ := by
  simp only [twistEig, twistScal, Nat.sub_self, pow_zero, mul_one]
  rw [neg_pow, ← pow_mul, mul_inv, ← inv_pow (a : k), ← inv_pow (-1 : k), inv_neg, inv_one, mul_comm (n + 2) n]

/-- The band cup with its projectors is the vertex from the empty channel. -/
lemma jwAt_nestCup_eq_Vop (a : kˣ) (n : ℕ) (hc : Level a n) :
    (jwAt (a ^ 2) n n * nestCup (a ^ 2) n n : Module.End k (ModelSpace k)) = sh n (Vop (a ^ 2) n n n) := by
  have hs := jwAt_mul_nestCup_slide (a ^ 2) (l := n) (i := n) (m := n) le_rfl hc
  rw [Nat.add_sub_cancel] at hs
  simp only [Vop, Qab, Nat.sub_self, show n + n - 2 * n = 0 by omega, sh_mul, sh_jwAt, sh_nestCup, zero_add]
  rw [show (jwAt (a ^ 2) n 0 : Module.End k (ModelSpace k)) = 1 from rfl, mul_one, mul_assoc, hs, ← mul_assoc,
    show (jwAt (a ^ 2) n n : Module.End k (ModelSpace k)) = sh n (jwAt (a ^ 2) 0 n) by rw [sh_jwAt, zero_add],
    ← sh_mul, jwAt_idem_of_level hc]

/-- A level bounds the levels below it. -/
lemma level_le {a : kˣ} {N M : ℕ} (h : Level a N) (hM : M ≤ N) : Level a M := fun j hj => h j (by omega)

/-- The twist of a band cup, both crossing senses (main's `bundleX_curl_cup` in `Diagram/BandCurl.lean`). -/
lemma bundleX_cup_twist (a : kˣ) (n : ℕ) (hc : Level a (2 * n + 2)) :
    bundleX (a : k) (eA a) n n n * sh n (Vop (a ^ 2) n n n) = (twistScal a n)⁻¹ • sh n (Vop (a ^ 2) n n n) ∧
    bundleX ((a : k)⁻¹) (eA a) n n n * sh n (Vop (a ^ 2) n n n) = twistScal a n • sh n (Vop (a ^ 2) n n n) := by
  have h := congrArg (sh n) (twist_Vop' a (le_refl n) (le_refl n) hc (by omega))
  rw [sh_mul, sh_bundleX, sh_smul, twistEig_self'] at h
  refine ⟨h, ?_⟩
  have hne : twistScal a n ≠ 0 := by
    unfold twistScal; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ a.ne_zero)
  calc bundleX ((a : k)⁻¹) (eA a) n n n * sh n (Vop (a ^ 2) n n n)
      = twistScal a n • ((twistScal a n)⁻¹ • (bundleX ((a : k)⁻¹) (eA a) n n n * sh n (Vop (a ^ 2) n n n))) := by
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    _ = twistScal a n • (bundleX ((a : k)⁻¹) (eA a) n n n *
          (bundleX (a : k) (eA a) n n n * sh n (Vop (a ^ 2) n n n))) := by rw [h, mul_smul_comm]
    _ = twistScal a n • sh n (Vop (a ^ 2) n n n) := by rw [← mul_assoc, bundleX_inv_mul a n n n, one_mul]

/-- **A curl on a band**, both senses: the cap turns the crossing beside the cup into the inverse crossing on the
cup, which is the twist of the cup; the zigzag then straightens the band. -/
theorem curl_op (a : kˣ) (n : ℕ) (hc : Level a (2 * n + 2)) :
    nestCap (a ^ 2) n n * bundleX (a : k) (eA a) 0 n n * (jwAt (a ^ 2) n n * nestCup (a ^ 2) n n) =
      twistScal a n • (jwAt (a ^ 2) 0 n : Module.End k (ModelSpace k)) ∧
    nestCap (a ^ 2) n n * bundleX ((a : k)⁻¹) (eA a) 0 n n * (jwAt (a ^ 2) n n * nestCup (a ^ 2) n n) =
      (twistScal a n)⁻¹ • (jwAt (a ^ 2) 0 n : Module.End k (ModelSpace k)) := by
  have hn : Level a n := level_le hc (by omega)
  have hr := nestCap_bundleX_rotate (k := k) a n n 0
  have hr' := nestCap_bundleX_inv_rotate (k := k) a n n 0
  have hb := nestCap_jwAt_nestCup_bend_right (k := k) (a ^ 2) 0 n hn
  simp only [zero_add] at hr hr' hb
  rw [mul_assoc] at hb
  obtain ⟨tp, tn⟩ := bundleX_cup_twist (k := k) a n hc
  rw [jwAt_nestCup_eq_Vop a n hn] at hb ⊢
  constructor
  · rw [hr, mul_assoc, tn, mul_smul_comm, ← hb]
  · rw [hr', mul_assoc, tp, mul_smul_comm, ← hb]

/-- Soundness of `curl`: a curl on a strand is its twist. -/
theorem Rule.sound_curl (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (ℓ : L) (s : Sense)
    (hc : Level a (2 * ν ℓ + 2)) (X Y : List L) (h : Word.Typed (Rule.lhs (.curl ℓ s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.curl ℓ s : Rule L S)) =
      (((Rule.curl ℓ s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, -⟩ := h
  have hl : Word.Typed (Rule.lhs (.curl x0 s : Rule L S)) [x0] [x0] := by
    simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply]
  have hr : Word.Typed (sl 0 (Gen.tw x0 s) : Word L S) [x0] [x0] := by
    simp [Word.Typed, Word.cod, sl, Gen.src, Gen.tgt, Slice.apply]
  simp only [Rule.rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
  rw [show x0 :: R = [x0] ++ R from rfl, eval_split D hD hl, eval_split D hD hr]
  congr 1
  have hn : Level a (ν x0) := level_le hc (by omega)
  obtain ⟨cp, cn⟩ := curl_op (k := k) a (ν x0) hc
  simp only [Rule.lhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt, List.take, List.nil_append,
    List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero, sh_zero_left',
    one_mul, projOn_single]
  cases s <;> simp only [Gen.op, sh_mul, sh_jwAt, sh_nestCup, sh_nestCap, zero_add, Units.val_inv_eq_inv_val,
    show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl, show (fun i => eA (k := k) a i) = eA a from rfl]
  · rw [cp, smul_mul_assoc, jwAt_idem_of_level hn, smul_mul_assoc, one_mul]
  · rw [cn, smul_mul_assoc, jwAt_idem_of_level hn, smul_mul_assoc, one_mul]

/-- Soundness of `rotJw`: the projector between a zigzag and its mirror is the projector. -/
theorem Rule.sound_rotJw (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    (ℓ : L) (X Y : List L) (h : Word.Typed (Rule.lhs (.rotJw ℓ : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.rotJw ℓ : Rule L S)) =
      (((Rule.rotJw ℓ : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨rfl, -⟩ := h
  have hz : Word.Typed (Rule.lhs (.zig x0 : Rule L S)) (x0 :: R) (x0 :: R) := by
    simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply]
  have hg : Word.Typed (Rule.lhs (.zag x0 : Rule L S)) (x0 :: R) (x0 :: R) := by
    simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply]
  have hj : Word.Typed (sl 0 (Gen.jw x0) : Word L S) (x0 :: R) (x0 :: R) := by
    simp [Word.Typed, Word.cod, sl, Gen.src, Gen.tgt, Slice.apply]
  have e : Rule.lhs (.rotJw x0 : Rule L S) = Rule.lhs (.zig x0) ++ (sl 0 (Gen.jw x0) ++ Rule.lhs (.zag x0)) := by
    simp [Rule.lhs]
  simp only [Rule.rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
  rw [e, eval_comp_word D hD hlev hz (FreeRibbon.typed_append hj hg), eval_comp_word D hD hlev hj hg,
    Rule.sound_zig D hD x0 (hlev x0) _ _ hz, Rule.sound_zag D hD x0 (hlev x0) _ _ hg, eval_jw_slice D hlev 0 x0 hj]
  simp only [Rule.rhs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul, Word.eval,
    Word.evalFrom, one_mul, projOn_idem a ν hlev]

/-- Admissibility is symmetric in the two legs. -/
lemma adm_swap {x y e : ℕ} (h : Adm x y e) : Adm y x e := by
  unfold Adm at *; omega

/-- Soundness of `legBraidV`: the crossing of the legs of a vertex is its half-twist eigenvalue (main's
`twist_Vop'`). -/
theorem Rule.sound_legBraidV (D : S.C → Module.End k (ModelSpace k)) (x y e : L)
    (hc : Adm (ν x) (ν y) (ν e) ∧ Level a (ν x + ν y + 2)) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.legBraidV x y e : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.legBraidV x y e : Rule L S)) =
      (((Rule.legBraidV x y e : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, R⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, List.take,
    List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    sh_zero_left', one_mul]
  obtain ⟨hA, hL⟩ := hc
  have hA' := adm_swap hA
  simp only [Gen.op, hA, hA', ite_true, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl,
    show (fun i => eA (k := k) a i) = eA a from rfl, Nat.add_comm (ν y) (ν x)]
  rw [twist_Vop' a (by unfold Adm at hA; omega) (by unfold Adm at hA; omega) hL le_rfl, smul_mul_assoc]

/-- Soundness of `legBraidW`: the crossing of the legs of a dual vertex is its half-twist eigenvalue (main's
`twist_Wop'`). -/
theorem Rule.sound_legBraidW (D : S.C → Module.End k (ModelSpace k)) (x y e : L)
    (hc : Adm (ν x) (ν y) (ν e) ∧ Level a (ν x + ν y + 2)) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.legBraidW x y e : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.legBraidW x y e : Rule L S)) =
      (((Rule.legBraidW x y e : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, R⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨⟨h0, h1⟩, -⟩ := h
  subst x0 x1
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, List.take,
    List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    sh_zero_left', one_mul]
  obtain ⟨hA, hL⟩ := hc
  have hA' := adm_swap hA
  simp only [Gen.op, hA, hA', ite_true, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl,
    show (fun i => eA (k := k) a i) = eA a from rfl, Nat.add_comm (ν y) (ν x)]
  rw [twist_Wop' a (by unfold Adm at hA; omega) (by unfold Adm at hA; omega) hL le_rfl, smul_mul_assoc]

omit [DecidableEq L] in
/-- **Transposition of an operator identity** for the pairing of the model space: if `A B = C D` and the four
operators have transposes with matching scalars, then `B' A' = D' C'`. -/
lemma adj_transpose {A A' B B' C C' D D' : Module.End k (ModelSpace k)} {c d c' d' : k} (hA : Adj A A' c)
    (hB : Adj B B' d) (hC : Adj C C' c') (hD : Adj D D' d') (h : A * B = C * D) (hcd : c * d = c' * d')
    (hne : c * d ≠ 0) : B' * A' = D' * C' := by
  refine eq_of_pairB fun x y => mul_left_cancel₀ hne ?_
  have h1 := (hA.mul hB) x y
  have h2 := (hC.mul hD) x y
  rw [h, h2, ← hcd] at h1
  exact h1.symm

omit [DecidableEq L] in
/-- The channel index of an admissible vertex is at most each leg, and recovers the channel. -/
lemma vertex_dims {x y e : ℕ} (h : Adm x y e) :
    (x + y - e) / 2 ≤ x ∧ (x + y - e) / 2 ≤ y ∧ x + y - 2 * ((x + y - e) / 2) = e := by
  unfold Adm at h; omega

omit [DecidableEq L] in
/-- Two crossings of one block over consecutive blocks are one bundle crossing. -/
lemma bundleX_merge_right (c : k) (e : ℕ → Module.End k (ModelSpace k)) (l x y : ℕ) :
    bundleX c e x l y * bundleX c e 0 l x = bundleX c e 0 l (x + y) := by
  simpa using (bundleX_add_right_gen c e 0 l x y).symm

omit [DecidableEq L] in
/-- Two crossings of consecutive blocks over one block are one bundle crossing. -/
lemma bundleX_merge_left (a : kˣ) (c : k) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (x y n : ℕ) :
    bundleX c (eA a) 0 x n * bundleX c (eA a) x y n = bundleX c (eA a) 0 (x + y) n := by
  simpa using (bundleX_split_gen a c hTL 0 x n y).symm

section
variable (a : kˣ) {x y f : ℕ} (hfx : f ≤ x) (hfy : f ≤ y)
include hfx hfy

omit [DecidableEq L] in
/-- **A vertex passes under a bundle crossing in its moving block** (main's `bundleX_Vop` is the over-crossing),
from the crossed-block form by the inverse crossings. -/
theorem bundleX_inv_Vop (l : ℕ) :
    bundleX ((a : k)⁻¹) (eA a) 0 l (x + y) * sh l (Vop (a ^ 2) x y f) =
      Vop (a ^ 2) x y f * bundleX ((a : k)⁻¹) (eA a) 0 l (x + y - 2 * f) := by
  have hC := bundleX_Vop_crossed (k := k) a (n := l) hfx hfy
  have i1 := bundleX_inv_mul_gen a (a : k) a.ne_zero (isTL_eA a) 0 (x + y) l
  have i2 := bundleX_inv_mul_gen a ((a : k)⁻¹) (inv_ne_zero a.ne_zero) (isTL_eA_inv a) 0 l (x + y - 2 * f)
  rw [inv_inv] at i2
  calc bundleX ((a : k)⁻¹) (eA a) 0 l (x + y) * sh l (Vop (a ^ 2) x y f)
      = bundleX ((a : k)⁻¹) (eA a) 0 l (x + y) * (sh l (Vop (a ^ 2) x y f) *
          (bundleX (a : k) (eA a) 0 (x + y - 2 * f) l * bundleX ((a : k)⁻¹) (eA a) 0 l (x + y - 2 * f))) := by
        rw [i2, mul_one]
    _ = bundleX ((a : k)⁻¹) (eA a) 0 l (x + y) * (bundleX (a : k) (eA a) 0 (x + y) l * Vop (a ^ 2) x y f) *
          bundleX ((a : k)⁻¹) (eA a) 0 l (x + y - 2 * f) := by rw [hC]; simp only [mul_assoc]
    _ = _ := by rw [← mul_assoc, i1, one_mul]

omit [DecidableEq L] in
/-- **A vertex passes under a bundle crossing in its crossed block** (main's `bundleX_Vop_crossed` is the
over-crossing), from the moving-block form by the inverse crossings. -/
theorem bundleX_inv_Vop_crossed (n : ℕ) :
    bundleX ((a : k)⁻¹) (eA a) 0 (x + y) n * Vop (a ^ 2) x y f =
      sh n (Vop (a ^ 2) x y f) * bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) n := by
  have hM := bundleX_Vop (k := k) a (c := n) hfx hfy
  have i1 := bundleX_inv_mul_gen a (a : k) a.ne_zero (isTL_eA a) 0 n (x + y)
  have i2 := bundleX_inv_mul_gen a ((a : k)⁻¹) (inv_ne_zero a.ne_zero) (isTL_eA_inv a) 0 (x + y - 2 * f) n
  rw [inv_inv] at i2
  calc bundleX ((a : k)⁻¹) (eA a) 0 (x + y) n * Vop (a ^ 2) x y f
      = bundleX ((a : k)⁻¹) (eA a) 0 (x + y) n * (Vop (a ^ 2) x y f *
          (bundleX (a : k) (eA a) 0 n (x + y - 2 * f) * bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) n)) := by
        rw [i2, mul_one]
    _ = bundleX ((a : k)⁻¹) (eA a) 0 (x + y) n * (bundleX (a : k) (eA a) 0 n (x + y) * sh n (Vop (a ^ 2) x y f)) *
          bundleX ((a : k)⁻¹) (eA a) 0 (x + y - 2 * f) n := by rw [hM]; simp only [mul_assoc]
    _ = _ := by rw [← mul_assoc, i1, one_mul]

omit [DecidableEq L] hfx hfy in
/-- **A dual vertex passes a bundle crossing in its moving block**, either sense: the transpose of the vertex in the
crossed block. -/
theorem Wop_bundleX_gen (c : k) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (hV : ∀ n, bundleX c (eA a) 0 (x + y) n * Vop (a ^ 2) x y f =
      sh n (Vop (a ^ 2) x y f) * bundleX c (eA a) 0 (x + y - 2 * f) n) (l : ℕ) :
    Wop (a ^ 2) x y f * bundleX c (eA a) 0 l (x + y) =
      bundleX c (eA a) 0 l (x + y - 2 * f) * sh l (Wop (a ^ 2) x y f) := by
  have hV0 := adj_sh_Vop (k := k) (a ^ 2) 0 x y f
  rw [sh_zero_left', sh_zero_left'] at hV0
  exact adj_transpose (adj_bundleX_coef a hTL 0 (x + y) l) hV0 (adj_sh_Vop (a ^ 2) l x y f)
    (adj_bundleX_coef a hTL 0 (x + y - 2 * f) l) (hV l) (by ring) (by simp)

omit [DecidableEq L] hfx hfy in
/-- **A dual vertex passes a bundle crossing in its crossed block**, either sense (main's `bundleX_Wop_crossed` is the
over-crossing): the transpose of the vertex in the moving block. -/
theorem bundleX_Wop_gen (c : k) (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (hV : ∀ l, bundleX c (eA a) 0 l (x + y) * sh l (Vop (a ^ 2) x y f) =
      Vop (a ^ 2) x y f * bundleX c (eA a) 0 l (x + y - 2 * f)) (n : ℕ) :
    bundleX c (eA a) 0 (x + y - 2 * f) n * Wop (a ^ 2) x y f =
      sh n (Wop (a ^ 2) x y f) * bundleX c (eA a) 0 (x + y) n := by
  have hV0 := adj_sh_Vop (k := k) (a ^ 2) 0 x y f
  rw [sh_zero_left', sh_zero_left'] at hV0
  exact (adj_transpose (adj_bundleX_coef a hTL 0 n (x + y)) (adj_sh_Vop (a ^ 2) n x y f) hV0
    (adj_bundleX_coef a hTL 0 n (x + y - 2 * f)) (hV n) (by ring) (by simp)).symm
end

/-- Soundness of `natVl`: a strand from the left crossing both legs of a vertex crosses its channel. An inadmissible vertex is `0` on both sides. -/
theorem Rule.sound_natVl (D : S.C → Module.End k (ModelSpace k)) (ℓ x y e : L) (s : Sense) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.natVl ℓ x y e s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natVl ℓ x y e s : Rule L S)) =
      (((Rule.natVl ℓ x y e s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, R⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨h1, h0, -⟩ := h
  subst x0 x1
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt, List.take,
    List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    sh_zero_left', one_mul, one_smul]
  congr 1
  simp only [Gen.op]
  split_ifs with hA
  swap
  · cases s <;> simp [sh_zero]
  obtain ⟨hfx, hfy, he⟩ := vertex_dims hA
  have hp := isTL_eA (k := k) a
  have hn := isTL_eA_inv (k := k) a
  cases s <;> simp only [Units.val_inv_eq_inv_val, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl,
    show (fun i => eA (k := k) a i) = eA a from rfl, sh_bundleX_gen]
  all_goals rw [bundleX_merge_right]
  · have := bundleX_Vop (k := k) a (c := ν ℓ) hfx hfy; rwa [he] at this
  · have := bundleX_inv_Vop (k := k) a hfx hfy (ν ℓ); rwa [he] at this

/-- Soundness of `natVr`: a strand from the right crossing both legs of a vertex crosses its channel. An inadmissible vertex is `0` on both sides. -/
theorem Rule.sound_natVr (D : S.C → Module.End k (ModelSpace k)) (ℓ x y e : L) (s : Sense) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.natVr ℓ x y e s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natVr ℓ x y e s : Rule L S)) =
      (((Rule.natVr ℓ x y e s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, R⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨h0, h1, -⟩ := h
  subst x0 x1
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt, List.take,
    List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    sh_zero_left', one_mul, one_smul]
  congr 1
  simp only [Gen.op]
  split_ifs with hA
  swap
  · cases s <;> simp [sh_zero]
  obtain ⟨hfx, hfy, he⟩ := vertex_dims hA
  have hp := isTL_eA (k := k) a
  have hn := isTL_eA_inv (k := k) a
  cases s <;> simp only [Units.val_inv_eq_inv_val, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl,
    show (fun i => eA (k := k) a i) = eA a from rfl, sh_bundleX_gen]
  · rw [bundleX_merge_left a _ hp]
    have := bundleX_Vop_crossed (k := k) a (n := ν ℓ) hfx hfy; rwa [he] at this
  · rw [bundleX_merge_left a _ hn]
    have := bundleX_inv_Vop_crossed (k := k) a hfx hfy (ν ℓ); rwa [he] at this

/-- Soundness of `natWl`: a strand from the left crossing the channel of a dual vertex crosses both its legs. An inadmissible vertex is `0` on both sides. -/
theorem Rule.sound_natWl (D : S.C → Module.End k (ModelSpace k)) (ℓ x y e : L) (s : Sense) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.natWl ℓ x y e s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natWl ℓ x y e s : Rule L S)) =
      (((Rule.natWl ℓ x y e s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, R⟩⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨⟨h0, h1⟩, h2, -⟩ := h
  subst x0 x1 x2
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt, List.take,
    List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    sh_zero_left', one_mul, one_smul]
  congr 1
  simp only [Gen.op]
  split_ifs with hA
  swap
  · cases s <;> simp [sh_zero]
  obtain ⟨hfx, hfy, he⟩ := vertex_dims hA
  have hp := isTL_eA (k := k) a
  have hn := isTL_eA_inv (k := k) a
  cases s <;> simp only [Units.val_inv_eq_inv_val, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl,
    show (fun i => eA (k := k) a i) = eA a from rfl, sh_bundleX_gen]
  all_goals rw [mul_assoc, bundleX_merge_right]
  · have := Wop_bundleX_gen (k := k) a (a : k) hp (fun n => bundleX_Vop_crossed a hfx hfy) (ν ℓ)
    rwa [he] at this
  · have := Wop_bundleX_gen (k := k) a ((a : k)⁻¹) hn (fun n => bundleX_inv_Vop_crossed a hfx hfy n) (ν ℓ)
    rwa [he] at this

/-- Soundness of `natWr`: a strand from the right crossing the channel of a dual vertex crosses both its legs. An inadmissible vertex is `0` on both sides. -/
theorem Rule.sound_natWr (D : S.C → Module.End k (ModelSpace k)) (ℓ x y e : L) (s : Sense) (X Y : List L)
    (h : Word.Typed (Rule.lhs (.natWr ℓ x y e s : Rule L S)) X Y) :
    Word.eval a ν D X (Rule.lhs (.natWr ℓ x y e s : Rule L S)) =
      (((Rule.natWr ℓ x y e s : Rule L S).rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, R⟩⟩⟩
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  · simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src] at h
  simp [Word.Typed, Word.cod, Rule.lhs, sl, Gen.src, Gen.tgt, Slice.apply] at h
  obtain ⟨⟨h1, h2⟩, h0, -⟩ := h
  subst x0 x1 x2
  simp only [Rule.lhs, Rule.rhs, Word.eval, Word.evalFrom, sl, Slice.apply, Gen.src, Gen.tgt, List.take,
    List.nil_append, List.cons_append, colSum, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, add_zero,
    sh_zero_left', one_mul, one_smul]
  congr 1
  simp only [Gen.op]
  split_ifs with hA
  swap
  · cases s <;> simp [sh_zero]
  obtain ⟨hfx, hfy, he⟩ := vertex_dims hA
  have hp := isTL_eA (k := k) a
  have hn := isTL_eA_inv (k := k) a
  cases s <;> simp only [Units.val_inv_eq_inv_val, show (fun i => modelE (a ^ 2) i) = eA (k := k) a from rfl,
    show (fun i => eA (k := k) a i) = eA a from rfl, sh_bundleX_gen]
  · rw [mul_assoc, bundleX_merge_left a _ hp]
    have := bundleX_Wop_gen (k := k) a (a : k) hp (fun l => bundleX_Vop a hfx hfy) (ν ℓ)
    rw [he] at this; exact this.symm
  · rw [mul_assoc, bundleX_merge_left a _ hn]
    have := bundleX_Wop_gen (k := k) a ((a : k)⁻¹) hn (fun l => bundleX_inv_Vop a hfx hfy l) (ν ℓ)
    rw [he] at this; exact this.symm

/-- **Local soundness of the rules**: on strands `X` where the left side and every word of the right side are typed
`X → Y`, the left side evaluates as the combination of the right side, under the rule's side condition. -/
theorem Rule.sound (D : S.C → Module.End k (ModelSpace k)) (hD : CouponLocal ν D) (hlev : ∀ ℓ, Level a (ν ℓ))
    (r : Rule L S) (hc : r.Cond a ν) (X Y : List L) (h : Word.Typed r.lhs X Y)
    (h' : ∀ p ∈ r.rhs a ν, Word.Typed p.2 X Y) :
    Word.eval a ν D X r.lhs = ((r.rhs a ν).map fun p => p.1 • Word.eval a ν D X p.2).sum := by
  cases r with
  | twEig ℓ s => exact Rule.sound_twEig D ℓ s X
  | jwAbs ℓ => exact Rule.sound_jwAbs D ℓ hc X Y h
  | zig ℓ => exact Rule.sound_zig D hD ℓ hc X Y h
  | zag ℓ => exact Rule.sound_zag D hD ℓ hc X Y h
  | loop ℓ => exact Rule.sound_loop D ℓ hc X
  | swap g₁ g₂ d => exact Rule.sound_swap D hD g₁ g₂ d X Y h
  | R2 ℓ m s => exact Rule.sound_R2 D ℓ m s X
  | natJw ℓ m s => exact Rule.sound_natJw D hD hlev ℓ m s X Y h
  | natCup ℓ m s => exact Rule.sound_natCup D ℓ m s X Y h
  | natCap ℓ m s => exact Rule.sound_natCap D ℓ m s X Y h
  | R3 ℓ m n s₁ s₂ s₃ => exact Rule.sound_R3 D ℓ m n s₁ s₂ s₃ hc X Y h
  | curl ℓ s => exact Rule.sound_curl D hD ℓ s hc X Y h
  | rotJw ℓ => exact Rule.sound_rotJw D hD hlev ℓ X Y h
  | legBraidV x y e => exact Rule.sound_legBraidV D x y e hc X Y h
  | legBraidW x y e => exact Rule.sound_legBraidW D x y e hc X Y h
  | natVl ℓ x y e s => exact Rule.sound_natVl D ℓ x y e s X Y h
  | natVr ℓ x y e s => exact Rule.sound_natVr D ℓ x y e s X Y h
  | natWl ℓ x y e s => exact Rule.sound_natWl D ℓ x y e s X Y h
  | natWr ℓ x y e s => exact Rule.sound_natWr D ℓ x y e s X Y h
  | _ => sorry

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
  rw [show 𝟙 X = FreeRibbon.ofWord (X := X) (Y := X) [] (FreeRibbon.typed_nil X.as) from rfl, eval_ofWord]
  simp [Word.eval, Word.evalFrom]

/-- **Composition** evaluates to the operator product, in the reverse (operator) order. -/
theorem eval_comp {X Y Z : FreeRibbon k a L ν S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    evalM D hD hlev (f ≫ g) = evalM D hD hlev g * evalM D hD hlev f := by
  induction f using Submodule.Quotient.induction_on with | H x =>
  induction g using Submodule.Quotient.induction_on with | H y =>
  change evalF (a := a) (ν := ν) D X.as Z.as (FreeRibbon.compF _ _ _ x y) =
    evalF (a := a) (ν := ν) D Y.as Z.as y * evalF (a := a) (ν := ν) D X.as Y.as x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  | single w c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_mul]
    | single w' c' =>
      rw [FreeRibbon.compF_single]
      simp only [evalF, Finsupp.linearCombination_single, smul_mul_smul_comm]
      rw [eval_comp_word D hD hlev w.2 w'.2, mul_comm c c']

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
  have := eval_gen D hD hlev (.cup ℓ) (typed_sl0 (.cup ℓ))
  simp only [Gen.op, Gen.src, projOn, mul_one] at this
  exact this

/-- **The cap** (evaluation of the self-duality of `[ℓ]`) evaluates to `nestCap` after the projectors. -/
theorem eval_cap [FreeRibbon.Rigid a ν] (ℓ : L) :
    evalM D hD hlev (ε_ (FreeRibbon.strand ℓ) (FreeRibbon.strand ℓ : FreeRibbon k a L ν S)) =
      nestCap (a ^ 2) 0 (ν ℓ) * projOn a ν [ℓ, ℓ] := by
  exact eval_gen D hD hlev (.cap ℓ) (typed_sl0 (.cap ℓ))

end FreeRibbon

end Lightlike.Engine
