import Lightlike.Engine.Bridges
import Lightlike.TuraevViro.CraneYetterGlueNode
import Lightlike.TuraevViro.HopfLinkRoot

/-!
# The glued 15j networks as engine terms

Statement card `docs/cards/string-diagram-engine.md`, (a)5 and (f): the networks `NodeKind.word J θ D` of the glued
Crane–Yetter families are engine terms with one coupon per slot. The labels are the ten triangles `Finset (Fin 5)`
with the colours `ν = J`; the coupon `(r, m)` is the slot `m̂`, from its lower to its upper legs (`r = false`) or,
in a reflected network, from its upper to its lower legs (`r = true`), interpreted by `D m`.

`net15jTerm` is the factor list `net15jShape` read at band level: each nested cup, cap and bundle crossing is one
generator on the labelled strand at its position (positions in `net15jShape` are colour sums; here they are strand
indices). A reflected network is the reversed word with cups and caps exchanged and the two strands of each crossing
exchanged (`net15jDR`, `Blk15.evalR`). The mirror image (`κ.inv`, coefficient `a⁻¹`) has every crossing of sense
`neg`.

`closedVal_word_eq_eval` needs the slot operators to absorb the projectors of their legs and to act only on their
legs (true of the dumbbells
`net15jDumb`, which are built from `Vop` and `Wop`), and the level condition at the colours. No other hypothesis:
the term has no free loop (`net15jTerm_freeLoops`, by the kernel), so the projectors of the engine are absorbed.
-/

open Lightlike.TemperleyLieb Lightlike.TV

namespace Lightlike.Engine

/-- The triangle `{x, y, z}`. -/
abbrev tri (x y z : Fin 5) : Finset (Fin 5) := {x, y, z}

/-- The lower legs of the slot `m̂`, as labels (`slotLow`). -/
def slotLowL : Fin 5 → List (Finset (Fin 5)) :=
  ![[tri 1 2 4, tri 2 3 4], [tri 2 3 4, tri 0 2 4], [tri 0 1 4, tri 1 3 4], [tri 1 2 4, tri 0 1 4],
    [tri 0 1 3, tri 1 2 3]]

/-- The upper legs of the slot `m̂`, as labels (`slotUp`). -/
def slotUpL : Fin 5 → List (Finset (Fin 5)) :=
  ![[tri 1 2 3, tri 1 3 4], [tri 0 3 4, tri 0 2 3], [tri 0 1 3, tri 0 3 4], [tri 0 2 4, tri 0 1 2],
    [tri 0 1 2, tri 0 2 3]]

/-- **The signature of the slots**: the coupon `(r, m)` goes from the lower to the upper legs of `m̂` (`r = false`)
or from the upper to the lower legs (`r = true`). -/
def sig15 : Sig (Finset (Fin 5)) where
  C := Bool × Fin 5
  src c := if c.1 then slotUpL c.2 else slotLowL c.2
  tgt c := if c.1 then slotLowL c.2 else slotUpL c.2

/-- **The plain 15j network as an engine word**, crossings of sense `s` (`net15jShape`, in the order of application). -/
def net15jWord (s : Sense) : Word (Finset (Fin 5)) sig15 :=
  sl 0 (.cup (tri 0 2 4)) ++ sl 1 (.cup (tri 1 2 4)) ++ sl 3 (.cup (tri 2 3 4)) ++ sl 2 (.cup (tri 0 1 4)) ++
  sl 1 (.coupon (false, 3)) ++ sl 4 (.coupon (false, 0)) ++ sl 6 (.coupon (false, 1)) ++ sl 0 (.cap (tri 0 2 4)) ++
  sl 2 (.X (tri 1 2 3) (tri 1 3 4) s) ++ sl 3 (.X (tri 1 2 3) (tri 0 3 4) s) ++ sl 4 (.cup (tri 0 1 3)) ++
  sl 1 (.coupon (false, 2)) ++ sl 5 (.coupon (false, 4)) ++ sl 2 (.cap (tri 0 3 4)) ++ sl 1 (.cap (tri 0 1 3)) ++
  sl 2 (.cap (tri 0 2 3)) ++ sl 0 (.cap (tri 0 1 2))

/-- The vertical reflection of a slice of `net15jWord`. -/
def vreflSlice (s : Slice (Finset (Fin 5)) sig15) : Slice (Finset (Fin 5)) sig15 :=
  match s.g with
  | .cup ℓ => ⟨s.k, .cap ℓ⟩
  | .cap ℓ => ⟨s.k, .cup ℓ⟩
  | .X ℓ m σ => ⟨s.k, .X m ℓ σ⟩
  | .coupon c => ⟨s.k, .coupon (!c.1, c.2)⟩
  | g => ⟨s.k, g⟩

/-- **The network of a node as an engine word**: plain or reflected, with crossings of sense `neg` for the mirror
image. -/
def net15jTerm (κ : NodeKind) : Word (Finset (Fin 5)) sig15 :=
  let w := net15jWord (if κ.inv then .neg else .pos)
  if κ.refl then (w.map vreflSlice).reverse else w

/-- The engine terms of the four kinds are closed words. -/
theorem net15jTerm_typed (κ : NodeKind) : Word.Typed (net15jTerm κ) [] [] := by
  unfold Word.Typed
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- **No free loop**: every band of a 15j network ends at slots (by the kernel, for the four kinds). -/
theorem net15jTerm_freeLoops (κ : NodeKind) : Word.freeLoops [] (net15jTerm κ) = some 0 := by
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

section congrD

variable {k : Type*} [Field k] {L : Type} [DecidableEq L] {S : Sig L}

/-- The operator of a generator reads the coupon interpretation only at its own coupon. -/
lemma Gen.op_congr_D (a : kˣ) (ν : L → ℕ) {D D' : S.C → Module.End k (ModelSpace k)} (g : Gen L S)
    (h : ∀ c, g = .coupon c → D c = D' c) : g.op a ν D = g.op a ν D' := by
  cases g with
  | coupon c => simp only [Gen.op, h c rfl]
  | X ℓ m s => cases s <;> rfl
  | tw ℓ s => cases s <;> rfl
  | _ => rfl

/-- The raw operator of a generator reads the coupon interpretation only at its own coupon. -/
lemma Gen.opRaw_congr_D (a : kˣ) (ν : L → ℕ) {D D' : S.C → Module.End k (ModelSpace k)} (g : Gen L S)
    (h : ∀ c, g = .coupon c → D c = D' c) : g.opRaw a ν D = g.opRaw a ν D' := by
  cases g with
  | coupon c => simp only [Gen.opRaw, h c rfl]
  | X ℓ m s => cases s <;> rfl
  | tw ℓ s => cases s <;> rfl
  | _ => rfl

/-- **The evaluation of a word reads the coupon interpretation only at the coupons of the word.** -/
lemma Word.evalFrom_congr_D (a : kˣ) (ν : L → ℕ) {D D' : S.C → Module.End k (ModelSpace k)} :
    ∀ (w : Word L S) (X : List L), (∀ s ∈ w, ∀ c, s.g = .coupon c → D c = D' c) →
      Word.evalFrom a ν D X w = Word.evalFrom a ν D' X w
  | [], _, _ => rfl
  | s :: w, X, h => by
    rw [Word.evalFrom, Word.evalFrom, Word.evalFrom_congr_D a ν w _ fun s' hs' => h s' (List.mem_cons_of_mem _ hs'),
      Gen.op_congr_D a ν s.g (h s List.mem_cons_self)]

/-- The same for the raw evaluation. -/
lemma Word.evalRawFrom_congr_D (a : kˣ) (ν : L → ℕ) {D D' : S.C → Module.End k (ModelSpace k)} :
    ∀ (w : Word L S) (X : List L), (∀ s ∈ w, ∀ c, s.g = .coupon c → D c = D' c) →
      Word.evalRawFrom a ν D X w = Word.evalRawFrom a ν D' X w
  | [], _, _ => rfl
  | s :: w, X, h => by
    rw [Word.evalRawFrom, Word.evalRawFrom,
      Word.evalRawFrom_congr_D a ν w _ fun s' hs' => h s' (List.mem_cons_of_mem _ hs'),
      Gen.opRaw_congr_D a ν s.g (h s List.mem_cons_self)]

/-- Whether a word has no vertex. -/
def Word.noVertex (w : Word L S) : Bool :=
  w.all fun s => match s.g with
    | .V _ _ _ | .W _ _ _ => false
    | _ => true

/-- A word with no vertex has admissible vertices. -/
lemma Word.vertexAdm_of_noVertex (ν : L → ℕ) {w : Word L S} (h : w.noVertex = true) : Word.VertexAdm ν w := by
  intro s hs
  have := List.all_eq_true.1 h s hs
  cases hg : s.g <;> simp_all

end congrD

/-- Whether every coupon of a word is oriented `r`. -/
def couponsOriented (r : Bool) (w : Word (Finset (Fin 5)) sig15) : Bool :=
  w.all fun s => match s.g with
    | .coupon c => c.1 == r
    | _ => true

/-- The coupons of the term of a node have its orientation (by the kernel). -/
theorem net15jTerm_couponsOriented (κ : NodeKind) : couponsOriented κ.refl (net15jTerm κ) = true := by
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- The term of a node has no vertex (by the kernel). -/
theorem net15jTerm_noVertex (κ : NodeKind) : (net15jTerm κ).noVertex = true := by
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- The labels the term of a node reads are triangles (by the kernel). -/
theorem net15jTerm_labels_card (κ : NodeKind) : ∀ t ∈ Word.labels [] (net15jTerm κ), t.card = 3 := by
  rcases κ with ⟨_ | _, _ | _⟩ <;> decide +kernel

/-- **The raw evaluation of the term of a node is the library's network**, factor by factor (`net15jDQ` for a
plain node, `net15jDR` for a reflected one), the slot `m̂` read as `D m`. -/
theorem evalRaw_net15jTerm (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (θ : ℝ)
    (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) :
    Word.evalRawFrom (aHalf θ) J (fun c : Bool × Fin 5 => D c.2) [] (net15jTerm κ) = κ.word J θ D := by
  rcases κ with ⟨_ | _, _ | _⟩ <;>
  simp only [net15jTerm, net15jWord, vreflSlice, sl, Bool.false_eq_true, if_false, if_true, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.append_assoc,
    Word.evalRawFrom, Slice.apply, Gen.src, Gen.tgt, sig15, slotLowL, slotUpL, Gen.opRaw, Gen.op, colSum,
    List.take, List.drop, List.map, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, NodeKind.word, net15jDQ, net15jDR, net15jShape,
    Blk15.evalQ, Blk15.evalR, slotPos, crossCoef, Sense.coef, List.prod_cons, List.prod_nil, mul_one, one_mul,
    mul_assoc, sh_nestCup, sh_nestCap, sh_bundleX_gen, sh_zero_left, aHalf_sq, eA, two_mul, add_zero, zero_add,
    add_assoc, add_comm, add_left_comm, Nat.add_sub_cancel]

/-- **The glued 15j networks are engine terms**/-- **The glued 15j networks are engine terms**: the closed value of the network of a node is that of the engine's
evaluation of its term, with the slot `m̂` interpreted by `D m`, for slot operators that absorb the projectors of
their legs and the ten triangle colours within the level. -/
theorem closedVal_word_eq_eval (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (θ : ℝ)
    (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (hlev : ∀ t : Finset (Fin 5), t.card = 3 → Level (aHalf θ) (J t))
    (hD : ∀ m, projOn (aHalf θ) J (sig15.tgt (κ.refl, m)) * D m * projOn (aHalf θ) J (sig15.src (κ.refl, m)) =
      D m)
    (hloc : ∀ m, IsLocal (colSum J (sig15.src (κ.refl, m))) (colSum J (sig15.tgt (κ.refl, m))) (D m)) :
    closedVal (κ.word J θ D) = closedVal (Word.eval (S := sig15) (aHalf θ) J (fun c : Bool × Fin 5 => D c.2) [] (net15jTerm κ)) := by
  -- the coupons of the other orientation do not occur: interpret them by `0`, so that every coupon absorbs
  set D' : Bool × Fin 5 → Module.End ℂ (ModelSpace ℂ) := fun c => if c.1 = κ.refl then D c.2 else 0 with hD'
  have hor : ∀ s ∈ net15jTerm κ, ∀ c, s.g = Gen.coupon c → (fun c : Bool × Fin 5 => D c.2) c = D' c := by
    intro s hs c hc
    have h := List.all_eq_true.1 (net15jTerm_couponsOriented κ) s hs
    simp only [hc, beq_iff_eq] at h
    simp [hD', h]
  have hproj : CouponProj (aHalf θ) J D' := by
    rintro ⟨r, m⟩
    by_cases hr : r = κ.refl
    · subst hr
      simpa [hD'] using hD m
    · simp [hD', hr]
  have hloc' : CouponLocal J D' := by
    rintro ⟨r, m⟩
    by_cases hr : r = κ.refl
    · subst hr
      simpa [hD'] using hloc m
    · simp only [hD', hr, if_false]
      intro Y
      simp
  have hlev' : ∀ t ∈ Word.labels [] (net15jTerm κ), Level (aHalf θ) (J t) :=
    fun t ht => hlev t (net15jTerm_labels_card κ t ht)
  have h := eval_eq_evalRaw (aHalf θ) J D' hproj hloc' hlev' (net15jTerm_typed κ) (net15jTerm_freeLoops κ)
    (Word.vertexAdm_of_noVertex J (net15jTerm_noVertex κ))
  unfold Word.eval at h ⊢
  rw [Word.evalFrom_congr_D _ _ _ _ hor, h, Word.evalRawFrom_congr_D _ _ _ _ (fun s hs c hc => (hor s hs c hc).symm),
    evalRaw_net15jTerm]
  simp [projOn]

end Lightlike.Engine
