import Lightlike.TuraevViro.GlobalJoinSlots
import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.MidBandRect
import Lightlike.TuraevViro.Star33GlueRoot
import Lightlike.TuraevViro.Star33GlueSchur

/-!
# The 15j network cut at any tetrahedron, glued at the root of unity

The slotted 15j word `net15jD` is a product of seventeen factors: rainbows of caps and cups, two bundle crossings and
the five slots. This file treats the factors by their shape (`Blk15`), so that one argument serves every slot:

* `ChainFits`, `chainW`: a product of factors fits on `w` strands and leaves `chainW` strands. A fitting product is a
  word of the Temperley–Lieb model (`isTLWord_chain`) and is entrywise continuous in the angle (`entryCont_chain`),
  given the same for the operators in its slots.
* `net15jShape`: the factors of `net15jD`; it fits on no strands and leaves none (`net15jShape_fits`).
* `net15jD_split`: at every slot `m̂`, the word is `A * sh p X * B` with the operator `X` of the slot, `A` and `B`
  products of the other factors, `B` creating `p + n + t` strands and `A` closing `p + n' + t`, where `n`, `n'` are
  the numbers of strands of the lower and upper legs of the slot.
* **Fusion in place at every slot** (`closedVal_net15jD_slot_Qab_root`, `closedVal_net15jD_slot_Qcd_root`) and
  **gluing at every slot** (`closedVal_net15jD_slot_glue_root`), at `q = e^{±iπ/r}`: the band theorem
  `closedVal_mid_band_Qab_root` applied at the position of the slot.
* For the 15j network itself: `net15jCutAt m X`, the network with the dumbbell of `m̂` replaced by `X`; with
  `V_j W_i` of one channel `e` in the slot it is the network with `I m = e` (`net15jCutAt_Vop_mul_Wop`); and its gluing
  at every slot at the root of unity (`closedVal_net15jCutAt_glue_root`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The factors of the slotted 15j word, by shape: a rainbow of caps or of cups, a bundle crossing, or a slot. -/
inductive Blk15
  | cap (l i : ℕ)
  | cup (l i : ℕ)
  | cross (s m n : ℕ)
  | slot (m : Fin 5)

namespace Blk15

variable (J : Finset (Fin 5) → ℕ)

/-- The number of strands of the lower legs of the slot `m̂`. -/
def lowW (m : Fin 5) : ℕ := (slotLow J m).1 + (slotLow J m).2

/-- The number of strands of the upper legs of the slot `m̂`. -/
def upW (m : Fin 5) : ℕ := (slotUp J m).1 + (slotUp J m).2

/-- The operator of a factor at `q = a²`, with `D m` in the slot `m̂` at its position. -/
noncomputable def eval (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) : Blk15 → Module.End k (ModelSpace k)
  | cap l i => nestCap (a ^ 2) l i
  | cup l i => nestCup (a ^ 2) l i
  | cross s m n => bandCross a s m n
  | slot m => sh (slotPos J m) (D m)

/-- The number of strands after a factor, from the number `w` before it. -/
def outW : Blk15 → ℕ → ℕ
  | cap _ i, w => w - 2 * i
  | cup _ i, w => w + 2 * i
  | cross _ _ _, w => w
  | slot m, w => w - lowW J m + upW J m

/-- A factor fits on `w` strands. -/
def Fits : Blk15 → ℕ → Prop
  | cap l i, w => l + 2 * i ≤ w
  | cup l _, w => l ≤ w
  | cross s m n, w => s + m + n ≤ w
  | slot m, w => slotPos J m + lowW J m ≤ w

/-- The slot of a factor, if it is one. -/
def slotOf : Blk15 → Option (Fin 5)
  | slot m => some m
  | _ => none

end Blk15

section chain

variable (J : Finset (Fin 5) → ℕ)

/-- The number of strands after a product of factors (the last factor acts first), from `w` strands. -/
def chainW : List Blk15 → ℕ → ℕ
  | [], w => w
  | b :: L, w => b.outW J (chainW L w)

/-- Every factor of a product fits on the strands left by the factors after it, from `w` strands. -/
def ChainFits : List Blk15 → ℕ → Prop
  | [], _ => True
  | b :: L, w => ChainFits L w ∧ b.Fits J (chainW J L w)

lemma chainW_append (L₁ L₂ : List Blk15) (w : ℕ) : chainW J (L₁ ++ L₂) w = chainW J L₁ (chainW J L₂ w) := by
  induction L₁ with
  | nil => rfl
  | cons b L ih => simp only [List.cons_append, chainW, ih]

lemma chainFits_append (L₁ L₂ : List Blk15) (w : ℕ) :
    ChainFits J (L₁ ++ L₂) w ↔ ChainFits J L₂ w ∧ ChainFits J L₁ (chainW J L₂ w) := by
  induction L₁ with
  | nil => simp [ChainFits]
  | cons b L ih => simp only [List.cons_append, ChainFits, ih, chainW_append, and_assoc]

/-- **A fitting product of factors is a word** of the model, from `w` strands to `chainW` strands, given that the
operators in its slots are words from their lower legs to their upper legs. -/
theorem isTLWord_chain (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) {L : List Blk15} {w : ℕ}
    (hL : ChainFits J L w)
    (hD : ∀ m, Blk15.slot m ∈ L → IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) (D m)) :
    IsTLWord (a ^ 2) w (chainW J L w) ((L.map (Blk15.eval J a D)).prod) := by
  induction L with
  | nil => simpa [chainW] using IsTLWord.one (q := a ^ 2) w
  | cons b L ih =>
    obtain ⟨hL, hb⟩ := hL
    have ih' := ih hL (fun m hm => hD m (List.mem_cons_of_mem _ hm))
    rw [List.map_cons, List.prod_cons]
    refine IsTLWord.mul ?_ ih'
    cases b with
    | cap l i =>
      simp only [Blk15.Fits] at hb
      exact IsTLWord.cast_counts (isTLWord_nestCap (a ^ 2) (l := l) (m := chainW J L w - 2 * i) (by omega) i) (by omega)
        rfl
    | cup l i => exact isTLWord_nestCup (a ^ 2) hb i
    | cross s m n => exact isTLWord_bundleX a hb
    | slot m =>
      simp only [Blk15.Fits] at hb
      have h := ((hD m List.mem_cons_self).sh (slotPos J m)).widen
        (chainW J L w - slotPos J m - Blk15.lowW J m)
      exact IsTLWord.cast_counts h (by omega) (by simp only [chainW, Blk15.outW]; omega)

/-- **A fitting product of factors is entrywise continuous** in the angle, on every wider window, given the same for
the operators in its slots. -/
theorem entryCont_chain (θ₀ : ℝ) (D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)) {L : List Blk15} {w : ℕ}
    (hL : ChainFits J L w)
    (hD : ∀ m, Blk15.slot m ∈ L → ∀ w', EntryCont (Blk15.lowW J m + w') (Blk15.upW J m + w') (fun θ => D θ m) θ₀) :
    ∀ w', EntryCont (w + w') (chainW J L w + w') (fun θ => (L.map (Blk15.eval J (aHalf θ) (D θ))).prod) θ₀ := by
  induction L with
  | nil => intro w'; simpa [chainW] using EntryCont.one (w + w') θ₀
  | cons b L ih =>
    obtain ⟨hL, hb⟩ := hL
    intro w'
    have ih' := ih hL (fun m hm => hD m (List.mem_cons_of_mem _ hm)) w'
    simp only [List.map_cons, List.prod_cons]
    refine EntryCont.mul ?_ ih'
    cases b with
    | cap l i =>
      simp only [Blk15.Fits] at hb
      have h := entryCont_nestCap (l := l) θ₀ i (chainW J L w + w') (by omega)
      have e : (fun θ => Blk15.eval J (aHalf θ) (D θ) (Blk15.cap l i)) =
          fun θ => (nestCap (qE θ) l i : Module.End ℂ (ModelSpace ℂ)) := by
        funext θ; simp only [Blk15.eval, aHalf_sq]
      rw [e]
      exact h.cast_counts rfl (by simp only [chainW, Blk15.outW]; omega)
    | cup l i =>
      have h := entryCont_nestCup (c := chainW J L w + w') (l := l) (by simp only [Blk15.Fits] at hb; omega) θ₀ i
      have e : (fun θ => Blk15.eval J (aHalf θ) (D θ) (Blk15.cup l i)) =
          fun θ => (nestCup (qE θ) l i : Module.End ℂ (ModelSpace ℂ)) := by
        funext θ; simp only [Blk15.eval, aHalf_sq]
      rw [e]
      exact h.cast_counts rfl (by simp only [chainW, Blk15.outW]; omega)
    | cross s m n =>
      simp only [Blk15.Fits] at hb
      exact (entryCont_bundleX (N := chainW J L w + w') θ₀ s m n (by omega)).cast_counts rfl
        (by simp only [chainW, Blk15.outW])
    | slot m =>
      simp only [Blk15.Fits] at hb
      have h := (hD m List.mem_cons_self (chainW J L w - slotPos J m - Blk15.lowW J m + w')).sh (slotPos J m)
      exact h.cast_counts (by omega) (by simp only [chainW, Blk15.outW]; omega)

end chain

section shape

variable (J : Finset (Fin 5) → ℕ)

/-- **The factors of the slotted 15j word** `net15jD`, by shape. -/
def net15jShape : List Blk15 :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  [.cap 0 f012, .cap (2 * f012) f023, .cap f012 f013, .cap (f012 + f013) f034, .slot 4, .slot 2,
    .cup (f012 + f014 + f134 + f034) f013, .cross (f012 + f014 + f134) f123 f034, .cross (f012 + f014) f123 f134,
    .cap 0 f024, .slot 1, .slot 0, .slot 3, .cup (f024 + f124) f014, .cup (f024 + 2 * f124) f234,
    .cup f024 f124, .cup 0 f024]

/-- The slotted word is the product of its factors. -/
theorem net15jD_eq_shape (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) :
    net15jD a J D = ((net15jShape J).map (Blk15.eval J a D)).prod := by
  simp only [net15jD, net15jShape, Blk15.eval, slotPos, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  rfl

/-- The positions and legs of the five slots. -/
lemma slot_data :
    slotPos J 0 = 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} ∧
    slotLow J 0 = (J {1, 2, 4}, J {2, 3, 4}) ∧
    slotUp J 0 = (J {1, 2, 3}, J {1, 3, 4}) ∧
    slotPos J 1 = 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} ∧
    slotLow J 1 = (J {2, 3, 4}, J {0, 2, 4}) ∧
    slotUp J 1 = (J {0, 3, 4}, J {0, 2, 3}) ∧
    slotPos J 2 = J {0, 1, 2} ∧
    slotLow J 2 = (J {0, 1, 4}, J {1, 3, 4}) ∧
    slotUp J 2 = (J {0, 1, 3}, J {0, 3, 4}) ∧
    slotPos J 3 = J {0, 2, 4} ∧
    slotLow J 3 = (J {1, 2, 4}, J {0, 1, 4}) ∧
    slotUp J 3 = (J {0, 2, 4}, J {0, 1, 2}) ∧
    slotPos J 4 = J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} ∧
    slotLow J 4 = (J {0, 1, 3}, J {1, 2, 3}) ∧
    slotUp J 4 = (J {0, 1, 2}, J {0, 2, 3}) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **The factors fit**: from no strands, every factor fits and none are left. A computation on the shape. -/
theorem net15jShape_fits : ChainFits J (net15jShape J) 0 ∧ chainW J (net15jShape J) 0 = 0 := by
  obtain ⟨p0, l0, u0, p1, l1, u1, p2, l2, u2, p3, l3, u3, p4, l4, u4⟩ := slot_data J
  simp only [net15jShape, ChainFits, chainW, Blk15.Fits, Blk15.outW, Blk15.lowW, Blk15.upW, p0, l0, u0, p1, l1, u1,
    p2, l2, u2, p3, l3, u3, p4, l4, u4, true_and]
  and_intros <;> omega

lemma map_slotOf_net15jShape : (net15jShape J).map Blk15.slotOf =
    [none, none, none, none, some 4, some 2, none, none, none, none, some 1, some 0, some 3, none, none, none,
      none] := rfl

/-- The index of the slot `m̂` among the factors of `net15jShape`. -/
def slotIdx : Fin 5 → ℕ := ![11, 10, 5, 12, 4]

/-- The factors before the slot `m̂` (applied after it). -/
def net15jPre (m : Fin 5) : List Blk15 := (net15jShape J).take (slotIdx m)

/-- The factors after the slot `m̂` (applied before it). -/
def net15jSuf (m : Fin 5) : List Blk15 := (net15jShape J).drop (slotIdx m + 1)

/-- The slot `m̂` sits between its prefix and suffix (a computation on the shape). -/
theorem net15jShape_eq_pre_suf (m : Fin 5) : net15jShape J = net15jPre J m ++ Blk15.slot m :: net15jSuf J m := by
  fin_cases m <;> rfl

lemma not_mem_pre_suf (m : Fin 5) :
    some m ∉ (net15jPre J m).map Blk15.slotOf ∧ some m ∉ (net15jSuf J m).map Blk15.slotOf := by
  rw [net15jPre, net15jSuf, List.map_take, List.map_drop, map_slotOf_net15jShape]
  fin_cases m <;> decide

lemma ne_of_mem_of_not_mem {L : List Blk15} {m m' : Fin 5} (h : some m ∉ L.map Blk15.slotOf)
    (hm' : Blk15.slot m' ∈ L) : m' ≠ m := by
  rintro rfl
  exact h (List.mem_map.mpr ⟨_, hm', rfl⟩)

/-- The strands to the right of the slot `m̂`. -/
def net15jPad (m : Fin 5) : ℕ := chainW J (net15jSuf J m) 0 - slotPos J m - Blk15.lowW J m

/-- **The slotted word split at any slot**: the prefix and the suffix of the slot `m̂` do not contain it; the suffix
creates `slotPos m + lowW m + pad` strands from none, and the prefix closes `slotPos m + upW m + pad`. -/
theorem net15jD_split (m : Fin 5) :
    (∀ (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (X : Module.End k (ModelSpace k)),
        net15jD a J (Function.update D m X) = ((net15jPre J m).map (Blk15.eval J a D)).prod * sh (slotPos J m) X *
          ((net15jSuf J m).map (Blk15.eval J a D)).prod) ∧
      ChainFits J (net15jSuf J m) 0 ∧ chainW J (net15jSuf J m) 0 = slotPos J m + Blk15.lowW J m + net15jPad J m ∧
      ChainFits J (net15jPre J m) (slotPos J m + Blk15.upW J m + net15jPad J m) ∧
      chainW J (net15jPre J m) (slotPos J m + Blk15.upW J m + net15jPad J m) = 0 ∧
      (∀ m', Blk15.slot m' ∈ net15jPre J m → m' ≠ m) ∧ (∀ m', Blk15.slot m' ∈ net15jSuf J m → m' ≠ m) := by
  obtain ⟨h1, h2⟩ := not_mem_pre_suf J m
  have hL := net15jShape_eq_pre_suf J m
  obtain ⟨hfit, hw⟩ := net15jShape_fits J
  rw [hL, chainFits_append] at hfit
  rw [hL, chainW_append] at hw
  obtain ⟨⟨hf2, hfs⟩, hf1⟩ := hfit
  simp only [chainW, Blk15.Fits, Blk15.outW] at hfs hf1 hw
  refine ⟨fun a D X => ?_, hf2, by simp only [net15jPad]; omega, ?_, ?_,
    fun m' hm' => ne_of_mem_of_not_mem h1 hm', fun m' hm' => ne_of_mem_of_not_mem h2 hm'⟩
  · have e : ∀ L : List Blk15, some m ∉ L.map Blk15.slotOf →
        L.map (Blk15.eval J a (Function.update D m X)) = L.map (Blk15.eval J a D) := fun L hL' =>
      List.map_congr_left fun b hb => by
        cases b with
        | slot m' =>
          simp only [Blk15.eval, Function.update_of_ne (ne_of_mem_of_not_mem hL' hb)]
        | _ => rfl
    rw [net15jD_eq_shape, hL, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      e _ h1, e _ h2, ← mul_assoc]
    simp only [Blk15.eval, Function.update_self]
  · rwa [show slotPos J m + Blk15.upW J m + net15jPad J m =
      chainW J (net15jSuf J m) 0 - Blk15.lowW J m + Blk15.upW J m by simp only [net15jPad]; omega]
  · rwa [show slotPos J m + Blk15.upW J m + net15jPad J m =
      chainW J (net15jSuf J m) 0 - Blk15.lowW J m + Blk15.upW J m by simp only [net15jPad]; omega]

/-- The product of the factors before the slot `m̂`. -/
noncomputable def net15jPreOp (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  ((net15jPre J m).map (Blk15.eval J a D)).prod

/-- The product of the factors after the slot `m̂`. -/
noncomputable def net15jSufOp (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  ((net15jSuf J m).map (Blk15.eval J a D)).prod

end shape

section root

variable (J : Finset (Fin 5) → ℕ)

/-- The channels of the legs `x, y` within the level `r`. -/
abbrev chanR (r x y : ℕ) : Finset ℕ := (Finset.range (min x y + 1)).filter (fun i => x + y - i ≤ r - 2)

/-- The prefix and suffix of the slotted word at the slot `m̂`, as words and continuous families. -/
theorem net15jD_split_root (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀) :
    ∃ A B : ℝ → Module.End ℂ (ModelSpace ℂ), ∃ t : ℕ,
      A = (fun θ => net15jPreOp J (aHalf θ) (D θ) m) ∧ B = (fun θ => net15jSufOp J (aHalf θ) (D θ) m) ∧
      t = net15jPad J m ∧
      (∀ θ X, net15jD (aHalf θ) J (Function.update (D θ) m X) = A θ * sh (slotPos J m) X * B θ) ∧
      (∀ θ, IsTLWord (qE θ) (slotPos J m + Blk15.upW J m + t) 0 (A θ)) ∧
      (∀ θ, IsTLWord (qE θ) 0 (slotPos J m + Blk15.lowW J m + t) (B θ)) ∧
      (∀ w, EntryCont (slotPos J m + Blk15.upW J m + t + w) w A θ₀) ∧
      (∀ w, EntryCont w (slotPos J m + Blk15.lowW J m + t + w) B θ₀) := by
  obtain ⟨heq, hf2, hw2, hf1, hw1, h1, h2⟩ := net15jD_split (k := ℂ) J m
  refine ⟨fun θ => net15jPreOp J (aHalf θ) (D θ) m, fun θ => net15jSufOp J (aHalf θ) (D θ) m, net15jPad J m,
    rfl, rfl, rfl, fun θ X => heq _ _ X, fun θ => ?_, fun θ => ?_, fun w => ?_, fun w => ?_⟩
  · have h := isTLWord_chain J (aHalf θ) (D θ) hf1 (fun m' hm' => by rw [aHalf_sq]; exact hD θ m' (h1 m' hm'))
    rwa [aHalf_sq, hw1] at h
  · have h := isTLWord_chain J (aHalf θ) (D θ) hf2 (fun m' hm' => by rw [aHalf_sq]; exact hD θ m' (h2 m' hm'))
    rwa [aHalf_sq, hw2] at h
  · have h := entryCont_chain J θ₀ D hf1 (fun m' hm' => hDc m' (h1 m' hm')) w
    rwa [hw1, zero_add] at h
  · have h := entryCont_chain J θ₀ D hf2 (fun m' hm' => hDc m' (h2 m' hm')) w
    rwa [hw2, zero_add] at h

/-- **Fusion in place at the lower legs of any slot**, at the root of unity: in the slotted word with `Z Q(a, b)` in
the slot `m̂` (`a, b` its lower legs), `Q(a, b)` becomes the sum of `κ_i⁻¹ V_i W_i` over the channels within the
level. -/
theorem closedVal_net15jD_slot_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (ha : 1 ≤ (slotLow J m).1) (hb : 1 ≤ (slotLow J m).2) (ha' : (slotLow J m).1 ≤ r - 2)
    (hb' : (slotLow J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) Z θ₀) :
    closedVal (net15jD (aHalf θ₀) J
        (Function.update (D θ₀) m (Z θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2))) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
        closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
          (Z θ₀ * (Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)))) := by
  obtain ⟨A, B, t, -, -, -, heq, hA, hB, hAc, hBc⟩ := net15jD_split_root J θ₀ m hD hDc
  have hT : ∀ θ, IsTLWord (qE θ) (slotPos J m + ((slotLow J m).1 + (slotLow J m).2) + t) 0
      (A θ * sh (slotPos J m) (Z θ)) := fun θ =>
    (hA θ).mul (IsTLWord.cast_counts (((hZ θ).sh (slotPos J m)).widen t) (by simp only [Blk15.lowW]; omega) (by omega))
  have hTc : ∀ w, EntryCont (slotPos J m + ((slotLow J m).1 + (slotLow J m).2) + t + w) w
      (fun θ => A θ * sh (slotPos J m) (Z θ)) θ₀ := fun w =>
    (hAc w).mul (((hZc (t + w)).sh (slotPos J m)).cast_counts (by simp only [Blk15.lowW]; omega) (by omega))
  have key := closedVal_mid_band_Qab_root hθ₀ hr (s := slotPos J m) (t := t) ha hb ha' hb' hT hB hTc hBc
  simp only [heq, sh_mul, mul_assoc] at key ⊢
  exact key

/-- **Fusion in place at the upper legs of any slot**, at the root of unity. -/
theorem closedVal_net15jD_slot_Qcd_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (hc : 1 ≤ (slotUp J m).1) (hd : 1 ≤ (slotUp J m).2) (hc' : (slotUp J m).1 ≤ r - 2)
    (hd' : (slotUp J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) Z θ₀) :
    closedVal (net15jD (aHalf θ₀) J
        (Function.update (D θ₀) m (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * Z θ₀))) =
      ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2, (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ *
        closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
          (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Z θ₀))) := by
  obtain ⟨A, B, t, -, -, -, heq, hA, hB, hAc, hBc⟩ := net15jD_split_root J θ₀ m hD hDc
  have hB' : ∀ θ, IsTLWord (qE θ) 0 (slotPos J m + ((slotUp J m).1 + (slotUp J m).2) + t)
      (sh (slotPos J m) (Z θ) * B θ) := fun θ =>
    (IsTLWord.cast_counts (((hZ θ).sh (slotPos J m)).widen t) (by omega) (by simp only [Blk15.upW]; omega)).mul (hB θ)
  have hBc' : ∀ w, EntryCont w (slotPos J m + ((slotUp J m).1 + (slotUp J m).2) + t + w)
      (fun θ => sh (slotPos J m) (Z θ) * B θ) θ₀ := fun w =>
    (((hZc (t + w)).sh (slotPos J m)).cast_counts (by omega) (by simp only [Blk15.upW]; omega)).mul (hBc w)
  have key := closedVal_mid_band_Qab_root hθ₀ hr (s := slotPos J m) (t := t) hc hd hc' hd' hA hB' hAc hBc'
  simp only [heq, sh_mul, mul_assoc] at key ⊢
  exact key

/-- **Gluing at any slot at the root of unity**: for `q = e^{±iπ/r}` and a continuous family of words `X` from the
lower legs `(a, b)` to the upper legs `(c, d)` of the slot `m̂` that meets the channels by Schur (`hS`), the slotted
word with `Q(c, d) X Q(a, b)` in the slot is the sum over the common channels `i, j` within the level of
`κ_j⁻¹ κ_i⁻¹ x_i` times the slotted word with `V_j(c, d) W_i(a, b)` there. One statement for all five slots. -/
theorem closedVal_net15jD_slot_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (ha : 1 ≤ (slotLow J m).1) (hb : 1 ≤ (slotLow J m).2) (ha' : (slotLow J m).1 ≤ r - 2)
    (hb' : (slotLow J m).2 ≤ r - 2) (hc : 1 ≤ (slotUp J m).1) (hd : 1 ≤ (slotUp J m).2)
    (hc' : (slotUp J m).1 ≤ r - 2) (hd' : (slotUp J m).2 ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (X θ))
    (hXc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∀ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
      Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * X θ₀ * Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i =
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          x i • jwAt (qE θ₀) 0 ((slotLow J m).1 + (slotLow J m).2 - 2 * i) else 0) :
    closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
        (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * X θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2))) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ * (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
            x i * closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
              (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)))
        else 0 := by
  have hdc : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  obtain ⟨A, B, t, -, -, -, heq, -⟩ := net15jD_split_root J θ₀ m hD hDc
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_
    (fun Y => closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m Y))) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hdc t (by omega)
  · intro z Y
    simp only [heq, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jD_slot_Qab_root J hθ₀ hr m hD hDc ha hb ha' hb'
      (Z := fun θ => Qab (qE θ) (slotUp J m).1 (slotUp J m).2 * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ))
      (fun w => (entryCont_Qab (N := Blk15.upW J m + w) (by simp only [Blk15.upW]; omega) θ₀
        (fun j hj => hdc j (by have := max_le hc' hd'; omega))).mul (hXc w))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ (slotLow J m).1 := by have := min_le_left (slotLow J m).1 (slotLow J m).2; omega
    have hib : i ≤ (slotLow J m).2 := by have := min_le_right (slotLow J m).1 (slotLow J m).2; omega
    exact closedVal_net15jD_slot_Qcd_root J hθ₀ hr m hD hDc hc hd hc' hd'
      (Z := fun θ => X θ * (Vop (qE θ) (slotLow J m).1 (slotLow J m).2 i * Wop (qE θ) (slotLow J m).1 (slotLow J m).2 i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hdc w))

end root

section net15j

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The two vertices of the dumbbell of every slot are admissible triads (a lookup in `Net15jAdmissible`). -/
theorem slot_triads (hT : Net15jAdmissible J I) (m : Fin 5) :
    IsTriad (slotLow J m).1 (slotLow J m).2 (I m) ∧ IsTriad (slotUp J m).1 (slotUp J m).2 (I m) := by
  obtain ⟨h4u, h2u, h4l, h2l, h1u, h0u, h3u, h1l, h0l, h3l⟩ := hT
  fin_cases m
  exacts [⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩]

/-- The legs of every slot are face colours. -/
theorem slot_legs_le {N : ℕ} (hJ : ∀ s, J s ≤ N) (m : Fin 5) :
    (slotLow J m).1 ≤ N ∧ (slotLow J m).2 ≤ N ∧ (slotUp J m).1 ≤ N ∧ (slotUp J m).2 ≤ N := by
  fin_cases m <;> exact ⟨hJ _, hJ _, hJ _, hJ _⟩

/-- **The dumbbell of every slot is a word** from its lower legs to its upper legs. -/
theorem isTLWord_net15jDumb (a : kˣ) (hT : Net15jAdmissible J I) (m : Fin 5) :
    IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) (net15jDumb a J I m) := by
  obtain ⟨hl, hu⟩ := slot_triads J I hT m
  obtain ⟨el, xl, yl⟩ := hl.arms
  obtain ⟨eu, xu, yu⟩ := hu.arms
  have hV := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (m := I m) xu yu (by omega)
  have hW := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (m := I m) xl yl (by omega)
  rw [Lightlike.TemperleyLieb.sh_zero_left] at hV hW
  exact IsTLWord.cast_counts (hV.mul hW) (by simp only [Blk15.lowW]; omega) (by simp only [Blk15.upW]; omega)

/-- **The dumbbell of every slot is entrywise continuous** in the angle at a root of unity. -/
theorem entryCont_net15jDumb {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ s, J s ≤ r - 2)
    (hI : ∀ m, I m ≤ r - 2) (hT : Net15jAdmissible J I) (m : Fin 5) (w : ℕ) :
    EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) (fun θ => net15jDumb (aHalf θ) J I m) θ₀ := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  obtain ⟨hl, hu⟩ := slot_triads J I hT m
  obtain ⟨el, xl, yl⟩ := hl.arms
  obtain ⟨eu, xu, yu⟩ := hu.arms
  obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le J hJ m
  have hIm := hI m
  have hV := entryCont_sh_Vop (p := 0) (m := I m + w) (N := r - 1) θ₀ xu yu (by omega) (by omega) (by omega)
    (by omega) hd
  have hW := entryCont_sh_Wop (p := 0) (m := I m + w) (N := r - 1) θ₀ xl yl (by omega) (by omega) (by omega)
    (by omega) hd
  have e : (fun θ => net15jDumb (aHalf θ) J I m) = fun θ =>
      sh 0 (Vop (qE θ) (slotUp J m).1 (slotUp J m).2 ((((slotUp J m).1 + (slotUp J m).2 - I m) / 2))) *
        sh 0 (Wop (qE θ) (slotLow J m).1 (slotLow J m).2 ((((slotLow J m).1 + (slotLow J m).2 - I m) / 2))) := by
    funext θ
    simp only [net15jDumb, arms15, aHalf_sq, Lightlike.TemperleyLieb.sh_zero_left]
  rw [e]
  exact (hV.mul hW).cast_counts (by simp only [Blk15.lowW]; omega) (by simp only [Blk15.upW]; omega)

/-- **The 15j network cut at the tetrahedron `m̂`**: the dumbbell of `m̂` replaced by the operator `X`, from the lower
legs of the slot to its upper legs. One definition for the five tetrahedra. -/
noncomputable def net15jCutAt (a : kˣ) (m : Fin 5) (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jD a J (Function.update (net15jDumb a J I) m X)

/-- **The closing identity at every slot**: the cut network with the dumbbell `V_j W_i` of a channel `e` in the slot
`m̂` is the 15j network with the tetrahedron colour `I m = e`. -/
theorem net15jCutAt_Vop_mul_Wop (a : kˣ) (m : Fin 5) (e : ℕ) (hT : Net15jAdmissible J (Function.update I m e))
    {i j : ℕ} (hi : i = arms15 (slotLow J m).1 (slotLow J m).2 e) (hj : j = arms15 (slotUp J m).1 (slotUp J m).2 e) :
    net15jCutAt J I a m (Vop (a ^ 2) (slotUp J m).1 (slotUp J m).2 j * Wop (a ^ 2) (slotLow J m).1 (slotLow J m).2 i) =
      net15j a J (Function.update I m e) := by
  rw [net15j_eq_net15jD a J _ hT, net15jCutAt]
  congr 1
  funext m'
  by_cases h : m' = m
  · subst h
    simp only [Function.update_self, net15jDumb, hi, hj]
  · simp only [Function.update_of_ne h, net15jDumb]

/-- **Gluing the 15j network at any tetrahedron at the root of unity**: `closedVal_net15jD_slot_glue_root` for the
cut network `net15jCutAt`, the other four dumbbells being words and continuous. -/
theorem closedVal_net15jCutAt_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2) (hT : Net15jAdmissible J I) (m : Fin 5)
    (ha : 1 ≤ (slotLow J m).1) (hb : 1 ≤ (slotLow J m).2) (hc : 1 ≤ (slotUp J m).1) (hd : 1 ≤ (slotUp J m).2)
    {X : ℝ → Module.End ℂ (ModelSpace ℂ)} (hX : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (X θ))
    (hXc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∀ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
      Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * X θ₀ * Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i =
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          x i • jwAt (qE θ₀) 0 ((slotLow J m).1 + (slotLow J m).2 - 2 * i) else 0) :
    closedVal (net15jCutAt J I (aHalf θ₀) m
        (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * X θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2)) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ * (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
            x i * closedVal (net15jCutAt J I (aHalf θ₀) m
              (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i))
        else 0 := by
  obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le J hJ m
  exact closedVal_net15jD_slot_glue_root J hθ₀ hr m (D := fun θ => net15jDumb (aHalf θ) J I)
    (fun θ m' _ => by rw [← aHalf_sq]; exact isTLWord_net15jDumb J I (aHalf θ) hT m')
    (fun m' _ w => entryCont_net15jDumb J I hθ₀ hr hJ hI hT m' w) ha hb l1 l2 hc hd u1 u2 hX hXc x hS

end net15j

section opened

variable (J : Finset (Fin 5) → ℕ)

/-- **The slotted word opened at the slot `m̂`**: the band operator of the slot (`midBandOpRect` of its prefix and
suffix), a word from the upper legs of the slot to its lower legs. Its Markov trace against the operator in the slot
is the closed word (`closedVal_net15jD_eq_mtr_openAt`); one definition for the five slots. -/
noncomputable def net15jOpenAt (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  midBandOpRect a (slotPos J m) (Blk15.lowW J m) (Blk15.upW J m) (net15jPad J m) (net15jPreOp J a D m)
    (net15jSufOp J a D m)

theorem isTLWord_net15jPreOp (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m')) :
    IsTLWord (a ^ 2) (slotPos J m + Blk15.upW J m + net15jPad J m) 0 (net15jPreOp J a D m) := by
  obtain ⟨-, -, -, hf1, hw1, h1, -⟩ := net15jD_split (k := k) J m
  have h := isTLWord_chain J a D hf1 (fun m' hm' => hD m' (h1 m' hm'))
  rwa [hw1] at h

theorem isTLWord_net15jSufOp (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m')) :
    IsTLWord (a ^ 2) 0 (slotPos J m + Blk15.lowW J m + net15jPad J m) (net15jSufOp J a D m) := by
  obtain ⟨-, hf2, hw2, -, -, -, h2⟩ := net15jD_split (k := k) J m
  have h := isTLWord_chain J a D hf2 (fun m' hm' => hD m' (h2 m' hm'))
  rwa [hw2] at h

/-- The opened word is a word from the upper legs of the slot to its lower legs. -/
theorem isTLWord_net15jOpenAt (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m')) :
    IsTLWord (a ^ 2) (Blk15.upW J m) (Blk15.lowW J m) (net15jOpenAt J a D m) :=
  midBandOpRect_word a (isTLWord_net15jPreOp J a D m hD) (isTLWord_net15jSufOp J a D m hD)

/-- The opened word is entrywise continuous in the angle. -/
theorem entryCont_net15jOpenAt (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont (Blk15.upW J m + w) (Blk15.lowW J m + w) (fun θ => net15jOpenAt J (aHalf θ) (D θ) m) θ₀ := by
  obtain ⟨A, B, t, rfl, rfl, rfl, -, -, -, hAc, hBc⟩ := net15jD_split_root J θ₀ m hD hDc
  exact entryCont_midBandOpRect hAc hBc w

/-- **The closed word is a trace against the opened word**, at every slot: for a word `Z` from the lower legs of
`m̂` to its upper legs, `⟨net15jD with Z in m̂⟩ = tr (O Z)` with `O` the opened word. -/
theorem closedVal_net15jD_eq_mtr_openAt (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m'))
    (hn : 1 ≤ Blk15.lowW J m) (hm : 1 ≤ Blk15.upW J m) {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) Z) :
    closedVal (net15jD a J (Function.update D m Z)) = mtr (a ^ 2) (Blk15.lowW J m) (net15jOpenAt J a D m * Z) := by
  rw [(net15jD_split (k := k) J m).1]
  exact closedVal_mid_band_eq_mtr_rect a hn hm (isTLWord_net15jPreOp J a D m hD) (isTLWord_net15jSufOp J a D m hD) hZ

/-- **The opened word represents the network**: the channel `e` of the opened word, read between a dual vertex of
the lower legs `(u, v)` and a vertex of the upper legs `(x, y)` of `m̂`, is the closed word with the dumbbell
`V_i(x, y) W_j(u, v)` of that channel in the slot. Hence the Schur coefficient of the opened word on the channel `e` is
`⟨network at e⟩ / Δ_e`, for the gluing (`closedVal_net15jD_slot_glue_root`) of another network along this one. -/
theorem mtr_Wop_net15jOpenAt_Vop (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m'))
    {x y u v i j : ℕ} (hup : Blk15.upW J m = x + y) (hlow : Blk15.lowW J m = u + v) (hn : 1 ≤ u + v)
    (hm : 1 ≤ x + y) (hix : i ≤ x) (hiy : i ≤ y) (hju : j ≤ u) (hjv : j ≤ v) (he : x + y - 2 * i = u + v - 2 * j) :
    mtr (a ^ 2) (x + y - 2 * i) (Wop (a ^ 2) u v j * net15jOpenAt J a D m * Vop (a ^ 2) x y i) =
      closedVal (net15jD a J (Function.update D m (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j))) := by
  have hO := isTLWord_net15jOpenAt J a D m hD
  rw [hup, hlow] at hO
  have hV := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (m := x + y - 2 * i) hix hiy (by omega)
  have hW := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (m := u + v - 2 * j) hju hjv (by omega)
  rw [Lightlike.TemperleyLieb.sh_zero_left] at hV hW
  have hV' : IsTLWord (a ^ 2) (x + y - 2 * i) (x + y) (Vop (a ^ 2) x y i) := hV.cast_counts rfl (by omega)
  have hW' : IsTLWord (a ^ 2) (u + v) (x + y - 2 * i) (Wop (a ^ 2) u v j) := hW.cast_counts (by omega) he.symm
  have hZ : IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j) := by
    rw [hup, hlow]; exact hV'.mul hW'
  rw [closedVal_net15jD_eq_mtr_openAt J a D m hD (by omega) (by omega) hZ, hlow]
  calc mtr (a ^ 2) (x + y - 2 * i) (Wop (a ^ 2) u v j * net15jOpenAt J a D m * Vop (a ^ 2) x y i)
      = mtr (a ^ 2) (x + y) (Vop (a ^ 2) x y i * (Wop (a ^ 2) u v j * net15jOpenAt J a D m)) :=
        mtr_mul_comm_word (a ^ 2) (hW'.mul hO) hV'
    _ = mtr (a ^ 2) (x + y) (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j * net15jOpenAt J a D m) := by rw [mul_assoc]
    _ = mtr (a ^ 2) (u + v) (net15jOpenAt J a D m * (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j)) :=
        mtr_mul_comm_word (a ^ 2) (hV'.mul hW') hO

end opened

section glue

/-- **Gluing two 15j networks along a tetrahedron, at any slots, at the root of unity.** The host `(Jh, Ih)` is cut
at its slot `m̂`, and the guest `(Jg, Ig)` is opened at its slot `n̂`, whose upper legs are the lower legs `(a, b)` of
`m̂` and whose lower legs are the upper legs `(c, d)` of `m̂`. The host with `Q(c, d) O Q(a, b)` in its slot (`O` the
opened guest) is the sum over the common channels `e = a + b - 2i = c + d - 2j` within the level of
`κ_j⁻¹ κ_i⁻¹ ⟨guest at e⟩ / Δ_e ⟨host at e⟩`, the networks at `e` carrying the dumbbell of the channel `e` in their
slot. One statement for every pair of slots with these legs. -/
theorem closedVal_net15jCutAt_glue_open_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 3 ≤ r)
    (Jh : Finset (Fin 5) → ℕ) (Ih : Fin 5 → ℕ) (hJh : ∀ s, Jh s ≤ r - 2) (hIh : ∀ m, Ih m ≤ r - 2)
    (hTh : Net15jAdmissible Jh Ih) (m : Fin 5)
    (Jg : Finset (Fin 5) → ℕ) (Ig : Fin 5 → ℕ) (hJg : ∀ s, Jg s ≤ r - 2) (hIg : ∀ m, Ig m ≤ r - 2)
    (hTg : Net15jAdmissible Jg Ig) (n : Fin 5) (hup : slotUp Jg n = slotLow Jh m) (hlow : slotLow Jg n = slotUp Jh m)
    (ha : 1 ≤ (slotLow Jh m).1) (hb : 1 ≤ (slotLow Jh m).2) (hc : 1 ≤ (slotUp Jh m).1) (hd : 1 ≤ (slotUp Jh m).2) :
    closedVal (net15jCutAt Jh Ih (aHalf θ₀) m (Qab (qE θ₀) (slotUp Jh m).1 (slotUp Jh m).2 *
        net15jOpenAt Jg (aHalf θ₀) (net15jDumb (aHalf θ₀) Jg Ig) n * Qab (qE θ₀) (slotLow Jh m).1 (slotLow Jh m).2)) =
      ∑ i ∈ chanR r (slotLow Jh m).1 (slotLow Jh m).2, ∑ j ∈ chanR r (slotUp Jh m).1 (slotUp Jh m).2,
        if (slotLow Jh m).1 + (slotLow Jh m).2 - 2 * i = (slotUp Jh m).1 + (slotUp Jh m).2 - 2 * j then
          (kapRec (qE θ₀) (slotUp Jh m).1 (slotUp Jh m).2 j)⁻¹ *
            (kapRec (qE θ₀) (slotLow Jh m).1 (slotLow Jh m).2 i)⁻¹ *
            (closedVal (net15jD (aHalf θ₀) Jg (Function.update (net15jDumb (aHalf θ₀) Jg Ig) n
                (Vop (qE θ₀) (slotLow Jh m).1 (slotLow Jh m).2 i * Wop (qE θ₀) (slotUp Jh m).1 (slotUp Jh m).2 j))) /
              chebD (loopVal (qE θ₀)) ((slotLow Jh m).1 + (slotLow Jh m).2 - 2 * i)) *
            closedVal (net15jCutAt Jh Ih (aHalf θ₀) m
              (Vop (qE θ₀) (slotUp Jh m).1 (slotUp Jh m).2 j * Wop (qE θ₀) (slotLow Jh m).1 (slotLow Jh m).2 i))
        else 0 := by
  set a := (slotLow Jh m).1 with ha_def
  set b := (slotLow Jh m).2 with hb_def
  set c := (slotUp Jh m).1 with hc_def
  set d := (slotUp Jh m).2 with hd_def
  have hwu : Blk15.upW Jg n = a + b := by simp only [Blk15.upW, hup]; rfl
  have hwl : Blk15.lowW Jg n = c + d := by simp only [Blk15.lowW, hlow]; rfl
  have hDg : ∀ θ m', m' ≠ n → IsTLWord (qE θ) (Blk15.lowW Jg m') (Blk15.upW Jg m') (net15jDumb (aHalf θ) Jg Ig m') :=
    fun θ m' _ => by rw [← aHalf_sq]; exact isTLWord_net15jDumb Jg Ig (aHalf θ) hTg m'
  have hDgc : ∀ m', m' ≠ n → ∀ w, EntryCont (Blk15.lowW Jg m' + w) (Blk15.upW Jg m' + w)
      (fun θ => net15jDumb (aHalf θ) Jg Ig m') θ₀ :=
    fun m' _ w => entryCont_net15jDumb Jg Ig hθ₀ (by omega) hJg hIg hTg m' w
  have hX : ∀ θ, IsTLWord (qE θ) (Blk15.lowW Jh m) (Blk15.upW Jh m)
      (net15jOpenAt Jg (aHalf θ) (net15jDumb (aHalf θ) Jg Ig) n) := fun θ => by
    have h := isTLWord_net15jOpenAt Jg (aHalf θ) (net15jDumb (aHalf θ) Jg Ig) n
      (fun m' hm' => by rw [aHalf_sq]; exact hDg θ m' hm')
    rw [aHalf_sq, hwu, hwl] at h
    exact h
  have hXc : ∀ w, EntryCont (Blk15.lowW Jh m + w) (Blk15.upW Jh m + w)
      (fun θ => net15jOpenAt Jg (aHalf θ) (net15jDumb (aHalf θ) Jg Ig) n) θ₀ := fun w =>
    (entryCont_net15jOpenAt Jg θ₀ n hDg hDgc w).cast_counts (by rw [hwu]; rfl) (by rw [hwl]; rfl)
  rw [closedVal_net15jCutAt_glue_root Jh Ih hθ₀ (by omega) hJh hIh hTh m ha hb hc hd hX hXc
    (schurCoef (qE θ₀) a b c d (net15jOpenAt Jg (aHalf θ₀) (net15jDumb (aHalf θ₀) Jg Ig) n))
    (schur_hS_root hθ₀ hr a b c d (hX θ₀))]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  split_ifs with he
  · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hia : i ≤ a := by have := min_le_left a b; omega
    have hib : i ≤ b := by have := min_le_right a b; omega
    have hjc : j ≤ c := by have := min_le_left c d; omega
    have hjd : j ≤ d := by have := min_le_right c d; omega
    have hjj : (c + d - (a + b - 2 * i)) / 2 = j := by omega
    have key := mtr_Wop_net15jOpenAt_Vop Jg (aHalf θ₀) (net15jDumb (aHalf θ₀) Jg Ig) n
      (fun m' _ => isTLWord_net15jDumb Jg Ig (aHalf θ₀) hTg m') hwu hwl (by omega) (by omega) hia hib hjc hjd he
    rw [aHalf_sq] at key
    rw [schurCoef, hjj, key]
  · rfl

end glue

end Lightlike.TV
