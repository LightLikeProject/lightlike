import Lightlike.TuraevViro.Star33Opening

/-!
# The 15j network with its five dumbbells as slots

In the word `net15j` the bottom and the top vertex of a tetrahedron `m̂` are separated by the vertices of other
tetrahedra, which act on other strands. Moving each top vertex down to its bottom vertex (`pass_Vop`, three times in
the first layer and once in the second) writes the network as `net15jD a J D` at `D = net15jDumb`: one word with an
operator `D m` in the slot of each tetrahedron `m`, where `net15jDumb m = V W` is the dumbbell of `m̂`
(`net15j_eq_net15jD`). Every slot is then reached by `Function.update`: the network with an operator `X` in the slot of
`m̂` and the dumbbells elsewhere is `net15jD a J (Function.update (net15jDumb a J I) m X)`, for every `m` alike.

`slotLow m` and `slotUp m` are the colours of the lower and the upper legs of the slot `m̂`, `slotPos m` its position.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section slots

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The arms `(x + y - c) / 2` of a vertex fusing `x, y` into `c`. -/
def arms15 (x y c : ℕ) : ℕ := (x + y - c) / 2

/-- The lower legs of the slot `m̂` (the two faces fused by its bottom vertex). -/
def slotLow : Fin 5 → ℕ × ℕ :=
  ![(J {1, 2, 4}, J {2, 3, 4}), (J {2, 3, 4}, J {0, 2, 4}), (J {0, 1, 4}, J {1, 3, 4}),
    (J {1, 2, 4}, J {0, 1, 4}), (J {0, 1, 3}, J {1, 2, 3})]

/-- The upper legs of the slot `m̂` (the two faces its top vertex splits into). -/
def slotUp : Fin 5 → ℕ × ℕ :=
  ![(J {1, 2, 3}, J {1, 3, 4}), (J {0, 3, 4}, J {0, 2, 3}), (J {0, 1, 3}, J {0, 3, 4}),
    (J {0, 2, 4}, J {0, 1, 2}), (J {0, 1, 2}, J {0, 2, 3})]

/-- **The dumbbell of the tetrahedron `m̂`**: its bottom vertex fusing the lower legs into the band of colour `I m`, then
its top vertex splitting the band into the upper legs. -/
noncomputable def net15jDumb (m : Fin 5) : Module.End k (ModelSpace k) :=
  Vop (a ^ 2) (slotUp J m).1 (slotUp J m).2 (arms15 (slotUp J m).1 (slotUp J m).2 (I m)) *
    Wop (a ^ 2) (slotLow J m).1 (slotLow J m).2 (arms15 (slotLow J m).1 (slotLow J m).2 (I m))

/-- **The 15j network with an operator in the slot of each tetrahedron**: the word `net15j` with each dumbbell
replaced by `D m`, placed by the widths of the legs. -/
noncomputable def net15jD (D : Fin 5 → Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (D 4) * sh f012 (D 2) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (D 1) * sh (2 * f024 + f012 + f014) (D 0) * sh f024 (D 3) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- **The 15j network is the slotted word with its dumbbells**: each top vertex moved down to its bottom vertex. -/
theorem net15j_eq_net15jD (hT : Net15jAdmissible J I) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jD a J (net15jDumb a J I) := by
  obtain ⟨h4, h2, h4', h2', h1, h0', h3, h1', h0, h3'⟩ := hT
  obtain ⟨e4, -, -⟩ := h4.arms; obtain ⟨e2, x2, y2⟩ := h2.arms; obtain ⟨e1, -, -⟩ := h1.arms
  obtain ⟨e0, x0, y0⟩ := h0'.arms; obtain ⟨e3, x3, y3⟩ := h3.arms
  have e4' := h4'.arms.1; have e2' := h2'.arms.1; have e1' := h1'.arms.1; have e0' := h0.arms.1
  have e3' := h3'.arms.1
  simp only [net15j, net15jD, net15jDumb, slotUp, slotLow, arms15, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, sh_mul, mul_assoc]
  -- the second layer: the top vertex of `2̂` passes the bottom vertex of `4̂`; the first layer: the top vertex of `3̂`
  -- passes the bottom vertices of `1̂` and `0̂`, the top vertex of `0̂` the bottom vertex of `1̂`
  rw [pass_Vop (a ^ 2) (p := J {0, 1, 2}) (s := J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3}) x2 y2 (by omega),
    pass_Vop (a ^ 2) (p := J {0, 2, 4}) (s := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) x3 y3 (by omega),
    pass_Vop (a ^ 2) (p := J {0, 2, 4}) (s := J {0, 2, 4} + I 3 + J {0, 1, 4}) x3 y3 (by omega),
    pass_Vop (a ^ 2) (p := 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
      (s := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) x0 y0 (by omega)]
  rw [show J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3} + 2 * ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) =
      J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} by omega,
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) +
        2 * ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) =
      2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by omega,
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) =
      2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} by omega]
  rfl

/-- The position of the slot `m̂` in the word `net15jD` (the strands to the left of its lower legs). -/
def slotPos : Fin 5 → ℕ :=
  ![2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4},
    2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4},
    J {0, 1, 2}, J {0, 2, 4}, J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}]

/-- **The factors of the slotted word**: a slot `m̂` (`Sum.inl m`) or a fixed operator (`Sum.inr T`). -/
noncomputable def net15jBlocks : List (Fin 5 ⊕ Module.End k (ModelSpace k)) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  [.inr (nestCap q 0 f012), .inr (nestCap q (2 * f012) f023), .inr (nestCap q f012 f013),
    .inr (nestCap q (f012 + f013) f034), .inl 4, .inl 2, .inr (nestCup q (f012 + f014 + f134 + f034) f013),
    .inr (bandCross a (f012 + f014 + f134) f123 f034), .inr (bandCross a (f012 + f014) f123 f134),
    .inr (nestCap q 0 f024), .inl 1, .inl 0, .inl 3, .inr (nestCup q (f024 + f124) f014),
    .inr (nestCup q (f024 + 2 * f124) f234), .inr (nestCup q f024 f124), .inr (nestCup q 0 f024)]

/-- The operator of a factor: the slot operator at its position, or the fixed operator. -/
noncomputable def blockOp (D : Fin 5 → Module.End k (ModelSpace k)) :
    Fin 5 ⊕ Module.End k (ModelSpace k) → Module.End k (ModelSpace k) :=
  Sum.elim (fun m => sh (slotPos J m) (D m)) id

/-- The slot of a factor, if it is one. -/
def blockSlot {α : Type*} : Fin 5 ⊕ α → Option (Fin 5) := Sum.elim some fun _ => none

/-- The slotted word is the product of its factors. -/
theorem net15jD_eq_prod (D : Fin 5 → Module.End k (ModelSpace k)) :
    net15jD a J D = ((net15jBlocks a J).map (blockOp J D)).prod := by
  simp only [net15jD, net15jBlocks, blockOp, slotPos, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Sum.elim_inl, Sum.elim_inr, id, mul_one, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  rfl

/-- **Every slot occurs exactly once** in the word (a computation on the shape of the word). -/
theorem count_blockSlot (m : Fin 5) : ((net15jBlocks (k := k) a J).map blockSlot).count (some m) = 1 := by
  have : (net15jBlocks (k := k) a J).map blockSlot =
      [none, none, none, none, some 4, some 2, none, none, none, none, some 1, some 0, some 3, none, none, none,
        none] := rfl
  rw [this]
  revert m
  decide

/-- **A product with one marked factor**: if the slot `m` occurs once among the factors, the product is
`A * sh p (D m) * B` with `A`, `B` the products of the factors before and after it, which do not involve `D m`. -/
theorem prod_blocks_split {L : List (Fin 5 ⊕ Module.End k (ModelSpace k))} {m : Fin 5}
    (hL : (L.map blockSlot).count (some m) = 1) :
    ∃ L₁ L₂ : List (Fin 5 ⊕ Module.End k (ModelSpace k)),
      L = L₁ ++ Sum.inl m :: L₂ ∧ some m ∉ L₁.map blockSlot ∧ some m ∉ L₂.map blockSlot := by
  induction L with
  | nil => simp at hL
  | cons b L ih =>
    rcases b with b | T
    · by_cases hb : b = m
      · subst hb
        refine ⟨[], L, rfl, by simp, ?_⟩
        intro hm
        have h0 : (L.map blockSlot).count (some b) = 0 := by
          rw [List.map_cons, show blockSlot (Sum.inl b : Fin 5 ⊕ Module.End k (ModelSpace k)) = some b from rfl,
            List.count_cons_self] at hL
          omega
        exact (List.count_eq_zero.mp h0) hm
      · have hL' : (L.map blockSlot).count (some m) = 1 := by
          simpa [blockSlot, List.count_cons, hb] using hL
        obtain ⟨L₁, L₂, rfl, h1, h2⟩ := ih hL'
        exact ⟨Sum.inl b :: L₁, L₂, rfl, by simpa [blockSlot, Ne.symm hb] using h1, h2⟩
    · have hL' : (L.map blockSlot).count (some m) = 1 := by
        simpa [blockSlot, List.count_cons] using hL
      obtain ⟨L₁, L₂, rfl, h1, h2⟩ := ih hL'
      exact ⟨Sum.inr T :: L₁, L₂, rfl, by simpa [blockSlot] using h1, h2⟩

/-- Factors without the slot `m` see only the operators outside it. -/
lemma map_blockOp_congr {L : List (Fin 5 ⊕ Module.End k (ModelSpace k))} {m : Fin 5}
    (hL : some m ∉ L.map blockSlot) {D D' : Fin 5 → Module.End k (ModelSpace k)} (hD : ∀ b, b ≠ m → D' b = D b) :
    L.map (blockOp J D') = L.map (blockOp J D) := by
  refine List.map_congr_left fun x hx => ?_
  rcases x with b | T
  · have hbm : b ≠ m := by
      rintro rfl
      exact hL (List.mem_map.mpr ⟨_, hx, rfl⟩)
    change sh (slotPos J b) (D' b) = sh (slotPos J b) (D b)
    rw [hD b hbm]
  · change T = T
    rfl

/-- **Every slot alike**: the slotted word with `X` in the slot `m̂` is `A * sh (slotPos m) X * B`, with `A` and `B`
independent of `X`. -/
theorem net15jD_update (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    ∃ A B : Module.End k (ModelSpace k), ∀ X,
      net15jD a J (Function.update D m X) = A * sh (slotPos J m) X * B := by
  obtain ⟨L₁, L₂, hL, h1, h2⟩ := prod_blocks_split (count_blockSlot (k := k) a J m)
  refine ⟨(L₁.map (blockOp J D)).prod, (L₂.map (blockOp J D)).prod, fun X => ?_⟩
  rw [net15jD_eq_prod, hL, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    map_blockOp_congr J h1 (fun b hb => Function.update_of_ne hb X D),
    map_blockOp_congr J h2 (fun b hb => Function.update_of_ne hb X D), mul_assoc]
  simp [blockOp]

end slots

end Lightlike.TV
