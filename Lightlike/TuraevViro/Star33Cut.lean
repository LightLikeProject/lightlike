import Lightlike.TuraevViro.Star33Words
import Lightlike.TemperleyLieb.DumbbellGlue

/-!
# The 4-band cut: gluing 4-simplices along a tetrahedron without a sum

The Crane–Yetter weight of a glued tetrahedron, `Σ_e Δ_e / (θ(a, b, e) θ(c, d, e))` over its colour, is the value of
one network in which the dumbbell of the tetrahedron in the first 4-simplex is cut out and replaced by the second
4-simplex, cut at the same four legs:

* `Qab_mul_mul_Qab_expand`: an operator `X` from the legs `a, b` to the legs `c, d` that meets the channels by Schur
  expands as `Q(c,d) X Q(a,b) = Σ_{same channel} κ⁻¹ κ⁻¹ x_i V_j W_i` (generic `q`);
* `linear_cut`, `closedVal_cut`: the same against a linear functional and in a closed network;
* `closedVal_cut_of_fusion`: the root-of-unity form, from the fusion identity in place for both pairs of legs (at
  `q = e^{±iπ/r}`, `closedVal_Qab_root` once the word is in rainbow form at the tetrahedron);
* `net15jCut3R`: the 15j network cut at the dumbbell of `3̂` (the vertical reflection of the network opened at that
  band, with its two vertices removed), an operator `(124, 014) → (024, 012)`; `net15jCut3`, `closedValCut3`: the 15j
  network with that dumbbell cut out and an operator in its place; `closedVal_net15jCut3_glue`: the gluing;
* the same at the dumbbell of `1̂` (`net15jCut1R`, `net15jCut1`, `closedValCut1`, `closedVal_net15jCut1_glue`), the
  slot of the star after the 3-3 move; the band of `1̂` is the rightmost one after its bottom vertex, so its cut word needs
  no rotation over infinity;
* the host cut at the dumbbell of `0̂` (`net15jCut0`, `closedValCut0`, `closedVal_net15jCut0_glue`), the slot of the
  tetrahedron `1345` of the host `01345` after the 3-3 move;
* the left-right mirror of the cut word at `1̂` with crossings kept (`net15jCut1RH`), for the reversed legs of the
  tetrahedron `1345`.

The closing identities of the cut words (that the cut network with `V_e W_e` in its slot is the 15j network, and that
the reflected cut word closes to the second network) are checked numerically and are isotopy targets.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The H-expansion (generic `q`).** If an operator `X` from the bands `a, b` to the bands `c, d` meets the channels
by Schur (`W_j(c,d) X V_i(a,b) = x_i p_e` when both channels are `e`, and `0` otherwise), then
`Q(c,d) X Q(a,b) = Σ_{i,j: same channel} κ_j(c,d)⁻¹ κ_i(a,b)⁻¹ x_i V_j(c,d) W_i(a,b)`. -/
theorem Qab_mul_mul_Qab_expand [CharZero k] (q : kˣ) (a b c d : ℕ)
    (hab : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (hab2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ c + d → chebD (loopVal q) j ≠ 0) (hcd2 : ∀ j, 1 ≤ j → j ≤ c + d + 1 → (q : k) ^ (2 * j) ≠ 1)
    (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min a b + 1), ∀ j ∈ Finset.range (min c d + 1),
      Wop q c d j * X * Vop q a b i = if a + b - 2 * i = c + d - 2 * j then x i • jwAt q 0 (a + b - 2 * i) else 0) :
    Qab q c d * X * Qab q a b = ∑ i ∈ Finset.range (min a b + 1), ∑ j ∈ Finset.range (min c d + 1),
      if a + b - 2 * i = c + d - 2 * j then
        ((kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i) • (Vop q c d j * Wop q a b i) else 0 := by
  have key : ∀ i ∈ Finset.range (min a b + 1), ∀ j ∈ Finset.range (min c d + 1),
      Eop q c d j * X * Eop q a b i = if a + b - 2 * i = c + d - 2 * j then
        ((kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i) • (Vop q c d j * Wop q a b i) else 0 := by
    intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    unfold Eop
    have e : Vop q c d j * Wop q c d j * X * (Vop q a b i * Wop q a b i) =
        Vop q c d j * (Wop q c d j * X * Vop q a b i) * Wop q a b i := by simp only [mul_assoc]
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, e, hS i hi j hj, smul_smul]
    split_ifs with h
    · rw [mul_smul_comm, smul_mul_assoc, smul_smul, h, Vop_mul_jwAt q c d hcd (by omega) (by omega)]
      congr 1; ring
    · simp
  set f : ℕ → ℕ → Module.End k (ModelSpace k) := fun i j => if a + b - 2 * i = c + d - 2 * j then
    ((kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i) • (Vop q c d j * Wop q a b i) else 0 with hf
  rw [fusion_identity q c d hcd hcd2, fusion_identity q a b hab hab2]
  calc (∑ j : Fin (min c d + 1), Eop q c d j) * X * (∑ i : Fin (min a b + 1), Eop q a b i)
      = ∑ i : Fin (min a b + 1), ∑ j : Fin (min c d + 1), Eop q c d j * X * Eop q a b i := by
        rw [Finset.mul_sum, Finset.sum_mul]; simp only [Finset.sum_mul]
    _ = ∑ i : Fin (min a b + 1), ∑ j : Fin (min c d + 1), f i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          key i (Finset.mem_range.mpr i.2) j (Finset.mem_range.mpr j.2)
    _ = ∑ i ∈ Finset.range (min a b + 1), ∑ j ∈ Finset.range (min c d + 1), f i j := by
        rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (min c d + 1), f i j)]
        exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => f i j) _

/-- **The 4-band cut in a closed network (generic `q`)**: cutting out the dumbbell of a tetrahedron (legs `a, b` below,
`c, d` above) and putting `X` in its place, `⟨L · Q(c,d) X Q(a,b) · R⟩` is the sum over the common channels of
`κ_j(c,d)⁻¹ κ_i(a,b)⁻¹ x_i ⟨L · V_j(c,d) W_i(a,b) · R⟩` (`x_i = tr (W X V) / Δ`, `sandwich_scalar`). -/
theorem closedVal_cut [CharZero k] (q : kˣ) (a b c d : ℕ)
    (hab : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (hab2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ c + d → chebD (loopVal q) j ≠ 0) (hcd2 : ∀ j, 1 ≤ j → j ≤ c + d + 1 → (q : k) ^ (2 * j) ≠ 1)
    (L R X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min a b + 1), ∀ j ∈ Finset.range (min c d + 1),
      Wop q c d j * X * Vop q a b i = if a + b - 2 * i = c + d - 2 * j then x i • jwAt q 0 (a + b - 2 * i) else 0) :
    closedVal (L * (Qab q c d * X * Qab q a b) * R) = ∑ i ∈ Finset.range (min a b + 1),
      ∑ j ∈ Finset.range (min c d + 1), if a + b - 2 * i = c + d - 2 * j then
        (kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i * closedVal (L * (Vop q c d j * Wop q a b i) * R) else 0 := by
  rw [Qab_mul_mul_Qab_expand q a b c d hab hab2 hcd hcd2 X x hS, Finset.mul_sum, Finset.sum_mul, closedVal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, closedVal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · simp [closedVal_zero]

/-- **The 4-band cut at the root of unity, from the fusion identity in place.** If, in the closed word, both pairs of
bands fuse within the level (`hab`: `⟨L · Z · Q(a,b) · R⟩ = Σ_{i ∈ Pab} κ_i⁻¹ ⟨L · Z · V_i W_i · R⟩`, and `hcd` for
`Q(c,d)`; at `q = e^{±iπ/r}` these are `closedVal_Qab_root` once the word is in rainbow form at the tetrahedron), and
`X` meets the channels by Schur, then
`⟨L · Q(c,d) X Q(a,b) · R⟩ = Σ_{i ∈ Pab, j ∈ Pcd, same channel} κ_j⁻¹ κ_i⁻¹ x_i ⟨L · V_j W_i · R⟩`. -/
theorem closedVal_cut_of_fusion (q : kˣ) (a b c d : ℕ) (Pab Pcd : Finset ℕ)
    (hab_d : ∀ i ∈ Pab, ∀ j ∈ Pcd, a + b - 2 * i = c + d - 2 * j → i ≤ a ∧ i ≤ b ∧ j ≤ c ∧ j ≤ d)
    (hdV : ∀ j, j ≤ c + d → chebD (loopVal q) j ≠ 0)
    (L R X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hab : ∀ Z : Module.End k (ModelSpace k), closedVal (L * Z * Qab q a b * R) =
      ∑ i ∈ Pab, (kapRec q a b i)⁻¹ * closedVal (L * Z * (Vop q a b i * Wop q a b i) * R))
    (hcd : ∀ Z : Module.End k (ModelSpace k), closedVal (L * Qab q c d * Z * R) =
      ∑ j ∈ Pcd, (kapRec q c d j)⁻¹ * closedVal (L * (Vop q c d j * Wop q c d j) * Z * R))
    (hS : ∀ i ∈ Pab, ∀ j ∈ Pcd,
      Wop q c d j * X * Vop q a b i = if a + b - 2 * i = c + d - 2 * j then x i • jwAt q 0 (a + b - 2 * i) else 0) :
    closedVal (L * (Qab q c d * X * Qab q a b) * R) = ∑ i ∈ Pab, ∑ j ∈ Pcd,
      if a + b - 2 * i = c + d - 2 * j then
        (kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i * closedVal (L * (Vop q c d j * Wop q a b i) * R) else 0 := by
  have e1 : L * (Qab q c d * X * Qab q a b) * R = L * (Qab q c d * X) * Qab q a b * R := by simp only [mul_assoc]
  rw [e1, hab]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e2 : L * (Qab q c d * X) * (Vop q a b i * Wop q a b i) * R =
      L * Qab q c d * (X * Vop q a b i * Wop q a b i) * R := by simp only [mul_assoc]
  rw [e2, hcd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e3 : L * (Vop q c d j * Wop q c d j) * (X * Vop q a b i * Wop q a b i) * R =
      L * (Vop q c d j * (Wop q c d j * X * Vop q a b i) * Wop q a b i) * R := by simp only [mul_assoc]
  rw [e3, hS i hi j hj]
  split_ifs with h
  · obtain ⟨-, -, hjc, hjd⟩ := hab_d i hi j hj h
    rw [h]
    simp only [mul_smul_comm, smul_mul_assoc, closedVal_smul]
    rw [Vop_mul_jwAt q c d hdV hjc hjd]
    ring
  · simp [closedVal_zero]

/-- **The 4-band cut against any linear functional** (generic `q`): `Φ (Q(c,d) X Q(a,b))` is the sum over the common
channels of `κ_j(c,d)⁻¹ κ_i(a,b)⁻¹ x_i Φ (V_j(c,d) W_i(a,b))`. -/
theorem linear_cut [CharZero k] (q : kˣ) (a b c d : ℕ)
    (hab : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) (hab2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ c + d → chebD (loopVal q) j ≠ 0) (hcd2 : ∀ j, 1 ≤ j → j ≤ c + d + 1 → (q : k) ^ (2 * j) ≠ 1)
    (Φ : Module.End k (ModelSpace k) →ₗ[k] k) (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min a b + 1), ∀ j ∈ Finset.range (min c d + 1),
      Wop q c d j * X * Vop q a b i = if a + b - 2 * i = c + d - 2 * j then x i • jwAt q 0 (a + b - 2 * i) else 0) :
    Φ (Qab q c d * X * Qab q a b) = ∑ i ∈ Finset.range (min a b + 1),
      ∑ j ∈ Finset.range (min c d + 1), if a + b - 2 * i = c + d - 2 * j then
        (kapRec q c d j)⁻¹ * (kapRec q a b i)⁻¹ * x i * Φ (Vop q c d j * Wop q a b i) else 0 := by
  rw [Qab_mul_mul_Qab_expand q a b c d hab hab2 hcd hcd2 X x hS, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · rw [map_zero]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

section words

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network cut at the dumbbell of `3̂`**, as an operator from its lower legs `(124, 014)` to its upper legs
`(024, 012)`: the vertical reflection of the network opened at the band of `3̂` with the two vertices of `3̂`
removed. Closed with `V_e(124, 014)` below and `W_e(024, 012)` above and the band `e` closed by a rainbow, it is the 15j
network with `I 3 = e` (checked numerically). -/
noncomputable def net15jCut3R : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  let m := f024 + f012
  let n := f124 + f014
  nestCap q m n * nestCap q (m + n) f124 * nestCap q (m + n + 2 * f124) f234 * nestCap q (m + n + f124) f014 *
    nestCap q (m + n + 2 * f124 + 2 * f234 + 2 * f014) f024 * nestCup q m n *
  sh (m + f014) (Vop q f124 f234 (arms f124 f234 (I 0))) *
  sh (m + f014 + I 0) (Vop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
  sh (f024 + f012 + f014 + f123 + f134) (Wop q f034 f023 (arms f034 f023 (I 1))) *
  bandCross a (f024 + f012 + f014) f134 f123 * bandCross a (f024 + f012 + f014 + f134) f034 f123 *
  nestCap q (f024 + f012 + f014 + f134 + f034) f013 *
  sh (f024 + f012) (Vop q f014 f134 (arms f014 f134 (I 2))) *
  sh (f024 + f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
  sh (f024 + f012) (Wop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f024 + f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
  nestCup q (f024 + f012 + f013) f034 * nestCup q (f024 + f012) f013 * nestCup q (f024 + 2 * f012) f023 *
    nestCup q f024 f012 * nestCup q 0 f024

/-- The part of the 15j network above its dumbbell of `3̂`, with the top vertex of `3̂` taken down to the bottom one
(they act on the band of `3̂` only). -/
noncomputable def net15jCutTop3 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh (f024 + (f024 + f012) + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + (f024 + f012) + f014) (Wop q f124 f234 (arms f124 f234 (I 0)))

/-- The cups of the 15j network below its dumbbell of `3̂`. -/
noncomputable def net15jCutBot3 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- **The 15j network with its dumbbell of `3̂` cut out** and an operator `X` from the lower legs `(124, 014)` to the
upper legs `(024, 012)` in its place. With `X = V_e W_e` it is the 15j network with `I 3 = e`, up to moving the top
vertex of `3̂` past the bottom vertices of `0̂` and `1̂` (far commutation; an isotopy target). -/
noncomputable def net15jCut3 (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop3 a J I * sh (J {0, 2, 4}) X * net15jCutBot3 a J

/-- The closed value of the cut network, as a linear functional of the operator in the cut. -/
noncomputable def closedValCut3 : Module.End k (ModelSpace k) →ₗ[k] k where
  toFun X := closedVal (net15jCut3 a J I X)
  map_add' X Y := by simp only [net15jCut3, sh_add, mul_add, add_mul, closedVal_add]
  map_smul' c X := by
    simp only [net15jCut3, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul, RingHom.id_apply, smul_eq_mul]

end words

/-- **Gluing two 4-simplices along the tetrahedron `3̂` by the 4-band cut (generic `q`).** With the cut word of the
second network `X` inserted in the dumbbell of `3̂` of the first, sandwiched by `Q(024, 012)` and `Q(124, 014)`, the
closed value is the sum over the common channels of `κ⁻¹ κ⁻¹ x_i` times the first network with that channel in its
dumbbell; with `x_i = ⟨second network⟩ / Δ` (the closing identity of the cut word, an isotopy target) this is the sum over
the tetrahedron colours of `Δ_e / (θ θ) ⟨first⟩ ⟨second⟩`, the Crane–Yetter weight of the glued tetrahedron. -/
theorem closedVal_net15jCut3_glue [CharZero k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hab : ∀ j, j ≤ J {1, 2, 4} + J {0, 1, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hab2 : ∀ j, 1 ≤ j → j ≤ J {1, 2, 4} + J {0, 1, 4} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ J {0, 2, 4} + J {0, 1, 2} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hcd2 : ∀ j, 1 ≤ j → j ≤ J {0, 2, 4} + J {0, 1, 2} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1),
      ∀ j ∈ Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1),
      Wop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) j * X * Vop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) i =
        if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
          x i • jwAt (a ^ 2) 0 (J {1, 2, 4} + J {0, 1, 4} - 2 * i) else 0) :
    closedVal (net15jCut3 a J I (Qab (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) * X *
        Qab (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}))) =
      ∑ i ∈ Finset.range (min (J {1, 2, 4}) (J {0, 1, 4}) + 1),
        ∑ j ∈ Finset.range (min (J {0, 2, 4}) (J {0, 1, 2}) + 1),
          if J {1, 2, 4} + J {0, 1, 4} - 2 * i = J {0, 2, 4} + J {0, 1, 2} - 2 * j then
            (kapRec (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) j)⁻¹ * (kapRec (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) i)⁻¹ *
              x i * closedVal (net15jCut3 a J I (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) j *
                Wop (a ^ 2) (J {1, 2, 4}) (J {0, 1, 4}) i)) else 0 :=
  linear_cut (a ^ 2) _ _ _ _ hab hab2 hcd hcd2 (closedValCut3 a J I) X x hS


section words

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network cut at the dumbbell of `1̂`**, as an operator from its lower legs `(234, 024)` to its upper legs
`(034, 023)`: the vertical reflection of the network opened at the band of `1̂` (rightmost after its bottom vertex, no
rotation) with the two vertices of `1̂` removed. -/
noncomputable def net15jCut1R : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  let n := f234 + f024
  let p1 := f024 + I 3 + f014 + I 0
  nestCap q 0 n *
  nestCap q n f024 * nestCap q (n + f024) f124 * nestCap q (n + f024 + 2 * f124) f234 *
    nestCap q (n + f024 + f124) f014 *
  sh (n + f024) (Vop q f124 f014 (arms f124 f014 (I 3))) *
  sh (n + f024 + I 3 + f014) (Vop q f124 f234 (arms f124 f234 (I 0))) *
  nestCup q (n + p1) n *
  sh (n + f024) (Wop q f024 f012 (arms f024 f012 (I 3))) *
  sh (n + 2 * f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
  nestCup q n f024 *
  bandCross a (n + f012 + f014) f134 f123 * bandCross a (n + f012 + f014 + f134) f034 f123 *
  nestCap q (n + f012 + f014 + f134 + f034) f013 *
  sh (n + f012) (Vop q f014 f134 (arms f014 f134 (I 2))) *
  sh (n + f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
  sh (n + f012) (Wop q f013 f034 (arms f013 f034 (I 2))) *
  sh (n + f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
  nestCup q (n + f012 + f013) f034 * nestCup q (n + f012) f013 * nestCup q (n + 2 * f012) f023 * nestCup q n f012

/-- The part of the 15j network above its dumbbell of `1̂`, without the top vertex of `1̂`. -/
noncomputable def net15jCutTop1 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3)))

/-- The part of the 15j network below its dumbbell of `1̂`. -/
noncomputable def net15jCutBot1 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- **The 15j network with its dumbbell of `1̂` cut out** and an operator `X` from the lower legs `(234, 024)` to the
upper legs `(034, 023)` in its place (the top vertex of `1̂` taken down to the bottom one: far commutation). -/
noncomputable def net15jCut1 (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop1 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) X * net15jCutBot1 a J I

/-- The closed value of the network cut at `1̂`, as a linear functional of the operator in the cut. -/
noncomputable def closedValCut1 : Module.End k (ModelSpace k) →ₗ[k] k where
  toFun X := closedVal (net15jCut1 a J I X)
  map_add' X Y := by simp only [net15jCut1, sh_add, mul_add, add_mul, closedVal_add]
  map_smul' c X := by
    simp only [net15jCut1, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul, RingHom.id_apply, smul_eq_mul]

end words

/-- **Gluing along the tetrahedron `1̂` by the 4-band cut (generic `q`)**: as `closedVal_net15jCut3_glue`, for the dumbbell
of `1̂` (legs `(234, 024)` below and `(034, 023)` above). -/
theorem closedVal_net15jCut1_glue [CharZero k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hab : ∀ j, j ≤ J {2, 3, 4} + J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hab2 : ∀ j, 1 ≤ j → j ≤ J {2, 3, 4} + J {0, 2, 4} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ J {0, 3, 4} + J {0, 2, 3} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hcd2 : ∀ j, 1 ≤ j → j ≤ J {0, 3, 4} + J {0, 2, 3} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1),
      ∀ j ∈ Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1),
      Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j * X * Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i =
        if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
          x i • jwAt (a ^ 2) 0 (J {2, 3, 4} + J {0, 2, 4} - 2 * i) else 0) :
    closedVal (net15jCut1 a J I (Qab (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) * X *
        Qab (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}))) =
      ∑ i ∈ Finset.range (min (J {2, 3, 4}) (J {0, 2, 4}) + 1),
        ∑ j ∈ Finset.range (min (J {0, 3, 4}) (J {0, 2, 3}) + 1),
          if J {2, 3, 4} + J {0, 2, 4} - 2 * i = J {0, 3, 4} + J {0, 2, 3} - 2 * j then
            (kapRec (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j)⁻¹ * (kapRec (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i)⁻¹ *
              x i * closedVal (net15jCut1 a J I (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j *
                Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i)) else 0 :=
  linear_cut (a ^ 2) _ _ _ _ hab hab2 hcd hcd2 (closedValCut1 a J I) X x hS

section words0

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the 15j network above its dumbbell of `0̂`, without the top vertex of `0̂` (the bottom vertex of `1̂`
moved right by the width the cut slot adds). -/
noncomputable def net15jCutTop0 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + (f123 + f134)) (Wop q f234 f024 (arms f234 f024 (I 1)))

/-- The part of the 15j network below its dumbbell of `0̂`. -/
noncomputable def net15jCutBot0 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- **The 15j network with its dumbbell of `0̂` cut out** and an operator `X` from the lower legs `(124, 234)` to the
upper legs `(123, 134)` in its place (the top vertex of `0̂` taken down to the bottom one, the bottom vertex of `1̂`
moved right; checked numerically: with `X = V_e W_e` it is the 15j network with `I 0 = e`). -/
noncomputable def net15jCut0 (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop0 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) X * net15jCutBot0 a J I

/-- The closed value of the network cut at `0̂`, as a linear functional of the operator in the cut. -/
noncomputable def closedValCut0 : Module.End k (ModelSpace k) →ₗ[k] k where
  toFun X := closedVal (net15jCut0 a J I X)
  map_add' X Y := by simp only [net15jCut0, sh_add, mul_add, add_mul, closedVal_add]
  map_smul' c X := by
    simp only [net15jCut0, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul, RingHom.id_apply, smul_eq_mul]

end words0

/-- **Gluing along the tetrahedron `0̂` by the 4-band cut (generic `q`)**: as `closedVal_net15jCut3_glue`, for the dumbbell
of `0̂` (legs `(124, 234)` below and `(123, 134)` above). -/
theorem closedVal_net15jCut0_glue [CharZero k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hab : ∀ j, j ≤ J {1, 2, 4} + J {2, 3, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hab2 : ∀ j, 1 ≤ j → j ≤ J {1, 2, 4} + J {2, 3, 4} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (hcd : ∀ j, j ≤ J {1, 2, 3} + J {1, 3, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hcd2 : ∀ j, 1 ≤ j → j ≤ J {1, 2, 3} + J {1, 3, 4} + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1)
    (X : Module.End k (ModelSpace k)) (x : ℕ → k)
    (hS : ∀ i ∈ Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1),
      ∀ j ∈ Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1),
      Wop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) j * X * Vop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) i =
        if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
          x i • jwAt (a ^ 2) 0 (J {1, 2, 4} + J {2, 3, 4} - 2 * i) else 0) :
    closedVal (net15jCut0 a J I (Qab (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) * X *
        Qab (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}))) =
      ∑ i ∈ Finset.range (min (J {1, 2, 4}) (J {2, 3, 4}) + 1),
        ∑ j ∈ Finset.range (min (J {1, 2, 3}) (J {1, 3, 4}) + 1),
          if J {1, 2, 4} + J {2, 3, 4} - 2 * i = J {1, 2, 3} + J {1, 3, 4} - 2 * j then
            (kapRec (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) j)⁻¹ * (kapRec (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) i)⁻¹ *
              x i * closedVal (net15jCut0 a J I (Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) j *
                Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) i)) else 0 :=
  linear_cut (a ^ 2) _ _ _ _ hab hab2 hcd hcd2 (closedValCut0 a J I) X x hS

section mirror

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The left-right mirror of the cut word at `1̂`, crossings kept**: `net15jCut1R` reflected in a vertical line (every
position mirrored in the current width, the legs of every vertex and the blocks of every crossing exchanged). It maps
the legs `(024, 234)` to `(023, 034)`, the order of the host `01345` at the tetrahedron `1345` against `12345`, and
closes to the 15j network (checked numerically, generated from the symbolic mirror). -/
noncomputable def net15jCut1RH : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q (f023 + f034) (f024 + f234) *
  nestCap q (f023 + f024 + f034 + f234) f024 *
  nestCap q (f023 + 2 * f024 + f034 + f234) f124 *
  nestCap q (f023 + 2 * f024 + f034 + f234) f234 *
  nestCap q (f023 + 2 * f024 + f034 + f124 + 3 * f234) f014 *
  sh (f014 + f023 + 2 * f024 + f034 + f124 + 3 * f234) (Vop q f014 f124 (arms f014 f124 (I 3))) *
  sh (f023 + 2 * f024 + f034 + 2 * f234) (Vop q f234 f124 (arms f234 f124 (I 0))) *
  nestCup q (f023 + f034) (f024 + f234) *
  sh (I 0 + f014 + f023 + f034) (Wop q f012 f024 (arms f012 f024 (I 3))) *
  sh (f023 + f034) (Wop q f134 f123 (arms f134 f123 (I 0))) *
  nestCup q (f012 + f014 + f023 + f034 + f123 + f134) f024 *
  bandCross a (f023 + f034) f123 f134 *
  bandCross a f023 f123 f034 *
  nestCap q (f023 + f123) f013 *
  sh (2 * f013 + f023 + f034 + f123) (Vop q f134 f014 (arms f134 f014 (I 2))) *
  sh f023 (Vop q f123 f013 (arms f123 f013 (I 4))) *
  sh (I 4 + f013 + f023 + f034) (Wop q f034 f013 (arms f034 f013 (I 2))) *
  sh f023 (Wop q f023 f012 (arms f023 f012 (I 4))) *
  nestCup q (f012 + f013 + 2 * f023) f034 *
  nestCup q (f012 + 2 * f023) f013 *
  nestCup q 0 f023 *
  nestCup q 0 f012

end mirror

end Lightlike.TV
