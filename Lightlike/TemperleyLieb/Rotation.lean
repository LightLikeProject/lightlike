import Mathlib
import Lightlike.TemperleyLieb.Closed
import Lightlike.TemperleyLieb.ShiftComm
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TemperleyLieb.Gram

/-!
# The rotation of a creation operator is invertible

An operator `B` of the model *creates `m` strands at the left end* (`IsCreation m B`) when `B * Y = sh m Y * B` for
every operator `Y`: it inserts its strands in front and passes the rest. A word of cups, vertices and crossings that
starts from no strands is such an operator. Creation operators with the same value on the vacuum are equal
(`IsCreation.ext`).

The *rotation* `rot n B` bends the first `n` output strands of `B` around to the right end, by a rainbow of `n` caps
and `n` cups: `rot n B = nestCap 0 n * sh n B * nestCup 0 n`. The inverse rotation `rotInv n m X` bends the last `n` of
the `m` output strands of `X` back to the left end. Both keep the creation property (`IsCreation.rot`,
`IsCreation.rotInv`). The rotation is undone by the inverse rotation (`rotInv_rot`): two zigzags around a box. That
is an isotopy no rewriting of words can perform, since the box stays inside the cup. The proof is an explicit
computation for one strand, on the vacuum (`rotInv_rot_one`), followed by an induction on the strands.
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-- An operator that creates `m` strands at the left end and passes the others. -/
def IsCreation (m : ℕ) (B : Module.End k (ModelSpace k)) : Prop := ∀ Y, B * Y = sh m Y * B

/-- The rank-one operator sending the vacuum to the basis vector of `τ`. -/
noncomputable def rkOp (τ : ℕ → Bool) : Module.End k (ModelSpace k) :=
  (Finsupp.lapply vacSeq).smulRight (single τ (1 : k))

lemma rkOp_apply (τ : ℕ → Bool) (u : ModelSpace k) : rkOp τ u = u vacSeq • single τ 1 := rfl

lemma rkOp_vac (τ : ℕ → Bool) : rkOp τ (vac k) = single τ 1 := by simp [rkOp_apply, vac]

lemma sh_zero_left (T : Module.End k (ModelSpace k)) : sh 0 T = T := by
  refine model_ext fun σ => ?_
  have h1 : pre 0 σ = id := by funext ρ j; simp [pre]
  have h2 : tl 0 σ = σ := by funext j; simp [tl]
  rw [sh_single, h1, h2, Finsupp.lmapDomain_id, one_smul]; rfl

/-- A creation operator on a basis vector. -/
lemma IsCreation.apply_single {m : ℕ} {B : Module.End k (ModelSpace k)} (hB : IsCreation m B) (τ : ℕ → Bool) :
    B (single τ 1) = sh m (rkOp τ) (B (vac k)) := by
  have := congrArg (fun T => T (vac k)) (hB (rkOp τ))
  simpa only [Module.End.mul_apply, rkOp_vac] using this

/-- **Creation operators are determined by their value on the vacuum.** -/
theorem IsCreation.ext {m : ℕ} {X X' : Module.End k (ModelSpace k)} (hX : IsCreation m X) (hX' : IsCreation m X')
    (h : X (vac k) = X' (vac k)) : X = X' :=
  model_ext fun σ => by rw [hX.apply_single, hX'.apply_single, h]

/-- The rotation: the first `n` output strands bent around to the right end. -/
noncomputable def rot (q : kˣ) (n : ℕ) (B : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  nestCap q 0 n * sh n B * nestCup q 0 n

/-- The inverse rotation: the last `n` of the `m` output strands bent back to the left end. -/
noncomputable def rotInv (q : kˣ) (n m : ℕ) (X : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  nestCap q m n * sh n X * nestCup q 0 n

theorem IsCreation.rot {q : kˣ} {m : ℕ} {B : Module.End k (ModelSpace k)} (hB : IsCreation m B) (n : ℕ) :
    IsCreation m (rot q n B) := by
  intro Y
  have h1 := nestCup_comm_sh (k := k) q (le_refl 0) Y n
  have h2 := nestCap_comm_sh (k := k) q (Nat.zero_le m) Y n
  rw [sh_zero_left, zero_add] at h1
  simp only [Lightlike.TemperleyLieb.rot, mul_assoc]
  rw [h1, show sh (2 * n) Y = sh n (sh n Y) by rw [sh_sh, two_mul], ← mul_assoc (sh n B), ← sh_mul, hB,
    sh_mul, sh_sh, sh_sh, show n + m + n = m + 2 * n by ring]
  simp only [← mul_assoc]
  rw [h2]

theorem IsCreation.rotInv {q : kˣ} {m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsCreation m X) (n : ℕ) :
    IsCreation m (rotInv q n m X) := by
  intro Y
  have h1 := nestCup_comm_sh (k := k) q (le_refl 0) Y n
  have h2 := nestCap_comm_sh (k := k) q (le_refl m) Y n
  rw [sh_zero_left, zero_add] at h1
  simp only [Lightlike.TemperleyLieb.rotInv, mul_assoc]
  rw [h1, show sh (2 * n) Y = sh n (sh n Y) by rw [sh_sh, two_mul], ← mul_assoc (sh n X), ← sh_mul, hX,
    sh_mul, sh_sh, sh_sh, show n + m + n = m + 2 * n by ring]
  simp only [← mul_assoc]
  rw [h2]

lemma rot_succ (q : kˣ) (n : ℕ) (B : Module.End k (ModelSpace k)) :
    rot q (n + 1) B = rot q 1 (rot q n B) := by
  simp only [Lightlike.TemperleyLieb.rot, sh_mul, sh_sh, sh_nestCap, sh_nestCup, zero_add]
  rw [show n + 1 = 1 + n by ring, nestCap_add, nestCup_add, show 1 + n = n + 1 by ring]
  simp only [mul_assoc]

lemma rotInv_succ (q : kˣ) (n m : ℕ) (X : Module.End k (ModelSpace k)) :
    rotInv q (n + 1) m X = rotInv q n m (rotInv q 1 m X) := by
  simp only [Lightlike.TemperleyLieb.rotInv, sh_mul, sh_sh, sh_nestCap, sh_nestCup, zero_add]
  rw [nestCap_add, nestCup_add, show m + n = n + m by ring]
  simp only [mul_assoc, zero_add]

/-! ### One strand -/

section one

variable (q : kˣ) {m : ℕ}

/-- The basis sequence `a x y b 0 0 …` of the two nested cups. -/
def cupSeq (a b x y : Bool) : ℕ → Bool := insertTwo (insertTwo vacSeq 0 a b) 1 x y

lemma cupOp_one_cupOp_zero :
    cupOp q 1 (cupOp q 0 (vac k)) = single (cupSeq false true false true) 1 -
      (q : k) • single (cupSeq false true true false) 1 -
      (q : k) • (single (cupSeq true false false true) 1 - (q : k) • single (cupSeq true false true false) 1) := by
  simp only [vac, cupOp_single, cupBasis, one_smul, map_sub, map_smul, cupSeq]

variable {ρ : ℕ → Bool} (hρ : tl m ρ = vacSeq) (hm : 1 ≤ m)
include hρ hm

omit hm in
lemma window_false {j : ℕ} (hj : m ≤ j) : ρ j = false := by
  have := congrFun hρ (j - m); simp only [tl, vacSeq] at this; rwa [show j - m + m = j by omega] at this

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The three nested zigzags of one strand on a basis vector. -/
lemma capcap_term (a b x y : Bool) :
    capOp q m (capOp q 1 (Finsupp.lmapDomain k k (pre 2 (cupSeq a b x y))
      (single (pre m ρ (tl 2 (cupSeq a b x y))) 1))) =
      (capWeight q x (ρ 0) * capWeight q y b) • single (Function.update ρ 0 a) 1 := by
  rw [lmap_single, capOp_single, one_smul, capBasis, capOp_single, capBasis]
  have hs1 : pre 2 (cupSeq a b x y) (pre m ρ (tl 2 (cupSeq a b x y))) 1 = x := by
    simp [pre, cupSeq, insertTwo]
  have hs2 : pre 2 (cupSeq a b x y) (pre m ρ (tl 2 (cupSeq a b x y))) (1 + 1) = ρ 0 := by
    simp [pre, cupSeq]; omega
  have hr1 : removeTwo (pre 2 (cupSeq a b x y) (pre m ρ (tl 2 (cupSeq a b x y)))) 1 m = y := by
    simp only [removeTwo, pre, tl]
    split_ifs <;> first | (exfalso; omega) |
      (simp only [cupSeq, insertTwo, vacSeq]; split_ifs <;> first | rfl | (exfalso; omega))
  have hr2 : removeTwo (pre 2 (cupSeq a b x y) (pre m ρ (tl 2 (cupSeq a b x y)))) 1 (m + 1) = b := by
    simp only [removeTwo, pre, tl]
    split_ifs <;> first | (exfalso; omega) |
      (simp only [cupSeq, insertTwo, vacSeq]; split_ifs <;> first | rfl | (exfalso; omega))
  have hr : removeTwo (removeTwo (pre 2 (cupSeq a b x y) (pre m ρ (tl 2 (cupSeq a b x y)))) 1) m =
      Function.update ρ 0 a := by
    funext j
    simp only [removeTwo, pre, tl, Function.update_apply]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) |
      (rw [window_false hρ (by omega)]; simp only [cupSeq, insertTwo, vacSeq]; split_ifs <;>
        first | rfl | (exfalso; omega)) |
      (simp only [cupSeq, insertTwo, vacSeq]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega))
  rw [hs1, hs2, hr1, hr2, hr, Finsupp.smul_single, smul_eq_mul, Finsupp.smul_single, smul_eq_mul, mul_one,
    mul_comm]

omit hm in
lemma sh_rkOp_single (τ : ℕ → Bool) :
    sh m (rkOp τ) (single ρ (1 : k)) = single (pre m ρ τ) 1 := by
  rw [sh_single, one_smul, rkOp_apply, hρ, Finsupp.single_eq_same, one_smul, lmap_single]

end one

lemma sh_rkOp_single_ne {m : ℕ} {ρ : ℕ → Bool} (h : tl m ρ ≠ vacSeq) (τ : ℕ → Bool) (c : k) :
    sh m (rkOp τ) (single ρ c) = 0 := by
  rw [sh_single, rkOp_apply]
  simp [h]

/-- The vectors of the one-strand computation. -/
noncomputable def oneStrandOp (q : kˣ) (m : ℕ) : Module.End k (ModelSpace k) :=
  let L : (ℕ → Bool) → Module.End k (ModelSpace k) := fun σ =>
    Finsupp.lmapDomain k k (pre 2 σ) * sh m (rkOp (tl 2 σ))
  capOp q m * capOp q 1 * (L (cupSeq false true false true) - (q : k) • L (cupSeq false true true false) -
    (q : k) • (L (cupSeq true false false true) - (q : k) • L (cupSeq true false true false)))

lemma oneStrandOp_mul (q : kˣ) {m : ℕ} (hm : 1 ≤ m) :
    oneStrandOp q m * sh m (rkOp vacSeq) = (sh m (rkOp vacSeq) : Module.End k (ModelSpace k)) := by
  refine Finsupp.lhom_ext fun ρ c => ?_
  by_cases h : tl m ρ = vacSeq
  · have hS : sh m (rkOp vacSeq) (single ρ c) = c • (single ρ 1 : ModelSpace k) := by
      rw [show single ρ c = c • (single ρ (1 : k)) by simp, map_smul, sh_rkOp_single h, ← h, pre_tl]
    rw [Module.End.mul_apply, hS, map_smul]
    congr 1
    simp only [oneStrandOp, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      sh_rkOp_single h, capcap_term q h hm]
    rcases h0 : ρ 0 with _ | _
    · have hu : Function.update ρ 0 false = ρ := by rw [← h0]; exact Function.update_eq_self 0 ρ
      simp only [capWeight, hu]
      have hq : (q : k) ≠ 0 := q.ne_zero
      have : ((q⁻¹ : kˣ) : k) = (q : k)⁻¹ := by simp
      simp only [this]
      match_scalars <;> field_simp <;> ring
    · have hu : Function.update ρ 0 true = ρ := by rw [← h0]; exact Function.update_eq_self 0 ρ
      simp only [capWeight, hu]
      have hq : (q : k) ≠ 0 := q.ne_zero
      have : ((q⁻¹ : kˣ) : k) = (q : k)⁻¹ := by simp
      simp only [this]
      match_scalars <;> field_simp <;> ring
  · rw [Module.End.mul_apply, sh_rkOp_single_ne h, map_zero]

/-- **One strand rotated and rotated back.** -/
theorem rotInv_rot_one (q : kˣ) {m : ℕ} (hm : 1 ≤ m) {B : Module.End k (ModelSpace k)} (hB : IsCreation m B) :
    rotInv q 1 m (rot q 1 B) = B := by
  refine IsCreation.ext ((hB.rot 1).rotInv 1) hB ?_
  have hc : ∀ l, (nestCap q l 1 : Module.End k (ModelSpace k)) = capOp q l := fun l => by simp [nestCap]
  have hu : ∀ l, (nestCup q l 1 : Module.End k (ModelSpace k)) = cupOp q l := fun l => by simp [nestCup]
  have key : ∀ σ, sh 2 B (single σ 1) = Finsupp.lmapDomain k k (pre 2 σ) (sh m (rkOp (tl 2 σ)) (B (vac k))) :=
    fun σ => by rw [sh_single, one_smul, hB.apply_single]
  have hv : B (vac k) = sh m (rkOp vacSeq) (B (vac k)) := hB.apply_single vacSeq
  simp only [rotInv, rot, sh_mul, sh_sh, hc, hu, sh_capOp, sh_cupOp, zero_add, Module.End.mul_apply,
    show (1 : ℕ) + 1 = 2 from rfl]
  rw [cupOp_one_cupOp_zero]
  simp only [map_sub, map_smul, key]
  rw [hv]
  generalize B (vac k) = u
  have := congrArg (fun T => T u) (oneStrandOp_mul q hm)
  simpa only [oneStrandOp, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
    map_smul] using this

/-- **The rotation of a creation operator is undone by the inverse rotation**: two zigzags of `n` strands around a
box. -/
theorem rotInv_rot (q : kˣ) {m : ℕ} {B : Module.End k (ModelSpace k)} (hB : IsCreation m B) :
    ∀ n, n ≤ m → rotInv q n m (rot q n B) = B
  | 0, _ => by simp [rotInv, rot, nestCap, nestCup, sh_zero_left]
  | n + 1, hn => by
    rw [rot_succ, rotInv_succ, rotInv_rot_one q (by omega) (hB.rot n), rotInv_rot q hB n (by omega)]

end Lightlike.TemperleyLieb
