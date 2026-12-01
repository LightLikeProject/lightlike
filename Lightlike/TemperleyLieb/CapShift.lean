import Lightlike.TemperleyLieb.ShiftComm
import Lightlike.TemperleyLieb.CrossingCup

/-!
# Caps and crossings past translated operators

The cap counterparts of `cupOp_comm_sh` and `nestCup_comm_sh`: a cap at a position `m ≤ s` carries `sh (s + 2) Y` to
`sh s Y` (`capOp_comm_sh`), a nest of `i` caps at `l ≤ s` carries `sh (s + 2i) Y` to `sh s Y` (`nestCap_comm_sh`). The
model crossings, strand crossings and bundle crossings lie in the Temperley–Lieb subalgebra of the strands they touch
(`crossA_mem`, `strandT_mem`, `bundleX_mem`), so they commute with operators translated beyond them
(`bundleX_comm_sh`).
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- Gluing commutes with `removeTwo` below the head, the head shrinking by two. -/
lemma pre_removeTwo_le {s m : ℕ} (hm : m ≤ s) (σ ρ : ℕ → Bool) :
    pre s (removeTwo σ m) ρ = removeTwo (pre (s + 2) σ ρ) m := by
  funext n
  simp only [pre, removeTwo]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- The tail of a removal below the head. -/
lemma tl_removeTwo_le {s m : ℕ} (hm : m ≤ s) (σ : ℕ → Bool) :
    tl s (removeTwo σ m) = tl (s + 2) σ := by
  funext n
  simp only [tl, removeTwo]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma pre_apply_lt {s j : ℕ} (hj : j < s) (σ ρ : ℕ → Bool) : pre s σ ρ j = σ j := by
  simp [pre, hj]

lemma capOp_lmap (q : kˣ) {s m : ℕ} (hm : m ≤ s) (σ : ℕ → Bool) (w : ModelSpace k) :
    capOp q m (Finsupp.lmapDomain k k (pre (s + 2) σ) w) =
      capWeight q (σ m) (σ (m + 1)) • Finsupp.lmapDomain k k (pre s (removeTwo σ m)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, smul_add]
  | single ρ c =>
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, capOp_single]
    simp only [capBasis, pre_apply_lt (show m < s + 2 by omega), pre_apply_lt (show m + 1 < s + 2 by omega),
      ← pre_removeTwo_le hm, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul,
      mul_comm]

/-- **A cap at a position `m ≤ s` carries `sh (s + 2) Y` to `sh s Y`.** -/
theorem capOp_comm_sh (q : kˣ) {s m : ℕ} (hm : m ≤ s) (Y : Module.End k (ModelSpace k)) :
    capOp q m * sh (s + 2) Y = sh s Y * capOp q m := by
  apply Finsupp.lhom_ext
  intro τ c
  rw [Module.End.mul_apply, Module.End.mul_apply, sh_single, map_smul, capOp_lmap q hm, capOp_single, capBasis,
    map_smul, sh_single, tl_removeTwo_le hm, smul_smul]

/-- **A nest of `i` caps at `l ≤ s` carries `sh (s + 2i) Y` to `sh s Y`.** -/
theorem nestCap_comm_sh (q : kˣ) {s l : ℕ} (hl : l ≤ s) (Y : Module.End k (ModelSpace k)) :
    ∀ i, nestCap q l i * sh (s + 2 * i) Y = sh s Y * nestCap q l i := by
  intro i
  induction i with
  | zero => simp [nestCap]
  | succ i ih =>
    rw [nestCap, mul_assoc, show s + 2 * (i + 1) = s + 2 * i + 2 by ring, capOp_comm_sh q (by omega) Y,
      ← mul_assoc, ih, mul_assoc]

/-- The model crossing lies in the Temperley–Lieb subalgebra of its two strands. -/
theorem crossA_mem (a : kˣ) {m N : ℕ} (hm : m < N) : crossA a m ∈ CSub (a ^ 2) N := by
  unfold crossA cross eA
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) (Subalgebra.smul_mem _ ?_ _)
  exact Algebra.subset_adjoin ⟨m, hm, rfl⟩

/-- A strand crossing lies in the subalgebra of the strands it touches. -/
theorem strandT_mem (a : kˣ) (s : ℕ) {N : ℕ} : ∀ n, s + n ≤ N → strandT (a : k) (eA a) s n ∈ CSub (a ^ 2) N
  | 0, _ => by simp [strandT]
  | n + 1, h => Subalgebra.mul_mem _ (strandT_mem a s n (by omega)) (crossA_mem a (by omega))

/-- **A bundle crossing lies in the subalgebra of the strands it touches.** -/
theorem bundleX_mem (a : kˣ) (s m : ℕ) {N : ℕ} : ∀ n, s + m + n ≤ N + 1 → 0 < m →
    bundleX (a : k) (eA a) s m n ∈ CSub (a ^ 2) N
  | 0, _, _ => by simp [bundleX]
  | n + 1, h, hm => Subalgebra.mul_mem _ (strandT_mem a (s + n) m (by omega)) (bundleX_mem a s m n (by omega) hm)

/-- **A bundle crossing commutes with the operators translated beyond its strands.** -/
theorem bundleX_comm_sh (a : kˣ) (s m n : ℕ) {t : ℕ} (ht : s + m + n ≤ t) (Y : Module.End k (ModelSpace k)) :
    bundleX (a : k) (eA a) s m n * sh t Y = sh t Y * bundleX (a : k) (eA a) s m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · induction n with
    | zero => simp [bundleX]
    | succ n ih => simp only [bundleX, strandT, one_mul]; exact ih (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bundleX]
  exact CSub_comm_sh (a ^ 2) (N := s + m + n - 1) (by omega) (bundleX_mem a s m n (by omega) hm) Y

end Lightlike.TemperleyLieb
