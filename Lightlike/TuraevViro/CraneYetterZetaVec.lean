import Mathlib
import Lightlike.TuraevViro.CraneYetterRootFour

/-!
# Integer coordinates in the basis `1, ζ, …, ζ¹⁵` of `ℚ(ζ)`, `ζ = e^{iπ/16}`

A monomial `s · √2^m · ζ^j` (with `√2 = ζ⁴ - ζ¹²` and `ζ¹⁶ = -1`) has an integer coefficient vector `zvMono s m j` in the
basis `1, ζ, …, ζ¹⁵` (`zvEval_mono`). A sum of such monomials is then the evaluation of the sum of the vectors
(`zvEval_sum`), and the sum of the vectors can be computed by kernel `decide`. This turns an exact evaluation of a finite
sum of Crane–Yetter weights at `r = 4` into a certificate over `ℤ`.
-/

open Finset

noncomputable section

namespace Lightlike.TV

/-- The coefficient vector of `c ζ^j` in the basis `1, ζ, …, ζ¹⁵`: the entry `(-1)^{⌊j/16⌋} c` at `j mod 16`. -/
def zvBasis (j : ℕ) (c : ℤ) : Fin 16 → ℤ := fun k => if k.val = j % 16 then (-1) ^ (j / 16) * c else 0

/-- The coefficient vector of `s √2^m ζ^j`, with `√2^m = 2^{⌊m/2⌋} √2^{m mod 2}` and `√2 = ζ⁴ - ζ¹²`. -/
def zvMono (s : ℤ) (m j : ℕ) : Fin 16 → ℤ :=
  if m % 2 = 0 then zvBasis j (s * 2 ^ (m / 2))
  else zvBasis (j + 4) (s * 2 ^ (m / 2)) - zvBasis (j + 12) (s * 2 ^ (m / 2))

/-- The element `Σ_k v_k ζ^k` of `ℂ` with integer coordinates `v`. -/
def zvEval (v : Fin 16 → ℤ) : ℂ := ∑ k : Fin 16, (v k : ℂ) * zeta32 ^ (k : ℕ)

lemma zvEval_sub (v w : Fin 16 → ℤ) : zvEval (v - w) = zvEval v - zvEval w := by
  unfold zvEval; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast [Pi.sub_apply]; ring

/-- The evaluation of a sum of vectors is the sum of the evaluations. -/
lemma zvEval_sum {ι : Type*} (s : Finset ι) (v : ι → Fin 16 → ℤ) :
    zvEval (∑ i ∈ s, v i) = ∑ i ∈ s, zvEval (v i) := by
  unfold zvEval
  simp only [Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma zeta32_pow_eq (j : ℕ) : zeta32 ^ j = (-1) ^ (j / 16) * zeta32 ^ (j % 16) := by
  conv_lhs => rw [← Nat.div_add_mod j 16, pow_add, pow_mul, zeta32_pow_sixteen]

lemma zvEval_basis (j : ℕ) (c : ℤ) : zvEval (zvBasis j c) = c * zeta32 ^ j := by
  unfold zvEval zvBasis
  have hk : ∀ k : Fin 16, (k.val = j % 16) ↔ k = ⟨j % 16, Nat.mod_lt _ (by norm_num)⟩ := fun k => by
    rw [Fin.ext_iff]
  simp only [hk]
  rw [Finset.sum_eq_single ⟨j % 16, Nat.mod_lt _ (by norm_num)⟩ (fun k _ hk' => by simp [hk'])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), zeta32_pow_eq j]
  push_cast
  ring

lemma sqrt_two_pow_eq (m : ℕ) :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ m = (2 : ℂ) ^ (m / 2) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (m % 2) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, h2]

/-- **The coefficient vector of a monomial** evaluates to it. -/
theorem zvEval_mono (s : ℤ) (m j : ℕ) :
    zvEval (zvMono s m j) = (s : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ m * zeta32 ^ j := by
  unfold zvMono
  rw [sqrt_two_pow_eq m]
  split_ifs with hm
  · rw [zvEval_basis, hm]; push_cast; ring
  · have h1 : m % 2 = 1 := by omega
    rw [zvEval_sub, zvEval_basis, zvEval_basis, h1, pow_one, sqrt_two_eq_zeta32]
    push_cast; ring

end Lightlike.TV
