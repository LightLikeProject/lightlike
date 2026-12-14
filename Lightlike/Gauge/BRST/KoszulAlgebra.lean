import Lightlike.Gauge.BRST.KoszulComplex

/-!
# Pointwise algebra of the Koszul differential

At one point the Koszul differential is the contraction `ι_u` with a vector `u ∈ ℝᵏ` on the exterior algebra of `ℝᵏ`,
written with one coefficient `A_T` for each subset `T`. The operator `wedgeD P`, `(wedgeD P)_T = Σ_{j ∈ T} ε(j, T∖j)
P_j(T∖j)`, is `Σ_j e_j ∧ P_j`. They satisfy the anticommutation rule `ι_u (Σ_j e_j ∧ P_j) + Σ_j e_j ∧ ι_u P_j =
Σ_j u_j P_j`, and `Σ_j e_j ∧ ι_{e_j}` is the degree.
-/

namespace Lightlike.Gauge.BRST

variable {k : ℕ}

/-- The contraction with `u`: `(ι_u A)_T = Σ_{i ∉ T} ε(i, T) u_i A_{T ∪ {i}}`. -/
def iota (u : Fin k → ℝ) (A : Finset (Fin k) → ℝ) (T : Finset (Fin k)) : ℝ :=
  ∑ i ∈ Tᶜ, koszulSign T i * u i * A (insert i T)

/-- `Σ_j e_j ∧ P_j`: `(wedgeD P)_T = Σ_{j ∈ T} ε(j, T ∖ {j}) P_j(T ∖ {j})`. -/
def wedgeD (P : Fin k → Finset (Fin k) → ℝ) (T : Finset (Fin k)) : ℝ :=
  ∑ j ∈ T, koszulSign (T.erase j) j * P j (T.erase j)

theorem koszulD_apply {X : Type*} (Φ : X → Fin k → ℝ) (c : Finset (Fin k) → X → ℝ) (S : Finset (Fin k)) (x : X) :
    koszulD Φ c S x = iota (Φ x) (fun T => c T x) S := rfl

theorem koszulSign_mul_self (S : Finset (Fin k)) (i : Fin k) : koszulSign S i * koszulSign S i = 1 := by
  unfold koszulSign; rw [← mul_pow]; norm_num

/-- The cross sign: for `i ∉ T` and `j ∈ T`, `ε(i, T) ε(j, (T ∖ j) ∪ i) = -ε(j, T ∖ j) ε(i, T ∖ j)`. -/
theorem koszulSign_cross {T : Finset (Fin k)} {i j : Fin k} (hi : i ∉ T) (hj : j ∈ T) :
    koszulSign T i * koszulSign (insert i (T.erase j)) j =
      -(koszulSign (T.erase j) j * koszulSign (T.erase j) i) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hiR : i ∉ T.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  have hjR : j ∉ T.erase j := Finset.notMem_erase j T
  nth_rewrite 1 [← Finset.insert_erase hj]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [koszulSign_insert_of_gt h, koszulSign_insert_of_lt hiR h]; ring
  · rw [koszulSign_insert_of_lt hjR h, koszulSign_insert_of_gt h]; ring

/-- **Anticommutation**: `ι_u (Σ_j e_j ∧ P_j) + Σ_j e_j ∧ ι_u P_j = Σ_j u_j P_j`. -/
theorem iota_wedgeD_add (u : Fin k → ℝ) (P : Fin k → Finset (Fin k) → ℝ) (T : Finset (Fin k)) :
    iota u (wedgeD P) T + wedgeD (fun j => iota u (P j)) T = ∑ i, u i * P i T := by
  unfold iota wedgeD
  -- the first sum: split `j = i` off the sum over `insert i T`
  have h1 : ∀ i ∈ Tᶜ, koszulSign T i * u i * ∑ j ∈ insert i T, koszulSign ((insert i T).erase j) j *
      P j ((insert i T).erase j) = u i * P i T + ∑ j ∈ T, koszulSign T i * koszulSign (insert i (T.erase j)) j *
        u i * P j (insert i (T.erase j)) := by
    intro i hi
    have hi' : i ∉ T := Finset.mem_compl.1 hi
    rw [Finset.sum_insert hi', Finset.erase_insert hi', mul_add, Finset.mul_sum]
    congr 1
    · have := koszulSign_mul_self T i; linear_combination (u i * P i T) * this
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hi' hj)]; ring
  -- the second sum: split `i = j` off the sum over `(T ∖ j)ᶜ = insert j Tᶜ`
  have h2 : ∀ j ∈ T, koszulSign (T.erase j) j * ∑ i ∈ (T.erase j)ᶜ, koszulSign (T.erase j) i * u i *
      P j (insert i (T.erase j)) = u j * P j T + ∑ i ∈ Tᶜ, koszulSign (T.erase j) j *
        koszulSign (T.erase j) i * u i * P j (insert i (T.erase j)) := by
    intro j hj
    have hjc : j ∉ Tᶜ := fun h => Finset.mem_compl.1 h hj
    rw [Finset.compl_erase, Finset.sum_insert hjc, Finset.insert_erase hj, mul_add, Finset.mul_sum]
    congr 1
    · have := koszulSign_mul_self (T.erase j) j; linear_combination (u j * P j T) * this
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (s := Tᶜ) (t := T)]
  have hcross : ∑ j ∈ T, ∑ i ∈ Tᶜ, koszulSign T i * koszulSign (insert i (T.erase j)) j * u i *
      P j (insert i (T.erase j)) + ∑ j ∈ T, ∑ i ∈ Tᶜ, koszulSign (T.erase j) j * koszulSign (T.erase j) i * u i *
        P j (insert i (T.erase j)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [koszulSign_cross (Finset.mem_compl.1 hi) hj]; ring
  have hdiag : ∑ i ∈ Tᶜ, u i * P i T + ∑ j ∈ T, u j * P j T = ∑ i, u i * P i T := by
    rw [add_comm]; exact Finset.sum_add_sum_compl T _
  linear_combination hcross + hdiag

/-- **The degree**: `Σ_{j ∈ T} ε(j, T∖j) · [j ∉ T∖j] ε(j, T∖j) A_T = |T| A_T`, i.e. `Σ_j e_j ∧ ι_{e_j} = deg`. -/
theorem wedgeD_iota_basis (A : Finset (Fin k) → ℝ) (T : Finset (Fin k)) :
    wedgeD (fun j S => iota (Pi.single j 1) A S) T = T.card * A T := by
  unfold wedgeD iota
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjc : j ∈ (T.erase j)ᶜ := Finset.mem_compl.2 (Finset.notMem_erase j T)
  dsimp only
  rw [Finset.sum_eq_single_of_mem j hjc (fun i _ hij => by simp [hij]),
    Pi.single_eq_same, Finset.insert_erase hj]
  have := koszulSign_mul_self (T.erase j) j
  push_cast; linear_combination A T * this

end Lightlike.Gauge.BRST
