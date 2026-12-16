import Lightlike.CFT.VOAHeisenberg

/-!
# Trust checks for the Heisenberg vertex operator algebra

* **The character.** The weight spaces of the Heisenberg vertex operator algebra (`heisenbergVOA`) have dimension
  `p(n)`, the number of partitions of `n` (`finrank_heisenbergVOA_wt`), so its character `Σₙ dim V_n qⁿ` is the
  product `∏_{n ≥ 1} (1 - qⁿ)⁻¹`, as formal power series over `ℚ` (`heisenberg_character`).
* **A wrong locality order.** The free boson field `a(z)` is local with itself of order `2` (`vlocal_bosonA`) but not
  of order `1`: `(z - w)[a(z), a(w)] = δ(z - w) · id ≠ 0` (`not_vlocal_bosonA_one`).
-/

open Finsupp PowerSeries

namespace Lightlike.CFT

variable (K : Type*) [Field K] [CharZero K]

/-- The weight space `V_n` of the Heisenberg vertex operator algebra has dimension `p(n)`, the number of partitions
of `n`. -/
theorem finrank_heisenbergVOA_wt (n : ℕ) :
    Module.finrank K ((heisenbergVOA K).wt n) = Fintype.card (Nat.Partition n) := by
  classical
  have hfin : Finite {t : Multiset ℕ+ | (deg t : ℤ) = n} := (finite_deg (n : ℤ)).to_subtype
  let := Fintype.ofFinite {t : Multiset ℕ+ | (deg t : ℤ) = n}
  show Module.finrank K (bosonDeg K n) = _
  rw [bosonDeg, (Finsupp.supportedEquivFinsupp (M := K) (R := K) _).finrank_eq, Module.finrank_finsupp_self]
  have e : {t : Multiset ℕ+ | (deg t : ℤ) = n} ≃ Nat.Partition n :=
    (Equiv.subtypeEquivRight (fun t => by simp only [Set.mem_ofPred_eq, Nat.cast_inj])).trans
      (Equiv.ofBijective _ ⟨degPartition_injective n, degPartition_surjective n⟩)
  exact Fintype.card_congr e

open PowerSeries.WithPiTopology in
/-- **The character of the Heisenberg vertex operator algebra**: `Σₙ dim V_n qⁿ = ∏_{n ≥ 1} (1 - qⁿ)⁻¹`, as a product
of formal power series over `ℚ` converging in the topology of coefficientwise convergence. -/
theorem heisenberg_character :
    HasProd (fun i : ℕ => (1 - (X : ℚ⟦X⟧) ^ (i + 1))⁻¹)
      (PowerSeries.mk fun n => (Module.finrank K ((heisenbergVOA K).wt n) : ℚ)) := by
  classical
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted (R := ℚ) (fun _ => True)
  convert h using 1
  · funext i
    simp only [ite_true]
    have h0 : constantCoeff ((X : ℚ⟦X⟧) ^ (i + 1)) = 0 := by simp
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    simp_rw [pow_mul]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0
  · congr 1
    funext n
    rw [finrank_heisenbergVOA_wt]
    congr 1
    simp [Nat.Partition.restricted]

/-- **A wrong locality order fails**: the free boson field is not local with itself of order `1`. -/
theorem not_vlocal_bosonA_one : ¬ VLocal (bosonA K (0 : K)) (bosonA K 0) 1 := by
  intro h
  have h1 := h 0 (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bosonA_comm] at h1
  rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num), smul_smul, smul_smul, ← add_smul] at h1
  have hv : (LinearMap.id : Module.End K (Multiset ℕ+ →₀ K)) ≠ 0 := by
    intro h0
    have := congrArg (fun f : Module.End K (Multiset ℕ+ →₀ K) => f (bosonVac K)) h0
    simp [bosonVac] at this
  have hc := (smul_eq_zero.mp h1).resolve_right hv
  norm_num at hc

end Lightlike.CFT
