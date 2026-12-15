import Lightlike.Asymptotics.EPRL.EprlHighEdgeForms
import Lightlike.Spin4.NodeProjector

open Matrix Finset

namespace Lightlike.Asymptotics.EPRL

open Lightlike.Spin4 Lightlike.SU2 Lightlike.SpinFoam Lightlike.Recoupling

lemma legFun_parity (n m : ℕ) (w : Idx n m → ℂ) (μ ν : ℤ) (h : ((n : ℤ) - μ) % 2 ≠ 0) :
    legFun n m w μ ν = 0 := by
  by_contra hne
  obtain ⟨a, b, rfl, -⟩ := exists_of_legFun_ne_zero n m w μ ν hne
  omega

lemma legFun_parity' (n m : ℕ) (w : Idx n m → ℂ) (μ ν : ℤ) (h : ((m : ℤ) - ν) % 2 ≠ 0) :
    legFun n m w μ ν = 0 := by
  by_contra hne
  obtain ⟨a, b, -, rfl⟩ := exists_of_legFun_ne_zero n m w μ ν hne
  omega

/-- A double sum over the projections of a product of two leg functions is a sum over the basis. -/
lemma sum_Icc_legFun_mul (n m : ℕ) (c : ℤ → ℤ → ℂ) (u w : Idx n m → ℂ) :
    ∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m, c μ ν * (legFun n m u μ ν * legFun n m w μ ν) =
      ∑ a : Fin (n + 1), ∑ b : Fin (m + 1),
        c ((n : ℤ) - 2 * (a : ℕ)) ((m : ℤ) - 2 * (b : ℕ)) * (u (a, b) * w (a, b)) := by
  rw [sum_Icc_parity_fin n _ fun μ hμ => by
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [legFun_parity n m u μ ν hμ]; ring]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_Icc_parity_fin m _ fun ν hν => by rw [legFun_parity' n m u _ ν hν]; ring]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [legFun_proj, legFun_proj]

/-- **The edge form of an edge from an incoming leg to an outgoing leg is a dot product**: the signs
`ε_n(μ) ε_m(ν)` of the pairing cancel those of the incoming leg function. -/
theorem edgeForm_in_out (n m : ℕ) (u w : Idx n m → ℂ) :
    ∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m,
      ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) *
        ((((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) * legFun n m u μ ν) * legFun n m w (-(-μ)) (-(-ν))) =
      u ⬝ᵥ w := by
  simp only [neg_neg]
  have := sum_Icc_legFun_mul n m (fun μ ν => ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) ^ 2) u w
  rw [show (∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m,
      ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) *
        ((((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) * legFun n m u μ ν) * legFun n m w μ ν)) =
      ∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m,
        ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) ^ 2 * (legFun n m u μ ν * legFun n m w μ ν) from
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, this]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [edgeSign_proj, edgeSign_proj]
  push_cast
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (a : ℕ) 2, mul_comm (b : ℕ) 2, pow_mul, pow_mul]
  norm_num

lemma edgeSign_mul_neg_proj (n : ℕ) (a : Fin (n + 1)) :
    edgeSign n ((n : ℤ) - 2 * (a : ℕ)) * edgeSign n (-((n : ℤ) - 2 * (a : ℕ))) = (-1) ^ n := by
  unfold edgeSign
  have h1 : (((n : ℤ) - ((n : ℤ) - 2 * (a : ℕ))) / 2) = (a : ℕ) := by omega
  have h2 : (((n : ℤ) - -((n : ℤ) - 2 * (a : ℕ))) / 2) = ((n - a : ℕ) : ℤ) := by
    have := a.isLt; omega
  rw [h1, h2, zpow_natCast, zpow_natCast, ← pow_add]
  have := a.isLt
  rw [show (a : ℕ) + (n - a) = n by omega]

/-- **The edge form of an edge from an outgoing leg to an incoming leg** is `(-1)^(n+m)` times a dot
product: after `μ ↦ -μ` the signs pair as `ε_n(μ) ε_n(-μ) = (-1)^n`. -/
theorem edgeForm_out_in (n m : ℕ) (u w : Idx n m → ℂ) :
    ∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m,
      ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) *
        (legFun n m w (-μ) (-ν) * (((edgeSign n (-μ) * edgeSign m (-ν) : ℝ) : ℂ) *
          legFun n m u (-μ) (-ν))) =
      (-1) ^ (n + m) * (w ⬝ᵥ u) := by
  have hneg : ∀ (j : ℕ) (F : ℤ → ℂ), ∑ μ ∈ Icc (-(j : ℤ)) j, F μ = ∑ μ ∈ Icc (-(j : ℤ)) j, F (-μ) := by
    intro j F
    refine sum_nbij' (fun μ => -μ) (fun μ => -μ) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ; simp only [mem_Icc] at hμ ⊢; omega
    · intro μ hμ; simp only [mem_Icc] at hμ ⊢; omega
    · intro μ _; exact neg_neg μ
    · intro μ _; exact neg_neg μ
    · intro μ _; simp
  rw [hneg n]
  conv_lhs => arg 2; ext μ; rw [hneg m]
  simp only [neg_neg]
  have := sum_Icc_legFun_mul n m (fun μ ν => ((edgeSign n (-μ) * edgeSign m (-ν) : ℝ) : ℂ) *
    ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ)) w u
  rw [show (∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m,
      ((edgeSign n (-μ) * edgeSign m (-ν) : ℝ) : ℂ) *
        (legFun n m w μ ν * (((edgeSign n μ * edgeSign m ν : ℝ) : ℂ) * legFun n m u μ ν))) =
      ∑ μ ∈ Icc (-(n : ℤ)) n, ∑ ν ∈ Icc (-(m : ℤ)) m,
        (((edgeSign n (-μ) * edgeSign m (-ν) : ℝ) : ℂ) * ((edgeSign n μ * edgeSign m ν : ℝ) : ℂ)) *
          (legFun n m w μ ν * legFun n m u μ ν) from
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, this]
  rw [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ha := edgeSign_mul_neg_proj n a
  have hb := edgeSign_mul_neg_proj m b
  have e : ((edgeSign n (-((n : ℤ) - 2 * (a : ℕ))) * edgeSign m (-((m : ℤ) - 2 * (b : ℕ))) : ℝ) : ℂ) *
      ((edgeSign n ((n : ℤ) - 2 * (a : ℕ)) * edgeSign m ((m : ℤ) - 2 * (b : ℕ)) : ℝ) : ℂ) =
      (-1) ^ (n + m) := by
    rw [← Complex.ofReal_mul]
    rw [show edgeSign n (-((n : ℤ) - 2 * (a : ℕ))) * edgeSign m (-((m : ℤ) - 2 * (b : ℕ))) *
        (edgeSign n ((n : ℤ) - 2 * (a : ℕ)) * edgeSign m ((m : ℤ) - 2 * (b : ℕ))) =
        (edgeSign n ((n : ℤ) - 2 * (a : ℕ)) * edgeSign n (-((n : ℤ) - 2 * (a : ℕ)))) *
        (edgeSign m ((m : ℤ) - 2 * (b : ℕ)) * edgeSign m (-((m : ℤ) - 2 * (b : ℕ)))) by ring, ha, hb]
    push_cast; ring
  rw [e]

end Lightlike.Asymptotics.EPRL
