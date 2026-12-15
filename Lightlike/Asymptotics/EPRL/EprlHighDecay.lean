import Lightlike.Asymptotics.EPRL.EprlCoherentNode
import Lightlike.Asymptotics.EPRL.Gluing
import Lightlike.Asymptotics.EPRL.EprlHighEdgeForms
import Lightlike.Asymptotics.EPRL.EprlHighLeg
import Lightlike.Spin4.NodeProjector
import Lightlike.Asymptotics.EPRL.Decay

/-!
# Decay of the coherent EPRL vertex for `γ > 1` without a gluing solution

Case 3 of Theorem 1 of Barrett, Dowdall, Fairbairn, Gomes and Hellmann (arXiv:0902.1170, eq. (22)) for
`γ > 1`: without a gluing solution the coherent vertex is `o(λ^{−M})` for every `M`
(`eprlVertexHigh_coh_decay_of_no_gluing`), with the exponential bound `C (λ+1)^20 q^λ`
(`eprlCohHigh_exp_decay_of_no_gluing`).

The route follows the source's integral form (19). `eprlVertexHigh_edgeForms` writes the vertex as a
`Spin(4)⁵` integral of ten edge forms. Each edge form is a dimension factor times a `Spin(4)` integral of
two leg amplitudes (`edgeForm_eq_integral`, through the resolution of the identity in coherent states).
Each leg amplitude has modulus at most a product of `SU(2)` overlaps raised to the spins (`|c₀| ≤ 1`,
`norm_edgeAmp_smul_le`), so at spins `λ n, λ m` the integrand is at most `Ψ^λ` for a continuous profile
`Ψ ≤ 1` on the compact group `Spin(4)⁵ × Spin(4)¹⁰`. `Ψ = 1` at a point forces the self-dual frames
`X = G₊` to glue on every edge with `k = n − m > 0` (`prod_edgePsi_lt_one`), so without a gluing solution
`max Ψ < 1` (`exists_prod_edgePsi_le`).
-/

open Matrix Finset MeasureTheory
open scoped Matrix Kronecker

namespace Lightlike.Asymptotics.EPRL

open Lightlike.Spin4 Lightlike.SU2 Lightlike.SpinFoam Lightlike.Recoupling

/-- Every entry of the lowest Clebsch–Gordan embedding has norm at most one, since its columns are
unit vectors (`eprlMapLow_isometry`). -/
theorem norm_eprlMapLow_le {n m : ℕ} (h : m ≤ n) (p : Idx n m) (c : Fin (n - m + 1)) :
    ‖eprlMapLow n m p c‖ ≤ 1 := by
  have h1 := congrFun (congrFun (eprlMapLow_isometry h) c) c
  simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h1
  have hs : ∑ q, ((‖eprlMapLow n m q c‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have hr : ∑ q, ‖eprlMapLow n m q c‖ ^ 2 = 1 := by exact_mod_cast hs
  have hle : ‖eprlMapLow n m p c‖ ^ 2 ≤ 1 :=
    hr ▸ Finset.single_le_sum (f := fun q => ‖eprlMapLow n m q c‖ ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)
  nlinarith [norm_nonneg (eprlMapLow n m p c)]

/-- **The Clebsch–Gordan constant of the lowest component has norm at most one.** -/
theorem norm_c0Low_le {n m : ℕ} (h : m ≤ n) : ‖c0Low n m‖ ≤ 1 :=
  norm_eprlMapLow_le h _ _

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
  have hneg : ∀ (j : ℕ) (F : ℤ → ℂ),
      ∑ μ ∈ Icc (-(j : ℤ)) j, F μ = ∑ μ ∈ Icc (-(j : ℤ)) j, F (-μ) := by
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

lemma continuous_cohState4_apply (n m : ℕ) (p : Idx n m) :
    Continuous fun G : Spin4 => cohState4 n m G p := by
  have h : (fun G : Spin4 => cohState4 n m G p) = fun G => (spin4Mat n m G *ᵥ fun p =>
      (Pi.single 0 1 : Fin (n + 1) → ℂ) p.1 * (Pi.single 0 1 : Fin (m + 1) → ℂ) p.2) p := by
    funext G; rw [cohState4_eq]
  rw [h]
  exact continuous_mulVec_spin4 n m _ p

/-- **A dot product through the coherent states of Spin(4)**: inserting the resolution of the identity
`(n+1)(m+1) ∫ |G⟩⟨G| dG = 1` between the two vectors. -/
theorem dotProduct_eq_integral_cohState4 (n m : ℕ) (x y : Idx n m → ℂ) :
    x ⬝ᵥ y = ((n : ℂ) + 1) * ((m : ℂ) + 1) *
      ∫ G, (x ⬝ᵥ cohState4 n m G) * (star (cohState4 n m G) ⬝ᵥ y) ∂haarSpin4 := by
  have hint : ∀ p q : Idx n m, Integrable (fun G : Spin4 =>
      x p * (cohState4 n m G p * star (cohState4 n m G q)) * y q) haarSpin4 := fun p q =>
    integrable_of_continuous4 ((continuous_const.mul ((continuous_cohState4_apply n m p).mul
      ((continuous_cohState4_apply n m q).star))).mul continuous_const)
  have hR := congrArg (fun M => x ⬝ᵥ (M *ᵥ y)) (resolution_cohState4 n m)
  simp only [one_mulVec] at hR
  rw [← hR]
  have e : ∀ G : Spin4, (x ⬝ᵥ cohState4 n m G) * (star (cohState4 n m G) ⬝ᵥ y) =
      ∑ p, ∑ q, x p * (cohState4 n m G p * star (cohState4 n m G q)) * y q := by
    intro G
    rw [dotProduct, dotProduct, Finset.sum_mul_sum]
    simp only [Pi.star_apply]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  simp_rw [integral_finsetSum _ fun q _ => hint _ q]
  simp only [dotProduct, mulVec, Matrix.smul_apply, of_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [integral_mul_const, integral_const_mul]
  ring

/-- The spin matrices commute with entrywise complex conjugation (the embedding `emb` is real). -/
theorem spinMat_map_star (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMat n (g.map star) = (spinMat n g).map star := by
  ext i j
  simp only [spinMat, mul_apply, conjTranspose_apply, map_apply, kron_apply, star_sum, star_mul',
    star_prod, star_star, emb_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    split_ifs <;> simp [star_nrm]
  · split_ifs <;> simp [star_nrm]

/-- The complex conjugate of a coherent state is the coherent state of the conjugate matrix. -/
theorem star_cohState (n : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    star (cohState n g) = cohState n (g.map star) := by
  funext a
  simp only [cohState, Pi.star_apply, mulVec, dotProduct, star_sum, star_mul', spinMat_map_star,
    map_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0 <;> simp [hb]

/-- A spin matrix sends a coherent state to the coherent state of the product. -/
theorem spinMat_mulVec_cohState (n : ℕ) (a g : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMat n a *ᵥ cohState n g = cohState n (a * g) := by
  rw [cohState, cohState, mulVec_mulVec, spinMat_mul]

/-- A Spin(4) matrix sends a Spin(4) coherent state to the coherent state of the products, as a
function of the two matrices. -/
theorem spin4Mat_mulVec_cohState4 (n m : ℕ) (a b : Matrix (Fin 2) (Fin 2) ℂ) (h : Spin4) :
    (spinMat n a ⊗ₖ spinMat m b) *ᵥ cohState4 n m h =
      fun p => cohState n (a * h.1) p.1 * cohState m (b * h.2) p.2 := by
  have : cohState4 n m h = fun p => cohState n h.1 p.1 * cohState m h.2 p.2 := rfl
  rw [this, kronecker_mulVec_prod, spinMat_mulVec_cohState, spinMat_mulVec_cohState]

/-- **The incoming side of an edge through a coherent state is a leg amplitude**:
`⟨h| G Y |k, g⟩ = (⟨n, G₊ᴴ h₊| ⊗ ⟨m, G₋ᴴ h₋|) Y |k, g⟩`. -/
theorem star_cohState4_dot_in (n m : ℕ) (G h : Spin4) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    star (cohState4 n m h) ⬝ᵥ (spin4Mat n m G *ᵥ (eprlMapLow n m *ᵥ cohState (n - m) g)) =
      legAmp n m ((G.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1) ((G.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.2) g := by
  have key : star (cohState4 n m h) ᵥ* spin4Mat n m G =
      star ((spin4Mat n m G)ᴴ *ᵥ cohState4 n m h) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [dotProduct_mulVec, key, spin4Mat, conjTranspose_kronecker, spinMat_conjTranspose,
    spinMat_conjTranspose, spin4Mat_mulVec_cohState4]
  simp only [legAmp, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type]

/-- **The outgoing side of an edge through a coherent state is a leg amplitude of conjugate matrices**:
the bilinear pairing of the outgoing leg vector with `|h⟩` is the leg amplitude at the entrywise
conjugates of `wᴴ G₊ᴴ h₊` and `wᴴ G₋ᴴ h₋`. -/
theorem dot_cohState4_out (n m : ℕ) (G h : Spin4) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (((eprlMapLow n m *ᵥ cohState (n - m) g) ᵥ* ((Wm n)ᴴ ⊗ₖ (Wm m)ᴴ)) ᵥ* (spin4Mat n m G)ᴴ) ⬝ᵥ
        cohState4 n m h =
      legAmp n m ((wMᴴ * ((G.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1)).map star)
        ((wMᴴ * ((G.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.2)).map star) g := by
  rw [← dotProduct_mulVec, ← dotProduct_mulVec, spin4Mat, conjTranspose_kronecker,
    spinMat_conjTranspose, spinMat_conjTranspose, spin4Mat_mulVec_cohState4, Wm, Wm,
    spinMat_conjTranspose, spinMat_conjTranspose, kronecker_mulVec_prod, spinMat_mulVec_cohState,
    spinMat_mulVec_cohState]
  simp only [legAmp, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← star_cohState, ← star_cohState]
  simp only [Pi.star_apply, star_star]
  ring

/-- The leg amplitude at the incoming end of an edge, through the coherent state of `h ∈ Spin(4)`: the matrices
`G₊ᴴ h₊`, `G₋ᴴ h₋` of the node element `G`. -/
noncomputable def ampIn (n m : ℕ) (G h : Spin4) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  legAmp n m ((G.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1) ((G.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.2) g

/-- The leg amplitude at the outgoing end of an edge, through the coherent state of `h ∈ Spin(4)`: the entrywise
conjugates of `wᴴ G₊ᴴ h₊`, `wᴴ G₋ᴴ h₋`. -/
noncomputable def ampOut (n m : ℕ) (G h : Spin4) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  legAmp n m ((wMᴴ * ((G.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1)).map star)
    ((wMᴴ * ((G.2 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.2)).map star) g

/-- **The pairing of an incoming and an outgoing leg vector is an integral of leg amplitudes**: inserting the
`Spin(4)` coherent resolution of the identity, `u ⬝ᵥ w = (n+1)(m+1) ∫ ampOut · ampIn`. -/
theorem dot_in_out_eq_integral (n m : ℕ) (Gs Gt : Spin4) (gs gt : Matrix (Fin 2) (Fin 2) ℂ) :
    (spin4Mat n m Gs *ᵥ (eprlMapLow n m *ᵥ cohState (n - m) gs)) ⬝ᵥ
        (((eprlMapLow n m *ᵥ cohState (n - m) gt) ᵥ* ((Wm n)ᴴ ⊗ₖ (Wm m)ᴴ)) ᵥ* (spin4Mat n m Gt)ᴴ) =
      ((n : ℂ) + 1) * ((m : ℂ) + 1) * ∫ h, ampOut n m Gt h gt * ampIn n m Gs h gs ∂haarSpin4 := by
  rw [dotProduct_comm, dotProduct_eq_integral_cohState4]
  simp only [dot_cohState4_out, star_cohState4_dot_in, ampIn, ampOut]

/-- The integrand of the edge `e` after the coherent resolution: on the edges `2, 3, 6` the outgoing leg sits at
the source node (and the sign `(-1)^(n_e + m_e)` of the reversed pairing enters), elsewhere at the target node. -/
noncomputable def edgeAmp (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → Spin4) (e : Fin 10)
    (h : Spin4) : ℂ :=
  if e = 2 ∨ e = 3 ∨ e = 6 then
    (-1 : ℂ) ^ (n e + m e) * (ampOut (n e) (m e) (X (edgeSrc e)) h (g e 0) *
      ampIn (n e) (m e) (X (edgeTgt e)) h (g e 1))
  else ampOut (n e) (m e) (X (edgeTgt e)) h (g e 1) * ampIn (n e) (m e) (X (edgeSrc e)) h (g e 0)

/-- **Each edge form of the `γ > 1` vertex is an integral of leg amplitudes** over `Spin(4)`: the coherent
resolution of the identity inserted between the two leg vectors of the edge. -/
theorem edgeForm_eq_integral (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → Spin4) (e : Fin 10) :
    ∑ μ ∈ Finset.Icc (-(n e : ℤ)) (n e), ∑ ν ∈ Finset.Icc (-(m e : ℤ)) (m e),
        ((edgeSign (n e) μ * edgeSign (m e) ν : ℝ) : ℂ) *
          (legFam (k5Spins n (edgeSrc e)) (k5Spins m (edgeSrc e)) (nodeBdry g (edgeSrc e))
              (X (edgeSrc e)) (srcLeg e) μ ν *
            legFam (k5Spins n (edgeTgt e)) (k5Spins m (edgeTgt e)) (nodeBdry g (edgeTgt e))
              (X (edgeTgt e)) (tgtLeg e) (-μ) (-ν)) =
      ((n e : ℂ) + 1) * ((m e : ℂ) + 1) * ∫ h, edgeAmp n m g X e h ∂haarSpin4 := by
  fin_cases e <;>
    simp only [legFam, k5Spins, nodeBdry, srcLeg, tgtLeg, edgeSrc, edgeTgt, Pi.sub_apply, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceFinMk]
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]
  · erw [edgeForm_out_in, dotProduct_comm, dot_in_out_eq_integral]
    simp [edgeAmp, edgeSrc, edgeTgt, integral_const_mul]; ring
  · erw [edgeForm_out_in, dotProduct_comm, dot_in_out_eq_integral]
    simp [edgeAmp, edgeSrc, edgeTgt, integral_const_mul]; ring
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]
  · erw [edgeForm_out_in, dotProduct_comm, dot_in_out_eq_integral]
    simp [edgeAmp, edgeSrc, edgeTgt, integral_const_mul]; ring
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]
  · erw [edgeForm_in_out, dot_in_out_eq_integral]; simp [edgeAmp, edgeSrc, edgeTgt]


/-- The normal of an element of `SU(2)` is a unit vector. -/
lemma bloch_dot_self (A : SU2) :
    bloch (A : Matrix (Fin 2) (Fin 2) ℂ) ⬝ᵥ bloch (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have h := normSq_overlap A A
  have h1 : ((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * A) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.2)
  rw [h1] at h
  simp at h
  linarith

/-- **An overlap of `SU(2)` elements has modulus at most one.** -/
lemma norm_overlap_le (A B : SU2) : ‖((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0‖ ≤ 1 := by
  have h := normSq_overlap A B
  have hA := bloch_dot_self A
  have hB := bloch_dot_self B
  have hle : bloch (A : Matrix (Fin 2) (Fin 2) ℂ) ⬝ᵥ bloch (B : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1 := by
    have : 0 ≤ (bloch (A : Matrix (Fin 2) (Fin 2) ℂ) - bloch (B : Matrix (Fin 2) (Fin 2) ℂ)) ⬝ᵥ
        (bloch (A : Matrix (Fin 2) (Fin 2) ℂ) - bloch (B : Matrix (Fin 2) (Fin 2) ℂ)) := by
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, hA, hB, dotProduct_comm (bloch (B : Matrix (Fin 2) (Fin 2) ℂ))] at this
    linarith
  have h2 : ‖((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, h]; linarith
  nlinarith [norm_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0)]

/-- **An overlap of `SU(2)` elements has modulus one exactly when their normals agree.** -/
lemma norm_overlap_eq_one_iff (A B : SU2) :
    ‖((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0‖ = 1 ↔
      bloch (A : Matrix (Fin 2) (Fin 2) ℂ) = bloch (B : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := normSq_overlap A B
  have hA := bloch_dot_self A
  have hB := bloch_dot_self B
  set u := bloch (A : Matrix (Fin 2) (Fin 2) ℂ)
  set v := bloch (B : Matrix (Fin 2) (Fin 2) ℂ)
  have key : (u - v) ⬝ᵥ (u - v) = 2 - 2 * (u ⬝ᵥ v) := by
    simp only [sub_dotProduct, dotProduct_sub, hA, hB, dotProduct_comm v u]; ring
  constructor
  · intro h1
    have h2 : Complex.normSq (((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0) = 1 := by
      rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    rw [h] at h2
    have h3 : (u - v) ⬝ᵥ (u - v) = 0 := by rw [key]; linarith
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h3)
  · intro huv
    have h2 : Complex.normSq (((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0) = 1 := by
      rw [h, huv, hB]; norm_num
    rw [Complex.normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg (((A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B) 0 0)]


/-- The overlaps of a leg amplitude, raised to the spins: `|⟨M|g⟩|^k |⟨M|J M'⟩|^m`. -/
noncomputable def legOvl (M M' g : Matrix (Fin 2) (Fin 2) ℂ) (k m : ℕ) : ℝ :=
  ‖(Mᴴ * g) 0 0‖ ^ k * ‖(Mᴴ * (M' * epsMat)) 0 0‖ ^ m

lemma coe_inv_su2 (U : SU2) : ((U⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  rfl

/-- **The leg amplitude at scaled spins is bounded by a power of its overlaps**: for `M, M', g ∈ SU(2)` and
`m ≤ n`, `|legAmp (c n) (c m) M M' g| ≤ (|⟨M|g⟩|^(n-m) |⟨M|J M'⟩|^m)^c`, using `|c₀| ≤ 1`. -/
theorem norm_legAmp_smul_le {n m : ℕ} (h : m ≤ n) (c : ℕ) (M M' g : SU2) :
    ‖legAmp (c * n) (c * m) (M : Matrix (Fin 2) (Fin 2) ℂ) (M' : Matrix (Fin 2) (Fin 2) ℂ)
        (g : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      legOvl M M' g (n - m) m ^ c := by
  rw [eprlMapLow_cohState (Nat.mul_le_mul_left c h), legOvl, mul_pow, ← pow_mul, ← pow_mul]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hc := norm_c0Low_le (Nat.mul_le_mul_left c h)
  have e : c * n - c * m = (n - m) * c := by rw [← Nat.mul_sub]; ring
  rw [e, mul_comm m c]
  calc ‖c0Low (c * n) (c * m)‖ * ‖(((M : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * g) 0 0‖ ^ ((n - m) * c) *
        ‖(((M : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (M' * epsMat)) 0 0‖ ^ (c * m)
      ≤ 1 * ‖(((M : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * g) 0 0‖ ^ ((n - m) * c) *
        ‖(((M : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (M' * epsMat)) 0 0‖ ^ (c * m) := by gcongr
    _ = _ := by rw [one_mul, mul_comm c m]

lemma conjTranspose_mul_su2 (A B : SU2) :
    (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (B : Matrix (Fin 2) (Fin 2) ℂ) = ((A⁻¹ * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Submonoid.coe_mul, coe_inv_su2]

lemma map_star_wM_mul_su2 (A : SU2) :
    ((wMᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ)).map star) =
      ((wSU2 * (wSU2⁻¹ * A) * wSU2⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : wMᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ) = ((wSU2⁻¹ * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Submonoid.coe_mul, coe_inv_su2]; rfl
  rw [h1, map_star_su2, Submonoid.coe_mul, Submonoid.coe_mul, coe_inv_su2]; rfl


lemma wSU2_inv_eq : (wSU2⁻¹ : SU2) = epsSU2 := by
  apply Subtype.ext
  rw [coe_inv_su2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [wSU2, epsSU2, wM, epsMat]

lemma map_star_wM_mul_su2' (A : SU2) :
    ((wMᴴ * (A : Matrix (Fin 2) (Fin 2) ℂ)).map star) = ((A * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [map_star_wM_mul_su2, ← wSU2_inv_eq]; congr 1; group

/-- The incoming leg amplitude at scaled spins is bounded by a power of its overlaps. -/
theorem norm_ampIn_smul_le {n m : ℕ} (h : m ≤ n) (c : ℕ) (G H : Spin4) (g : SU2) :
    ‖ampIn (c * n) (c * m) G H g‖ ≤
      legOvl ((G.1⁻¹ * H.1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) ((G.2⁻¹ * H.2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) g
        (n - m) m ^ c := by
  rw [ampIn, conjTranspose_mul_su2, conjTranspose_mul_su2]
  exact norm_legAmp_smul_le h c _ _ g

/-- The outgoing leg amplitude at scaled spins is bounded by a power of its overlaps. -/
theorem norm_ampOut_smul_le {n m : ℕ} (h : m ≤ n) (c : ℕ) (G H : Spin4) (g : SU2) :
    ‖ampOut (c * n) (c * m) G H g‖ ≤
      legOvl ((G.1⁻¹ * H.1 * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
        ((G.2⁻¹ * H.2 * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) g (n - m) m ^ c := by
  rw [ampOut, conjTranspose_mul_su2, conjTranspose_mul_su2, map_star_wM_mul_su2', map_star_wM_mul_su2']
  exact norm_legAmp_smul_le h c _ _ g

/-- The incoming overlaps of the edge leg at the node element `G`, through `H`. -/
noncomputable def ovIn (G H : Spin4) (b : SU2) (k m : ℕ) : ℝ :=
  legOvl ((G.1⁻¹ * H.1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) ((G.2⁻¹ * H.2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) b k m

/-- The outgoing overlaps of the edge leg at the node element `G`, through `H`. -/
noncomputable def ovOut (G H : Spin4) (b : SU2) (k m : ℕ) : ℝ :=
  legOvl ((G.1⁻¹ * H.1 * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    ((G.2⁻¹ * H.2 * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) b k m

/-- The modulus profile of the edge `e`: the overlaps of its two leg amplitudes, raised to the spins. -/
noncomputable def edgePsi (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → Spin4) (e : Fin 10)
    (H : Spin4) : ℝ :=
  if e = 2 ∨ e = 3 ∨ e = 6 then
    ovOut (X (edgeSrc e)) H (g e 0) (n e - m e) (m e) * ovIn (X (edgeTgt e)) H (g e 1) (n e - m e) (m e)
  else ovOut (X (edgeTgt e)) H (g e 1) (n e - m e) (m e) * ovIn (X (edgeSrc e)) H (g e 0) (n e - m e) (m e)

lemma legOvl_nonneg (M M' g : Matrix (Fin 2) (Fin 2) ℂ) (k m : ℕ) : 0 ≤ legOvl M M' g k m := by
  unfold legOvl; positivity

/-- **The edge amplitude at scaled spins is bounded by the `c`-th power of the edge profile.** -/
theorem norm_edgeAmp_smul_le (n m : Fin 10 → ℕ) (hmn : ∀ e, m e ≤ n e) (c : ℕ) (g : Fin 10 → Fin 2 → SU2)
    (X : Fin 5 → Spin4) (e : Fin 10) (H : Spin4) :
    ‖edgeAmp (fun e => c * n e) (fun e => c * m e) g X e H‖ ≤ edgePsi n m g X e H ^ c := by
  unfold edgeAmp edgePsi ovIn ovOut
  split_ifs
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, mul_pow]
    exact mul_le_mul (norm_ampOut_smul_le (hmn e) c _ _ _) (norm_ampIn_smul_le (hmn e) c _ _ _)
      (norm_nonneg _) (pow_nonneg (legOvl_nonneg _ _ _ _ _) _)
  · rw [norm_mul, mul_pow]
    exact mul_le_mul (norm_ampOut_smul_le (hmn e) c _ _ _) (norm_ampIn_smul_le (hmn e) c _ _ _)
      (norm_nonneg _) (pow_nonneg (legOvl_nonneg _ _ _ _ _) _)

/-- The leg overlaps of `SU(2)` elements are at most one. -/
lemma legOvl_le_one (M M' g : SU2) (k m : ℕ) :
    legOvl (M : Matrix (Fin 2) (Fin 2) ℂ) (M' : Matrix (Fin 2) (Fin 2) ℂ) g k m ≤ 1 := by
  unfold legOvl
  have h1 := norm_overlap_le M g
  have h2 := norm_overlap_le M (M' * epsSU2)
  rw [Submonoid.coe_mul] at h2
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) h1)
        (pow_le_one₀ (norm_nonneg _) (by simpa [epsSU2] using h2)) (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = 1 := one_mul 1

/-- If the leg overlaps are one and the first exponent is positive, the first overlap has modulus one. -/
lemma legOvl_eq_one {M M' g : SU2} {k m : ℕ} (hk : 0 < k)
    (h : legOvl (M : Matrix (Fin 2) (Fin 2) ℂ) (M' : Matrix (Fin 2) (Fin 2) ℂ) g k m = 1) :
    ‖((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g) 0 0‖ = 1 := by
  unfold legOvl at h
  have h1 := norm_overlap_le M g
  have h2 := norm_overlap_le M (M' * epsSU2)
  rw [Submonoid.coe_mul] at h2
  have h2' : ‖((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * ((M' : Matrix (Fin 2) (Fin 2) ℂ) * epsMat)) 0 0‖ ≤ 1 := by
    simpa [epsSU2] using h2
  have ha : ‖((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g) 0 0‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
  have hb : ‖((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * ((M' : Matrix (Fin 2) (Fin 2) ℂ) * epsMat)) 0 0‖ ^ m ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) h2'
  have hb0 := pow_nonneg (norm_nonneg ((((M : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
    ((M' : Matrix (Fin 2) (Fin 2) ℂ) * epsMat)) 0 0)) m
  have ha0 := pow_nonneg (norm_nonneg (((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g) 0 0)) k
  have hak : ‖((M : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g) 0 0‖ ^ k = 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp hak


/-- Equal normals stay equal under a common left rotation. -/
lemma bloch_mul_left_eq {A B : SU2} (U : SU2)
    (h : bloch (A : Matrix (Fin 2) (Fin 2) ℂ) = bloch (B : Matrix (Fin 2) (Fin 2) ℂ)) :
    bloch ((U * A : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = bloch ((U * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← norm_overlap_eq_one_iff] at h ⊢
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
  rw [Submonoid.coe_mul, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, hU, Matrix.one_mul]
  exact h

/-- Right multiplication by `ε` reverses the normal. -/
lemma bloch_mul_epsSU2 (A : SU2) :
    bloch ((A * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -bloch (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Submonoid.coe_mul]
  exact bloch_mul_epsMat A.2

/-- Equal normals after an inverse left rotation. -/
lemma bloch_inv_mul_eq {G H B : SU2}
    (h : bloch ((G⁻¹ * H : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = bloch (B : Matrix (Fin 2) (Fin 2) ℂ)) :
    bloch (H : Matrix (Fin 2) (Fin 2) ℂ) = bloch ((G * B : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have := bloch_mul_left_eq G h
  rwa [mul_inv_cancel_left] at this

/-- A product of numbers in `[0, 1]` equal to one has every factor equal to one. -/
lemma prod_eq_one_of_le_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) (hp : ∏ i ∈ s, f i = 1) : ∀ i ∈ s, f i = 1 := by
  intro i hi
  by_contra hne
  have hlt : f i < 1 := lt_of_le_of_ne (h1 i hi) hne
  have hrest : ∏ j ∈ s.erase i, f j ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))
  rw [← Finset.mul_prod_erase s f hi] at hp
  nlinarith [mul_le_mul_of_nonneg_left hrest (h0 i hi)]

lemma ovIn_le_one (G H : Spin4) (b : SU2) (k m : ℕ) : ovIn G H b k m ≤ 1 := legOvl_le_one _ _ _ _ _
lemma ovOut_le_one (G H : Spin4) (b : SU2) (k m : ℕ) : ovOut G H b k m ≤ 1 := legOvl_le_one _ _ _ _ _
lemma ovIn_nonneg (G H : Spin4) (b : SU2) (k m : ℕ) : 0 ≤ ovIn G H b k m := legOvl_nonneg _ _ _ _ _
lemma ovOut_nonneg (G H : Spin4) (b : SU2) (k m : ℕ) : 0 ≤ ovOut G H b k m := legOvl_nonneg _ _ _ _ _

lemma edgePsi_nonneg (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → Spin4) (e : Fin 10)
    (H : Spin4) : 0 ≤ edgePsi n m g X e H := by
  unfold edgePsi; split_ifs <;> exact mul_nonneg (ovOut_nonneg _ _ _ _ _) (ovIn_nonneg _ _ _ _ _)

lemma edgePsi_le_one (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → Spin4) (e : Fin 10)
    (H : Spin4) : edgePsi n m g X e H ≤ 1 := by
  unfold edgePsi
  split_ifs <;>
  · calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (ovOut_le_one _ _ _ _ _) (ovIn_le_one _ _ _ _ _)
          (ovIn_nonneg _ _ _ _ _) zero_le_one
      _ = 1 := one_mul 1

/-- Two factors in `[0, 1]` with product one are both one. -/
lemma eq_one_of_mul_eq_one {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 ∧ b = 1 := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb ha0, mul_le_mul_of_nonneg_right ha hb0]

/-- **A unit edge profile glues the self-dual frames of the edge** (for `k_e > 0`): the normals of
`X_a g_ab ε` and `X_b g_ba` agree, with `X = G₊`. -/
theorem bloch_frames_of_edgePsi_eq_one (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → Spin4)
    (e : Fin 10) (H : Spin4) (hk : 0 < n e - m e) (h1 : edgePsi n m g X e H = 1) :
    bloch (((X (edgeSrc e)).1 * g e 0 * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      bloch (((X (edgeTgt e)).1 * g e 1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold edgePsi at h1
  split_ifs at h1
  · obtain ⟨ho, hi⟩ := eq_one_of_mul_eq_one (ovOut_nonneg _ _ _ _ _) (ovOut_le_one _ _ _ _ _)
      (ovIn_nonneg _ _ _ _ _) (ovIn_le_one _ _ _ _ _) h1
    have ho' := (norm_overlap_eq_one_iff _ _).mp (legOvl_eq_one hk ho)
    have hi' := (norm_overlap_eq_one_iff _ _).mp (legOvl_eq_one hk hi)
    -- ho' : bloch (G_s⁻¹ H ε) = bloch g0 ;  hi' : bloch (G_t⁻¹ H) = bloch g1
    rw [mul_assoc] at ho'
    have a1 := bloch_inv_mul_eq ho'
    have a2 := bloch_inv_mul_eq hi'
    rw [bloch_mul_epsSU2] at a1
    rw [bloch_mul_epsSU2, ← a2, ← a1, neg_neg]
  · obtain ⟨ho, hi⟩ := eq_one_of_mul_eq_one (ovOut_nonneg _ _ _ _ _) (ovOut_le_one _ _ _ _ _)
      (ovIn_nonneg _ _ _ _ _) (ovIn_le_one _ _ _ _ _) h1
    have ho' := (norm_overlap_eq_one_iff _ _).mp (legOvl_eq_one hk ho)
    have hi' := (norm_overlap_eq_one_iff _ _).mp (legOvl_eq_one hk hi)
    rw [mul_assoc] at ho'
    have a1 := bloch_inv_mul_eq ho'
    have a2 := bloch_inv_mul_eq hi'
    rw [bloch_mul_epsSU2] at a1
    rw [bloch_mul_epsSU2, ← a2, ← a1]


/-- **Without a gluing solution for the spins `k = n − m`, the edge profiles multiply to less than
one** at every point of `Spin(4)⁵ × Spin(4)¹⁰`: a product equal to one would make every edge with
`k_e > 0` glue for `X = G₊`, which would give `|F_k(G₊)| = 1`. -/
theorem prod_edgePsi_lt_one (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2)
    (h : ¬ ∃ X : Fin 5 → SU2, ‖cohAmp (n - m) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1)
    (X : Fin 5 → Spin4) (H : Fin 10 → Spin4) : ∏ e, edgePsi n m g X e (H e) < 1 := by
  refine lt_of_le_of_ne (Finset.prod_le_one₀ (fun e _ => edgePsi_nonneg _ _ _ _ _ _)
    (fun e _ => edgePsi_le_one _ _ _ _ _ _)) fun hp => h ⟨fun a => (X a).1, ?_⟩
  have he := prod_eq_one_of_le_one (fun e _ => edgePsi_nonneg n m g X e (H e))
    (fun e _ => edgePsi_le_one n m g X e (H e)) hp
  have hg : IsSU2Data (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) := fun e s => (g e s).2
  unfold cohAmp
  rw [norm_prod]
  refine Finset.prod_eq_one fun e _ => ?_
  rw [norm_pow, Pi.sub_apply]
  rcases Nat.eq_zero_or_pos (n e - m e) with hk | hk
  · rw [hk, pow_zero]
  · have hb := bloch_frames_of_edgePsi_eq_one n m g X e (H e) hk (he e (Finset.mem_univ _))
    rw [(norm_prop_eq_one_iff hg (fun a => (X a).1) e).mpr (by simpa [frameSrc, frameTgt] using hb), one_pow]


lemma continuous_entry_ct_mul {α : Type*} [TopologicalSpace α] {A B : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => ((A x)ᴴ * B x) 0 0 :=
  (hA.matrix_conjTranspose.matrix_mul hB).matrix_elem 0 0

lemma continuous_legOvl {α : Type*} [TopologicalSpace α] {M M' : α → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Continuous M) (hM' : Continuous M') (b : Matrix (Fin 2) (Fin 2) ℂ) (k m : ℕ) :
    Continuous fun x => legOvl (M x) (M' x) b k m := by
  unfold legOvl
  exact ((continuous_entry_ct_mul hM continuous_const).norm.pow k).mul
    ((continuous_entry_ct_mul hM (hM'.matrix_mul continuous_const)).norm.pow m)

lemma continuous_ovIn {α : Type*} [TopologicalSpace α] {G H : α → Spin4} (hG : Continuous G)
    (hH : Continuous H) (b : SU2) (k m : ℕ) : Continuous fun x => ovIn (G x) (H x) b k m := by
  unfold ovIn
  exact continuous_legOvl (continuous_subtype_val.comp (hG.fst.inv.mul hH.fst))
    (continuous_subtype_val.comp (hG.snd.inv.mul hH.snd)) _ k m

lemma continuous_ovOut {α : Type*} [TopologicalSpace α] {G H : α → Spin4} (hG : Continuous G)
    (hH : Continuous H) (b : SU2) (k m : ℕ) : Continuous fun x => ovOut (G x) (H x) b k m := by
  unfold ovOut
  exact continuous_legOvl (continuous_subtype_val.comp ((hG.fst.inv.mul hH.fst).mul continuous_const))
    (continuous_subtype_val.comp ((hG.snd.inv.mul hH.snd).mul continuous_const)) _ k m

/-- The profile product is continuous on `Spin(4)⁵ × Spin(4)¹⁰`. -/
lemma continuous_prod_edgePsi (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) :
    Continuous fun p : (Fin 5 → Spin4) × (Fin 10 → Spin4) => ∏ e, edgePsi n m g p.1 e (p.2 e) := by
  refine continuous_finsetProd _ fun e _ => ?_
  have hX : ∀ a : Fin 5, Continuous fun p : (Fin 5 → Spin4) × (Fin 10 → Spin4) => p.1 a :=
    fun a => (continuous_apply a).comp continuous_fst
  have hH : Continuous fun p : (Fin 5 → Spin4) × (Fin 10 → Spin4) => p.2 e :=
    (continuous_apply e).comp continuous_snd
  unfold edgePsi
  by_cases he : e = 2 ∨ e = 3 ∨ e = 6
  · simp only [he, ite_true]
    exact (continuous_ovOut (hX _) hH _ _ _).mul (continuous_ovIn (hX _) hH _ _ _)
  · simp only [he, ite_false]
    exact (continuous_ovOut (hX _) hH _ _ _).mul (continuous_ovIn (hX _) hH _ _ _)

/-- **Compactness**: without a gluing solution for `k = n − m`, the profile product is at most some
`q < 1` on all of `Spin(4)⁵ × Spin(4)¹⁰`. -/
theorem exists_prod_edgePsi_le (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2)
    (h : ¬ ∃ X : Fin 5 → SU2, ‖cohAmp (n - m) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (X : Fin 5 → Spin4) (H : Fin 10 → Spin4), ∏ e, edgePsi n m g X e (H e) ≤ q := by
  have hne : (Set.univ : Set ((Fin 5 → Spin4) × (Fin 10 → Spin4))).Nonempty := ⟨(1, 1), Set.mem_univ _⟩
  have hc := (continuous_prod_edgePsi n m g).continuousOn (s := Set.univ)
  obtain ⟨p, -, hp⟩ := (isCompact_univ (X := (Fin 5 → Spin4) × (Fin 10 → Spin4))).exists_isMaxOn hne hc
  have hlt := prod_edgePsi_lt_one n m g h p.1 p.2
  refine ⟨∏ e, edgePsi n m g p.1 e (p.2 e), Finset.prod_nonneg fun e _ => edgePsi_nonneg _ _ _ _ _ _, hlt,
    fun X H => ?_⟩
  have h2 := isMaxOn_iff.mp hp (X, H) (Set.mem_univ _)
  simpa only using h2

/-- **The `γ > 1` EPRL vertex with coherent boundary data**: the vertex amplitude `eprlVertexHigh`
contracted with the coherent intertwiners of the five nodes (with their signs), the left side of
`eprlVertexHigh_coherent`. The spins `n`, `m` are the doubled `j⁺`, `j⁻` of the ten edges and `g` the
`SU(2)` boundary data, `g e 0` at the source node of the edge `e` and `g e 1` at its target. -/
noncomputable def eprlCohHigh (n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) : ℂ :=
  ∑ P ∈ Fintype.piFinset (fun a : Fin 5 =>
      channel (k5Spins n a 0 - k5Spins m a 0) (k5Spins n a 1 - k5Spins m a 1)
        (k5Spins n a 2 - k5Spins m a 2) (k5Spins n a 3 - k5Spins m a 3)),
    (∏ a, (nodeSign (k5Spins n a - k5Spins m a) *
      hsInner (ivec (k5Spins n a 0 - k5Spins m a 0) (k5Spins n a 1 - k5Spins m a 1)
        (k5Spins n a 2 - k5Spins m a 2) (k5Spins n a 3 - k5Spins m a 3) (P a))
        (homForm (k5Spins n a - k5Spins m a)
          (cohInt (k5Spins n a - k5Spins m a) (nodeBdry g a))))) * eprlVertexHigh n m P

lemma norm_nodeConst (n m : Fin 4 → ℕ) : ‖nodeConst n m‖ = 1 := by
  simp [nodeConst, nodeSign]

lemma norm_natCast_add_one (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring

/-- **The coherent `γ > 1` vertex at scaled spins is bounded by its dimension factors times `q^λ`**,
for any `q` that bounds the profile product. -/
theorem norm_eprlCohHigh_smul_le (n m : Fin 10 → ℕ) (hmn : ∀ e, m e ≤ n e) (g : Fin 10 → Fin 2 → SU2)
    {q : ℝ} (hq : ∀ (X : Fin 5 → Spin4) (H : Fin 10 → Spin4), ∏ e, edgePsi n m g X e (H e) ≤ q) (lam : ℕ) :
    ‖eprlCohHigh (lam • n) (lam • m) g‖ ≤
      (∏ e, (((lam * n e : ℕ) : ℝ) + 1) * (((lam * m e : ℕ) : ℝ) + 1)) * q ^ lam := by
  have hmn' : ∀ e, (lam • m) e ≤ (lam • n) e := fun e => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact Nat.mul_le_mul_left _ (hmn e)
  have hs : ∀ k : Fin 10 → ℕ, lam • k = fun e => lam * k e := fun k => by ext e; simp
  unfold eprlCohHigh
  rw [eprlVertexHigh_edgeForms _ _ hmn' g, norm_mul, norm_prod,
    Finset.prod_eq_one (fun a _ => norm_nodeConst _ _), one_mul]
  calc _ ≤ ((∏ e, (((lam * n e : ℕ) : ℝ) + 1) * (((lam * m e : ℕ) : ℝ) + 1)) * q ^ lam) *
        (Measure.pi fun _ : Fin 5 => haarSpin4).real Set.univ := by
        refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun X => ?_)
        rw [Finset.prod_congr rfl (fun e _ => edgeForm_eq_integral (lam • n) (lam • m) g X e),
          Finset.prod_mul_distrib, norm_mul, ← integral_fintype_prod_eq_prod
            (fun e h => edgeAmp (lam • n) (lam • m) g X e h)]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · rw [norm_prod]
          refine le_of_eq (Finset.prod_congr rfl fun e _ => ?_)
          rw [norm_mul, norm_natCast_add_one, norm_natCast_add_one]
          simp [Pi.smul_apply, smul_eq_mul]
        · calc _ ≤ q ^ lam * (Measure.pi fun _ : Fin 10 => haarSpin4).real Set.univ := by
                refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun H => ?_)
                rw [norm_prod, hs n, hs m]
                calc ∏ e, ‖edgeAmp (fun e => lam * n e) (fun e => lam * m e) g X e (H e)‖
                    ≤ ∏ e, edgePsi n m g X e (H e) ^ lam :=
                      Finset.prod_le_prod₀ (fun e _ => norm_nonneg _)
                        fun e _ => norm_edgeAmp_smul_le n m hmn lam g X e (H e)
                  _ = (∏ e, edgePsi n m g X e (H e)) ^ lam := Finset.prod_pow _ _ _
                  _ ≤ q ^ lam := pow_le_pow_left₀ (Finset.prod_nonneg fun e _ => edgePsi_nonneg _ _ _ _ _ _)
                      (hq X H) lam
            _ = q ^ lam := by simp
    _ = _ := by simp


/-- The dimension factor of one edge grows at most quadratically in the spin scale. -/
lemma dimFactor_le (a b lam : ℕ) :
    (((lam * a : ℕ) : ℝ) + 1) * (((lam * b : ℕ) : ℝ) + 1) ≤ ((a + 1) * (b + 1) : ℝ) * ((lam : ℝ) + 1) ^ 2 := by
  push_cast
  have ha : (lam : ℝ) * a + 1 ≤ (a + 1) * (lam + 1) := by
    nlinarith [(Nat.cast_nonneg lam : (0 : ℝ) ≤ lam), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hb : (lam : ℝ) * b + 1 ≤ (b + 1) * (lam + 1) := by
    nlinarith [(Nat.cast_nonneg lam : (0 : ℝ) ≤ lam), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  calc ((lam : ℝ) * a + 1) * (lam * b + 1) ≤ ((a + 1) * (lam + 1)) * ((b + 1) * (lam + 1)) :=
        mul_le_mul ha hb (by positivity) (by positivity)
    _ = _ := by ring

/-- **Exponential decay of the coherent `γ > 1` vertex without a gluing solution**: if no
`X ∈ SU(2)⁵` glues the boundary data for the spins `k = n − m`, then
`|eprlCohHigh (λ n) (λ m) g| ≤ C (λ + 1)^20 q^λ` with `q < 1`. This is stronger than the `o(λ^{−M})` of
BDFGH eq. (22) (`eprlVertexHigh_coh_decay_of_no_gluing` follows from it), as
`eprlCoh_exp_decay_of_no_gluing` is for `0 < γ < 1`. -/
theorem eprlCohHigh_exp_decay_of_no_gluing (n m : Fin 10 → ℕ) (hmn : ∀ e, m e ≤ n e)
    (g : Fin 10 → Fin 2 → SU2)
    (h : ¬ ∃ X : Fin 5 → SU2, ‖cohAmp (n - m) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ lam : ℕ, ‖eprlCohHigh (lam • n) (lam • m) g‖ ≤ C * ((lam : ℝ) + 1) ^ 20 * q ^ lam := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_prod_edgePsi_le n m g h
  refine ⟨∏ e, ((n e + 1) * (m e + 1) : ℝ), q, by positivity, hq0, hq1, fun lam => ?_⟩
  refine (norm_eprlCohHigh_smul_le n m hmn g hq lam).trans ?_
  have hpoly : ∏ e, (((lam * n e : ℕ) : ℝ) + 1) * (((lam * m e : ℕ) : ℝ) + 1) ≤
      (∏ e, ((n e + 1) * (m e + 1) : ℝ)) * ((lam : ℝ) + 1) ^ 20 := by
    calc _ ≤ ∏ e : Fin 10, (((n e + 1) * (m e + 1) : ℝ) * ((lam : ℝ) + 1) ^ 2) :=
          Finset.prod_le_prod₀ (fun e _ => by positivity) fun e _ => dimFactor_le _ _ _
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul]
  exact mul_le_mul_of_nonneg_right hpoly (pow_nonneg hq0 lam)

/-- **The coherent `γ > 1` EPRL vertex is `o(λ^{−M})` without a gluing solution** (Barrett, Dowdall,
Fairbairn, Gomes and Hellmann, arXiv:0902.1170, Theorem 1 case (3), eq. (22), for `γ > 1`). Here `n e` is
the doubled `j⁺` and `m e` the doubled `j⁻` of the edge `e`, and `g` gives the `SU(2)` coherent boundary
data (`g e 0` at the source node, `g e 1` at the target). If no `X ∈ SU(2)⁵` has `|F_k(X)| = 1` for the
spins `k = n − m` (no gluing solution), then `λ^M |eprlCohHigh (λ n) (λ m) g| → 0` for every `M`.

Differences from the source:
1. The hypothesis is that the data admit no `SU(2)` gluing solution for the spins `k`, not that they are
   neither a non-degenerate 4-geometry nor a vector geometry. By the source's (39) the `γ > 1` critical
   points are those of (37), as for `γ < 1` (`eprlCoh_exp_decay_of_no_gluing`). For data that satisfy
   closure the two readings agree through the source's §5.2, which is not formalized here.
2. The spins are any `m ≤ n`. The source ties them through `γ` (`j^± = |1 ± γ| k / 2`), so this is more
   general.
3. The overall sign `(−1)^χ'` and the normalisation of the vertex are not compared with the source.
   They do not affect `o(λ^{−M})`. -/
theorem eprlVertexHigh_coh_decay_of_no_gluing (n m : Fin 10 → ℕ) (hmn : ∀ e, m e ≤ n e)
    {g : Fin 10 → Fin 2 → SU2}
    (h : ¬ ∃ X : Fin 5 → SU2, ‖cohAmp (n - m) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1) (M : ℕ) :
    Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ M * ‖eprlCohHigh (lam • n) (lam • m) g‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨C, q, hC, hq0, hq1, hb⟩ := eprlCohHigh_exp_decay_of_no_gluing n m hmn g h
  have hlim : Filter.Tendsto (fun lam : ℕ => C * 2 ^ 20 * ((lam : ℝ) ^ (M + 20) * q ^ lam))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one (M + 20)
      (by rwa [abs_of_nonneg hq0])).const_mul (C * 2 ^ 20)
  refine squeeze_zero' (Filter.Eventually.of_forall fun lam => by positivity) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with lam hlam
  have hl : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have h2 : ((lam : ℝ) + 1) ^ 20 ≤ 2 ^ 20 * (lam : ℝ) ^ 20 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 20
  calc (lam : ℝ) ^ M * ‖eprlCohHigh (lam • n) (lam • m) g‖
      ≤ (lam : ℝ) ^ M * (C * ((lam : ℝ) + 1) ^ 20 * q ^ lam) :=
        mul_le_mul_of_nonneg_left (hb lam) (by positivity)
    _ ≤ (lam : ℝ) ^ M * (C * (2 ^ 20 * (lam : ℝ) ^ 20) * q ^ lam) := by gcongr
    _ = C * 2 ^ 20 * ((lam : ℝ) ^ (M + 20) * q ^ lam) := by ring


/-- The identity boundary data, as `SU(2)` elements: their matrices are `oneData`. -/
lemma coe_one_bdry : (fun (e : Fin 10) (s : Fin 2) => (((fun _ _ => 1 : Fin 10 → Fin 2 → SU2) e s : SU2) :
    Matrix (Fin 2) (Fin 2) ℂ)) = oneData := by
  funext e s; simp [oneData]

/-- **Non-vacuity**: the identity data glue for no `X` when `k = n − m` is nonzero on the edges `01`,
`04` and `14` (the triangle of `oneData_not_glued`). -/
theorem noGluing_oneData (n m : Fin 10 → ℕ) (h0 : n 0 - m 0 ≠ 0) (h3 : n 3 - m 3 ≠ 0) (h6 : n 6 - m 6 ≠ 0) :
    ¬ ∃ X : Fin 5 → SU2, ‖cohAmp (n - m)
      (fun e s => (((fun _ _ => 1 : Fin 10 → Fin 2 → SU2) e s : SU2) : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 := by
  rintro ⟨X, h1⟩
  rw [coe_one_bdry] at h1
  have hg := (norm_cohAmp_eq_one_iff (n - m) isSU2Data_oneData X).mp h1
  exact oneData_not_glued X ⟨hg 0 h0, hg 3 h3, hg 6 h6⟩

/-- **Non-vacuity of the decay theorem**: for the identity data with `j⁺ = 1`, `j⁻ = 1/2` on every
edge (doubled spins `2` and `1`, so `k = 1`), the coherent `γ > 1` vertex is `o(λ^{−M})`. -/
theorem eprlCohHigh_oneData_decay (M : ℕ) :
    Filter.Tendsto (fun lam : ℕ => (lam : ℝ) ^ M *
      ‖eprlCohHigh (lam • fun _ => 2) (lam • fun _ => 1) (fun _ _ => 1)‖) Filter.atTop (nhds 0) :=
  eprlVertexHigh_coh_decay_of_no_gluing _ _ (fun _ => by norm_num)
    (noGluing_oneData _ _ (by norm_num) (by norm_num) (by norm_num)) M

/-- **Wrong input**: with `m = n` (so `k = 0` on every edge) the no-gluing hypothesis fails for any
data, since then `F_k = 1`: the theorem says nothing about such spins. -/
theorem gluing_of_eq (n : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) :
    ∃ X : Fin 5 → SU2, ‖cohAmp (n - n) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 :=
  ⟨fun _ => 1, by simp [cohAmp]⟩

end Lightlike.Asymptotics.EPRL
