import Lightlike.Asymptotics.EPRL.EprlCoherentNode
import Lightlike.Asymptotics.EPRL.Gluing
import Lightlike.Asymptotics.EPRL.EprlHighEdgeForms
import Lightlike.Asymptotics.EPRL.EprlHighLeg
import Lightlike.Spin4.NodeProjector

/-!
# Decay of the coherent EPRL vertex for `γ > 1` without a gluing solution

Work in progress: the pieces of the closed form of the edge forms of `eprlVertexHigh_edgeForms`.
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

end Lightlike.Asymptotics.EPRL
