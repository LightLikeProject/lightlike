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

end Lightlike.Asymptotics.EPRL
