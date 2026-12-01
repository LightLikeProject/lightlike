import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelTransform
import Lightlike.Lorentz.SL2RPlancherel.BlockSameSurjective
import Lightlike.Lorentz.SL2RPlancherel.DiscreteOnto

/-!
# The Plancherel transform of `SL(2,ℝ)` is onto

`planT : L²(SL(2,ℝ)) → planH` is onto (`planT_surjective`), given the surjectivity of the block isometries.  Its range
is closed (it is `1/(2π)` times an isometry, `norm_sq_planT`), and its orthocomplement is zero.  An element `y` orthogonal
to the range has no discrete part: the matrix coefficients `u_i` of the discrete series lie in the discrete part, on
which the principal-series outputs vanish (the norm identity and Parseval for the Hilbert basis `discreteBasis`), and
`planT u_i` has a single nonzero discrete coordinate.  And `y` has no principal-series part: a function `F` whose `K × K`
components vanish outside one block `m` (`exists_single_block`, from `kkIso_surjective`) has outputs only at the
`K`-type of `m`, and these outputs exhaust `L²(0, ∞)` by the surjectivity of the block isometries and of the unimodular
multiplications (`mulU_surjective`).
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped Real InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- Multiplication by a unimodular function is onto. -/
lemma mulU_surjective (ω : ℝ → ℂ) (hm : Measurable ω) (h1 : ∀ ρ : ℝ, 0 < ρ → ‖ω ρ‖ = 1) :
    Function.Surjective (mulU ω hm h1) := by
  intro z
  have hm' : Measurable fun ρ => (starRingEnd ℂ) (ω ρ) := Complex.continuous_conj.measurable.comp hm
  have h1' : ∀ ρ : ℝ, 0 < ρ → ‖(starRingEnd ℂ) (ω ρ)‖ = 1 := fun ρ hρ => by rw [Complex.norm_conj, h1 ρ hρ]
  refine ⟨mulU (fun ρ => (starRingEnd ℂ) (ω ρ)) hm' h1' z, Lp.ext ?_⟩
  filter_upwards [coeFn_mulU ω hm h1 (mulU (fun ρ => (starRingEnd ℂ) (ω ρ)) hm' h1' z),
    coeFn_mulU (fun ρ => (starRingEnd ℂ) (ω ρ)) hm' h1' z, ae_restrict_mem measurableSet_Ioi] with ρ e1 e2 hρ
  rw [e1, e2, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1 ρ hρ]
  simp

/-- The even block output as a function of the `K × K` component. -/
def evenBlockOut (p : ℤ × ℤ) (k : L2Ioi) : L2Ioi :=
  if 0 ≤ p.1 ∧ p.2 ≤ 0 then Lightlike.Lorentz.SL2RPlancherel.blockL2 p.1.toNat (-p.2).toNat k
  else if p.1 ≤ 0 ∧ 0 ≤ p.2 then Lightlike.Lorentz.SL2RPlancherel.blockL2 (-p.1).toNat p.2.toNat k
  else if 0 < p.1 ∧ 0 < p.2 then
    blockL2N p.1.toNat p.2.toNat ((contPartN p.1.toNat p.2.toNat).orthogonalProjectionOnto k)
  else blockL2N (-p.1).toNat (-p.2).toNat ((contPartN (-p.1).toNat (-p.2).toNat).orthogonalProjectionOnto k)

lemma evenOut_eq_blockOut (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) :
    evenOut F p = evenBlockOut p (kkL2 F ![2 * p.1, 2 * p.2]) := rfl

lemma evenBlockOut_zero (p : ℤ × ℤ) : evenBlockOut p 0 = 0 := by
  unfold evenBlockOut; split_ifs <;> simp

lemma evenBlockOut_surjective (hb : CoshApproxIter) (p : ℤ × ℤ) : Function.Surjective (evenBlockOut p) := by
  intro z
  unfold evenBlockOut
  split_ifs with h1 h2 h3
  · exact blockL2_surjective hb _ _ z
  · exact blockL2_surjective hb _ _ z
  · obtain ⟨c, hc⟩ := blockL2N_surjective hb p.1.toNat p.2.toNat z
    exact ⟨c, by rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self c]; exact hc⟩
  · obtain ⟨c, hc⟩ := blockL2N_surjective hb (-p.1).toNat (-p.2).toNat z
    exact ⟨c, by rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self c]; exact hc⟩

/-- The odd block output as a function of the `K × K` component. -/
def oddBlockOut (p : ℤ × ℤ) (k : L2Ioi) : L2Ioi :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then oppCLM p.2.toNat p.1.toNat k
  else if p.1 ≤ -1 ∧ p.2 ≤ -1 then oppCLM (-1 - p.2).toNat (-1 - p.1).toNat k
  else if p.1 ≤ -1 then sameBlockIso p.2.toNat (-1 - p.1).toNat k
  else sameBlockIso p.1.toNat (-1 - p.2).toNat k

lemma oddOut_eq_blockOut (F : Lp ℂ 2 haarR) (p : ℤ × ℤ) :
    oddOut F p = oddBlockOut p (kkL2 F ![2 * p.1 + 1, 2 * p.2 + 1]) := rfl

lemma oddBlockOut_zero (p : ℤ × ℤ) : oddBlockOut p 0 = 0 := by
  unfold oddBlockOut; split_ifs <;> simp

lemma oddBlockOut_surjective (hos : ∀ j k, Function.Surjective (sameBlockIso j k))
    (hoo : ∀ s l, Function.Surjective (oppBlockIso s l)) (p : ℤ × ℤ) : Function.Surjective (oddBlockOut p) := by
  intro z
  unfold oddBlockOut
  split_ifs with h1 h2 h3
  · obtain ⟨c, hc⟩ := hoo p.2.toNat p.1.toNat z
    refine ⟨c, ?_⟩
    simp only [oppCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self c]
    exact hc
  · obtain ⟨c, hc⟩ := hoo (-1 - p.2).toNat (-1 - p.1).toNat z
    refine ⟨c, ?_⟩
    simp only [oppCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self c]
    exact hc
  · exact hos _ _ z
  · exact hos _ _ z

/-- **A function of `L²(SL(2,ℝ))` with a single `K × K` component**, for `m₀ - m₁` even. -/
lemma exists_single_block (m : Fin 2 → ℤ) (hm : Even (m 0 - m 1)) (k : L2Ioi) :
    ∃ F : Lp ℂ 2 haarR, ∀ m', kkL2 F m' = if m' = m then k else 0 := by
  classical
  set v : KKSpace := lp.single 2 m ((((2 * π : ℝ) : ℂ)) • k) with hv
  obtain ⟨F, hF⟩ := kkIso_surjective v fun m' hm' => by
    have hne : m' ≠ m := by rintro rfl; exact (Int.not_odd_iff_even.2 hm) hm'
    rw [hv, lp.single_apply_ne _ _ _ hne]
  refine ⟨F, fun m' => ?_⟩
  have h2 : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have e := kkIso_apply_eq F m'
  rw [hF, hv] at e
  by_cases hm' : m' = m
  · subst hm'
    rw [lp.single_apply_self] at e
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
    exact (smul_right_injective _ h2 e).symm
  · rw [lp.single_apply_ne _ _ _ hm'] at e
    rw [show (if m' = m then k else 0) = 0 from ite_eq_right_iff.2 fun h => absurd h hm']
    exact (smul_eq_zero.1 e.symm).resolve_left h2

/-! ### The orthocomplement of the range -/

lemma norm_sq_eq_integral (F : Lp ℂ 2 haarR) : ‖F‖ ^ 2 = ∫ g, ‖F g‖ ^ 2 ∂haarR := by
  have h := norm_toLp_sq (Lp.memLp F)
  rwa [Lp.toLp_coeFn] at h

lemma integral_haarN_norm_sq (F : Lp ℂ 2 haarR) : ∫ g, ‖F g‖ ^ 2 ∂haarN = normK * ‖F‖ ^ 2 := by
  rw [integral_haarN, norm_sq_eq_integral, smul_eq_mul]

lemma inner_planT (F : Lp ℂ 2 haarR) (y : planH) :
    ⟪planT F, y⟫_ℂ = (∑' p, ⟪tieOutEven F p, (y.fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p⟫_ℂ) +
      (∑' p, ⟪tieOutOddU F p, (y.fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p⟫_ℂ) +
      ((∑' q, ⟪discCoefP F q, (y.snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q⟫_ℂ) +
        ∑' q, ⟪discCoefM F q, (y.snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q⟫_ℂ) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, lp.inner_eq_tsum, lp.inner_eq_tsum,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  rfl

/-- On the discrete part, the principal-series outputs vanish. -/
lemma planT_fst_eq_zero_of_mem {F : Lp ℂ 2 haarR} (hF : F ∈ discreteAll) : (planT F).fst = 0 := by
  have hpars : ‖F‖ ^ 2 = ∑' i, ‖⟪discFam i, F⟫_ℂ‖ ^ 2 := by
    have h1 : ‖(⟨F, hF⟩ : discreteAll)‖ = ‖discreteBasis.repr ⟨F, hF⟩‖ := (discreteBasis.repr.norm_map _).symm
    rw [show ‖F‖ = ‖(⟨F, hF⟩ : discreteAll)‖ from rfl, h1, norm_sq_lp]
    exact tsum_congr fun i => by rw [discreteBasis_repr_apply]
  have hsum := discFam_orthonormal.inner_products_summable F
  have hsplit : ∑' i, ‖⟪discFam i, F⟫_ℂ‖ ^ 2 =
      (∑' q : ℕ × ℕ × ℕ, ‖⟪discFam (false, q), F⟫_ℂ‖ ^ 2) + ∑' q : ℕ × ℕ × ℕ, ‖⟪discFam (true, q), F⟫_ℂ‖ ^ 2 := by
    rw [hsum.tsum_prod' fun b => hsum.prod_factor b, tsum_bool]
  have hsnd : ‖(planT F).snd‖ ^ 2 = normK * ‖F‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [planT, WithLp.toLp_snd, WithLp.toLp_fst]
    rw [norm_sq_lp_mk, norm_sq_lp_mk]
    simp_rw [norm_sq_discCoefP, norm_sq_discCoefM]
    rw [tsum_mul_left, tsum_mul_left, ← mul_add, hpars, hsplit]
    rfl
  have htot := norm_sq_planT F
  rw [WithLp.prod_norm_sq_eq_of_L2, hsnd, integral_haarN_norm_sq] at htot
  have : ‖(planT F).fst‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

lemma discCoef_const_ne_zero (q : ℕ × ℕ × ℕ) :
    ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK *
      Real.sqrt (schurRatio (show 2 ≤ q.1 + 2 by omega))) : ℝ) : ℂ) ≠ 0 := by
  have hw : (0 : ℝ) < ((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2 := by push_cast; linarith [(Nat.cast_nonneg q.1 : (0 : ℝ) ≤ q.1)]
  have := Real.sqrt_pos.2 hw
  have := Real.sqrt_pos.2 (schurRatio_pos (show 2 ≤ q.1 + 2 by omega))
  have := normK_pos
  exact_mod_cast (by positivity : (0 : ℝ) < _).ne'

lemma inner_discFam_discFam (i j : Bool × ℕ × (ℕ × ℕ)) : ⟪discFam i, discFam j⟫_ℂ = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.1 discFam_orthonormal) i j

/-- An element orthogonal to the range of `planT` has no discrete part. -/
lemma snd_eq_zero_of_orthogonal {y : planH} (hy : ∀ F, ⟪planT F, y⟫_ℂ = 0) : y.snd = 0 := by
  have hP : ∀ q, (y.snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = 0 := by
    intro q0
    have h := hy (discFam (false, q0))
    have hmem : discFam (false, q0) ∈ discreteAll :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [inner_planT] at h
    have h0 := planT_fst_eq_zero_of_mem hmem
    have hE : ∀ p, tieOutEven (discFam (false, q0)) p = 0 := fun p => by
      have := congrArg (fun x : WithLp 2 (PSpace × PSpace) => ((x.fst : ∀ _ : ℤ × ℤ, L2Ioi) p)) h0
      simpa [planT] using this
    have hO : ∀ p, tieOutOddU (discFam (false, q0)) p = 0 := fun p => by
      have := congrArg (fun x : WithLp 2 (PSpace × PSpace) => ((x.snd : ∀ _ : ℤ × ℤ, L2Ioi) p)) h0
      simpa [planT] using this
    have hDP : ∀ q, discCoefP (discFam (false, q0)) q = if q = q0 then
        ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK *
          Real.sqrt (schurRatio (show 2 ≤ q.1 + 2 by omega))) : ℝ) : ℂ) else 0 := fun q => by
      rw [discCoefP_eq, show uLpBar (show 2 ≤ q.1 + 2 by omega) q.2 = discFam (false, q) from rfl,
        inner_discFam_discFam]
      by_cases hq : q = q0
      · subst hq; simp
      · have : ((false, q) : Bool × ℕ × (ℕ × ℕ)) ≠ (false, q0) := fun h => hq (by simpa using h)
        simp [this, hq]
    have hDM : ∀ q, discCoefM (discFam (false, q0)) q = 0 := fun q => by
      rw [discCoefM_eq, show uLp (show 2 ≤ q.1 + 2 by omega) q.2 = discFam (true, q) from rfl, inner_discFam_discFam]
      simp
    simp only [hE, hO, hDP, hDM, inner_zero_left, tsum_zero, zero_add] at h
    rw [tsum_eq_single q0 fun q hq => by simp [hq]] at h
    simp only [↓reduceIte] at h
    rw [RCLike.inner_apply, add_zero] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact h1
    · exact absurd h1 ((map_ne_zero _).2 (discCoef_const_ne_zero q0))
  have hM : ∀ q, (y.snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = 0 := by
    intro q0
    have h := hy (discFam (true, q0))
    have hmem : discFam (true, q0) ∈ discreteAll :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [inner_planT] at h
    have h0 := planT_fst_eq_zero_of_mem hmem
    have hE : ∀ p, tieOutEven (discFam (true, q0)) p = 0 := fun p => by
      have := congrArg (fun x : WithLp 2 (PSpace × PSpace) => ((x.fst : ∀ _ : ℤ × ℤ, L2Ioi) p)) h0
      simpa [planT] using this
    have hO : ∀ p, tieOutOddU (discFam (true, q0)) p = 0 := fun p => by
      have := congrArg (fun x : WithLp 2 (PSpace × PSpace) => ((x.snd : ∀ _ : ℤ × ℤ, L2Ioi) p)) h0
      simpa [planT] using this
    have hDM : ∀ q, discCoefM (discFam (true, q0)) q = if q = q0 then
        ((Real.sqrt (((q.1 + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (normK *
          Real.sqrt (schurRatio (show 2 ≤ q.1 + 2 by omega))) : ℝ) : ℂ) else 0 := fun q => by
      rw [discCoefM_eq, show uLp (show 2 ≤ q.1 + 2 by omega) q.2 = discFam (true, q) from rfl,
        inner_discFam_discFam]
      by_cases hq : q = q0
      · subst hq; simp
      · have : ((true, q) : Bool × ℕ × (ℕ × ℕ)) ≠ (true, q0) := fun h => hq (by simpa using h)
        simp [this, hq]
    have hDP : ∀ q, discCoefP (discFam (true, q0)) q = 0 := fun q => by
      rw [discCoefP_eq, show uLpBar (show 2 ≤ q.1 + 2 by omega) q.2 = discFam (false, q) from rfl, inner_discFam_discFam]
      simp
    simp only [hE, hO, hDP, hDM, inner_zero_left, tsum_zero, zero_add] at h
    rw [tsum_eq_single q0 fun q hq => by simp [hq]] at h
    simp only [↓reduceIte] at h
    rw [RCLike.inner_apply] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact h1
    · exact absurd h1 ((map_ne_zero _).2 (discCoef_const_ne_zero q0))
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · exact lp.ext (funext fun q => by rw [show (y.snd.ofLp.1 : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = _ from hP q]; rfl)
  · exact lp.ext (funext fun q => by rw [show (y.snd.ofLp.2 : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = _ from hM q]; rfl)

lemma vec_two_eq_iff (a b c d : ℤ) : (![a, b] : Fin 2 → ℤ) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- An element orthogonal to the range of `planT` with no discrete part has no principal-series part. -/
lemma fst_eq_zero_of_orthogonal (hb : CoshApproxIter) (hos : ∀ j k, Function.Surjective (sameBlockIso j k))
    (hoo : ∀ s l, Function.Surjective (oppBlockIso s l)) {y : planH} (hy : ∀ F, ⟪planT F, y⟫_ℂ = 0)
    (hsnd : y.snd = 0) : y.fst = 0 := by
  have hP : ∀ q, (y.snd.fst : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = 0 := fun q => by rw [hsnd]; rfl
  have hM : ∀ q, (y.snd.snd : ∀ _ : ℕ × ℕ × ℕ, ℂ) q = 0 := fun q => by rw [hsnd]; rfl
  have hE : ∀ p0, (y.fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p0 = 0 := by
    intro p0
    set m : Fin 2 → ℤ := ![2 * p0.1, 2 * p0.2] with hm
    have hme : Even (m 0 - m 1) := ⟨p0.1 - p0.2, by simp [hm]; ring⟩
    obtain ⟨k, hk⟩ := (mulU_surjective (evenPhase p0) (measurable_evenPhase p0) (fun ρ _ => norm_evenPhase p0 ρ)).comp
      (evenBlockOut_surjective hb p0) ((y.fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p0)
    obtain ⟨F, hF⟩ := exists_single_block m hme k
    have h := hy F
    rw [inner_planT] at h
    have hEv : ∀ p, tieOutEven F p = if p = p0 then (y.fst.fst : ∀ _ : ℤ × ℤ, L2Ioi) p0 else 0 := fun p => by
      rw [tieOutEven, evenOut_eq_blockOut, hF]
      by_cases hp : p = p0
      · subst hp
        rw [show (if (![2 * p.1, 2 * p.2] : Fin 2 → ℤ) = m then k else 0) = k from
          ite_eq_left_iff.2 fun h => absurd (by rw [hm]) h, ite_eq_left rfl]
        exact hk
      · have : (![2 * p.1, 2 * p.2] : Fin 2 → ℤ) ≠ m := by
          rw [hm, Ne, vec_two_eq_iff]; intro h'; exact hp (Prod.ext (by omega) (by omega))
        simp [this, hp, evenBlockOut_zero]
    have hOd : ∀ p, tieOutOddU F p = 0 := fun p => by
      have : (![2 * p.1 + 1, 2 * p.2 + 1] : Fin 2 → ℤ) ≠ m := by
        rw [hm, Ne, vec_two_eq_iff]; intro h'; omega
      simp [tieOutOddU, tieOutOdd, oddOut_eq_blockOut, hF, this, oddBlockOut_zero]
    simp only [hEv, hOd, hP, hM, inner_zero_left, inner_zero_right, tsum_zero, add_zero] at h
    rw [tsum_eq_single p0 fun p hp => by simp [hp]] at h
    simp only [↓reduceIte, inner_self_eq_zero] at h
    exact h
  have hO : ∀ p0, (y.fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p0 = 0 := by
    intro p0
    set m : Fin 2 → ℤ := ![2 * p0.1 + 1, 2 * p0.2 + 1] with hm
    have hme : Even (m 0 - m 1) := ⟨p0.1 - p0.2, by simp [hm]; ring⟩
    obtain ⟨k, hk⟩ := ((mulU_surjective (oddPhaseU p0) (measurable_oddPhaseU p0) (norm_oddPhaseU p0)).comp
      (mulU_surjective (oddPhase p0) (measurable_oddPhase p0) (fun _ hρ => norm_oddPhase p0 hρ))).comp
      (oddBlockOut_surjective hos hoo p0) ((y.fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p0)
    obtain ⟨F, hF⟩ := exists_single_block m hme k
    have h := hy F
    rw [inner_planT] at h
    have hOd : ∀ p, tieOutOddU F p = if p = p0 then (y.fst.snd : ∀ _ : ℤ × ℤ, L2Ioi) p0 else 0 := fun p => by
      rw [tieOutOddU, tieOutOdd, oddOut_eq_blockOut, hF]
      by_cases hp : p = p0
      · subst hp
        rw [show (if (![2 * p.1 + 1, 2 * p.2 + 1] : Fin 2 → ℤ) = m then k else 0) = k from
          ite_eq_left_iff.2 fun h => absurd (by rw [hm]) h, ite_eq_left rfl]
        exact hk
      · have : (![2 * p.1 + 1, 2 * p.2 + 1] : Fin 2 → ℤ) ≠ m := by
          rw [hm, Ne, vec_two_eq_iff]; intro h'; exact hp (Prod.ext (by omega) (by omega))
        simp [this, hp, oddBlockOut_zero]
    have hEv : ∀ p, tieOutEven F p = 0 := fun p => by
      have : (![2 * p.1, 2 * p.2] : Fin 2 → ℤ) ≠ m := by
        rw [hm, Ne, vec_two_eq_iff]; intro h'; omega
      simp [tieOutEven, evenOut_eq_blockOut, hF, this, evenBlockOut_zero]
    simp only [hEv, hOd, hP, hM, inner_zero_left, inner_zero_right, tsum_zero, zero_add, add_zero] at h
    rw [tsum_eq_single p0 fun p hp => by simp [hp]] at h
    simp only [↓reduceIte, inner_self_eq_zero] at h
    exact h
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · exact lp.ext (funext fun p => by rw [show (y.fst.ofLp.1 : ∀ _ : ℤ × ℤ, L2Ioi) p = _ from hE p]; rfl)
  · exact lp.ext (funext fun p => by rw [show (y.fst.ofLp.2 : ∀ _ : ℤ × ℤ, L2Ioi) p = _ from hO p]; rfl)

/-- **The Plancherel transform of `SL(2,ℝ)` is onto `planH`**, given the surjectivity of the odd block isometries and
the `C^k` cosh approximation. -/
theorem planT_surjective (hb : CoshApproxIter) (hos : ∀ j k, Function.Surjective (sameBlockIso j k))
    (hoo : ∀ s l, Function.Surjective (oppBlockIso s l)) : Function.Surjective planT := by
  set S : Submodule ℂ planH := LinearMap.range planTL with hS
  have hnorm : ∀ F, ‖planTL F‖ = Real.sqrt normK * ‖F‖ := fun F => by
    have h := norm_sq_planT F
    rw [integral_haarN_norm_sq] at h
    rw [show planTL F = planT F from rfl, ← Real.sqrt_sq (norm_nonneg (planT F)), h,
      Real.sqrt_mul normK_pos.le, Real.sqrt_sq (norm_nonneg F)]
  have hSc : IsClosed (S : Set planH) := by
    have hK : 0 < Real.sqrt normK := Real.sqrt_pos.2 normK_pos
    set L : Lp ℂ 2 haarR →ₗᵢ[ℂ] planH :=
      { toLinearMap := ((Real.sqrt normK)⁻¹ : ℂ) • planTL
        norm_map' := fun F => by
          rw [LinearMap.smul_apply, norm_smul, hnorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le,
            ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] } with hL
    have hr : (S : Set planH) = Set.range L := by
      ext x
      constructor
      · rintro ⟨F, rfl⟩
        exact ⟨((Real.sqrt normK : ℝ) : ℂ) • F, by
          simp only [hL, LinearIsometry.coe_mk, LinearMap.smul_apply, map_smul, smul_smul]
          rw [mul_inv_cancel₀ (by exact_mod_cast hK.ne'), one_smul]⟩
      · rintro ⟨F, rfl⟩
        exact ⟨((Real.sqrt normK)⁻¹ : ℂ) • F, by simp [hL, map_smul]⟩
    rw [hr]
    exact L.isometry.isClosedEmbedding.isClosed_range
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy' : ∀ F, ⟪planT F, y⟫_ℂ = 0 := fun F =>
      Submodule.inner_right_of_mem_orthogonal (show planTL F ∈ S from ⟨F, rfl⟩) hy
    have h2 := snd_eq_zero_of_orthogonal hy'
    have h1 := fst_eq_zero_of_orthogonal hb hos hoo hy' h2
    exact (WithLp.ext_iff 2).2 (Prod.ext h1 h2)
  have htop : S.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 hbot
  rw [hSc.submodule_topologicalClosure_eq] at htop
  intro y
  have : y ∈ S := by rw [htop]; trivial
  obtain ⟨F, hF⟩ := this
  exact ⟨F, hF⟩

end Lightlike.Lorentz.SL2ROddPlancherel
