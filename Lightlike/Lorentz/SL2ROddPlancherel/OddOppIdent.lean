import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddOppTrunc

/-!
# The odd opposite-sign block isometry is the principal-series transform on every test function

For the odd opposite-sign block `(1/2 + s, -(1/2 + l))` and a test function `K` of `(0, ∞)` the continuous part of the source
`π √sinh K`, mapped by the block isometry, is the principal-series transform `transOppO s l K` almost everywhere
(`oppBlock_srcL`), with no condition on `K`.  On the test functions orthogonal to the discrete profiles this is the image
identity (`oppBlock_srcL_of_orth`: such a `K` is the profile of a generator).  A general `K` is corrected by a combination of
truncated moment functions, whose sources converge to its discrete part and whose transforms tend to `0` pointwise, and by a
finite-dimensional correction that makes the moments vanish exactly.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

/-- The transform of the odd opposite-sign block `(1/2 + s, -(1/2 + l))`. -/
def transOppO (s l : ℕ) (χ : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  transO (oppConstO s l) (fun ρ => Wn s ρ * Wn l ρ) (l : ℤ) (s : ℤ) χ ρ

/-- The continuous part of the odd opposite-sign block followed by the block isometry. -/
def oppCLM (s l : ℕ) : L2Ioi →L[ℂ] L2Ioi :=
  (oppBlockIso s l).toContinuousLinearMap.comp
    (LinearMap.range (blockE (good_oppProf l s))).topologicalClosure.orthogonalProjectionOnto

lemma pairO_add_test (t : ℝ) (m n : ℤ) {χ ψ : ℝ → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    pairO 1 t m n (χ + ψ) = pairO 1 t m n χ + pairO 1 t m n ψ := by
  unfold pairO
  rw [← integral_add (integrableOn_pairO t m n hχ hχc) (integrableOn_pairO t m n hψ hψc)]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

lemma pairO_smul_test (t : ℝ) (m n : ℤ) (c : ℂ) (χ : ℝ → ℂ) :
    pairO 1 t m n (c • χ) = c * pairO 1 t m n χ := by
  unfold pairO
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `⟪m_i, src K⟫ = π ∫ K m_i sinh`. -/
theorem inner_momVec_srcL (s l : ℕ) (i : DiscIdx l s) (K : testPos) :
    inner ℂ (momVec s l i) (srcL K) = ((Real.pi : ℝ) : ℂ) *
      ∫ ξ in Ioi (0 : ℝ), (K.1 : ℝ → ℂ) ξ * ((oppMom s l i.1 ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  have h1 : (momVec s l i : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] momSrc s l i.1 :=
    MemLp.coeFn_toLp (memLp_momSrc s l i.1 i.2 i.1.2)
  have h2 : (srcL K : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] srcFun K.1 :=
    MemLp.coeFn_toLp (memLp_srcFun K.1)
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioi] with ξ e1 e2 hξ
  rw [e1, e2, momSrc_eq_ofReal, srcFun, RCLike.inner_apply', Complex.conj_ofReal]
  have hs : 0 ≤ Real.sinh ξ := (Real.sinh_pos_iff.2 hξ).le
  have hr : Real.sqrt (Real.sinh ξ) * oppMom s l i.1 ξ * (Real.pi * Real.sqrt (Real.sinh ξ)) =
      Real.pi * oppMom s l i.1 ξ * Real.sinh ξ := by
    have := Real.mul_self_sqrt hs
    linear_combination (Real.pi * oppMom s l i.1 ξ) * this
  calc (((Real.sqrt (Real.sinh ξ) * oppMom s l i.1 ξ : ℝ)) : ℂ) *
        (((Real.pi * Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * (K.1 : ℝ → ℂ) ξ)
      = ((Real.sqrt (Real.sinh ξ) * oppMom s l i.1 ξ * (Real.pi * Real.sqrt (Real.sinh ξ)) : ℝ) : ℂ) *
        (K.1 : ℝ → ℂ) ξ := by push_cast; ring
    _ = _ := by rw [hr]; push_cast; ring

/-- **On test functions orthogonal to the discrete profiles the block isometry of the continuous part is the transform.** -/
theorem oppBlock_srcL_of_orth (s l : ℕ) (K : testPos)
    (hK : ∀ ν : OppIdx l s, inner ℂ (psiVecO l s ν) (srcL K) = 0) :
    (oppCLM s l (srcL K) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] transOppO s l K.1 := by
  have hperp : srcL K ∈ (discSpanO l s)ᗮ := mem_orthogonal_discSpanO l s hK
  have hmom : ∀ i : ℕ, s ≤ i + l → i < s →
      ∫ ξ in Ioi (0 : ℝ), (K.1 : ℝ → ℂ) ξ * ((oppMom s l i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) = 0 := by
    intro i hli hil
    have hmem : momVec s l ⟨⟨i, hil⟩, hli⟩ ∈ discSpanO l s := by
      rw [← momSpan_eq_discSpanO]
      exact Submodule.subset_span ⟨_, rfl⟩
    have h0 : inner ℂ (momVec s l ⟨⟨i, hil⟩, hli⟩) (srcL K) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem hperp
    rw [inner_momVec_srcL] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast Real.pi_ne_zero)
  obtain ⟨G, hG, hGeq⟩ := exists_oppProf_eq s l K.1.2.1 K.1.2.2 K.2 hmom
  set G' : smoothCS := ⟨G, hG.1, hG.2⟩ with hG'
  have hsrc : srcL K = blockE (good_oppProf l s) G' := by
    refine MemLp.toLp_congr (memLp_srcFun K.1) (memLp_blockSrc (good_oppProf l s) hG) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    show srcFun K.1 ξ = blockSrc (fun G => oppProf G s l) G ξ
    rw [srcFun, blockSrc, hGeq ξ hξ]
  have hmemc : srcL K = (blockEcl (good_oppProf l s) G' : L2Ioi) := hsrc
  have hproj : (LinearMap.range (blockE (good_oppProf l s))).topologicalClosure.orthogonalProjectionOnto
      (srcL K) = blockEcl (good_oppProf l s) G' := by
    rw [hmemc, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hW0 : ∀ ρ : ℝ, 0 < ρ → 0 ≤ Wn s ρ * Wn l ρ := fun ρ _ => by
    have := Wn_pos s ρ; have := Wn_pos l ρ; positivity
  have happ : oppBlockIso s l (blockEcl (good_oppProf l s) G') =
      blockF (continuous_oppWeight s l) hW0 (oppClaim_all s l) G' :=
    blockL2Cl_apply (good_oppProf l s) (continuous_oppWeight s l) hW0 (oppClaim_all s l) G'
  show ((oppBlockIso s l ((LinearMap.range (blockE (good_oppProf l s))).topologicalClosure.orthogonalProjectionOnto
    (srcL K)) : L2Ioi) : ℝ → ℂ) =ᵐ[_] _
  rw [hproj, happ]
  filter_upwards [MemLp.coeFn_toLp (memLp_blockTgt (continuous_oppWeight s l) hW0 (oppClaim_all s l) hG),
    ae_restrict_mem measurableSet_Ioi] with ρ hρ hρ0
  have hρ0' : (0 : ℝ) < ρ := hρ0
  have hρ' : ((blockF (continuous_oppWeight s l) hW0 (oppClaim_all s l) G' : L2Ioi) : ℝ → ℂ) ρ =
      blockTgt (fun ρ => Wn s ρ * Wn l ρ) G ρ := hρ
  rw [hρ']
  unfold transOppO
  rw [transO_congr (oppConstO s l) (fun ρ => Wn s ρ * Wn l ρ) (l : ℤ) (s : ℤ)
    (fun ξ hξ => (hGeq ξ hξ).symm)]
  exact (transO_eq_blockTgt (P := fun G => oppProf G s l) (fun ν => pairO_oppProf_explicit hG s l ν)
    (oppConstO_ne_zero s l)).symm

/-- The moments `v ↦ (⟪ψ_ν, v⟫)_ν` against the profiles of the odd discrete series. -/
def psiMom (s l : ℕ) : L2Ioi →L[ℂ] (OppIdx l s → ℂ) :=
  ContinuousLinearMap.pi fun ν => innerSL ℂ (psiVecO l s ν)

/-- The moments of the source of a test function. -/
def qO (s l : ℕ) : testPos →ₗ[ℂ] (OppIdx l s → ℂ) := (psiMom s l).toLinearMap ∘ₗ srcL

/-- The pairing with the coefficient `Φ^t_{l,s}`, as a linear functional of the test function. -/
def evalPair (s l : ℕ) (t : ℝ) : testPos →ₗ[ℂ] ℂ where
  toFun K := pairO 1 t (l : ℤ) (s : ℤ) K.1
  map_add' F G := by
    show pairO 1 t (l : ℤ) (s : ℤ) ((F.1 : ℝ → ℂ) + G.1) = _
    rw [pairO_add_test _ _ _ F.1.2.1.continuous F.1.2.2 G.1.2.1.continuous G.1.2.2]
  map_smul' c F := by
    show pairO 1 t (l : ℤ) (s : ℤ) (c • (F.1 : ℝ → ℂ)) = _
    rw [pairO_smul_test, RingHom.id_apply, smul_eq_mul]

/-- **A test function is approximated by test functions orthogonal to the discrete profiles**: there are test functions
`ψ_n` with vanishing moments, whose sources converge to the part `u` of the source of `K` orthogonal to the discrete span and
whose pairings with every coefficient `Φ^t_{l,s}` converge to that of `K`. -/
theorem exists_corrected_seq (s l : ℕ) (K : testPos) :
    ∃ (u : L2Ioi) (ψt : ℕ → testPos), u ∈ (discSpanO l s)ᗮ ∧ oppCLM s l (srcL K) = oppCLM s l u ∧
      (∀ n ν, inner ℂ (psiVecO l s ν) (srcL (ψt n)) = 0) ∧
      Tendsto (fun n => srcL (ψt n)) atTop (𝓝 u) ∧
      ∀ t : ℝ, Tendsto (fun n => pairO 1 t (l : ℤ) (s : ℤ) (ψt n).1) atTop
        (𝓝 (pairO 1 t (l : ℤ) (s : ℤ) K.1)) := by
  classical
  set v := srcL K with hv
  set P := (discSpanO l s).starProjection v with hP
  have hPmem : P ∈ discSpanO l s := (discSpanO l s).starProjection_apply_mem v
  have hPmom : P ∈ momSpan s l := by rw [momSpan_eq_discSpanO]; exact hPmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hPmom
  set u := v - P with hu
  have huo : u ∈ (discSpanO l s)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hmu : psiMom s l u = 0 := by
    funext ν
    simp only [psiMom, ContinuousLinearMap.pi_apply, innerSL_apply_apply, Pi.zero_apply]
    exact Submodule.inner_right_of_mem_orthogonal (psiVecO_mem_discSpanO l s ν) huo
  have hPc : oppCLM s l v = oppCLM s l u := by
    have h0 : (LinearMap.range (blockE (good_oppProf l s))).topologicalClosure.orthogonalProjectionOnto P = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, closure_range_blockE]
      exact Submodule.le_orthogonal_orthogonal _ hPmem
    have : u + P = v := by rw [hu]; abel
    rw [← this, map_add]
    simp only [oppCLM, ContinuousLinearMap.comp_apply, map_add, h0, map_zero, add_zero]
  -- the approximating test functions
  set ψ : ℕ → testPos := fun n => K + ∑ i, (-c i) • truncTO s l i.1 n with hψ
  have hsrcψ : Tendsto (fun n => srcL (ψ n)) atTop (𝓝 u) := by
    have h := (tendsto_const_nhds (x := v)).add
      (tendsto_finsetSum (Finset.univ : Finset (DiscIdx l s))
        fun i _ => (tendsto_srcL_truncTO s l i).const_smul (-c i))
    have e : v + ∑ i, (-c i) • momVec s l i = u := by
      simp only [neg_smul, Finset.sum_neg_distrib, hc, hu, sub_eq_add_neg]
    rw [e] at h
    refine h.congr fun n => ?_
    simp only [hψ, map_add, map_sum, map_smul, hv]
  -- the finite-dimensional correction
  set q := qO s l with hq
  have : Module.Free ℂ (LinearMap.range q) := Module.Free.of_divisionRing ℂ _
  have : Module.Projective ℂ (LinearMap.range q) := Module.Projective.of_free
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective q.rangeRestrict
    (LinearMap.range_rangeRestrict q)
  set y : ℕ → LinearMap.range q := fun n => q.rangeRestrict (ψ n) with hy
  have hqψ : Tendsto (fun n => q (ψ n)) atTop (𝓝 0) := by
    have := ((psiMom s l).continuous.tendsto u).comp hsrcψ
    rw [hmu] at this
    exact this
  have hy0 : Tendsto y atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    simpa [hy] using hqψ
  set ψt : ℕ → testPos := fun n => ψ n + (-1 : ℂ) • r (y n) with hψt
  have hqψt : ∀ n, q (ψt n) = 0 := by
    intro n
    have h2 : q (r (y n)) = q (ψ n) := by
      have := LinearMap.congr_fun hr (y n)
      have e : (q.rangeRestrict (r (y n)) : OppIdx l s → ℂ) = (y n : OppIdx l s → ℂ) := by
        rw [show q.rangeRestrict (r (y n)) = (q.rangeRestrict ∘ₗ r) (y n) from rfl, this]; rfl
      simpa [hy] using e
    show q (ψ n + (-1 : ℂ) • r (y n)) = 0
    rw [map_add, map_smul, h2, neg_one_smul, add_neg_cancel]
  have hA1 : Tendsto (fun n => srcL (r (y n))) atTop (𝓝 0) := by
    let A1 : LinearMap.range q →L[ℂ] L2Ioi := LinearMap.toContinuousLinearMap (srcL ∘ₗ r)
    have h := (A1.continuous.tendsto 0).comp hy0
    rw [map_zero] at h
    exact h
  refine ⟨u, ψt, huo, hPc, fun n ν => ?_, ?_, fun t => ?_⟩
  · have := congrFun (hqψt n) ν
    simpa [hq, qO, psiMom] using this
  · have := hsrcψ.add (hA1.const_smul (-1 : ℂ))
    rw [smul_zero, add_zero] at this
    refine this.congr fun n => ?_
    have hh := map_add srcL (ψ n) ((-1 : ℂ) • r (y n))
    rw [map_smul] at hh
    exact hh.symm
  · have hA2 : Tendsto (fun n => evalPair s l t (r (y n))) atTop (𝓝 0) := by
      let A2 : LinearMap.range q →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (evalPair s l t ∘ₗ r)
      have h := (A2.continuous.tendsto 0).comp hy0
      rw [map_zero] at h
      exact h
    have htr : ∀ i : DiscIdx l s,
        Tendsto (fun n => pairO 1 t (l : ℤ) (s : ℤ) (truncFunO s l i.1 n)) atTop (𝓝 0) :=
      fun i => tendsto_pairO_truncFunO t s l i
    have h := ((tendsto_const_nhds (x := pairO 1 t (l : ℤ) (s : ℤ) K.1)).add
      (tendsto_finsetSum (Finset.univ : Finset (DiscIdx l s))
        fun i _ => (htr i).const_mul (-c i))).add (hA2.const_mul (-1 : ℂ))
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
    refine h.congr fun n => ?_
    have he : evalPair s l t (ψt n) = evalPair s l t K +
        ∑ i, (-c i) * evalPair s l t (truncTO s l i.1 n) + (-1 : ℂ) * evalPair s l t (r (y n)) := by
      simp only [hψt, hψ, map_add, map_sum, map_smul, smul_eq_mul]
    exact he.symm

/-- **The odd opposite-sign block isometry is the principal-series transform on every test function**: for `K` smooth with
compact support in `(0, ∞)`, `oppBlockIso (P_cont (π √sinh K)) = transOppO K` almost everywhere. -/
theorem oppBlock_srcL (s l : ℕ) (K : testPos) :
    (oppCLM s l (srcL K) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] transOppO s l K.1 := by
  obtain ⟨u, ψt, -, hPc, horth, hsrc, hpair⟩ := exists_corrected_seq s l K
  have hB : Tendsto (fun n => oppCLM s l (srcL (ψt n))) atTop (𝓝 (oppCLM s l u)) :=
    ((oppCLM s l).continuous.tendsto u).comp hsrc
  have hae : ∀ n, (oppCLM s l (srcL (ψt n)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      transOppO s l (ψt n).1 := fun n => oppBlock_srcL_of_orth s l (ψt n) (horth n)
  have hpt : ∀ ρ, Tendsto (fun n => transOppO s l (ψt n).1 ρ) atTop (𝓝 (transOppO s l K.1 ρ)) := by
    intro ρ
    unfold transOppO transO
    exact (hpair (2 * ρ)).const_mul _
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hB).exists_seq_tendsto_ae
  rw [hPc]
  filter_upwards [hlim, ae_all_iff.2 hae] with x hx hx'
  have h2 : Tendsto (fun k => (oppCLM s l (srcL (ψt (ns k))) : ℝ → ℂ) x) atTop
      (𝓝 (transOppO s l K.1 x)) :=
    ((hpt x).comp hns.tendsto_atTop).congr fun k => (hx' (ns k)).symm
  exact tendsto_nhds_unique hx h2

/-- **The pairing of a test function with the odd opposite-sign coefficient is even in the parameter, in modulus.** -/
theorem norm_pairO_neg_opp (s l : ℕ) (K : testPos) (t : ℝ) :
    ‖pairO 1 (-t) (l : ℤ) (s : ℤ) K.1‖ = ‖pairO 1 t (l : ℤ) (s : ℤ) K.1‖ := by
  obtain ⟨u, ψt, -, -, horth, -, hpair⟩ := exists_corrected_seq s l K
  have hsym : ∀ n, ‖pairO 1 (-t) (l : ℤ) (s : ℤ) (ψt n).1‖ = ‖pairO 1 t (l : ℤ) (s : ℤ) (ψt n).1‖ := by
    intro n
    have hperp : srcL (ψt n) ∈ (discSpanO l s)ᗮ := mem_orthogonal_discSpanO l s (horth n)
    have hmom : ∀ i : ℕ, s ≤ i + l → i < s →
        ∫ ξ in Ioi (0 : ℝ), ((ψt n).1 : ℝ → ℂ) ξ * ((oppMom s l i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) = 0 := by
      intro i hli hil
      have hmem : momVec s l ⟨⟨i, hil⟩, hli⟩ ∈ discSpanO l s := by
        rw [← momSpan_eq_discSpanO]
        exact Submodule.subset_span ⟨_, rfl⟩
      have h0 : inner ℂ (momVec s l ⟨⟨i, hil⟩, hli⟩) (srcL (ψt n)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hmem hperp
      rw [inner_momVec_srcL] at h0
      exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast Real.pi_ne_zero)
    obtain ⟨G, hG, hGeq⟩ := exists_oppProf_eq s l (ψt n).1.2.1 (ψt n).1.2.2 (ψt n).2 hmom
    have e : ∀ ν : ℝ, pairO 1 ν (l : ℤ) (s : ℤ) (ψt n).1 =
        oppConstO s l ν * ((1 / 2 : ℂ) * oddHat (abelTransform G) (ν / 2)) := by
      intro ν
      rw [← pairO_oppProf_explicit hG s l ν]
      unfold pairO
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
      rw [hGeq ξ hξ]
    have hc : ‖oppConstO s l (-t)‖ = ‖oppConstO s l t‖ := by
      have h1 := norm_sq_oppConstO s l (t / 2)
      have h2 := norm_sq_oppConstO s l (-(t / 2))
      rw [show 2 * (t / 2) = t by ring] at h1
      rw [show 2 * (-(t / 2)) = -t by ring] at h2
      have hW : Wn s (-(t / 2)) * Wn l (-(t / 2)) = Wn s (t / 2) * Wn l (t / 2) := by
        simp only [Wn, neg_sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2.trans (hW.trans h1.symm))
    rw [e (-t), e t, show -t / 2 = -(t / 2) by ring, oddHat_neg (fun x => abelTransform_neg G x)]
    simp only [norm_mul, hc]
  exact tendsto_nhds_unique ((hpair (-t)).norm) (((hpair t).norm).congr fun n => (hsym n).symm)

/-- **The odd opposite-sign block isometry is the transform on every smooth compactly supported source**, the `K × K`
components of a smooth compactly supported function on `SL(2,ℝ)` included. -/
theorem oppBlock_srcFun (s l : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (oppCLM s l ((memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g)) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] transOppO s l g := by
  refine ae_eq_of_cut (oppCLM s l) hg hc (fun N => transOppO s l (cutNearZero g N)) _
    (fun N => oppBlock_srcL s l (cutNearZeroT hg N)) (fun ρ _ => ?_)
  unfold transOppO transO
  exact (tendsto_pairO_cutNearZero (2 * ρ) (l : ℤ) (s : ℤ) hg.continuous hc).const_mul _

/-- **The Plancherel identity of the continuous part of an odd opposite-sign block**:
`‖oppBlockIso (P_cont (π √sinh g))‖² = ∫_{(0,∞)} ρ coth(πρ) |⟪g, Φ^{2ρ}_{l,s}⟫|² dρ`. -/
theorem norm_sq_oppCLM_srcFun (s l : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ‖oppCLM s l ((memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g))‖ ^ 2 =
      ∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * ‖pairO 1 (2 * ρ) (l : ℤ) (s : ℤ) g‖ ^ 2 := by
  rw [norm_sq_Lp_two_eq']
  refine integral_congr_ae ?_
  filter_upwards [oppBlock_srcFun s l hg hc, ae_restrict_mem measurableSet_Ioi] with ρ hρ hρ0
  have hρ0' : (0 : ℝ) < ρ := hρ0
  rw [hρ, transOppO, norm_transO _ _ _ _ _ hρ0' (norm_sq_oppConstO s l ρ)
    (by have := Wn_pos s ρ; have := Wn_pos l ρ; positivity), mul_pow,
    Real.sq_sqrt (rhoCothR_nonneg hρ0')]

/-- **The Plancherel decomposition of an odd opposite-sign block for every smooth compactly supported source**:
`‖π √sinh g‖² = ∫_{(0,∞)} ρ coth(πρ) |⟪g, Φ^{2ρ}_{l,s}⟫|² dρ + ‖P_disc (π √sinh g)‖²`. -/
theorem norm_sq_srcFun_eq_oddOpp (s l : ℕ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ‖(memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g)‖ ^ 2 =
      (∫ ρ in Ioi (0 : ℝ), rhoCothR ρ * ‖pairO 1 (2 * ρ) (l : ℤ) (s : ℤ) g‖ ^ 2) +
        ‖(discSpanO l s).orthogonalProjectionOnto ((memLp_srcFun_of_continuous hg.continuous hc).toLp (srcFun g))‖ ^ 2 := by
  rw [norm_sq_eq_cont_add_disc_odd s l, ← norm_sq_oppCLM_srcFun s l hg hc]
  rfl

end Lightlike.Lorentz.SL2ROddPlancherel
