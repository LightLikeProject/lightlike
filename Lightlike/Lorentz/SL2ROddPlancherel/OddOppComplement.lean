import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddOppSurj
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockL2
import Lightlike.Lorentz.SL2ROddPlancherel.OddBlockClaims
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteSpan
import Lightlike.Lorentz.SL2RPlancherel.OddDiscreteOrth
import Lightlike.Lorentz.SL2RPlancherel.KTypeOppositeL2
import Lightlike.Lorentz.SL2RPlancherel.DiscreteBlock

/-!
# The complement of the odd opposite-sign images is the discrete span

For the odd opposite-sign block `(1/2 + s, -(1/2 + l))` the orthogonal complement in `L²(0, ∞)` of the images
`G ↦ π √sinh · oppProf G s l` of the generators is spanned by the profiles of the odd discrete series `D_{2ν+1}`,
`1 ≤ ν ≤ min(s, l)` (`orthogonal_range_blockE_le`).  The complement lies in the span of the `min(s, l)` moment vectors
(the surjectivity `exists_oppProf_eq` on the common kernel of the moment functionals); the profiles of the discrete series
are orthogonal to the images (`inner_psiVecO_blockE`), `min(s, l)` orthogonal vectors, so the two spans agree.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2R Lightlike.Lorentz.SL2RPlancherel

/-- The moment vector `(2 cosh(ξ/2))⁻¹ √(sinh ξ) φ_i(ξ)` of the odd block, as a function. -/
def momSrc (s l i : ℕ) (ξ : ℝ) : ℂ := (((2 * Real.cosh (ξ / 2))⁻¹ : ℝ) : ℂ) * phiSrc l s i ξ

lemma continuous_cosh_inv : Continuous (fun ξ : ℝ => (2 * Real.cosh (ξ / 2))⁻¹) :=
  Continuous.inv₀ (by fun_prop) fun x => by positivity

theorem memLp_momSrc (s l i : ℕ) (h1 : s ≤ i + l) (h2 : i < s) :
    MemLp (momSrc s l i) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hg := memLp_phiSrc l s i h1 h2
  refine MemLp.of_le_mul (c := 1) hg ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (Complex.continuous_ofReal.comp continuous_cosh_inv).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · simp only [momSrc, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    have h : |(2 * Real.cosh (ξ / 2))⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      have := Real.one_le_cosh (ξ / 2)
      rw [inv_le_one_iff₀]; right; linarith
    exact mul_le_of_le_one_left (norm_nonneg _) h

/-- The moment vectors of the odd opposite-sign block. -/
def momVec (s l : ℕ) (i : DiscIdx l s) : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_momSrc s l i.1 i.2 i.1.2).toLp (momSrc s l i.1)

/-- The span of the moment vectors. -/
def momSpan (s l : ℕ) : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  Submodule.span ℂ (Set.range (momVec s l))

/-- **The images are orthogonal to the discrete directions**: `⟨ψ_ν, blockE G⟩ = 0` for the odd opposite-sign block. -/
theorem inner_psiVecO_blockE (s l : ℕ) (ν : OppIdx l s) (G : smoothCS) :
    inner ℂ (psiVecO l s ν) (blockE (good_oppProf l s) G) = 0 := by
  have hG : IsGen (G : ℝ → ℂ) := ⟨G.2.1, G.2.2⟩
  choose F hFs hFeq B hB hBl using fun i : ℕ => closed_ext (closed_oppProf hG i l)
  refine inner_psiVecO_of_ae l s ν (H := F) (fun i => (hFs i).contDiffOn.of_le (by norm_cast))
    (fun i => (hFs i).continuous.continuousOn) (fun i => ⟨B i, hB i, hBl i⟩) ?_ (Real.pi : ℂ)
    (blockE (good_oppProf l s) G) ?_
  · intro i ξ hξ
    have hev : oppProf (G : ℝ → ℂ) i l =ᶠ[nhds ξ] F i := by
      filter_upwards [Ioi_mem_nhds hξ] with x hx
      exact hFeq i x hx
    rw [← hFeq (i + 1) ξ hξ]
    simp only [oppProf]
    exact ladUp_congr _ _ hev
  · have h1 : ((blockE (good_oppProf l s) G : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) : ℝ → ℂ)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] blockSrc (fun G => oppProf G s l) G :=
      MemLp.coeFn_toLp (memLp_blockSrc (good_oppProf l s) hG)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with ξ e1 hξ
    rw [e1, blockSrc, hFeq s ξ hξ]
    push_cast
    ring

/-- **The orthocomplement of the odd opposite-sign images lies in the span of the moment vectors.** -/
theorem orthogonal_range_blockE_le_mom (s l : ℕ) :
    (LinearMap.range (blockE (good_oppProf l s)))ᗮ ≤ momSpan s l := by
  intro f hf
  have hf' : ∀ G : smoothCS, inner ℂ (blockE (good_oppProf l s) G) f = 0 := fun G =>
    (Submodule.mem_orthogonal _ _).1 hf _ (LinearMap.mem_range_self _ G)
  set ι := posE with hι
  set Λ : testPos →ₗ[ℂ] ℂ := (innerₛₗ ℂ f).comp ι with hΛ
  set μ : DiscIdx l s → testPos →ₗ[ℂ] ℂ := fun i => (innerₛₗ ℂ (momVec s l i)).comp ι with hμ
  have hinv : ContDiffOn ℝ ∞ (fun ξ => (((Real.pi * Real.sqrt (Real.sinh ξ))⁻¹ : ℝ) : ℂ)) (Ioi 0) := by
    have hsq : ContDiffOn ℝ ∞ (fun ξ => Real.sqrt (Real.sinh ξ)) (Ioi 0) :=
      Real.contDiff_sinh.contDiffOn.sqrt fun x hx => (Real.sinh_pos_iff.2 hx).ne'
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_const.mul hsq).inv fun x hx => ?_)
    exact mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hx)).ne'
  -- `Λ` vanishes on the common kernel of the `μ i`
  have hker : ⨅ i, LinearMap.ker (μ i) ≤ LinearMap.ker Λ := by
    intro K hK
    rw [Submodule.mem_iInf] at hK
    have hμK : ∀ i, inner ℂ (momVec s l i) (ι K) = 0 := fun i => hK i
    set H : ℝ → ℂ := fun x => (K : ℝ → ℂ) x * (((Real.pi * Real.sqrt (Real.sinh x))⁻¹ : ℝ) : ℂ) with hH
    have hKs : ContDiff ℝ ∞ (K : ℝ → ℂ) := K.1.2.1
    have hKsub : tsupport (K : ℝ → ℂ) ⊆ Ioi 0 := K.2
    have hHs : ContDiff ℝ ∞ H := contDiff_mul_of_tsupport_subset isOpen_Ioi hKs hKsub hinv
    have hHsupp : tsupport H ⊆ tsupport (K : ℝ → ℂ) :=
      closure_mono (Function.support_mul_subset_left _ _)
    have hHc : HasCompactSupport H := K.1.2.2.mono' ((subset_tsupport _).trans hHsupp)
    -- the moments of `H`
    have hmom : ∀ i : ℕ, s ≤ i + l → i < s →
        ∫ ξ in Ioi (0 : ℝ), H ξ * ((oppMom s l i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) = 0 := by
      intro i hli hil
      have h0 := hμK ⟨⟨i, hil⟩, hli⟩
      rw [MeasureTheory.L2.inner_def] at h0
      have h1 : (momVec s l ⟨⟨i, hil⟩, hli⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] momSrc s l i :=
        MemLp.coeFn_toLp (memLp_momSrc s l i hli hil)
      have h2 : (ι K : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] (K : ℝ → ℂ) :=
        MemLp.coeFn_toLp (memLp_restrict_Ioi_zero K.1)
      have e : ∫ ξ in Ioi (0 : ℝ), H ξ * ((oppMom s l i ξ : ℝ) : ℂ) * (Real.sinh ξ : ℂ) =
          (((Real.pi : ℝ) : ℂ))⁻¹ * ∫ a in Ioi (0 : ℝ),
            inner ℂ ((momVec s l ⟨⟨i, hil⟩, hli⟩ : ℝ → ℂ) a) ((ι K : ℝ → ℂ) a) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioi] with ξ e1 e2 hξ
        rw [e1, e2, momSrc, phiSrc, RCLike.inner_apply', hH, oppMom]
        have hs : 0 < Real.sinh ξ := Real.sinh_pos_iff.2 hξ
        have hsq : 0 < Real.sqrt (Real.sinh ξ) := Real.sqrt_pos.2 hs
        have hss := Real.mul_self_sqrt hs.le
        have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hsqC : ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
        have hssC : ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) * ((Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) =
            ((Real.sinh ξ : ℝ) : ℂ) := by exact_mod_cast hss
        have hcC : (((2 * Real.cosh (ξ / 2)) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (2 * Real.cosh (ξ / 2)) ≠ 0)
        simp only [map_mul, Complex.conj_ofReal]
        rw [← hssC]
        push_cast
        field_simp
      rw [e, h0, mul_zero]
    obtain ⟨G, hGg, hG⟩ := exists_oppProf_eq s l hHs hHc (hHsupp.trans hKsub) hmom
    have heq : ι K = blockE (good_oppProf l s) ⟨G, hGg.1, hGg.2⟩ := by
      refine Lp.ext ?_
      have h2 : (ι K : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] (K : ℝ → ℂ) :=
        MemLp.coeFn_toLp (memLp_restrict_Ioi_zero K.1)
      have h3 : (blockE (good_oppProf l s) ⟨G, hGg.1, hGg.2⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          blockSrc (fun G => oppProf G s l) G := MemLp.coeFn_toLp (memLp_blockSrc (good_oppProf l s) hGg)
      filter_upwards [h2, h3, ae_restrict_mem measurableSet_Ioi] with ξ e2 e3 hξ
      rw [e2, e3, blockSrc, hG ξ hξ]
      simp only [hH]
      have hsq : 0 < Real.sqrt (Real.sinh ξ) := Real.sqrt_pos.2 (Real.sinh_pos_iff.2 hξ)
      have hne : ((Real.pi * Real.sqrt (Real.sinh ξ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos Real.pi_pos hsq).ne'
      rw [Complex.ofReal_inv]
      field_simp
    show inner ℂ f (ι K) = 0
    rw [heq, ← inner_conj_symm, hf' _, map_zero]
  -- so `Λ` is a combination of the `μ i`
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (mem_span_of_iInf_ker_le_ker (ι := DiscIdx l s) (𝕜 := ℂ) (E := testPos) (L := μ) (K := Λ)
      (by exact hker))
  set w := ∑ i, (starRingEnd ℂ) (c i) • momVec s l i with hw
  have hwW : w ∈ momSpan s l :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- `f - w` is orthogonal to every test function
  have horth : ∀ K : testPos, inner ℂ (f - w) (ι K) = 0 := by
    intro K
    have hΛK : Λ K = ∑ i, c i * inner ℂ (momVec s l i) (ι K) := by
      rw [← hc]; simp [hμ]
    rw [inner_sub_left, hw, sum_inner]
    simp only [inner_smul_left, Complex.conj_conj]
    rw [← hΛK]
    show inner ℂ f (ι K) - Λ K = 0
    exact sub_self _
  have hg0 : f - w = 0 := by
    set g := f - w with hg
    have hgl : LocallyIntegrableOn (fun x => (starRingEnd ℂ) ((g : ℝ → ℂ) x)) (Ioi 0) :=
      locallyIntegrableOn_conj (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp g).locallyIntegrable (by norm_num)))
    have key := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hgl ?_
    · refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
      filter_upwards [key] with x hx hxpos
      have := hx hxpos
      simpa using congrArg (starRingEnd ℂ) this
    intro r hr hrc hrsub
    have hrC : (fun x => ((r x : ℝ) : ℂ)) ∈ smoothCS :=
      ⟨Complex.ofRealCLM.contDiff.comp hr, by
        simpa [HasCompactSupport, tsupport, Function.support] using hrc⟩
    have hrT : (⟨_, hrC⟩ : smoothCS) ∈ testPos := by
      show tsupport (fun x => ((r x : ℝ) : ℂ)) ⊆ Ioi 0
      simpa [tsupport, Function.support] using hrsub
    have h0 := horth ⟨⟨_, hrC⟩, hrT⟩
    rw [MeasureTheory.L2.inner_def] at h0
    have h2 : (ι ⟨⟨_, hrC⟩, hrT⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => ((r x : ℝ) : ℂ) :=
      MemLp.coeFn_toLp (memLp_restrict_Ioi_zero ⟨_, hrC⟩)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx => by
      have : x ∉ tsupport r := fun h => hx (hrsub h)
      simp [image_eq_zero_of_notMem_tsupport this]]
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx, RCLike.inner_apply', Complex.real_smul, mul_comm]
  have : f = w := sub_eq_zero.mp hg0
  rw [this]
  exact hwW

instance momSpan_finiteDimensional (s l : ℕ) : FiniteDimensional ℂ (momSpan s l) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem finrank_discSpanO (s l : ℕ) : Module.finrank ℂ (discSpanO s l) = min l s := by
  have hli : LinearIndependent ℂ (psiUnitO s l) := (psiUnitO_orthonormal s l).linearIndependent
  rw [← span_psiUnitO_eq s l, finrank_span_eq_card hli]
  simp [Fintype.card_fin]

/-- **The discrete span of the odd opposite-sign block is the span of its moment vectors.** -/
theorem momSpan_eq_discSpanO (s l : ℕ) : momSpan s l = discSpanO l s := by
  have hdisc : discSpanO l s ≤ (LinearMap.range (blockE (good_oppProf l s)))ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨G, rfl⟩ := hu
    rw [← inner_conj_symm, inner_psiVecO_blockE, map_zero]
  have hle : discSpanO l s ≤ momSpan s l := hdisc.trans (orthogonal_range_blockE_le_mom s l)
  have hcard : Module.finrank ℂ (momSpan s l) ≤ min s l := by
    calc Module.finrank ℂ (momSpan s l) ≤ Fintype.card (DiscIdx l s) := finrank_range_le_card _
      _ ≤ min s l := card_discIdx_le l s
  have hdim : Module.finrank ℂ (momSpan s l) ≤ Module.finrank ℂ (discSpanO l s) := by
    rw [finrank_discSpanO]; exact hcard
  exact (Submodule.eq_of_le_of_finrank_le hle hdim).symm

/-- **The orthocomplement of the odd opposite-sign images is the discrete part**: a vector of `L²(0, ∞)` orthogonal to
every `blockE G` lies in the span of the profiles of the odd discrete series `D_{2ν+1}`, `1 ≤ ν ≤ min(s, l)`. -/
theorem orthogonal_range_blockE_le (s l : ℕ) :
    (LinearMap.range (blockE (good_oppProf l s)))ᗮ ≤ discSpanO l s :=
  (momSpan_eq_discSpanO s l) ▸ orthogonal_range_blockE_le_mom s l

end Lightlike.Lorentz.SL2ROddPlancherel
