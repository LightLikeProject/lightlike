import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.BiInvariant
import Lightlike.Lorentz.SL2RPlancherel.HaarTorusIntegral

/-!
# `K`-biinvariant classes in `L²(SL(2,ℝ))` are exactly the lifts of `L²(1, ∞)`

A class `f ∈ L²(SL(2,ℝ))` is `K`-biinvariant (`IsKBiInvariant`) when `f(k_α g k_θ) = f(g)` almost
everywhere, for every `α, θ`. The lifts `biLift F = (2π)⁻¹ F ∘ v` are `K`-biinvariant
(`isKBiInvariant_biLift`); conversely every `K`-biinvariant class is a lift (`exists_biLift_eq`),
so the range of `biLift` is the space of `K`-biinvariant classes (`range_biLift`).

The converse averages over the torus `K × K`. By Fubini, for almost every `g`, `f(k_a g k_b) = f(g)`
for almost every `(a, b) ∈ (0, 2π]²`, so `f(g) = (4π²)⁻¹ ∫∫ f(k_a g k_b) da db`; for
`g = k_α a_ξ k_θ` this torus average is the profile `Φ(ξ) = ∫∫ f(k_a a_ξ k_b) da db`, independent of
`(α, θ)` by the periodicity of `k`. Hence `f = (4π²)⁻¹ Φ(arcosh v)` almost everywhere, and
`F = (2π)(4π²)⁻¹ Φ ∘ arcosh` is the preimage. Milestone HA3.

## Main results

* `IsKBiInvariant`: almost-everywhere `K`-biinvariance of a class in `L²(SL(2,ℝ))`.
* `isKBiInvariant_biLift`: the lifts are `K`-biinvariant.
* `exists_biLift_eq`: every `K`-biinvariant class is `biLift F` for some `F ∈ L²(1, ∞)`.
* `range_biLift`: `{f | IsKBiInvariant f} = Set.range biLift`.
-/

open MeasureTheory Set Lightlike.Lorentz.SL2R
open scoped ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- A class `f ∈ L²(SL(2,ℝ))` is `K`-biinvariant: for all `α, θ`, `f(k_α g k_θ) = f(g)` for almost
every `g`. -/
def IsKBiInvariant (f : Lp ℂ 2 haarR) : Prop :=
  ∀ α θ : ℝ, ∀ᵐ g ∂haarR, f (rot α * g * rot θ) = f g

/-- The map `g ↦ k_α g k_θ` preserves the Haar measure of `SL(2,ℝ)`. -/
lemma measurePreserving_rot_mul_mul_rot (α θ : ℝ) :
    MeasurePreserving (fun g : SL2R => rot α * g * rot θ) haarR haarR :=
  (measurePreserving_mul_right haarR (rot θ)).comp (measurePreserving_mul_left haarR (rot α))

/-- **The lifts are `K`-biinvariant**: `biLift F = (2π)⁻¹ F ∘ v` is a `K`-biinvariant class. -/
theorem isKBiInvariant_biLift (F : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ)))) :
    IsKBiInvariant (biLift F) := by
  intro α θ
  have h1 : ∀ᵐ g ∂haarR, biLift F (rot α * g * rot θ) =
      ((2 * Real.pi : ℂ))⁻¹ • F (coshRadius (rot α * g * rot θ)) :=
    (measurePreserving_rot_mul_mul_rot α θ).quasiMeasurePreserving.ae (coeFn_biLift F)
  filter_upwards [h1, coeFn_biLift F] with g h1 h2
  rw [h1, h2, coshRadius_rot_mul_mul_rot]

/-- Conjugating a polar point `k_α a_ξ k_θ` by the rotations `k_a`, `k_b` shifts the angles:
`k_a (k_α a_ξ k_θ) k_b = k_{a+α} a_ξ k_{θ+b}`. -/
lemma rot_mul_polarMap_mul_rot (a b : ℝ) (p : ℝ × (ℝ × ℝ)) :
    rot a * polarMap p * rot b = polarMap (p.1, (a + p.2.1, p.2.2 + b)) := by
  simp only [polarMap, rot_add, mul_assoc]

/-- The integral over a period `(0, 2π]` of a `2π`-periodic function does not depend on a shift of
the variable. -/
lemma setIntegral_Ioc_add_of_periodic {f : ℝ → ℂ} (hf : Function.Periodic f (2 * Real.pi))
    (c : ℝ) : ∫ x in Ioc 0 (2 * Real.pi), f (x + c) = ∫ x in Ioc 0 (2 * Real.pi), f x := by
  have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le h2, ← intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_comp_add_right, zero_add]
  have := hf.intervalIntegral_add_eq c 0
  rw [zero_add] at this
  rw [add_comm (2 * Real.pi) c, this]

/-- The torus average of a function periodic in both variables is unchanged by shifting both
variables: `∫_0^{2π} ∫_0^{2π} h(a + α, θ + b) db da = ∫_0^{2π} ∫_0^{2π} h(a, b) db da`. -/
lemma setIntegral_torus_add_of_periodic {h : ℝ → ℝ → ℂ}
    (h1 : ∀ a b, h (a + 2 * Real.pi) b = h a b) (h2 : ∀ a b, h a (b + 2 * Real.pi) = h a b)
    (α θ : ℝ) :
    ∫ a in Ioc 0 (2 * Real.pi), ∫ b in Ioc 0 (2 * Real.pi), h (a + α) (θ + b) =
      ∫ a in Ioc 0 (2 * Real.pi), ∫ b in Ioc 0 (2 * Real.pi), h a b := by
  have hin : ∀ a, ∫ b in Ioc 0 (2 * Real.pi), h a (θ + b) =
      ∫ b in Ioc 0 (2 * Real.pi), h a b := fun a => by
    simp_rw [add_comm θ]
    exact setIntegral_Ioc_add_of_periodic (f := h a) (fun b => h2 a b) θ
  simp_rw [hin]
  exact setIntegral_Ioc_add_of_periodic (f := fun a => ∫ b in Ioc 0 (2 * Real.pi), h a b)
    (fun a => by simp only [h1]) α

/-- `k_{a + 2π} = k_a`, in the polar map. -/
lemma polarMap_add_two_pi_left (ξ a b : ℝ) :
    polarMap (ξ, (a + 2 * Real.pi, b)) = polarMap (ξ, (a, b)) := by
  have h := rot_periodic a
  simp only [polarMap, h]

/-- `k_{b + 2π} = k_b`, in the polar map. -/
lemma polarMap_add_two_pi_right (ξ a b : ℝ) :
    polarMap (ξ, (a, b + 2 * Real.pi)) = polarMap (ξ, (a, b)) := by
  have h := rot_periodic b
  simp only [polarMap, h]

/-- The torus average `∫_0^{2π} ∫_0^{2π} f(k_a g k_b) db da` of `f` along the `K × K`-orbit of
`g`. -/
def torusAvg (f : SL2R → ℂ) (g : SL2R) : ℂ :=
  ∫ a in Ioc 0 (2 * Real.pi), ∫ b in Ioc 0 (2 * Real.pi), f (rot a * g * rot b)

/-- The torus average at the polar point `k_α a_ξ k_θ` is the profile
`Φ(ξ) = ∫_0^{2π} ∫_0^{2π} f(k_a a_ξ k_b) db da`, independent of `(α, θ)`. -/
lemma torusAvg_polarMap (f : SL2R → ℂ) (ξ α θ : ℝ) :
    torusAvg f (polarMap (ξ, (α, θ))) =
      ∫ a in Ioc 0 (2 * Real.pi), ∫ b in Ioc 0 (2 * Real.pi), f (polarMap (ξ, (a, b))) := by
  have e : ∀ a b : ℝ, f (rot a * polarMap (ξ, (α, θ)) * rot b) =
      f (polarMap (ξ, (a + α, θ + b))) := fun a b => by
    rw [rot_mul_polarMap_mul_rot]
  simp only [torusAvg, e]
  exact setIntegral_torus_add_of_periodic (h := fun a b => f (polarMap (ξ, (a, b))))
    (fun a b => by simp only [polarMap_add_two_pi_left])
    (fun a b => by simp only [polarMap_add_two_pi_right]) α θ

/-- **Torus averaging of a `K`-biinvariant function**: if `f(k_α g k_θ) = f(g)` almost everywhere
for all `α, θ`, then for almost every `g` the torus average of `f` along `g` is `(2π)² f(g)`. -/
lemma ae_torusAvg_eq {f : SL2R → ℂ} (hfm : StronglyMeasurable f)
    (hf : ∀ α θ : ℝ, ∀ᵐ g ∂haarR, f (rot α * g * rot θ) = f g) :
    ∀ᵐ g ∂haarR, torusAvg f g = ((2 * Real.pi) * (2 * Real.pi) : ℝ) • f g := by
  have hcont : Continuous fun x : SL2R × (ℝ × ℝ) => rot x.2.1 * x.1 * rot x.2.2 :=
    ((continuous_rot.comp (continuous_fst.comp continuous_snd)).mul continuous_fst).mul
      (continuous_rot.comp (continuous_snd.comp continuous_snd))
  have hmeas : MeasurableSet
      {x : SL2R × (ℝ × ℝ) | f (rot x.2.1 * x.1 * rot x.2.2) = f x.1} :=
    measurableSet_eq_fun (hfm.measurable.comp hcont.measurable)
      (hfm.measurable.comp measurable_fst)
  have h1 : ∀ᵐ g ∂haarR, ∀ᵐ q ∂((volume.restrict (Ioc 0 (2 * Real.pi))).prod
      (volume.restrict (Ioc 0 (2 * Real.pi)))), f (rot q.1 * g * rot q.2) = f g :=
    (Measure.ae_ae_comm (p := fun g (q : ℝ × ℝ) => f (rot q.1 * g * rot q.2) = f g) hmeas).2
      (ae_of_all _ fun q => hf q.1 q.2)
  filter_upwards [h1] with g hg
  have hcg : Continuous fun q : ℝ × ℝ => rot q.1 * g * rot q.2 :=
    ((continuous_rot.comp continuous_fst).mul continuous_const).mul
      (continuous_rot.comp continuous_snd)
  have hset : MeasurableSet {q : ℝ × ℝ | f (rot q.1 * g * rot q.2) = f g} :=
    measurableSet_eq_fun (hfm.measurable.comp hcg.measurable) measurable_const
  rw [Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × ℝ => f (rot q.1 * g * rot q.2) = f g) hset]
    at hg
  have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hin : ∀ᵐ a ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      ∫ b in Ioc 0 (2 * Real.pi), f (rot a * g * rot b) = (2 * Real.pi) • f g := by
    filter_upwards [hg] with a ha
    rw [integral_congr_ae ha, setIntegral_const, Real.volume_real_Ioc_of_le h2, sub_zero]
  rw [torusAvg, integral_congr_ae hin, setIntegral_const, Real.volume_real_Ioc_of_le h2,
    sub_zero, smul_smul]

/-- `arcosh` is measurable. -/
lemma measurable_arcosh : Measurable Real.arcosh := by
  unfold Real.arcosh
  fun_prop

/-- The radial profile `ξ ↦ ∫_0^{2π} ∫_0^{2π} f(k_a a_ξ k_b) db da` of a strongly measurable `f`
is strongly measurable. -/
lemma stronglyMeasurable_profile {f : SL2R → ℂ} (hfm : StronglyMeasurable f) :
    StronglyMeasurable fun ξ : ℝ =>
      ∫ a in Ioc 0 (2 * Real.pi), ∫ b in Ioc 0 (2 * Real.pi), f (polarMap (ξ, (a, b))) := by
  have h3 : StronglyMeasurable fun w : (ℝ × ℝ) × ℝ => f (polarMap (w.1.1, (w.1.2, w.2))) :=
    hfm.comp_measurable (continuous_polarMap.measurable.comp (by fun_prop))
  have h1 : StronglyMeasurable fun q : ℝ × ℝ =>
      ∫ b in Ioc 0 (2 * Real.pi), f (polarMap (q.1, (q.2, b))) :=
    h3.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi)))
  exact h1.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi)))

/-- Almost every point of the polar measure has `ξ > 0`. -/
lemma ae_polarMeasure_pos : ∀ᵐ z ∂polarMeasure, 0 < z.1 := by
  have h : ∀ᵐ ξ ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun ξ => ((Real.sinh ξ).toNNReal : ℝ≥0∞)), 0 < ξ :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [polarMeasure, Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
  filter_upwards [h] with ξ hξ
  exact ae_of_all _ fun _ => hξ

/-- **The profile of a `K`-biinvariant function**: a strongly measurable `f` with
`f(k_α g k_θ) = f(g)` almost everywhere for all `α, θ` equals, almost everywhere on `SL(2,ℝ)`,
a measurable function of `arcosh v(g)`, the radial coordinate `ξ` of `g = k_α a_ξ k_θ`. -/
theorem exists_profile {f : SL2R → ℂ} (hfm : StronglyMeasurable f)
    (hf : ∀ α θ : ℝ, ∀ᵐ g ∂haarR, f (rot α * g * rot θ) = f g) :
    ∃ φ : ℝ → ℂ, Measurable φ ∧ ∀ᵐ g ∂haarR, f g = φ (Real.arcosh (coshRadius g)) := by
  have hc : ((2 * Real.pi) * (2 * Real.pi) : ℝ) ≠ 0 := by positivity
  set φ : ℝ → ℂ := fun ξ => (((2 * Real.pi) * (2 * Real.pi) : ℝ)⁻¹) •
    ∫ a in Ioc 0 (2 * Real.pi), ∫ b in Ioc 0 (2 * Real.pi), f (polarMap (ξ, (a, b))) with hφ
  have hφm : Measurable φ :=
    ((stronglyMeasurable_profile hfm).const_smul (((2 * Real.pi) * (2 * Real.pi) : ℝ)⁻¹)).measurable
  refine ⟨φ, hφm, ?_⟩
  have hT : AEMeasurable polarMap polarMeasure := continuous_polarMap.measurable.aemeasurable
  have h1 := ae_torusAvg_eq hfm hf
  rw [haarR_eq_map_polarMeasure] at h1 ⊢
  have h2 := ae_of_ae_map hT h1
  have hset : MeasurableSet {g : SL2R | f g = φ (Real.arcosh (coshRadius g))} :=
    measurableSet_eq_fun hfm.measurable
      (hφm.comp (measurable_arcosh.comp measurable_coshRadius))
  refine (ae_map_iff hT hset).2 ?_
  filter_upwards [h2, ae_polarMeasure_pos] with z hz hpos
  obtain ⟨ξ, α, θ⟩ := z
  have hv : coshRadius (polarMap (ξ, (α, θ))) = Real.cosh ξ := coshRadius_polar α ξ θ
  simp only at hpos
  rw [hv, Real.arcosh_cosh hpos.le]
  simp only [torusAvg_polarMap] at hz
  rw [hφ]
  simp only
  rw [hz, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Every `K`-biinvariant class is a lift**: a `K`-biinvariant `f ∈ L²(SL(2,ℝ))` is
`biLift F = (2π)⁻¹ F ∘ v` for some `F ∈ L²(1, ∞)`. -/
theorem exists_biLift_eq {f : Lp ℂ 2 haarR} (hf : IsKBiInvariant f) :
    ∃ F : Lp ℂ 2 (volume.restrict (Ioi (1 : ℝ))), biLift F = f := by
  obtain ⟨φ, hφ, hae⟩ := exists_profile (Lp.stronglyMeasurable f) hf
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set G : ℝ → ℂ := fun v => (2 * Real.pi : ℂ) * φ (Real.arcosh v) with hG
  have hGm : Measurable G := measurable_const.mul (hφ.comp measurable_arcosh)
  have hGv : (fun g => ((2 * Real.pi : ℂ))⁻¹ • G (coshRadius g)) =ᵐ[haarR] f := by
    filter_upwards [hae] with g hg
    simp only [hG, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ h2π, one_mul, hg]
  have hmem : MemLp (fun g => ((2 * Real.pi : ℂ))⁻¹ • G (coshRadius g)) 2 haarR :=
    (Lp.memLp f).ae_eq hGv.symm
  have hmemG : MemLp (fun g => G (coshRadius g)) 2 haarR := by
    refine (hmem.const_smul ((2 * Real.pi : ℂ))).ae_eq (Filter.Eventually.of_forall fun g => ?_)
    exact smul_inv_smul₀ h2π _
  have hmapped : MemLp G 2 (haarR.map coshRadius) :=
    (memLp_map_measure_iff hGm.aestronglyMeasurable
      measurable_coshRadius.aemeasurable).2 hmemG
  rw [map_coshRadius_haarR] at hmapped
  have h0 : ENNReal.ofReal (4 * Real.pi ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hmemF : MemLp G 2 (volume.restrict (Ioi (1 : ℝ))) :=
    hmapped.of_measure_le_smul (c := (ENNReal.ofReal (4 * Real.pi ^ 2))⁻¹)
      (ENNReal.inv_ne_top.2 h0)
      (by rw [smul_smul, ENNReal.inv_mul_cancel h0 ofReal_four_pi_sq_ne_top, one_smul])
  refine ⟨hmemF.toLp G, Lp.ext ?_⟩
  have hF : ∀ᵐ g ∂haarR, hmemF.toLp G (coshRadius g) = G (coshRadius g) :=
    ae_comp_coshRadius hmemF.coeFn_toLp
  filter_upwards [coeFn_biLift (hmemF.toLp G), hF, hGv] with g h1 h2 h3
  rw [h1, h2, h3]

/-- **The `K`-biinvariant classes are exactly the range of `biLift`.** -/
theorem range_biLift :
    {f : Lp ℂ 2 haarR | IsKBiInvariant f} = Set.range biLift := by
  ext f
  constructor
  · intro hf
    exact exists_biLift_eq hf
  · rintro ⟨F, rfl⟩
    exact isKBiInvariant_biLift F

end Lightlike.Lorentz.SL2RPlancherel
