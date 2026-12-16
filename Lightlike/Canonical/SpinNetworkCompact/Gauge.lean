import Lightlike.Canonical.SpinNetworkCompact.Complete

/-!
# Spin networks for a compact group: the gauge average is the projection onto the gauge-invariant functions

The gauge action `g ↦ gauge g` on `L²(G^E)` is strongly continuous (`continuous_gauge`), so the gauge average
`gaugeAvg f = ∫_{G^V} gauge g f dg` is defined; by right invariance of the Haar measure it is gauge invariant, and
it is the orthogonal projection onto the closed subspace `gaugeInv` (`gaugeAvg_eq_starProjection`).
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

section Pure

variable {G : Type*} [Group G] {V E : Type} (src tgt : E → V)

lemma act_act_inv (g : V → G) (h : E → G) : act src tgt g (act src tgt g⁻¹ h) = h := by
  funext e
  simp [act, mul_assoc]

/-- `act g ∘ act h = act (g h)`. -/
lemma act_act (g h : V → G) (x : E → G) : act src tgt g (act src tgt h x) = act src tgt (g * h) x := by
  funext e
  simp only [act, Pi.mul_apply, mul_inv_rev]
  group

end Pure

section Top

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V E : Type} (src tgt : E → V)

lemma continuous_act (g : V → G) : Continuous (act src tgt g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

/-- The gauge action is jointly continuous in the gauge transformation and the holonomies. -/
lemma continuous_act_uncurry :
    Continuous fun p : (V → G) × (E → G) => act src tgt p.1 p.2 :=
  continuous_pi fun e => (((continuous_apply (src e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul ((continuous_apply (tgt e)).comp continuous_fst).inv

end Top

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ]

variable {V E : Type} [Fintype E] (src tgt : E → V)

omit [SecondCountableTopology G] in
lemma gauge_ae (g : V → G) (f : Lp ℂ 2 (haarPi μ E)) :
    gauge μ src tgt g f =ᵐ[haarPi μ E] f ∘ act src tgt g :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_act μ src tgt g)

/-- `gauge g` on a continuous class is the class of the composite. -/
lemma gauge_toLp (g : V → G) (a : C(E → G, ℂ)) :
    gauge μ src tgt g (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ a) =
      ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ (a.comp ⟨act src tgt g, continuous_act src tgt g⟩) := by
  refine Lp.ext ?_
  have h2 := (measurePreserving_act μ src tgt g).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarPi μ E) (𝕜 := ℂ) a)
  filter_upwards [gauge_ae μ src tgt g (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ a), h2,
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := haarPi μ E) (𝕜 := ℂ)
      (a.comp ⟨act src tgt g, continuous_act src tgt g⟩)] with x hx1 hx2 hx3
  rw [hx3]
  exact hx1.trans hx2

/-- For a continuous function `a`, `g ↦ gauge g a` is continuous into `L²`. -/
lemma continuous_gauge_toLp (a : C(E → G, ℂ)) :
    Continuous fun g : V → G => gauge μ src tgt g (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ a) := by
  simp_rw [gauge_toLp]
  have hc : Continuous fun g : V → G => a.comp ⟨act src tgt g, continuous_act src tgt g⟩ := by
    have := (ContinuousMap.curry (⟨fun p : (V → G) × (E → G) => a (act src tgt p.1 p.2),
      a.continuous.comp (continuous_act_uncurry src tgt)⟩ : C((V → G) × (E → G), ℂ))).continuous
    convert this using 1
    funext g; ext x; rfl
  exact (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ).continuous.comp hc

/-- **The gauge action is strongly continuous**: `g ↦ gauge g f` is continuous into `L²` for every `f`. -/
theorem continuous_gauge (f : Lp ℂ 2 (haarPi μ E)) :
    Continuous fun g : V → G => gauge μ src tgt g f := by
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) (μ := haarPi μ E) (by norm_num)
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha⟩ := hd.exists_dist_lt f (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.tendsto_nhds.1 ((continuous_gauge_toLp μ src tgt a).tendsto g₀) (ε / 3)
    (by positivity)] with g hg
  set a' := ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ a
  calc dist (gauge μ src tgt g f) (gauge μ src tgt g₀ f)
      ≤ dist (gauge μ src tgt g f) (gauge μ src tgt g a') + dist (gauge μ src tgt g a') (gauge μ src tgt g₀ a') +
          dist (gauge μ src tgt g₀ a') (gauge μ src tgt g₀ f) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [(gauge μ src tgt g).dist_map, (gauge μ src tgt g₀).dist_map, dist_comm a' f]
        gcongr
    _ = ε := by ring

omit [SecondCountableTopology G] in
lemma mem_gaugeInv {f : Lp ℂ 2 (haarPi μ E)} :
    f ∈ gaugeInv μ src tgt ↔ ∀ g : V → G, gauge μ src tgt g f = f := Iff.rfl

omit [SecondCountableTopology G] in
/-- The gauge-invariant subspace is closed. -/
lemma isClosed_gaugeInv : IsClosed (gaugeInv μ src tgt : Set (Lp ℂ 2 (haarPi μ E))) := by
  have : (gaugeInv μ src tgt : Set (Lp ℂ 2 (haarPi μ E))) =
      ⋂ g : V → G, {f | gauge μ src tgt g f = f} := by
    ext f; simp [mem_gaugeInv]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (gauge μ src tgt g).continuous continuous_id

instance : CompleteSpace (gaugeInv μ src tgt) := (isClosed_gaugeInv μ src tgt).completeSpace_coe

omit [SecondCountableTopology G] in
/-- `gauge h ∘ gauge g = gauge (g h)`. -/
lemma gauge_gauge (g h : V → G) (f : Lp ℂ 2 (haarPi μ E)) :
    gauge μ src tgt h (gauge μ src tgt g f) = gauge μ src tgt (g * h) f := by
  refine Lp.ext ?_
  have h1 := gauge_ae μ src tgt h (gauge μ src tgt g f)
  have h2 := (measurePreserving_act μ src tgt h).quasiMeasurePreserving.ae_eq_comp (gauge_ae μ src tgt g f)
  have h3 := gauge_ae μ src tgt (g * h) f
  filter_upwards [h1, h2, h3] with x e1 e2 e3
  rw [e1, e3]
  simp only [Function.comp_apply] at e2 ⊢
  rw [e2, act_act]

variable [Fintype V]

/-- The integrand of the gauge average is integrable. -/
lemma integrable_gauge (f : Lp ℂ 2 (haarPi μ E)) :
    Integrable (fun g : V → G => gauge μ src tgt g f) (haarPi μ V) :=
  (continuous_gauge μ src tgt f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The gauge average** `P f = ∫_{G^V} gauge(g) f dg`, against the product Haar measure. -/
def gaugeAvg (f : Lp ℂ 2 (haarPi μ E)) : Lp ℂ 2 (haarPi μ E) := ∫ g, gauge μ src tgt g f ∂(haarPi μ V)

omit [SecondCountableTopology G] in
/-- The gauge average of a function is gauge invariant (right invariance of the Haar measure). -/
lemma gaugeAvg_mem_gaugeInv (f : Lp ℂ 2 (haarPi μ E)) : gaugeAvg μ src tgt f ∈ gaugeInv μ src tgt := by
  intro h
  unfold gaugeAvg
  rw [← (gauge μ src tgt h).integral_comp_comm]
  simp_rw [gauge_gauge]
  unfold haarPi
  exact integral_mul_right_eq_self (fun g => gauge μ src tgt g f) h

/-- The gauge average of a function orthogonal to the gauge-invariant ones is orthogonal to them. -/
lemma gaugeAvg_mem_orthogonal {r : Lp ℂ 2 (haarPi μ E)} (hr : r ∈ (gaugeInv μ src tgt)ᗮ) :
    gaugeAvg μ src tgt r ∈ (gaugeInv μ src tgt)ᗮ := by
  intro w hw
  unfold gaugeAvg
  rw [← integral_inner (integrable_gauge μ src tgt r) w]
  have : ∀ g : V → G, inner ℂ w (gauge μ src tgt g r) = 0 := fun g => by
    rw [← hw g, LinearIsometry.inner_map_map]
    exact hr w hw
  simp [this]

/-- **The gauge average is the orthogonal projection onto the gauge-invariant functions.** -/
theorem gaugeAvg_eq_starProjection (f : Lp ℂ 2 (haarPi μ E)) :
    gaugeAvg μ src tgt f = (gaugeInv μ src tgt).starProjection f := by
  set K := gaugeInv μ src tgt
  set q := K.starProjection f
  have hq : q ∈ K := K.starProjection_apply_mem f
  have hr : f - q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
  have hsplit : f = q + (f - q) := by abel
  have hq' : gaugeAvg μ src tgt q = q := by
    unfold gaugeAvg
    simp_rw [show ∀ g : V → G, gauge μ src tgt g q = q from fun g => hq g]
    simp
  have hr' : gaugeAvg μ src tgt (f - q) = 0 := by
    have h1 := gaugeAvg_mem_gaugeInv μ src tgt (f - q)
    have h2 := gaugeAvg_mem_orthogonal μ src tgt hr
    exact (Submodule.mem_bot ℂ).1 (K.inf_orthogonal_eq_bot ▸ ⟨h1, h2⟩)
  have hadd : gaugeAvg μ src tgt f = gaugeAvg μ src tgt q + gaugeAvg μ src tgt (f - q) := by
    unfold gaugeAvg
    rw [← integral_add (integrable_gauge μ src tgt q) (integrable_gauge μ src tgt (f - q))]
    congr 1
    funext g
    rw [← map_add, ← hsplit]
  rw [hadd, hq', hr', add_zero]

end

end Lightlike.Canonical.SpinNetworkCompact
