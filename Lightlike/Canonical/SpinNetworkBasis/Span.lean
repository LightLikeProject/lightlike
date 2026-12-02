import Lightlike.Canonical.SpinNetworkBasis.GaugeSpan

/-!
# Spin networks span the gauge-invariant functions

For a finite directed graph, vertices `V`, edges `E`, source and target maps `src tgt : E → V` (loops, multiple
edges and isolated vertices allowed), and the gauge action `gauge g` of `g : V → SU(2)` on `L²(SU(2)^E)`:

* **The gauge average is the orthogonal projection onto the gauge-invariant functions**
  (`gaugeAvg_eq_starProjection`): `P f = ∫_{SU(2)^V} gauge(g) f dg` (Bochner integral against the product Haar
  measure) is the orthogonal projection of `f` onto `gaugeInv`. The integrand is continuous in `g`
  (`continuous_gauge`: first for continuous `f`, then by density and because each `gauge g` is an isometry).
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkBasis

open Lightlike Lightlike.Spin4 Lightlike.HarmonicAnalysis

noncomputable section

variable {V E : Type} [Fintype E] (src tgt : E → V)

/-! ## The gauge average -/

omit [Fintype E] in
/-- The gauge action is jointly continuous in the gauge transformation and the holonomies. -/
lemma continuous_act_uncurry :
    Continuous fun p : (V → SU2) × (E → SU2) => act src tgt p.1 p.2 :=
  continuous_pi fun e => (((continuous_apply (src e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul ((continuous_apply (tgt e)).comp continuous_fst).inv

/-- For a continuous function `a`, `g ↦ gauge g a` is continuous into `L²`. -/
lemma continuous_gauge_toLp (a : C(E → SU2, ℂ)) :
    Continuous fun g : V → SU2 => gauge src tgt g (ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ a) := by
  simp_rw [gauge_toLp]
  have hc : Continuous fun g : V → SU2 => a.comp ⟨act src tgt g, continuous_act src tgt g⟩ := by
    have := (ContinuousMap.curry (⟨fun p : (V → SU2) × (E → SU2) => a (act src tgt p.1 p.2),
      a.continuous.comp (continuous_act_uncurry src tgt)⟩ : C((V → SU2) × (E → SU2), ℂ))).continuous
    convert this using 1
    funext g; ext x; rfl
  exact (ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ).continuous.comp hc

/-- **The gauge action is strongly continuous**: `g ↦ gauge g f` is continuous into `L²` for every `f`. -/
theorem continuous_gauge (f : Lp ℂ 2 (haarPi E)) : Continuous fun g : V → SU2 => gauge src tgt g f := by
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) (μ := haarPi E) (by norm_num)
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha⟩ := hd.exists_dist_lt f (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.tendsto_nhds.1 ((continuous_gauge_toLp src tgt a).tendsto g₀) (ε / 3) (by positivity)]
    with g hg
  set a' := ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ a
  calc dist (gauge src tgt g f) (gauge src tgt g₀ f)
      ≤ dist (gauge src tgt g f) (gauge src tgt g a') + dist (gauge src tgt g a') (gauge src tgt g₀ a') +
          dist (gauge src tgt g₀ a') (gauge src tgt g₀ f) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [(gauge src tgt g).dist_map, (gauge src tgt g₀).dist_map, dist_comm a' f]
        gcongr
    _ = ε := by ring

/-- The gauge-invariant subspace is closed. -/
lemma isClosed_gaugeInv : IsClosed (gaugeInv src tgt : Set (Lp ℂ 2 (haarPi E))) := by
  have : (gaugeInv src tgt : Set (Lp ℂ 2 (haarPi E))) = ⋂ g : V → SU2, {f | gauge src tgt g f = f} := by
    ext f; simp [mem_gaugeInv]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (gauge src tgt g).continuous continuous_id

instance : CompleteSpace (gaugeInv src tgt) := (isClosed_gaugeInv src tgt).completeSpace_coe

omit [Fintype E] in
/-- `act g ∘ act h = act (g h)`. -/
lemma act_act (g h : V → SU2) (x : E → SU2) : act src tgt g (act src tgt h x) = act src tgt (g * h) x := by
  funext e
  simp only [act, Pi.mul_apply, mul_inv_rev]
  group

/-- `gauge h ∘ gauge g = gauge (g h)`. -/
lemma gauge_gauge (g h : V → SU2) (f : Lp ℂ 2 (haarPi E)) :
    gauge src tgt h (gauge src tgt g f) = gauge src tgt (g * h) f := by
  refine Lp.ext ?_
  have h1 := gauge_ae src tgt h (gauge src tgt g f)
  have h2 := (measurePreserving_act src tgt h).quasiMeasurePreserving.ae_eq_comp (gauge_ae src tgt g f)
  have h3 := gauge_ae src tgt (g * h) f
  filter_upwards [h1, h2, h3] with x e1 e2 e3
  rw [e1, e3]
  simp only [Function.comp_apply] at e2 ⊢
  rw [e2, act_act]

variable [Fintype V]

/-- The product Haar measure on `SU(2)^V` is right invariant. -/
instance haarPi_isMulRightInvariant : (haarPi V).IsMulRightInvariant := by
  unfold haarPi; infer_instance

/-- The integrand of the gauge average is integrable. -/
lemma integrable_gauge (f : Lp ℂ 2 (haarPi E)) :
    Integrable (fun g : V → SU2 => gauge src tgt g f) (haarPi V) :=
  (continuous_gauge src tgt f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The gauge average** `P f = ∫_{SU(2)^V} gauge(g) f dg`, against the product Haar measure. -/
def gaugeAvg (f : Lp ℂ 2 (haarPi E)) : Lp ℂ 2 (haarPi E) := ∫ g, gauge src tgt g f ∂(haarPi V)

/-- The gauge average of a function is gauge invariant (right invariance of the Haar measure). -/
lemma gaugeAvg_mem_gaugeInv (f : Lp ℂ 2 (haarPi E)) : gaugeAvg src tgt f ∈ gaugeInv src tgt := by
  intro h
  unfold gaugeAvg
  rw [← (gauge src tgt h).integral_comp_comm]
  simp_rw [gauge_gauge]
  exact integral_mul_right_eq_self (fun g => gauge src tgt g f) h

/-- The gauge average of a function orthogonal to the gauge-invariant ones is orthogonal to them. -/
lemma gaugeAvg_mem_orthogonal {r : Lp ℂ 2 (haarPi E)} (hr : r ∈ (gaugeInv src tgt)ᗮ) :
    gaugeAvg src tgt r ∈ (gaugeInv src tgt)ᗮ := by
  intro w hw
  unfold gaugeAvg
  rw [← integral_inner (integrable_gauge src tgt r) w]
  have : ∀ g : V → SU2, inner ℂ w (gauge src tgt g r) = 0 := fun g => by
    rw [← hw g, LinearIsometry.inner_map_map]
    exact hr w hw
  simp [this]

/-- **The gauge average is the orthogonal projection onto the gauge-invariant functions** (for every finite
directed graph). -/
theorem gaugeAvg_eq_starProjection (f : Lp ℂ 2 (haarPi E)) :
    gaugeAvg src tgt f = (gaugeInv src tgt).starProjection f := by
  set K := gaugeInv src tgt
  set q := K.starProjection f
  have hq : q ∈ K := K.starProjection_apply_mem f
  have hr : f - q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
  have hsplit : f = q + (f - q) := by abel
  have hq' : gaugeAvg src tgt q = q := by
    unfold gaugeAvg
    simp_rw [show ∀ g : V → SU2, gauge src tgt g q = q from fun g => hq g]
    simp
  have hr' : gaugeAvg src tgt (f - q) = 0 := by
    have h1 := gaugeAvg_mem_gaugeInv src tgt (f - q)
    have h2 := gaugeAvg_mem_orthogonal src tgt hr
    exact (Submodule.mem_bot ℂ).1 (K.inf_orthogonal_eq_bot ▸ ⟨h1, h2⟩)
  have hadd : gaugeAvg src tgt f = gaugeAvg src tgt q + gaugeAvg src tgt (f - q) := by
    unfold gaugeAvg
    rw [← integral_add (integrable_gauge src tgt q) (integrable_gauge src tgt (f - q))]
    congr 1
    funext g
    rw [← map_add, ← hsplit]
  rw [hadd, hq', hr', add_zero]

end

end Lightlike.Canonical.SpinNetworkBasis
