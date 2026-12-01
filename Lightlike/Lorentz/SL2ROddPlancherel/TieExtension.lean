import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddTieOut

/-!
# A limit in `L²(0, ∞)` of functions that converge pointwise is the pointwise limit; the block outputs are the unique continuous extension

If vectors `u k` of `L²(0, ∞)` converge to `v` and `u k` agrees almost everywhere with a function `G k` that converges
pointwise (almost everywhere) to `Glim`, then `v = Glim` almost everywhere.  It identifies the block output of a function
that is a limit of smooth compactly supported functions with the limit of the matrix coefficients.

For a general `F ∈ L²(SL(2,ℝ))` the operator `π_ν(F) = ∫ F(g) π_ν(g) dg` of a principal series is not defined by an integral, so
the statement for every `F ∈ L²` is that the outputs `tieOutEven F p` and `tieOutOdd F p` are the unique continuous extension to
`L²` of the matrix coefficients of the smooth compactly supported functions (`tieOutEven_unique`, `tieOutOdd_unique`).

Differences from the Plancherel theorem as it is stated for `L²(SL(2,ℝ))`: (1) the matrix coefficients are the transform on the
smooth compactly supported functions and its continuous extension, not an integral for every `F ∈ L²`; (2) the block output equals
the matrix coefficient only up to the unimodular phase, removed in `tieOutEven` and `tieOutOdd`, which has no effect on the norms;
(3) the discrete weight `formalDegree n = (n - 1)/(8π²)` is `(n/2 - 1/2)/(4π²)`, with `n/2` the half weight.
-/

open MeasureTheory Set Complex Filter Topology Lightlike.Lorentz.SL2R
open scoped ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **A limit in `L²(0, ∞)` is the pointwise limit**: if `u k → v` in `L²(0, ∞)`, `u k = G k` almost everywhere and
`G k → Glim` almost everywhere, then `v = Glim` almost everywhere. -/
theorem ae_eq_of_tendsto_L2Ioi {u : ℕ → L2Ioi} {v : L2Ioi} (hu : Tendsto u atTop (𝓝 v))
    (G : ℕ → ℝ → ℂ) (Glim : ℝ → ℂ)
    (hG : ∀ k, (u k : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] G k)
    (hlim : ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), Tendsto (fun k => G k ρ) atTop (𝓝 (Glim ρ))) :
    (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] Glim := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) hu
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hG, hlim] with ρ h1 h2 h3
  exact tendsto_nhds_unique h1 ((h3.comp hns.tendsto_atTop).congr fun i => (h2 (ns i)).symm)

/-- The classes in `L²(SL(2,ℝ))` of the smooth compactly supported functions of the matrix entries. -/
def smoothClassSet : Set (Lp ℂ 2 (haarR : Measure SL2R)) :=
  {F | ∃ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f ∧ F = hf.toLp f}

/-- **The smooth compactly supported functions are dense in `L²(SL(2,ℝ))`.** -/
theorem dense_smoothClassSet : Dense smoothClassSet := by
  rw [Metric.dense_iff]
  intro F r hr
  obtain ⟨f, hf, hs, hFf⟩ := exists_smoothClass_approx F (ε := r / 2) (by positivity)
  refine ⟨hf.toLp f, ?_, ⟨f, hf, hs, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  linarith

/-- **The even block outputs with the phase removed are the unique continuous extension of the matrix coefficients**: a
continuous map `T : L²(SL(2,ℝ)) → L²(0, ∞)` that agrees, on every smooth compactly supported `f`, almost everywhere with the
density `√(ρ tanh(πρ))/(π (2π)²)` times the matrix coefficient `piCoeff (-2ρ) f a b` of the even principal series is
`F ↦ tieOutEven F (a, b)`.  For a general `F ∈ L²` the matrix coefficient `∫ F(g) ⟨e_a, π_ν(g) e_b⟩ dg` need not converge, so
the transform is this extension. -/
theorem tieOutEven_unique (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi) (hT : Continuous T)
    (h : ∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
      (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => ((tieDensityE ρ : ℝ) : ℂ) * piCoeff (-(2 * ρ)) f p.1 p.2) :
    T = fun F => tieOutEven F p := by
  refine Continuous.ext_on dense_smoothClassSet hT (continuous_tieOutEven p) ?_
  rintro F ⟨f, hf, hs, rfl⟩
  obtain ⟨Fs, hFs, hfF, hc⟩ := hs
  exact Lp.ext ((h f hf ⟨Fs, hFs, hfF, hc⟩).trans (tieOutEven_ae hFs hfF hc hf p).symm)

/-- **The odd block outputs with the phase removed are the unique continuous extension of the matrix coefficients**, as for
the even ones, with the density `√(ρ coth(πρ))/(π (2π)²)` and `piCoeffO (±2ρ) f a b`. -/
theorem tieOutOdd_unique (p : ℤ × ℤ) (T : Lp ℂ 2 (haarR : Measure SL2R) → L2Ioi) (hT : Continuous T)
    (h : ∀ (f : SL2R → ℂ) (hf : MemLp f 2 haarR), IsSmoothClass f →
      (T (hf.toLp f) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun ρ => ((tieDensityO ρ : ℝ) : ℂ) * piCoeffO (oddParam p ρ) f p.1 p.2) :
    T = fun F => tieOutOdd F p := by
  refine Continuous.ext_on dense_smoothClassSet hT (continuous_tieOutOdd p) ?_
  rintro F ⟨f, hf, hs, rfl⟩
  obtain ⟨Fs, hFs, hfF, hc⟩ := hs
  exact Lp.ext ((h f hf ⟨Fs, hFs, hfF, hc⟩).trans (tieOutOdd_ae hFs hfF hc hf p).symm)

end Lightlike.Lorentz.SL2ROddPlancherel
