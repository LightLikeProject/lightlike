import Lightlike.Asymptotics.EPRL.Suppression
import Lightlike.Asymptotics.EPRL.MaxSetFinite

/-!
# The coherent 15j integral is suppressed when its maxima are noncritical

`suppression_finite_max` is stated for any continuous function on `SU(2)⁴` bounded by `1` whose finitely many maxima
are noncritical. Here it is applied to the coherent 15j integral `coh15j (λ n) g` with SU(2) boundary data: after the
gauge fixing it is `∫ gaugeF n g ^ λ` (`coh15j_smul_eq_integral`), the amplitude is bounded by `1`
(`norm_cohAmp_le`) and smooth in every chart (`contDiff_gaugeF_chartMap`), so `coh15j_suppression` needs only the
finiteness and the noncriticality of the maxima.
-/

open MeasureTheory Filter Asymptotics
open scoped ContDiff

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

namespace Lightlike.Asymptotics.EPRL

open Lightlike Lightlike.Spin4 Lightlike.Oscillatory

/-- **The rescaled coherent 15j integral after gauge fixing**: `coh15j (λ n) g = ∫ gaugeF n g ^ λ` over `SU(2)⁴`. -/
lemma coh15j_smul_eq_integral (n : Fin 10 → ℕ) (g : BdryData) (lam : ℕ) :
    coh15j (lam • n) g = ∫ Y : Fin 4 → SU2, gaugeF n g Y ^ lam ∂(haarN (N := 4)) := by
  rw [coh15j_eq_gaugeFixed]
  congr 1
  funext Y
  exact cohF_smul n _ lam _

/-- **The gauge-fixed amplitude is smooth in every chart.** -/
lemma contDiff_gaugeF_chartMap (n : Fin 10 → ℕ) (g : BdryData) (p : Fin 4 → SU2) :
    ContDiff ℝ ∞ (fun q => gaugeF n g (chartMap p q)) := by
  have hfun : (fun q => gaugeF n g (chartMap p q)) =
      fun q => cohAmp n g (qchart (fun a : Fin 5 => ((Fin.snoc p (1 : SU2) : Fin 5 → SU2) a :
        Matrix (Fin 2) (Fin 2) ℂ)) q) := by
    funext q
    unfold gaugeF cohF chartMap
    rw [snoc_gamma_eq_qchart]
  rw [hfun]
  exact (contDiff_cohAmp' n g).comp (contDiff_qchart _)

/-- **The coherent 15j integral decays faster than every power of the spin scale when its finitely many maxima are
noncritical**: for SU(2) boundary data `g`, if the points of `SU(2)⁴` where the gauge-fixed amplitude has modulus `1` are
the finite set `K` and the logarithmic phase is noncritical at each of them, then `coh15j (λ n) g = O(λ^{-k})` for
every `k`. -/
theorem coh15j_suppression (n : Fin 10 → ℕ) {g : BdryData} (hg : IsSU2Data g) (K : Finset (Fin 4 → SU2))
    (hK : ∀ Y, ‖gaugeF n g Y‖ = 1 → Y ∈ K) (hv : ∀ p ∈ K, ‖gaugeF n g p‖ = 1)
    (hnc : ∀ p ∈ K, fderiv ℝ (logPhase (fun q => gaugeF n g (chartMap p q)) (gaugeF n g p)) 0 ≠ 0) (k : ℕ) :
    (fun lam : ℕ => coh15j (lam • n) g) =O[atTop] fun lam : ℕ => ((lam : ℝ) ^ k)⁻¹ := by
  have h := suppression_finite_max (gaugeF n g) (continuous_cohF4 n g)
    (fun Y => norm_cohAmp_le n hg (Fin.snoc Y 1)) K hK hv
    (fun p _ => contDiff_gaugeF_chartMap n g p) hnc k
  exact h.congr_left fun lam => (coh15j_smul_eq_integral n g lam).symm

end Lightlike.Asymptotics.EPRL
