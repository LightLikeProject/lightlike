import Lightlike.Poincare.ConePauliLubanskiStone

/-!
# The massless one-particle representation of helicity `n/2` on `L²`

For a measure `ν` on the forward light cone invariant under `SL(2,ℂ)` and finite on compacts, one statement collecting
the massless one-particle representation of helicity `n/2` on `L²(ν)`:

* `V(a, A) = T(a) U(A)` (`poincareCone`), the translations by phases and `SL(2,ℂ)` by the representation induced from
  the helicity character `(W₀₀)ⁿ` of the little group `ISO(2)` (its translations act trivially, the finite-helicity
  case), preserves the `L²` norm and is a representation of `ℝ⁴ ⋊ SL(2,ℂ)`:
  `V(a, A) V(b, B) = V(a + Λ(A) b, A B)`, `V(0, 1) = 1`;
* every momentum of the cone has `P² = 0` in signature `(+,−,−,−)`;
* the Pauli–Lubanski operator `W^μ = ½ ε^{μijk} A_{ij} p_k` built from the Stone generators `A_{ij}` of the Lorentz
  one-parameter groups acts on a test function by `(n/2) p^μ` (`pauliLubanski_stone_massless`): `W = h P`, `h = n/2`;
* `W_μ W^μ = 0`, from the Stone generators (`pauliLubanski_sq_stone_massless`).

## References

* X. Bekaert, N. Boulanger, *The unitary representations of the Poincaré group in any spacetime dimension*,
  arXiv:hep-th/0611263v2, §1.2 (page 4 of v2: `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ`), §3.2 (page 12: the stabiliser of a
  light-like vector is `ISO(D − 2)`), §3.3 (pages 14–15: the helicity representations, `W = h P`).
-/

open MeasureTheory Matrix Lightlike.Lorentz Lightlike.OperatorAlgebras.Spectral.Stone

namespace Lightlike.Poincare

variable {ν : Measure LightCone}

/-- **The massless one-particle representation of helicity `n/2` on `L²(ν)`**: `V(a, A) = T(a) U(A)` preserves the
`L²` norm and satisfies the group law of `ℝ⁴ ⋊ SL(2,ℂ)` with `V(0, 1) = 1`; every momentum has `P² = 0`; the
Pauli–Lubanski operator built from the Stone generators acts on test functions by `(n/2) p^μ` (`W = h P`, `h = n/2`),
and its Minkowski square vanishes. -/
theorem massless_oneParticle_L2 (n : ℤ) [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ A : SL2C, MeasurePreserving (fun Q : LightCone => A • Q) ν ν) :
    (∀ (a : Transl) (A : SL2C) (f : Lp ℂ 2 ν), ‖poincareCone n hν a A f‖ = ‖f‖) ∧
    (∀ (a b : Transl) (A B : SL2C) (f : Lp ℂ 2 ν),
      poincareCone n hν a A (poincareCone n hν b B f) = poincareCone n hν (a + translAct A b) (A * B) f) ∧
    (∀ f : Lp ℂ 2 ν, poincareCone n hν 0 1 f = f) ∧
    (∀ Q : LightCone, coord0 Q.1 ^ 2 - coordV Q.1 0 ^ 2 - coordV Q.1 1 ^ 2 - coordV Q.1 2 ^ 2 = 0) ∧
    (∀ (F : ConeTest) (μ : Fin 4),
      ∑ i, ∑ j, ∑ k, ((1 / 2 * levi μ i j k : ℝ) : ℂ) •
          generator (lorGroupCone n hν i j)
            ⟨(F.mulP k).toL2 ν, (generator_lorGroupCone n hν (F.mulP k) i j).fst⟩ =
        (F.mulMom n μ).toL2 ν) ∧
    (∀ F : ConeTest, ∑ μ, minkW μ • plStone n hν μ (F.mulMom n μ) = 0) :=
  ⟨fun a A f => (poincareCone n hν a A).norm_map f,
    fun a b A B f => poincareCone_mul n hν a b A B f,
    fun f => poincareCone_one n hν f,
    fun Q => by linarith [coord0_sq_lightCone Q],
    fun F μ => F.plStone_eq n hν μ,
    fun F => F.pauliLubanski_sq_stone_massless n hν⟩

end Lightlike.Poincare
