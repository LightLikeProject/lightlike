import Lightlike.Poincare.OneParticle

/-!
# The massive one-particle representation of spin `n/2` on `L²`

For a mass `m > 0`, spin `s = n/2` and a measure `μ` on the mass shell invariant under `SL(2,ℂ)` and finite on
compacts, one statement collecting the massive one-particle representation on `L²(μ; ℂ^{n+1})`:

* `V(a, A) = T(a) U(A)` (`poincareL2`), the translations by phases and `SL(2,ℂ)` by the action induced from the spin
  `n/2` representation of the little group `SU(2)`, preserves the `L²` norm and is a representation of
  `ℝ⁴ ⋊ SL(2,ℂ)`: `V(a, A) V(b, B) = V(a + Λ(A) b, A B)`, `V(0, 1) = 1`;
* every momentum of the shell has `P² = m²` in signature `(+,−,−,−)`;
* the Pauli–Lubanski operator `W^μ = ½ ε^{μνρσ} A_{νρ} p_σ` built from the Stone generators `A_{νρ}` of the Lorentz
  one-parameter groups acts on a chart test function by the matrix field `(1/i) plMat` (`pauliLubanski_stone`), and
  `W_μ W^μ = Σ_μ η_{μμ} (i plMat)^μ (i plMat)^μ = −m² s(s+1)` at every momentum (`pauliLubanski_sq_generators`).
-/

open MeasureTheory Matrix Lightlike.Lorentz Lightlike.SU2 Lightlike.OperatorAlgebras.Spectral.Stone

namespace Lightlike.Poincare

variable {m : ℝ} {μ : Measure (MassShell m)}

/-- **The massive one-particle representation of spin `n/2` on `L²(μ; ℂ^{n+1})`**: `V(a, A) = T(a) U(A)` preserves
the `L²` norm and satisfies the group law of `ℝ⁴ ⋊ SL(2,ℂ)` with `V(0, 1) = 1`; every momentum has `P² = m²`; the
Pauli–Lubanski operator built from the Stone generators acts on chart test functions by `(1/i) plMat`, and its
Minkowski square is `−m² s(s+1)`, `s = n/2`, at every momentum. -/
theorem massive_oneParticle_L2 (hm : 0 < m) (n : ℕ) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ A : SL2C, MeasurePreserving (shellAct A) μ μ) :
    (∀ (a : Transl) (A : SL2C) (f : Lp (Spinor n) 2 μ), ‖poincareL2 hm n hμ a A f‖ = ‖f‖) ∧
    (∀ (a b : Transl) (A B : SL2C) (f : Lp (Spinor n) 2 μ),
      poincareL2 hm n hμ a A (poincareL2 hm n hμ b B f) = poincareL2 hm n hμ (a + translAct A b) (A * B) f) ∧
    (∀ f : Lp (Spinor n) 2 μ, poincareL2 hm n hμ 0 1 f = f) ∧
    (∀ P : MassShell m, coord0 P.1 ^ 2 - coordV P.1 0 ^ 2 - coordV P.1 1 ^ 2 - coordV P.1 2 ^ 2 = m ^ 2) ∧
    (∀ (F : ChartTest n) (μ' : Fin 4),
      ∑ ν, ∑ ρ, ∑ σ, ((1 / 2 * levi μ' ν ρ σ : ℝ) : ℂ) •
          generator (lorGroupL2 hm n hμ ν ρ)
            ⟨(F.mulP hm σ).toL2 hm μ, (generator_lorGroupL2 hm hμ (F.mulP hm σ) ν ρ).fst⟩ =
        Complex.I⁻¹ • (F.memLp_plMat hm (μ := μ) μ').toLp _) ∧
    (∀ P : MassShell m,
      ∑ μ', minkW μ' • ((Complex.I • plMat hm n P μ') * (Complex.I • plMat hm n P μ')) =
        (-(m : ℂ) ^ 2 * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :=
  ⟨fun a A f => (poincareL2 hm n hμ a A).norm_map f,
    fun a b A B f => poincareL2_mul hm n hμ a b A B f,
    fun f => poincareL2_one hm n hμ f,
    fun P => coords_sq P,
    fun F μ' => F.pauliLubanski_stone hm hμ μ',
    fun P => pauliLubanski_sq_generators hm n P⟩

end Lightlike.Poincare
