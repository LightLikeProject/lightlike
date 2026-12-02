import Lightlike.Lorentz.EPRL

/-!
# The EPRL vertex amplitude with the `ε` twist is finite

`eprlVertex` contracts the coefficients `ι` with the ten EPRL matrix coefficients without the `ε` twist. The EPRL
contraction of SU(2)-invariant intertwiners twists the bra legs (the legs `b > a` at the tetrahedron `a`) by the
structure map `ε : e_m ↦ (-1)^m e_{J−m}`, which identifies the dual of spin `J/2` with spin `J/2` (the module
docstring of `Lightlike/Lorentz/EPRL.lean`). Moving the twist from the legs to the coefficients, the twisted amplitude
`eprlAmplitude γ J ι` is the untwisted vertex of the twisted coefficients `eprlTwist J ι` (by definition), so it is the
absolutely convergent integral of its contracted integrand (`eprlAmplitude_eq_integral`,
`integrable_eprlAmplitude_integrand`, `lintegral_enorm_eprlAmplitude_integrand_lt_top`): **the EPRL amplitude itself is
finite** for every Immirzi parameter, all spins and every coefficient array.

Why it is finite: the finiteness theorem `integrable_eprlIntegrand` holds for **every** coefficient array, and the twist
maps an array to an array (`eprlTwist J ι`), so the twisted amplitude is a case of it.

Source of the convention: the sign `(-1)^m` and the reflection `m ↦ J − m` are the ones described in the module
docstring of `Lightlike/Lorentz/EPRL.lean`. Neither Engle–Pereira–Rovelli–Livine, arXiv:0711.0146 (Section IV, the
Lorentzian theory, eqs. (38)–(41), where the amplitude is written with the 15j symbol of SL(2,ℂ)), nor
Engle–Pereira–Rovelli, arXiv:0705.2388, defines a structure map `ε` (both read); so the convention is not matched against
a source here, and the finiteness does not depend on it.
-/

open MeasureTheory

namespace Lightlike.Lorentz

/-- **The coefficients twisted on the bra legs**: at the tetrahedron `a`, each leg `j` towards a vertex `b > a`
has its magnetic index `m` replaced by `J − m` with the sign `(-1)^m` of `ε : e_m ↦ (-1)^m e_{J−m}`. -/
noncomputable def eprlTwist (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) : Fin 5 → (Fin 4 → ℕ) → ℂ :=
  fun a mv => (∏ j : Fin 4, if a < a.succAbove j then (-1 : ℂ) ^ mv j else 1) *
    ι a fun j => if a < a.succAbove j then J s(a, a.succAbove j) - mv j else mv j

/-- **The Lorentzian EPRL vertex amplitude with the `ε` twist** on the bra legs: the untwisted vertex `eprlVertex` of
the twisted coefficients. -/
noncomputable def eprlAmplitude (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) : ℂ :=
  eprlVertex γ J (eprlTwist J ι)

/-- The twisted amplitude is the integral of its contracted integrand: the untwisted results apply because they hold
for every coefficient array and `eprlTwist J ι` is one. -/
theorem eprlAmplitude_eq_integral (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) :
    eprlAmplitude γ J ι = ∫ x, eprlIntegrand γ J (eprlTwist J ι) x ∂haar4 :=
  eprlVertex_eq_integral γ J (eprlTwist J ι)

/-- **Finiteness of the EPRL amplitude with the `ε` twist**: its contracted integrand is integrable for every Immirzi
parameter, all spins and every coefficient array. -/
theorem integrable_eprlAmplitude_integrand (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) :
    Integrable (eprlIntegrand γ J (eprlTwist J ι)) haar4 :=
  integrable_eprlIntegrand γ J (eprlTwist J ι)

/-- **Finiteness of the twisted amplitude, as a Lebesgue integral**: `∫ |integrand| < ∞`. -/
theorem lintegral_enorm_eprlAmplitude_integrand_lt_top (γ : ℝ) (J : Sym2 (Fin 5) → ℕ)
    (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) : ∫⁻ x, ‖eprlIntegrand γ J (eprlTwist J ι) x‖ₑ ∂haar4 < ⊤ :=
  lintegral_enorm_eprlIntegrand_lt_top γ J (eprlTwist J ι)

end Lightlike.Lorentz
