import Mathlib
import Lightlike.Dirac.ConnesDistance4

/-!
# Connes' distance on the circle: the general formula

Extends `circConnesDist_eq` (short arcs, `|p - q| ≤ L/2`) to all pairs of points:
the spectral distance on `ℝ / Lℤ` is the geodesic distance `⨅ m : ℤ, |p - q - m L|`
(`= min (|p-q|, L - |p-q|)` after reduction to `|p - q| ≤ L`).

Only `Lightlike.Dirac.circConnesDist` of `ConnesDistance4.lean` is used.
-/

open Real

namespace Lightlike.Dirac

/-- The circle distance is invariant under translating the first point by a period. -/
lemma circConnesDist_add_int_mul (L p q : ℝ) (m : ℤ) :
    circConnesDist L (p + m * L) q = circConnesDist L p q := by
  unfold circConnesDist
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, by rw [hf.1.int_mul m p]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, by rw [hf.1.int_mul m p]⟩

/-- The circle distance is invariant under translating the second point by a period. -/
lemma circConnesDist_add_int_mul' (L p q : ℝ) (m : ℤ) :
    circConnesDist L p (q + m * L) = circConnesDist L p q := by
  rw [circConnesDist_comm, circConnesDist_add_int_mul, circConnesDist_comm]

/-- Any two points can be brought within `L / 2` by an integer period shift. -/
lemma exists_int_abs_le_half {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    ∃ m : ℤ, |p - q - m * L| ≤ L / 2 := by
  refine ⟨round ((p - q) / L), ?_⟩
  have h := abs_sub_round ((p - q) / L)
  have e : p - q - (round ((p - q) / L) : ℝ) * L = ((p - q) / L - round ((p - q) / L)) * L := by
    field_simp
  rw [e, abs_mul, abs_of_pos hL]
  nlinarith

/-- **Connes' distance on the circle, all pairs**: the spectral distance on `ℝ / Lℤ` (Dirac operator
`D = γ d/dx`) is the geodesic distance `⨅ m : ℤ, |p - q - m L|`. -/
theorem circConnesDist_eq_iInf {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    circConnesDist L p q = ⨅ m : ℤ, |p - q - m * L| := by
  obtain ⟨m, hm⟩ := exists_int_abs_le_half hL p q
  have hshift : circConnesDist L p q = |p - q - m * L| := by
    have h1 := circConnesDist_add_int_mul L (p - m * L) q m
    have e : p - m * L + m * L = p := by ring
    rw [e] at h1
    have h2 : |p - m * L - q| ≤ L / 2 := by rwa [sub_right_comm]
    rw [h1, circConnesDist_eq hL h2, sub_right_comm]
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun m' => circConnesDist_le p q m'
  · rw [hshift]
    exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩ m

/-- Corollary: the circle distance is attained and is at most `L / 2`. -/
theorem circConnesDist_le_half {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    circConnesDist L p q ≤ L / 2 := by
  obtain ⟨m, hm⟩ := exists_int_abs_le_half hL p q
  exact (circConnesDist_le p q m).trans hm

/-! ## The spectral distance with the commutator norm on `L²(ℝ/Lℤ)`

Martinetti (arXiv:1604.00499, eqs. (2.7)-(2.10)) defines the spectral distance as the supremum of
`|f(p) - f(q)|` over the ball `‖[D, f]‖ ≤ 1`, in the operator norm on the Hilbert space. Here the Hilbert space is
`L²(ℝ/Lℤ)` (`circL2`: the `L²` norm over one period) and `D = -i d/dx` (`circDirac`) on its dense domain of smooth
`L`-periodic functions (`CircDom`). `[D, f]` is multiplication by `-i f'`, a bounded operator, so its operator
norm is the supremum of `‖[D, f] ψ‖` over the unit ball of the domain (`circCommNorm`). That norm is
`sup |f'|` (`circCommNorm_eq`), so the two balls coincide and the spectral distance is the geodesic distance
(`circSpecDist_eq_iInf`).
-/

/-- The `L²` norm over one period `[0, L]`. -/
noncomputable def circL2 (L : ℝ) (ψ : ℝ → ℂ) : ℝ := √(∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2)

/-- The dense domain of `D`: smooth `L`-periodic functions. -/
def CircDom (L : ℝ) (ψ : ℝ → ℂ) : Prop := Function.Periodic ψ L ∧ ContDiff ℝ ⊤ ψ

/-- The Dirac operator `D = -i d/dx` of the circle. -/
noncomputable def circDirac (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => -Complex.I * deriv ψ x

/-- The commutator `[D, f] ψ = D (f ψ) - f D ψ`. -/
noncomputable def circComm (f : ℝ → ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => circDirac (fun y => (f y : ℂ) * ψ y) x - (f x : ℂ) * circDirac ψ x

/-- The operator norm of `[D, f]` on `L²(ℝ/Lℤ)`: the supremum of `‖[D, f] ψ‖` over the unit ball of the dense
domain. -/
noncomputable def circCommNorm (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup {r | ∃ ψ, CircDom L ψ ∧ circL2 L ψ ≤ 1 ∧ r = circL2 L (circComm f ψ)}

/-- Martinetti's spectral distance (2.7) on the circle: the supremum of `|f p - f q|` over the periodic `C¹`
functions with `‖[D, f]‖ ≤ 1`. -/
noncomputable def circSpecDist (L p q : ℝ) : ℝ :=
  sSup {r | ∃ f : ℝ → ℝ, Function.Periodic f L ∧ ContDiff ℝ 1 f ∧ circCommNorm L f ≤ 1 ∧ r = |f p - f q|}

/-- **The commutator norm is the supremum of `|f'|`.** -/
theorem circCommNorm_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} (hf : Function.Periodic f L)
    (hf1 : ContDiff ℝ 1 f) : circCommNorm L f = ⨆ x, |deriv f x| := by
  sorry

/-- **Connes' distance on the circle with the commutator norm** (Martinetti (2.7), (2.10)): the spectral
distance on `L²(ℝ/Lℤ)` with `D = -i d/dx` is the geodesic distance `⨅ m : ℤ, |p - q - m L|`. -/
theorem circSpecDist_eq_iInf {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    circSpecDist L p q = ⨅ m : ℤ, |p - q - m * L| := by
  sorry

end Lightlike.Dirac
