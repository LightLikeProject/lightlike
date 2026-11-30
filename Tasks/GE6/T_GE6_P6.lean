import Lightlike.GR.KerrHorizon

/-!
# Task T-GE6-P6

Extreme Kerr: M - M_irr = (1 - 1/√2) M, about 29 % of M (Carroll (7.149), (7.152)).

The statement is `Lightlike.kerr_extreme_extraction`, at the end of this file. Replace its `sorry`
by a proof and change nothing else in the file: the proof-task check rejects any other change
(CONTRIBUTING.md).

Hint. At `a = M`, `r₊ = M`, so `M_irr² = M²/2`.

## What the statement uses

Definitions the statement names (without the `Lightlike.` prefix), by file:

* `Lightlike/GR/KerrHorizon.lean`: `kerrRplus`

Lemmas about them, which a proof may use:

* `kerrΔ_rplus` (`Lightlike/GR/KerrHorizon.lean`)
* `rplus_sq_add` (`Lightlike/GR/KerrHorizon.lean`)
* `kerrKappa_eq` (`Lightlike/GR/KerrHorizon.lean`)
* `kerr_chi_null` (`Lightlike/GR/KerrHorizon.lean`)
* `kerrKappa_eq_altas` (`Lightlike/GR/KerrHorizon.lean`)
* `kerr_schwarzschild_limit` (`Lightlike/GR/KerrHorizon.lean`)

Everything they depend on, and the further lemmas about them, in one block:

    scripts/context-pack Lightlike.kerr_extreme_extraction

## References

Milestone GE6 (Kerr in Boyer–Lindquist coordinates; Killing horizons, surface gravity and angular
velocity), ROADMAP section "Lorentzian and Riemannian geometry".
Source: M. Visser, The Kerr spacetime: a brief introduction (2007), in The Kerr Spacetime, Cambridge
University Press (2009), Section 9; S. M. Carroll, Lecture Notes on General Relativity (1997), eq.
(7.125); S. M. Carroll, Lecture Notes on General Relativity (1997), eq. (7.126); S. M. Carroll,
Lecture Notes on General Relativity (1997), eq. (7.127); S. M. Carroll, Lecture Notes on General
Relativity (1997), eq. (7.117); S. M. Carroll, Lecture Notes on General Relativity (1997), eq.
(7.149); S. M. Carroll, Lecture Notes on General Relativity (1997), eq. (7.152); S. M. Carroll,
Lecture Notes on General Relativity (1997), eq. (7.154) (`visser-2007`, `carroll-1997`,
`carroll-1997`, `carroll-1997`, `carroll-1997`, `carroll-1997`, `carroll-1997`, `carroll-1997` in
docs/tasks/sources.yaml).
Lock and dependencies: `docs/tasks/tasks.yaml`. This header is written by `scripts/tasks.py deps`
from the plan, the sources and the library.
-/

open Matrix

namespace Lightlike

/-- **Extreme Kerr: the energy extractable by the Penrose process is `M - M_irr = (1 - 1/√2) M`, about 29 % of `M` (Carroll, eqs. (7.149), (7.152) and the sentence after it, `G = 1`).** -/
theorem kerr_extreme_extraction (M : ℝ) (hM : 0 < M) :
    M - Real.sqrt ((kerrRplus M M ^ 2 + M ^ 2) / 4) = (1 - Real.sqrt 2 / 2) * M ∧
      0.29 < 1 - Real.sqrt 2 / 2 ∧ 1 - Real.sqrt 2 / 2 < 0.30 := by
  have hs2' : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : kerrRplus M M = M := by
    unfold kerrRplus
    rw [sub_self, Real.sqrt_zero, add_zero]
  have hkey : kerrRplus M M ^ 2 + M ^ 2 = 2 * M ^ 2 := by rw [hr]; ring
  have hp : (0:ℝ) ≤ M * Real.sqrt 2 / 2 :=
    div_nonneg (mul_nonneg hM.le (Real.sqrt_nonneg 2)) (by norm_num)
  have hE : M ^ 2 / 2 = (M * Real.sqrt 2 / 2) ^ 2 := by
    rw [show (M * Real.sqrt 2 / 2) ^ 2 = M ^ 2 * Real.sqrt 2 ^ 2 / 4 by ring, hs2']
    ring
  have h2 : Real.sqrt ((kerrRplus M M ^ 2 + M ^ 2) / 4) = M * Real.sqrt 2 / 2 := by
    rw [hkey, show 2 * M ^ 2 / 4 = M ^ 2 / 2 by ring, hE, Real.sqrt_sq_eq_abs,
      abs_of_nonneg hp]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    ring
  · have hhigh : Real.sqrt 2 < (142:ℝ)/100 := by
      by_contra hcon
      rw [not_lt] at hcon
      have hprod : (0:ℝ) ≤ (Real.sqrt 2 - (142:ℝ)/100) * (Real.sqrt 2 + (142:ℝ)/100) :=
        mul_nonneg (sub_nonneg.mpr hcon)
          (add_nonneg (Real.sqrt_nonneg 2) (by norm_num : (0:ℝ) ≤ (142:ℝ)/100))
      have hexp : (Real.sqrt 2 - (142:ℝ)/100) * (Real.sqrt 2 + (142:ℝ)/100)
          = Real.sqrt 2 ^ 2 - ((142:ℝ)/100) ^ 2 := by ring
      rw [hexp] at hprod
      have h142 : 2 < ((142:ℝ)/100) ^ 2 := by norm_num
      linarith [hs2', hprod, h142]
    linarith [hhigh]
  · have hlow : (14:ℝ)/10 < Real.sqrt 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      have hprod : (0:ℝ) ≤ ((14:ℝ)/10 - Real.sqrt 2) * ((14:ℝ)/10 + Real.sqrt 2) :=
        mul_nonneg (sub_nonneg.mpr hcon)
          (add_nonneg (by norm_num : (0:ℝ) ≤ (14:ℝ)/10) (Real.sqrt_nonneg 2))
      have hexp : ((14:ℝ)/10 - Real.sqrt 2) * ((14:ℝ)/10 + Real.sqrt 2)
          = ((14:ℝ)/10) ^ 2 - Real.sqrt 2 ^ 2 := by ring
      rw [hexp] at hprod
      have h14 : ((14:ℝ)/10) ^ 2 < 2 := by norm_num
      linarith [hs2', hprod, h14]
    linarith [hlow]

end Lightlike
