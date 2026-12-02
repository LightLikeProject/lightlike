import Lightlike.Canonical.Triad

/-!
# Traces of matrix products contracted with `ε^{μνρ}`

The algebra behind the Chern–Simons density on `ℝ³`: sums `Σ_{μνρ} ε^{μνρ} f(μ, ν, ρ)` (`epsSum`, with `ε` the
Levi-Civita symbol `Canonical.eps3`) change sign under a transposition of the indices (`epsSum_swap12`,
`epsSum_swap23`), are invariant under their cyclic permutation (`epsSum_cyc`), and vanish on functions symmetric in
two indices (`epsSum_eq_zero_of_symm23`). The cubic forms `[XYZ] = Σ ε tr(X_μ Y_ν Z_ρ)` of matrix-valued 1-forms
(`cubic`) are invariant under the cyclic rotation of the letters (`cubic_cyc`).
-/

open Matrix

noncomputable section

namespace Lightlike.Gauge.ChernSimons

open Lightlike.Canonical

lemma eps3_swap12 (a b c : Fin 3) : eps3 b a c = -eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [eps3, Matrix.det_fin_three]

lemma eps3_swap23 (a b c : Fin 3) : eps3 a c b = -eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [eps3, Matrix.det_fin_three]

lemma eps3_cyc (a b c : Fin 3) : eps3 b c a = eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [eps3, Matrix.det_fin_three]

/-- The contraction `Σ_{μνρ} ε^{μνρ} f(μ, ν, ρ)` with the Levi-Civita symbol of `ℝ³`. -/
def epsSum (f : Fin 3 → Fin 3 → Fin 3 → ℂ) : ℂ := ∑ μ, ∑ ν, ∑ ρ, (eps3 μ ν ρ : ℂ) * f μ ν ρ

lemma epsSum_add (f g : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    epsSum (fun μ ν ρ => f μ ν ρ + g μ ν ρ) = epsSum f + epsSum g := by
  simp only [epsSum, mul_add, Finset.sum_add_distrib]

lemma epsSum_sub (f g : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    epsSum (fun μ ν ρ => f μ ν ρ - g μ ν ρ) = epsSum f - epsSum g := by
  simp only [epsSum, mul_sub, Finset.sum_sub_distrib]

lemma epsSum_smul (c : ℂ) (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    epsSum (fun μ ν ρ => c * f μ ν ρ) = c * epsSum f := by
  simp only [epsSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exchanging the first two indices changes the sign. -/
lemma epsSum_swap12 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) : epsSum (fun μ ν ρ => f ν μ ρ) = -epsSum f := by
  unfold epsSum
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [eps3_swap12]; push_cast; ring

/-- Exchanging the last two indices changes the sign. -/
lemma epsSum_swap23 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) : epsSum (fun μ ν ρ => f μ ρ ν) = -epsSum f := by
  unfold epsSum
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [eps3_swap23]; push_cast; ring

/-- A cyclic permutation of the indices leaves the sum unchanged. -/
lemma epsSum_cyc (f : Fin 3 → Fin 3 → Fin 3 → ℂ) : epsSum (fun μ ν ρ => f ν ρ μ) = epsSum f := by
  have h1 := epsSum_swap12 (fun μ ν ρ => f μ ρ ν)
  have h2 := epsSum_swap23 f
  exact h1.trans (by rw [h2, neg_neg])

/-- A function symmetric in the last two indices has zero contraction. -/
lemma epsSum_eq_zero_of_symm23 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) (h : ∀ μ ν ρ, f μ ρ ν = f μ ν ρ) :
    epsSum f = 0 := by
  have := epsSum_swap23 f
  simp only [h] at this
  linear_combination this / 2

variable {k : ℕ}

/-- The cubic form `[XYZ] = Σ ε^{μνρ} tr(X_μ Y_ν Z_ρ)` of three matrix-valued 1-forms on `ℝ³`. -/
def cubic (X Y Z : Fin 3 → Matrix (Fin k) (Fin k) ℂ) : ℂ := epsSum fun μ ν ρ => trace (X μ * Y ν * Z ρ)

/-- **The cubic form is invariant under cyclic rotation of the letters.** -/
lemma cubic_cyc (X Y Z : Fin 3 → Matrix (Fin k) (Fin k) ℂ) : cubic X Y Z = cubic Y Z X := by
  unfold cubic
  rw [← epsSum_cyc (fun μ ν ρ => trace (Y μ * Z ν * X ρ))]
  congr 1
  funext μ ν ρ
  rw [Matrix.trace_mul_cycle (Y ν) (Z ρ) (X μ)]

/-- Letters in the order `(μ, ρ, ν)`: `Σ ε tr(X_μ Y_ρ Z_ν) = −[XYZ]`. -/
lemma cubic_swap23 (X Y Z : Fin 3 → Matrix (Fin k) (Fin k) ℂ) :
    epsSum (fun μ ν ρ => trace (X μ * Y ρ * Z ν)) = -cubic X Y Z :=
  epsSum_swap23 fun μ ν ρ => trace (X μ * Y ν * Z ρ)

/-- Letters in the order `(ν, μ, ρ)`: `Σ ε tr(X_ν Y_μ Z_ρ) = −[XYZ]`. -/
lemma cubic_swap12 (X Y Z : Fin 3 → Matrix (Fin k) (Fin k) ℂ) :
    epsSum (fun μ ν ρ => trace (X ν * Y μ * Z ρ)) = -cubic X Y Z :=
  epsSum_swap12 fun μ ν ρ => trace (X μ * Y ν * Z ρ)


lemma epsSum_trace_eq_cubic (X Y Z : Fin 3 → Matrix (Fin k) (Fin k) ℂ) :
    epsSum (fun μ ν ρ => trace (X μ * Y ν * Z ρ)) = cubic X Y Z := rfl

/-- **The algebraic core of the gauge transformation of the Chern–Simons density**, with `a = A + V` for the
right-invariant form `V = ∂g g⁻¹` and the derivatives `D_νρ = ∂_ν A_ρ`. -/
lemma cs_core (A V : Fin 3 → Matrix (Fin k) (Fin k) ℂ) (D : Fin 3 → Fin 3 → Matrix (Fin k) (Fin k) ℂ) :
    epsSum (fun μ ν ρ => trace ((A μ + V μ) * (D ν ρ - V ρ * V ν + (A ρ + V ρ) * V ν - V ν * (A ρ + V ρ)))) +
        2 / 3 * cubic (fun μ => A μ + V μ) (fun μ => A μ + V μ) (fun μ => A μ + V μ) =
      epsSum (fun μ ν ρ => trace (A μ * D ν ρ)) + 2 / 3 * cubic A A A -
        epsSum (fun μ ν ρ => trace (-(V ν * V μ * A ρ) + V ν * D μ ρ)) - 1 / 3 * cubic V V V := by
  unfold cubic
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, trace_add,
    trace_sub, trace_neg, epsSum_add, epsSum_sub]
  have hn : epsSum (fun μ ν ρ => -trace (V ν * V μ * A ρ)) = -epsSum (fun μ ν ρ => trace (V ν * V μ * A ρ)) := by
    simp only [epsSum, mul_neg, Finset.sum_neg_distrib]
  rw [hn]
  simp only [epsSum_trace_eq_cubic]
  rw [cubic_swap12, epsSum_swap12 (fun μ ν ρ => trace (V μ * D ν ρ)), cubic_swap23 A V V, cubic_swap23 V V V,
    cubic_swap23 A A V, cubic_swap23 V A V]
  have h1 : cubic V V A = cubic A V V := by rw [cubic_cyc, cubic_cyc]
  have h2 : cubic V A V = cubic A V V := by rw [cubic_cyc]
  have h3 : cubic A V A = cubic A A V := by rw [cubic_cyc, cubic_cyc]
  have h4 : cubic V A A = cubic A A V := by rw [cubic_cyc]
  rw [h1, h2, h3, h4]
  ring


/-- A function symmetric in the first two indices has zero contraction. -/
lemma epsSum_eq_zero_of_symm12 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) (h : ∀ μ ν ρ, f ν μ ρ = f μ ν ρ) :
    epsSum f = 0 := by
  have := epsSum_swap12 f
  simp only [h] at this
  linear_combination this / 2

/-- The Chern–Simons form `Σ ε tr(X_μ Y_νρ) + (2/3)[XXX]` of a 1-form `X` and its derivatives `Y_νρ = ∂_ν X_ρ`. -/
def csForm (X : Fin 3 → Matrix (Fin k) (Fin k) ℂ) (Y : Fin 3 → Fin 3 → Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  epsSum (fun μ ν ρ => trace (X μ * Y ν ρ)) + 2 / 3 * cubic X X X

/-- **Dunne's (58) at the level of matrices**: for `G` invertible with inverse `Gi`, first derivatives `dG` and
symmetric second derivatives `ddG`, the gauge-transformed field `Gi A G + Gi dG` with its derivatives has Chern–Simons
form `csForm A D − Σ ε tr(∂_μ(∂_ν G Gi A_ρ)) − (1/3) [uuu]`, `u = Gi dG`. -/
lemma csForm_gauge (A : Fin 3 → Matrix (Fin k) (Fin k) ℂ) (D : Fin 3 → Fin 3 → Matrix (Fin k) (Fin k) ℂ)
    (G Gi : Matrix (Fin k) (Fin k) ℂ) (hl : Gi * G = 1) (hr : G * Gi = 1) (dG : Fin 3 → Matrix (Fin k) (Fin k) ℂ)
    (ddG : Fin 3 → Fin 3 → Matrix (Fin k) (Fin k) ℂ) (hs : ∀ μ ν, ddG ν μ = ddG μ ν) :
    csForm (fun μ => Gi * A μ * G + Gi * dG μ)
        (fun ν ρ => -(Gi * dG ν * Gi * A ρ * G) + Gi * D ν ρ * G + Gi * A ρ * dG ν - Gi * dG ν * Gi * dG ρ +
          Gi * ddG ν ρ) =
      csForm A D - epsSum (fun μ ν ρ => trace (ddG μ ν * Gi * A ρ - dG ν * Gi * dG μ * Gi * A ρ +
          dG ν * Gi * D μ ρ)) - 1 / 3 * cubic (fun μ => Gi * dG μ) (fun μ => Gi * dG μ) (fun μ => Gi * dG μ) := by
  set V : Fin 3 → Matrix (Fin k) (Fin k) ℂ := fun μ => dG μ * Gi with hV
  have hconj : ∀ X Y : Matrix (Fin k) (Fin k) ℂ, Gi * X * G * (Gi * Y * G) = Gi * (X * Y) * G := fun X Y => by
    simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc (Gi * X), hr, Matrix.mul_one]
  have htr : ∀ X : Matrix (Fin k) (Fin k) ℂ, trace (Gi * X * G) = trace X := fun X => by
    rw [Matrix.trace_mul_cycle, hr, Matrix.one_mul]
  have hAg : ∀ μ, Gi * A μ * G + Gi * dG μ = Gi * (A μ + V μ) * G := fun μ => by
    simp only [hV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hl, Matrix.mul_one]
  have hdAg : ∀ ν ρ, -(Gi * dG ν * Gi * A ρ * G) + Gi * D ν ρ * G + Gi * A ρ * dG ν - Gi * dG ν * Gi * dG ρ +
      Gi * ddG ν ρ = Gi * (D ν ρ + ddG ν ρ * Gi - V ρ * V ν + (A ρ + V ρ) * V ν - V ν * (A ρ + V ρ)) * G :=
    fun ν ρ => by
      simp only [hV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hl,
        Matrix.mul_one]
      abel
  simp only [csForm, hAg, hdAg]
  have h1 : epsSum (fun μ ν ρ => trace (Gi * (A μ + V μ) * G *
      (Gi * (D ν ρ + ddG ν ρ * Gi - V ρ * V ν + (A ρ + V ρ) * V ν - V ν * (A ρ + V ρ)) * G))) =
      epsSum (fun μ ν ρ => trace ((A μ + V μ) * (D ν ρ - V ρ * V ν + (A ρ + V ρ) * V ν - V ν * (A ρ + V ρ)))) := by
    have hz : epsSum (fun μ ν ρ => trace ((A μ + V μ) * (ddG ν ρ * Gi))) = 0 :=
      epsSum_eq_zero_of_symm23 _ fun μ ν ρ => by rw [hs]
    rw [← sub_eq_zero, ← epsSum_sub]
    rw [← hz]
    congr 1
    funext μ ν ρ
    rw [hconj, htr, ← trace_sub, ← Matrix.mul_sub]
    congr 2
    abel
  have h2 : cubic (fun μ => Gi * (A μ + V μ) * G) (fun μ => Gi * (A μ + V μ) * G) (fun μ => Gi * (A μ + V μ) * G) =
      cubic (fun μ => A μ + V μ) (fun μ => A μ + V μ) (fun μ => A μ + V μ) := by
    unfold cubic
    congr 1
    funext μ ν ρ
    rw [hconj, hconj, htr]
  have h3 : epsSum (fun μ ν ρ => trace (ddG μ ν * Gi * A ρ - dG ν * Gi * dG μ * Gi * A ρ + dG ν * Gi * D μ ρ)) =
      epsSum (fun μ ν ρ => trace (-(V ν * V μ * A ρ) + V ν * D μ ρ)) := by
    have hz : epsSum (fun μ ν ρ => trace (ddG μ ν * Gi * A ρ)) = 0 :=
      epsSum_eq_zero_of_symm12 _ fun μ ν ρ => by rw [hs]
    rw [← sub_eq_zero, ← epsSum_sub, ← hz]
    congr 1
    funext μ ν ρ
    simp only [hV, Matrix.mul_assoc, trace_add, trace_sub, trace_neg]
    ring
  have h4 : cubic (fun μ => Gi * dG μ) (fun μ => Gi * dG μ) (fun μ => Gi * dG μ) = cubic V V V := by
    unfold cubic
    congr 1
    funext μ ν ρ
    simp only [hV, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Gi]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, h4]
  exact cs_core A V D

end Lightlike.Gauge.ChernSimons
