import Lightlike.OperatorAlgebras.FockExists
import Lightlike.OperatorAlgebras.ShaleSufficiency
import Lightlike.OperatorAlgebras.TestsShaleInfinite
import Lightlike.OperatorAlgebras.TestsShaleSqueeze

/-!
# Milestone OP2: one place for the done-when and the trust checks

Done-when: a Fock representation exists on every complex Hilbert space (`fockRepOf`), and a Bogoliubov
transformation is implemented in a Fock representation if and only if its antilinear part is
Hilbert-Schmidt (`shale_criterion`, Shale 1962).

Trust checks: for one mode `|α|² - |β|² = 1` (the general identity `Bogoliubov.norm_alpha_sq_sub_norm_beta_sq`,
here for the squeezing with `α z = a z`, `β z = b z̄`); the one-mode squeezing is implemented
(`implements_squeeze`); the squeezing of every mode of `ℓ²(ℕ)` with constant `|β| = |b| ≠ 0` is not
implemented (`not_implements_squeezeEllTwo`). In general: every Bogoliubov transformation of one mode has
`|α|² - |β|² = 1` (`bogoliubov_one_mode_norm_alpha_sq_sub_norm_beta_sq`), and every Bogoliubov transformation of
`ℓ²(ℕ)` with `‖β eₙ‖ = c ≠ 0` on every basis vector, or `‖β eₙ‖ ≥ c > 0`, is not implemented in any Fock representation
(`not_implements_of_norm_betaPart_eq`, `not_implements_of_le_norm_betaPart`).

The statements below only restate existing results in the form of the milestone line, so a change in one of
them breaks this file.
-/

universe u

namespace Lightlike.OperatorAlgebras

/-- **OP2, done-when**: a Fock representation on every complex Hilbert space, and Shale's criterion in it. -/
theorem fockRepOf_implements_iff (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (T : Bogoliubov h) :
    Implements (fockRepOf h).toCCRRep T ↔ IsHilbertSchmidt T.betaPart :=
  shale_criterion (fockRepOf h) T

/-- **One mode**: the squeezing with `a² - b² = 1` has `|α|² - |β|² = 1` on the unit vector `1 : ℂ`. -/
theorem squeeze_norm_alpha_sq_sub_norm_beta_sq_one (a b : ℝ) (hab : a ^ 2 - b ^ 2 = 1) :
    ‖(Bogoliubov.squeeze a b hab).alphaPart 1‖ ^ 2 - ‖(Bogoliubov.squeeze a b hab).betaPart 1‖ ^ 2 = 1 := by
  have := (Bogoliubov.squeeze a b hab).norm_alpha_sq_sub_norm_beta_sq 1
  simpa using this

/-- **Infinitely many modes with constant `|β|`** are not implementable, in any Fock representation. -/
theorem squeezeEllTwo_not_implementable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : FockRep EllTwo K) (a b : ℝ) (hab : a ^ 2 - b ^ 2 = 1) (hb : b ≠ 0) :
    ¬ Implements R.toCCRRep (squeezeEllTwo a b hab) :=
  not_implements_squeezeEllTwo R a b hab hb

/-- The same squeezing of one mode is implemented (the control of the previous theorem). -/
theorem squeeze_implementable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : FockRep ℂ K) (a b : ℝ) (hab : a ^ 2 - b ^ 2 = 1) :
    Implements R.toCCRRep (Bogoliubov.squeeze a b hab) :=
  implements_squeeze R a b hab

/-- **One mode, every Bogoliubov transformation**: `|α|² - |β|² = 1` for a Bogoliubov transformation of `ℂ`,
with `α = α(1)` and `β = β(1)` the complex-linear and antilinear parts on the unit vector. -/
theorem bogoliubov_one_mode_norm_alpha_sq_sub_norm_beta_sq (T : Bogoliubov ℂ) :
    ‖T.alphaPart 1‖ ^ 2 - ‖T.betaPart 1‖ ^ 2 = 1 := by
  simpa using T.norm_alpha_sq_sub_norm_beta_sq 1

/-- **Infinitely many modes with `|β|` bounded below are not implementable**: a Bogoliubov transformation of
`ℓ²(ℕ)` whose antilinear part has `‖β eₙ‖ ≥ c > 0` on every basis vector is not implemented in any Fock
representation (its antilinear part is not Hilbert-Schmidt). -/
theorem not_implements_of_le_norm_betaPart {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : FockRep EllTwo K) (T : Bogoliubov EllTwo) {c : ℝ} (hc : 0 < c)
    (hβ : ∀ n, c ≤ ‖T.betaPart (ellTwoBasis n)‖) : ¬ Implements R.toCCRRep T := fun hT => by
  have h1 := shale_necessity_of_implements R T hT ℕ ellTwoBasis
  have h2 : Summable fun _ : ℕ => c ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg c)
      (fun n => pow_le_pow_left₀ hc.le (hβ n) 2) h1
  rw [summable_const_iff] at h2
  exact hc.ne' ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- **Infinitely many modes with constant `|β| ≠ 0`**: a Bogoliubov transformation of `ℓ²(ℕ)` with
`‖β eₙ‖ = c ≠ 0` on every basis vector is not implemented in any Fock representation. -/
theorem not_implements_of_norm_betaPart_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (R : FockRep EllTwo K) (T : Bogoliubov EllTwo) {c : ℝ} (hc : c ≠ 0)
    (hβ : ∀ n, ‖T.betaPart (ellTwoBasis n)‖ = c) : ¬ Implements R.toCCRRep T := by
  have hc0 : 0 < c := lt_of_le_of_ne (hβ 0 ▸ norm_nonneg _) (Ne.symm hc)
  exact not_implements_of_le_norm_betaPart R T hc0 fun n => (hβ n).ge

end Lightlike.OperatorAlgebras

/-! Deprecated names (kept for one release) -/

@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.op2_fock_and_shale := _root_.Lightlike.OperatorAlgebras.fockRepOf_implements_iff
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.op2_infinite_modes_not_implementable := _root_.Lightlike.OperatorAlgebras.squeezeEllTwo_not_implementable
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.op2_one_mode_alpha_beta := _root_.Lightlike.OperatorAlgebras.squeeze_norm_alpha_sq_sub_norm_beta_sq_one
@[deprecated (since := "0.4.0")] alias _root_.Lightlike.OperatorAlgebras.op2_one_mode_implementable := _root_.Lightlike.OperatorAlgebras.squeeze_implementable
