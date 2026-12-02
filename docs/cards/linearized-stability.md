# Statement card: linearized stability of an equilibrium (DS1)

| | |
|---|---|
| Result | not written yet: the milestone DS1 (v2.0), whose checklist is to be written. Closest here: Mathlib's matrix exponential; elsewhere (cite only): Tau Ceti `exists_norm_exp_smul_le_of_aeval_eq_zero` and `ExponentialDichotomy/Hyperbolic.lean` |
| Source | L. Perko, *Differential Equations and Dynamical Systems*, Springer (2001), chapter "Linear Systems in ℝⁿ" (cited; not read: no open copy) |
| Card written | 2 Dec 2026. The registered source (Perko) was not read, so that comparison is pending. Updated the same day with open-copy statements read in G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (preliminary version), Theorem 6.10, and N. Berglund, *Geometrical theory of dynamical systems*, arXiv:math/0111177, Corollary 2.2.11 |

## 1. The source

Not read. The claim is the classical linearized stability theorem (Lyapunov; Perko's chapters 1–2). For ẋ = f(x)
with f of class C¹ on ℝⁿ and f(x₀) = 0: if every eigenvalue of Df(x₀) has negative real part, x₀ is asymptotically
stable, with an exponential rate; if one eigenvalue has positive real part, x₀ is unstable.

## 2. The intended Lean statements

- m1: f : ℝⁿ → ℝⁿ C¹ with f x₀ = 0 and every eigenvalue of Df(x₀) with Re < 0 ⇒ there are δ, C, α > 0 such that
  every solution with ‖x(0) − x₀‖ < δ exists for all t ≥ 0 and ‖x(t) − x₀‖ ≤ C e^{−αt} ‖x(0) − x₀‖.
- m2: some eigenvalue with Re > 0 ⇒ x₀ is not Lyapunov stable.
- Both for a non-symmetric Df(x₀): the trust check is the Jordan block [[−1, 100], [0, −1]], stable although its
  symmetric part is not negative definite.

## 3. Differences

None known. The milestone's "for a non-symmetric Df(x₀)" excludes a proof through the symmetric part alone (a
Lyapunov function from the Lyapunov equation is the standard route).

## 3a. Open-copy statements, matches and differences from the done-when

- Teschl, Theorem 6.10 (Exponential stability via linearization): "Suppose f ∈ C¹ has a fixed point x0 and suppose that
  all eigenvalues of the Jacobian matrix at x0 have negative real part. Then x0 is exponentially stable." This matches
  m1.
- Berglund, Corollary 2.2.11: "Assume x⋆ is an equilibrium point such that A = ∂f/∂x(x⋆) has at least one eigenvalue
  with positive real part. Then x⋆ is unstable." This matches m2 with no hyperbolicity assumption. Its proof uses
  Lyapunov matrices for the stable and unstable blocks and Chetaev's theorem, and handles purely imaginary eigenvalues.
  Teschl's own instability statement (after Theorem 9.5) assumes a hyperbolic fixed point, so it is narrower than m2.
- The non-symmetric trust check ([[−1, 100], [0, −1]]) is consistent with both: neither proof uses the symmetric part.

## 4. Conjecture check

Not a conjecture: textbook theorem. The comparison is pending until the source is read at its location.
