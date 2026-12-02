# Statement card: linearized stability of an equilibrium (DS1)

| | |
|---|---|
| Result | not written yet: the milestone DS1 (v2.0), whose checklist is to be written. Closest here: Mathlib's matrix exponential; elsewhere (cite only): Tau Ceti `exists_norm_exp_smul_le_of_aeval_eq_zero` and `ExponentialDichotomy/Hyperbolic.lean` |
| Source | L. Perko, *Differential Equations and Dynamical Systems*, Springer (2001), chapter "Linear Systems in ℝⁿ" (cited; not read: no open copy) |
| Card written | 2 Dec 2026. The source was not read, so the comparison is pending |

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

## 4. Conjecture check

Not a conjecture: textbook theorem. The comparison is pending until the source is read at its location.
