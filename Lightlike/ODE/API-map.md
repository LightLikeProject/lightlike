# Ordinary differential equations

## Abstract (Alpha)

This API collects results on autonomous ordinary differential equations on finite-dimensional real spaces that
are used across the library. It defines the stability of an equilibrium and proves the exponential decay of the
exponential of a real square matrix whose eigenvalues all have negative real part, the linear part of the
linearized stability theorem, and the theorem itself: an equilibrium of a C¹ field at which every eigenvalue of the
derivative has negative real part is exponentially stable; if some eigenvalue has positive real part, it is unstable.

## Content (Alpha)

An equilibrium of ẋ = f(x) is Lyapunov stable if solutions starting close to it stay close, asymptotically stable if
moreover solutions from a neighbourhood exist for all time and tend to it, and exponentially stable if they do so at
an exponential rate; exponential stability implies asymptotic stability [1].

For a complex linear map of a finite-dimensional space the space is the direct sum of the generalized eigenspaces,
with bounded projections, and the exponential of the map grows at most like e^{βt} for every β above the real parts
of the eigenvalues [1]. For a real square matrix whose complex eigenvalues all have negative real part,
‖e^{tA}‖ ≤ C e^{−αt} for t ≥ 0, with no symmetry assumption on A [1].

Near an equilibrium a solution follows the linear flow: if f(x) is D(x − x₀) up to ε ‖x − x₀‖, the solution differs
from x₀ + e^{tD}(x(0) − x₀) by at most ε ‖x(0) − x₀‖ t e^{(2‖D‖+1)t} while it stays near x₀ [2]. Hence the linearized
stability theorem: for f : ℝⁿ → ℝⁿ of class C¹ with f(x₀) = 0, if every eigenvalue of Df(x₀) has negative real part,
then x₀ is exponentially stable, and so asymptotically stable [2] {1}.

For a complex linear map, the generalized eigenspaces whose eigenvalues have real part at least σ₊ and those with
real part at most σ₋ < σ₊ give a splitting that commutes with e^{tB}, on which e^{tB} grows at least like e^{bt} and
at most like e^{at} for any b < σ₊ and a > σ₋ [3]. Hence linearized instability: if some eigenvalue of Df(x₀) has
positive real part, x₀ is not Lyapunov stable, whatever the other eigenvalues are, imaginary ones included [3] {2}.
At a hyperbolic fixed point of ẋ = Ax + N(x), N C¹ with N(0) = 0 and DN(0) = 0, the orbits that stay near it in the
past (future) decay exponentially, ‖γ(τ)‖ ≤ C e^{βτ} ‖γ(0)‖ for τ ≤ 0 (‖γ(t)‖ ≤ C e^{−βt} ‖γ(0)‖ for t ≥ 0), for every
rate β below the rate of an exponential dichotomy of A, the estimate (9.21) of Teschl's Theorem 9.4 [6] {1}.

Both theorems hold for f of class C¹ only on an open set containing x₀, as Teschl and Berglund state them: stability
of an equilibrium depends only on the field near it, since solutions that start close enough stay in a small ball,
and a field of class C¹ on an open set agrees near x₀ with its product with a bump function, which is C¹ everywhere
and has the same derivative at x₀ [4].

Trust checks: ẋ = −x is asymptotically stable and ẋ = x is not; the centre ẋ = (−y, x) satisfies the hypothesis of
neither theorem; the Jordan block with rows (−1, 100) and (0, −1), whose symmetric part is not negative definite, is
asymptotically stable [5]. The field equal to −x on the open unit ball and to 0 outside it, not continuous, is
exponentially stable at 0 by the open-set form [5].

## Lean References

1. Lightlike/ODE/LinearizedStability.lean - `ODE.IsLyapunovStable`, `ODE.IsAsymptoticallyStable`,
   `ODE.IsExponentiallyStable`, `ODE.IsExponentiallyStable.isAsymptoticallyStable`,
   `ODE.exists_genEigen_decomposition`, `ODE.exists_norm_exp_smul_le`, `ODE.norm_exp_le_of_re_neg`
2. Lightlike/ODE/Linearization.lean - `ODE.norm_sub_exp_le`, `ODE.isExponentiallyStable_of_re_neg`,
   `ODE.isExponentiallyStable_of_re_neg_of_contDiffOn`
3. Lightlike/ODE/Instability.lean - `ODE.exists_spectral_split`, `ODE.exists_spectral_gap`,
   `ODE.not_isLyapunovStable_of_re_pos`, `ODE.not_isLyapunovStable_of_re_pos_of_contDiffOn`
4. Lightlike/ODE/OpenDomain.lean - `ODE.IsExponentiallyStable.of_eqOn_ball`, `ODE.IsLyapunovStable.of_eqOn_ball`,
   `ODE.exists_contDiff_eventuallyEq`
5. Lightlike/ODE/TestsStability.lean - `ODE.neg_isAsymptoticallyStable`, `ODE.id_not_isLyapunovStable`,
   `ODE.centre_not_re_neg`, `ODE.centre_not_re_pos`, `ODE.jordan_symm_not_negDef`,
   `ODE.jordan_isAsymptoticallyStable`, `ODE.cutoffNeg_isExponentiallyStable`
6. Lightlike/ODE/StableManifold/Decay.lean - `ODE.ExpDichotomy.norm_lpSol_le_exp_Pu`,
   `ODE.exists_local_unstable_graph_decay`, `ODE.exists_local_stable_graph_decay`, `ODE.hyperbolic_local_manifolds_decay`

## References

1. G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140,
   American Mathematical Society (2012).
2. N. Berglund, *Geometrical Theory of Dynamical Systems*, lecture notes, ETH Zürich (2001), arXiv:math/0111177.
