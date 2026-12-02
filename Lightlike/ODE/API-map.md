# Ordinary differential equations

## Abstract (Alpha)

This API collects results on autonomous ordinary differential equations on finite-dimensional real spaces that
are used across the library. It defines the stability of an equilibrium and proves the exponential decay of the
exponential of a real square matrix whose eigenvalues all have negative real part, the linear part of the
linearized stability theorem.

## Content (Alpha)

An equilibrium of ẋ = f(x) is Lyapunov stable if solutions starting close to it stay close, asymptotically stable if
moreover solutions from a neighbourhood exist for all time and tend to it, and exponentially stable if they do so at
an exponential rate; exponential stability implies asymptotic stability [1].

For a complex linear map of a finite-dimensional space the space is the direct sum of the generalized eigenspaces,
with bounded projections, and the exponential of the map grows at most like e^{βt} for every β above the real parts
of the eigenvalues [1]. For a real square matrix whose complex eigenvalues all have negative real part,
‖e^{tA}‖ ≤ C e^{−αt} for t ≥ 0, with no symmetry assumption on A [1].

## Lean References

1. Lightlike/ODE/LinearizedStability.lean - `ODE.IsLyapunovStable`, `ODE.IsAsymptoticallyStable`,
   `ODE.IsExponentiallyStable`, `ODE.IsExponentiallyStable.isAsymptoticallyStable`,
   `ODE.exists_genEigen_decomposition`, `ODE.exists_norm_exp_smul_le`, `ODE.norm_exp_le_of_re_neg`

## References
