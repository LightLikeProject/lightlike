# Probability

## Abstract (Alpha)

This API collects general results of probability theory used across the library. It defines Poisson point processes
with an arbitrary intensity measure, proves that they exist for every s-finite (in particular every σ-finite)
intensity, that their law is determined by a finite intensity, and that, conditioned on its number of points in a set
of finite positive intensity, a Poisson process is a set of independent points there.

## Content (Alpha)

A Poisson process with intensity λ is a random measure with values in ℕ ∪ {∞}, with Poisson counts of mean λ(B) on
sets of finite intensity and independent counts on disjoint sets [1] {1}. For the finite-intensity process (a Poisson
number of independent points), counts on any finite family of disjoint sets are independent [2].

For every s-finite λ, the superposition of independent finite processes of the pieces of λ is a Poisson process with
intensity λ; hence Poisson processes exist for every σ-finite intensity [3] {1}.

The law of a random measure is determined by the joint laws of its values on finitely many disjoint sets; so two
Poisson processes with the same finite intensity have the same law [4] {1}.

The restriction of a Poisson process to a set is a Poisson process with the restricted intensity, and, given
N(B) = n for 0 < λ(B) < ∞, the restriction to B has the law of n independent points with distribution
λ(· ∩ B)/λ(B) [5] {1}. The count of a set of finite intensity has mean and variance λ(B) [6]. A Poisson process with
Lebesgue intensity on ℝ exists and satisfies these statements, and it has infinitely many points almost surely [7].

A binomial process (a fixed number of independent points) has dependent counts on disjoint sets of positive
measure, so it is not a Poisson process for any intensity [8].

The finite-intensity process itself, and the dependence of the counts of a fixed number of independent points, are in
`Lightlike/CausalSets/PoissonProcessCounts/`.

## Lean References

1. Lightlike/Probability/PoissonProcess/Basic.lean - `Probability.IsPoissonProcess`, `Probability.IsPoissonProcess.eq_top_ae`,
   `Probability.IsCountingSum`, `Probability.IsPoissonProcess.isCountingSum`
2. Lightlike/Probability/PoissonProcess/FiniteIndependence.lean - `Probability.integral_poissonProcess_exp_sum`,
   `Probability.iIndepFun_poissonProcess_ptCount`
3. Lightlike/Probability/PoissonProcess/Existence.lean - `Probability.map_superN_apply`,
   `Probability.iIndepFun_superN`, `Probability.superN_eq_top_ae`, `Probability.exists_isPoissonProcess_of_sFinite`,
   `Probability.exists_isPoissonProcess`
4. Lightlike/Probability/PoissonProcess/Uniqueness.lean - `Probability.ext_of_map_disjoint`,
   `Probability.IsPoissonProcess.map_counts`, `Probability.IsPoissonProcess.map_eq`
5. Lightlike/Probability/PoissonProcess/Conditioning.lean - `Probability.IsPoissonProcess.restrict`,
   `Probability.isPoissonProcess_configMeasure`, `Probability.IsPoissonProcess.cond_restrict`
6. Lightlike/Probability/PoissonProcess/Moments.lean - `Probability.IsPoissonProcess.integral_count`,
   `Probability.IsPoissonProcess.variance_count`
7. Lightlike/Probability/PoissonProcess/Tests.lean - `Probability.lebesgue_count_unit`,
   `Probability.lebesgue_count_univ`, `Probability.lebesgue_cond_unit`
8. Lightlike/Probability/PoissonProcess/Binomial.lean - `Probability.not_indepFun_binomialMeasure`,
   `Probability.not_isPoissonProcess_binomialMeasure`

## References

1. G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2017).
