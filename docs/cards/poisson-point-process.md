# Statement card: Poisson point processes on measure spaces (RN1)

| | |
|---|---|
| Result | partly on `main`, finite intensity: `Lightlike/CausalSets/PoissonProcessCounts/` (`cond_poissonProcess_count`, `not_indepCount_sample`); the milestone RN1 (v2.0), whose checklist is to be written. Elsewhere (cite only): Tau Ceti `IsPoissonRandomMeasure`, `isPoissonRandomMeasure_poissonLaw` (σ-finite intensity) |
| Source | G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge (2017), chapter "Poisson Processes" (the authors' online copy could not be fetched as a PDF; not read) |
| Card written | 2 Dec 2026. The source was not read, so the comparison is pending |

## 1. The source

Not read. The claims are the standard ones, as in Last–Penrose chapter 3 (PROXY, from the chapter title and the
standard literature):

- existence of a Poisson process with any s-finite (in particular σ-finite) intensity measure λ;
- counts on disjoint sets independent and Poisson(λ(B));
- given N(B) = n, the restriction to a set B with 0 < λ(B) < ∞ is a sample of n independent points with law
  λ(· ∩ B)/λ(B).

## 2. The intended Lean statements

- m1 (existence): for a σ-finite measure λ on a measurable space, there is a random counting measure N with
  N(B) ~ Poisson(λ(B)) for every B with λ(B) < ∞, and N(B₁), …, N(B_k) independent for disjoint B₁, …, B_k.
- m2 (conditioning): for 0 < λ(B) < ∞, the law of N restricted to B, conditioned on N(B) = n, is that of
  Σ_{i≤n} δ_{Xᵢ} with X₁, …, X_n i.i.d. of law λ(· ∩ B)/λ(B).
- t1: E N(B) = Var N(B) = λ(B). t2: the binomial process has dependent counts (on `main`: `not_indepCount_sample`).

## 3. Differences

The library's version is for finite intensity. σ-finite intensity is the milestone's generality ("on measure
spaces"); the finite case is a special case and counts as partial.

## 4. Conjecture check

Not a conjecture: textbook theorems. The comparison is pending until the source is read at its location.
