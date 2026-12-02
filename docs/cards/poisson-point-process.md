# Statement card: Poisson point processes on measure spaces (RN1)

| | |
|---|---|
| Result | partly on `main`, finite intensity: `Lightlike/CausalSets/PoissonProcessCounts/` (`cond_poissonProcess_count`, `not_indepCount_sample`); the milestone RN1 (v2.0), whose checklist is to be written. Elsewhere (cite only): Tau Ceti `IsPoissonRandomMeasure`, `isPoissonRandomMeasure_poissonLaw` (σ-finite intensity) |
| Source | G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge (2017), chapter "Poisson Processes" (read in the authors' preliminary edition, stoch.math.kit.edu, version of 21 Aug 2017; the printed edition was not compared) |
| Card written | 2 Dec 2026; updated the same day after Definition 3.1, Theorem 3.6 and Proposition 3.8 were read in the preliminary edition |

## 1. The source

Read (preliminary edition):
- Definition 3.1: "Let λ be an s-finite measure on X. A Poisson process with intensity measure λ is a point process η on
  X with the following two properties: (i) For every B ∈ X the distribution of η(B) is Poisson with parameter λ(B) …
  (ii) For every m ∈ N and all pairwise disjoint sets B1, …, Bm ∈ X the random variables η(B1), …, η(Bm) are
  independent".
- Theorem 3.6 (Existence theorem): "Let λ be an s-finite measure on X. Then there exists a Poisson process on X with
  intensity measure λ."
- Proposition 3.8: for 0 < λ(X) < ∞, "η has the distribution of a mixed binomial process with mixing distribution
  Po(λ(X)) and sampling distribution Q := λ(X)⁻¹λ. The conditional distribution P(η ∈ · | η(X) = m), m ∈ N, is that
  of a binomial process with sample size m and sampling distribution Q."

The earlier summary of the claims, written before the source was read:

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

Against the source (read): m1 is Theorem 3.6 with Definition 3.1, stated in the source for **s-finite** λ, which is more
general than σ-finite. The checklist text stays σ-finite. The plan is to prove the s-finite version and derive the
σ-finite item as a corollary. m2 is Proposition 3.8 applied to the restriction of η to B. t2 matches
the source's binomial-process contrast (the library's `not_indepCount_sample`).

## 4. Conjecture check

Not a conjecture: textbook theorems, read in Last–Penrose, Definition 3.1, Theorem 3.6 and Proposition 3.8.
