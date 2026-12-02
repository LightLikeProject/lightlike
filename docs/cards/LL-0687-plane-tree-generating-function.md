# Statement card: the generating function and the asymptotics of plane trees (LL-0687)

| | |
|---|---|
| Result | `Lightlike.PlaneTree.planeTree_generatingFunction`, `Lightlike.PlaneTree.count_eq_catalan`, `Lightlike.PlaneTree.catalan_isEquivalent`, entry LL-0687 (area GFT, milestone RN3) |
| File | `Lightlike/GFT/CatalanAsymptotics/PlaneTreeGeneratingFunction.lean`, lines 40–52 (`OrderedTree`, `edges`), 106 (`count`), 109 and 356 (theorems); `Lightlike/GFT/CatalanAsymptotics/CatalanAsymptotics.lean`, line 80 |
| Source | S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*, arXiv:1112.0510v1 (2 Dec 2011), Theorem 17.11, eq. (17.13) (printed p. 77) |
| Card written | 2 Dec 2026, from the rendered p. 77 of the arXiv PDF and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 77) "In the case ν ⩾ 1 and σ² = τΨ′(τ) < ∞ (which is automatic if ν > 1), i.e. our case Iα, Theorem 17.6 can be sharpened substantially as follows […].

> **Theorem 17.11.** Let w = (w_k), τ and σ² be as in Theorem 7.1, and let d := span(w). If ν ⩾ 1 and σ² < ∞, then, for n ≡ 1 (mod d),
>
> Z_n ∼ d/√(2πσ²) · Φ(τ)ⁿ τ^{1−n} / n^{3/2} = d √(Φ(τ)/(2πΦ″(τ))) (Φ(τ)/τ)ⁿ n^{−3/2}. (17.13)"

Here Z_n is the total weight of the ordered rooted trees with n nodes for the weight sequence w, Φ(t) = Σ w_k t^k is its generating function, and τ is fixed by Theorem 7.1 (in the case ν ⩾ 1, the solution of τΦ′(τ) = Φ(τ)). Theorem 7.1 and the definitions of Z_n and Φ were not read for this card at their own locations; they are stated here as Theorem 17.11 uses them.

## 2. The Lean statement, verbatim

```lean
inductive OrderedTree : Type
  | node : List OrderedTree → OrderedTree

noncomputable def count (n : ℕ) : ℕ := Nat.card {t : OrderedTree // t.edges = n}

theorem count_eq_catalan (n : ℕ) : count n = catalan n

theorem planeTree_generatingFunction :
    genSeries ^ 2 * PowerSeries.X + 1 = genSeries ∧
    (∀ z : ℂ, ‖z‖ < 1 / 4 → Summable fun n => (count n : ℂ) * z ^ n) ∧
    (∀ z : ℂ, 1 / 4 < ‖z‖ → ¬ Summable fun n => (count n : ℂ) * z ^ n) ∧
    (∀ z ∈ ball (0 : ℂ) (1 / 4), z ≠ 0 → gf z = (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z)) ∧
    (∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball (1 / 4) (1 / 8)) ∧ AnalyticOnNhd ℂ B (ball (1 / 4) (1 / 8)) ∧
      B (1 / 4) ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) (1 / 4) ∩ ball (1 / 4) (1 / 8), gf z = A z - B z * (1 - 4 * z) ^ (1 / 2 : ℂ)) ∧
    (¬ ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ (1 / 4 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ F U ∧
      Set.EqOn F gf (U ∩ ball (0 : ℂ) (1 / 4))) ∧
    (∀ n, count n = catalan n) ∧
    (fun n : ℕ => (count n : ℝ)) ~[atTop] fun n : ℕ => (4 : ℝ) ^ n / (√Real.pi * (n : ℝ) ^ (3 / 2 : ℝ))
```

`genSeries` is the formal power series `Σ count n · Xⁿ` and `gf z = Σ count n · zⁿ` its sum over ℂ.

## 3. Dictionary

| Lean | Meaning | Janson |
|---|---|---|
| `OrderedTree` | a root with an ordered list of subtrees | an ordered rooted (plane) tree |
| `count n` | the number of plane trees with `n` edges | Z_{n+1} for the weights w_k = 1, k ⩾ 0 (difference 1) |
| `catalan n` | the Catalan number `C_n` | — |
| the last conjunct | `count n ∼ 4ⁿ / (√π n^{3/2})` | (17.13) for w_k = 1 (difference 2) |
| `genSeries ^ 2 * X + 1 = genSeries` | `T = 1 + zT²` | not part of Theorem 17.11 (difference 3) |

## 4. Differences from the source

1. **Counting by edges, not by nodes** (kind: convention). Janson's Z_n counts trees with n nodes; Lean's `count n` counts plane trees with n edges, so `count n = Z_{n+1}` for the weight sequence w_k = 1.
2. **The special case w_k = 1** (kind: narrower range; the milestone's case). Lean proves the asymptotics for plane trees only, not for general weight sequences. With w_k = 1: Φ(t) = 1/(1 − t); τΦ′(τ) = Φ(τ) gives τ = 1/2; Φ(τ) = 2, Φ″(τ) = 16, Φ(τ)/τ = 4 and span(w) = d = 1, so (17.13) reads Z_n ∼ (1/(4√π)) 4ⁿ n^{−3/2}. At n = m + 1 this is 4^m (m + 1)^{−3/2}/√π ∼ 4^m m^{−3/2}/√π, Lean's last conjunct. Numerical evidence, not proof (SymPy, exact Catalan numbers): the ratio of `catalan (n − 1)` to the specialised (17.13) is 1.00188 at n = 200 and 1.00019 at n = 2000; the control weights w_k = 1 for k ⩽ 2 (Motzkin trees) give the rate 3, not 4.
3. **The generating-function statements** (kind: not compared). The functional equation, the radius 1/4, the closed form, the square-root singularity and the absence of an analytic continuation at 1/4 are not part of Theorem 17.11. Janson's generating-function relations for simply generated trees were not read at a cited location for this card, so their comparison is pending.
4. **The proof route** (no difference in the statement). Janson proves (17.13) by a local central limit theorem; Lean proves the plane-tree case from Mathlib's asymptotics of the central binomial coefficient (`centralBinom_isEquivalent`) and `count_eq_catalan`.

## 5. Why each hypothesis is needed

The Lean statement has no hypotheses. Janson's hypotheses hold in the special case: ν ⩾ 1 because Φ(t) = 1/(1 − t) has radius 1 and tΦ′(t)/Φ(t) = t/(1 − t) → ∞ as t → 1 (taking ν as that limit, Janson's definition as recalled, not read for this card); σ² < ∞ because τ = 1/2 lies inside the radius; d = 1 because w_k > 0 for every k, so (17.13) holds for every n.
