# Statement card: the implications between the pointwise energy conditions (LL-0306)

| | |
|---|---|
| Result | `Lightlike.weakEC_of_dominantEC`, `Lightlike.nullEC_of_weakEC`, `Lightlike.nullEC_of_strongEC`, `Lightlike.nullEC_of_dominantEC`, entry LL-0306 (area Spacetime, milestone GE14 item m1) |
| File | `Lightlike/Spacetime/EnergyConditionsImplications.lean`, lines 73, 77, 86 and 90; the definitions in `Lightlike/Spacetime/EnergyConditions.lean`, lines 194–212 |
| Source | E. Curiel, *A Primer on Energy Conditions*, arXiv:1405.0403 (2014), §2.1 "Pointilliste Energy Conditions": the list of conditions (p. 6) and the implications stated on pp. 7–8 |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (pp. 3, 6–8) and the Lean files named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 6) The physical forms of the conditions:

> null energy condition (NEC) … physical: for any null vector k^a, T_mn k^m k^n ≥ 0
> weak energy condition (WEC) … physical: for any timelike vector ξ^a, T_mn ξ^m ξ^n ≥ 0
> strong energy condition (SEC) … physical: for any timelike vector ξ^a, (T_mn − ½ T g_mn) ξ^m ξ^n ≥ 0
> dominant energy condition (DEC) … physical: 1. for any timelike vector ξ^a, T_mn ξ^m ξ^n ≥ 0, and T^a_n ξ^n is causal; 2. for any two co-oriented timelike vectors ξ^a and η^a, T_mn ξ^m η^n ≥ 0

(p. 3) "'T' to the trace of T_ab (T^n_n)", in a four-dimensional spacetime; "For conventions about the metric signature … I follow Malament (2012b)".

(p. 7) "It is easy to see, by considerations of continuity, that the WEC implies the NEC."

(p. 8) "The SEC does not imply the WEC, for the SEC can be satisfied even if the ordinary mass-density is negative. The SEC does, however, imply the NEC." … "the SDEC implies the DEC, which implies the WEC."

## 2. The Lean statement, verbatim

```lean
def NullEC (g T : V →L[ℝ] V →L[ℝ] ℝ) : Prop := ∀ k : V, g k k = 0 → 0 ≤ T k k
def WeakEC (g T : V →L[ℝ] V →L[ℝ] ℝ) : Prop := ∀ v : V, g v v < 0 → 0 ≤ T v v
def StrongEC [FiniteDimensional ℝ V] (g T : V →L[ℝ] V →L[ℝ] ℝ) (hg : IsLorentzianForm 4 g) : Prop :=
  ∀ v : V, g v v < 0 → 0 ≤ T v v - (1 / 2) * traceG g T hg.bilinForm_nondegenerate * g v v
def DominantEC [FiniteDimensional ℝ V] (g T : V →L[ℝ] V →L[ℝ] ℝ) (hg : IsLorentzianForm 4 g) : Prop :=
  (∀ ξ : V, g ξ ξ < 0 → 0 ≤ T ξ ξ ∧
      g (raiseT g T hg.bilinForm_nondegenerate ξ) (raiseT g T hg.bilinForm_nondegenerate ξ) ≤ 0) ∧
    ∀ ξ η : V, g ξ ξ < 0 → g η η < 0 → g ξ η < 0 → 0 ≤ T ξ η

theorem nullEC_of_weakEC (hg : IsLorentzianForm 4 g) (h : WeakEC g T) : NullEC g T
theorem nullEC_of_strongEC [FiniteDimensional ℝ V] (hg : IsLorentzianForm 4 g)
    (h : StrongEC g T hg) : NullEC g T
theorem weakEC_of_dominantEC [FiniteDimensional ℝ V] {hg : IsLorentzianForm 4 g}
    (h : DominantEC g T hg) : WeakEC g T
theorem nullEC_of_dominantEC [FiniteDimensional ℝ V] (hg : IsLorentzianForm 4 g)
    (h : DominantEC g T hg) : NullEC g T
```

Here `g` and `T` are bilinear forms on a real vector space `V` (one tangent space). `IsLorentzianForm 4 g` says `V` has a basis `e₀, …, e₃` with `g(eᵢ, eⱼ) = ηᵢⱼ`, η = diag(−1, 1, 1, 1) (`Spacetime/Lorentzian.lean`, line 62): a four-dimensional `V` with a form of signature (−, +, +, +). `traceG` is the trace `g^{ab} T_ab`, and `raiseT ξ` is the vector `T^a_n ξ^n`. The field versions (`NullECField` and so on, `EnergyConditionsField.lean`) apply these at every point.

## 3. Dictionary

| Lean | Meaning | Curiel |
|---|---|---|
| `g v v < 0`, `g k k = 0` | timelike, null (signature (−, +, +, +)) | "timelike vector ξ^a", "null vector k^a" |
| `NullEC` | `T(k, k) ≥ 0` for null `k` | NEC, physical form |
| `WeakEC` | `T(v, v) ≥ 0` for timelike `v` | WEC, physical form |
| `StrongEC` | `(T − ½ tr_g T · g)(v, v) ≥ 0` for timelike `v` | SEC, physical form; `traceG` is Curiel's `T = T^n_n` |
| `DominantEC`, first conjunct | `T(ξ, ξ) ≥ 0` and `T^a_n ξ^n` causal for timelike `ξ` | DEC, physical form 1 |
| `DominantEC`, second conjunct | `T(ξ, η) ≥ 0` for co-oriented timelike `ξ, η` (`g(ξ, η) < 0`) | DEC, physical form 2 |
| `nullEC_of_weakEC` | WEC ⟹ NEC | "the WEC implies the NEC" (p. 7) |
| `nullEC_of_strongEC` | SEC ⟹ NEC | "The SEC does, however, imply the NEC" (p. 8) |
| `weakEC_of_dominantEC` | DEC ⟹ WEC | "the DEC, which implies the WEC" (p. 8) |
| `nullEC_of_dominantEC` | DEC ⟹ NEC | the composite of the two |

## 4. Differences from the source

1. **Pointwise algebra** (kind: representation). Curiel states the conditions on a spacetime, for all vectors at every point. Lean states them for one pair of forms `(g, T)` on one vector space, and the field versions apply them pointwise. The implications are pointwise in both.
2. **The DEC is the conjunction of Curiel's two physical forms** (kind: representation; the hypothesis is stronger than either form alone). Curiel lists two physical formulations, "1." and "2.", of the DEC. Lean's `DominantEC` requires both. So `weakEC_of_dominantEC` and `nullEC_of_dominantEC` assume more than either formulation. Each formulation alone also implies the WEC (form 1 contains it; form 2 at `η = ξ` gives it, since `g(ξ, ξ) < 0` makes `ξ` co-oriented with itself). That is a short argument, not a Lean theorem. PROXY.
3. **Causal includes the zero vector** (kind: none, noted). Lean's "causal" is `g(Tξ, Tξ) ≤ 0`, which includes `Tξ = 0`, as Curiel's "causal" must for `T = 0`. Likewise `NullEC` quantifies over all `k` with `g(k, k) = 0`, including `k = 0`, where the condition is trivial.
4. **Signature** (kind: convention, with no effect). Lean uses (−, +, +, +). Curiel follows Malament for the signature and does not state it in the text read. Under `g ↦ −g` with `T_ab` fixed, the trace `T` changes sign, and both `T(ξ, ξ)` and `½ T g(ξ, ξ)` are unchanged. So each condition as written is the same in either signature, once timelike and null are read in that signature. ASSUMPTION: Malament's signature was not checked.
5. **Dimension four** (kind: scope, as in the source). `IsLorentzianForm 4 g` fixes `dim V = 4`, as Curiel's spacetime is four-dimensional. The factor ½ in the SEC is the four-dimensional one.
6. **Further implications not claimed** (kind: none). Curiel: "The SEC does not imply the WEC". The entry claims no such implication. The non-implications are on main as separate results (`cosmo_energyConditions` and the perfect-fluid equivalences of LL-0180), not as part of this entry.
7. **Catalogue note** (kind: citation; not fixed here). LL-0306 records `curiel-2014` "§2.1", check "null", and its note says "The comparison with Curiel, section 2.1, is pending: the implications are not read at that location." They are read here, on pp. 7–8 of §2.1. Updating the note is for the entry's maintainers, and nothing in the catalogue is changed by this card.
8. **Reading caveat.** Read from a PDF text extraction; the rendered pages were not compared.

## 5. Why each hypothesis is needed

- **`hg : IsLorentzianForm 4 g`** (for the null implications). The null conditions follow from the timelike ones by continuity, `k = lim (k + εw)` with `w` timelike. This needs every null vector to be a limit of timelike ones, which holds for a Lorentzian form. For a degenerate form it can fail: for `g = 0` every vector is null and none is timelike, so the WEC holds vacuously while the NEC is a condition on every `T(k, k)`.
- **`[FiniteDimensional ℝ V]`.** The trace `traceG` and the raised vector `raiseT` use the inverse of `g`, which needs a finite-dimensional space.
