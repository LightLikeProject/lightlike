# Statement card: the SL(2,ℂ) principal series restricted to SU(2) (LL-0017)

| | |
|---|---|
| Result | `Lightlike.Lorentz.principalSeries_isHilbertSum` and `Lightlike.Lorentz.intertwiner_eq_smul` (with `intertwiner_eq_zero`, `principalSeries_suV`), entry LL-0017 (area Lorentz, milestone HA1 item m1) |
| File | `Lightlike/Lorentz/SU2Decomposition.lean`, lines 194, 202, 297, 306, 324 |
| Source | P. Martin-Dussaud, *A Primer of Group Theory for Loop Quantum Gravity and Spin-foams*, arXiv:1902.08439 (2019), §7.3.4 "SU(2)-realisation" (pp. 65-66) and §7.3.5 "Canonical basis", eqs. (37)-(38) (pp. 66-67); the catalogue cites §7.3.4 |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (read: §7.3.4 in full and §7.3.5 to eq. (40), pp. 65-67) and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(§7.3.4, p. 65.) "Following Rühl ([46] p. 57), we are going to build another realisation of the unitary principal representations." It realises the principal series (p, k) on a space D^(p,k)[u] of functions φ on SU(2) with the covariance property (31), "κ*F(e^{iθσ₃}u) = e^{−2iθk} κ*F(u)", and states (p. 66): "Thus D^(p,k)[u] is a third equivalent realisation of the unitary principal series."

(§7.3.5, pp. 66-67.)

> Thus, the covariance property is satisfied if m = −k, and so ∀j ∈ {|k|, |k| + 1, ...}, ∀q ∈ {−j, ..., j}, D^j_{−k,q} ∈ D^(p,k)[u]. (37)

> Since the D^j_{mn}(u) form a basis of L²(SU(2)), we show easily that the subset exhibited in (37) form a basis of D^(p,k)[u]. Another consequence is the following decomposition of D^(p,k)[u] into irreps of SU(2): D^(p,k)[u] ≅ ⊕_{j=|k|}^{∞} Q_j. (38)

The labels (p, k) are those of Rovelli–Vidotto and Barrett in the translation table of §7.2 (p. 62): (p, k) = (ρ_MD/2, m/2), with (ρ_MD, m) the labels of (10).

## 2. The Lean statements, verbatim

```lean
noncomputable def suV (ℓ : ℕ) : Espace (dsp n ℓ) →ₗᵢ[ℂ] L2C

theorem principalSeries_suV (ℓ : ℕ) (u : SU2) (x : Espace (dsp n ℓ)) :
    principalSeries n ρ (SL2C.ofSU2 u) (suV n ρ ℓ x) = suV n ρ ℓ (spinE (dsp n ℓ) u x)

theorem principalSeries_isHilbertSum :
    IsHilbertSum ℂ (fun ℓ => Espace (dsp n ℓ)) (suV n ρ)

theorem intertwiner_eq_zero {m : ℕ} (hm : ∀ ℓ : ℕ, m ≠ 2 * ℓ + n.natAbs)
    {S : (Fin (m + 1) → ℂ) →ₗ[ℂ] L2C} (hS : IsPSIntertwiner n ρ S) : S = 0

theorem intertwiner_eq_smul (ℓ : ℕ) {S : (Fin (dsp n ℓ + 1) → ℂ) →ₗ[ℂ] L2C}
    (hS : IsPSIntertwiner n ρ S) :
    ∃ c : ℂ, ∀ x, S x = c • suV n ρ ℓ (WithLp.toLp 2 x)
```

in `namespace Lightlike.Lorentz` with `variable (n : ℤ) (ρ : ℝ)`; `dsp n ℓ = 2ℓ + |n|` is the doubled spin of level `ℓ`, `Espace m` is `ℂ^{m+1}` with the `L²` norm, `spinE m u` is the spin-`m/2` representation `spinMat m` of `Lightlike/SU2/SpinRep.lean`, and `IsPSIntertwiner n ρ S` says that `S` intertwines a spin representation with `π|_{SU(2)}`.

## 3. Dictionary

| Lean | Meaning | Martin-Dussaud |
|---|---|---|
| `principalSeries n ρ` on `L²(ℂ)` | the principal series `(k, ρ)`, `k = n/2` | (p, k) = (ρ, n/2), realised on L²(ℂ) (§7.2) or on D^(p,k)[u] (§7.3.4) |
| `ℓ ↦ dsp n ℓ = 2ℓ + |n|` | the spins `j = |k| + ℓ`, doubled | j ∈ {|k|, |k| + 1, …} of (37)-(38) |
| `suV n ρ ℓ`, `principalSeries_suV` | an isometric SU(2)-intertwiner from spin `j` into `L²(ℂ)` | the embedding of Q_j in (38), spanned by D^j_{−k,q} |
| `IsHilbertSum` | the ranges are mutually orthogonal and span a dense subspace | the decomposition (38) as a Hilbert direct sum |
| `intertwiner_eq_zero`, `intertwiner_eq_smul` | no other spin occurs, and each `j = |k| + ℓ` occurs once | the index set of (38): each j ≥ |k| once, no others |

## 4. Differences from the source

1. **Realisation** (kind: representation). Martin-Dussaud reads the decomposition in the SU(2)-realisation D^(p,k)[u], where the summands are spanned by Wigner functions; Lean states it on `L²(ℂ)`, the realisation of §7.2, with the summands as the ranges of explicit isometries `suV`. The two realisations are intertwined by (34)-(35); that equivalence is not used or stated in Lean.
2. **Multiplicity one as a separate statement** (kind: stronger; nothing to approve). (38) is a decomposition; that each j occurs once and no other spin occurs is read off its index set. Lean proves it as two theorems: every SU(2)-intertwiner from a spin not of the form `|k| + ℓ` vanishes (`intertwiner_eq_zero`), and every intertwiner from spin `|k| + ℓ` is a multiple of `suV n ρ ℓ` (`intertwiner_eq_smul`).
3. **Labels** (kind: convention). Martin-Dussaud's (p, k) are Lean's (ρ, n/2); see the LL-0015 card for the exponent comparison. In particular j runs over |k|, |k| + 1, … with j − k ∈ ℤ, which is `dsp n ℓ = 2ℓ + |n|` in doubled units.
4. **Location** (kind: citation). The decomposition (38) is in §7.3.5 (p. 67), one subsection after the cited §7.3.4, which builds the realisation it is read in.
5. **Reading caveat.** The text was read from a PDF text extraction; the formulas quoted above lost no symbols that change their meaning, but the rendered page was not compared.

## 5. Why each hypothesis is needed

- **`n : ℤ`, `ρ : ℝ`, no other hypothesis.** The decomposition holds for every principal-series representation; `ρ` enters the isometries `suV` (through `tlin`) but not the spins that occur.
- **`hm` in `intertwiner_eq_zero`.** It excludes exactly the spins that do occur; for `m = 2ℓ + |n|` the intertwiners are the multiples of `suV n ρ ℓ` (`intertwiner_eq_smul`), not zero.
- **`IsPSIntertwiner`.** Multiplicity is a statement about SU(2)-intertwiners; without it `S` is an arbitrary linear map.
