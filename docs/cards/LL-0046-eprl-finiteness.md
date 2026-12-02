# Statement card: finiteness of the Lorentzian EPRL vertex amplitude (LL-0046)

| | |
|---|---|
| Result | `Lightlike.Lorentz.integrable_eprlIntegrand`, with `lintegral_enorm_eprlIntegrand_lt_top`, `eprlVertex_eq_integral` and the general `integrable_linkProd_inner`; entry LL-0046 (`main: true`, area Lorentz, since 0.1.0) |
| File | `Lightlike/Lorentz/EPRL.lean`, lines 124, 226, 232, 239 |
| Source | J. Engle and R. Pereira, *Regularization and finiteness of the Lorentzian LQG vertices*, Phys. Rev. D 79 (2009) 084034, arXiv:0805.4696, §4 (pp. 6-9) with eqs. (22)-(23) (p. 6) and Appendix A, Corollary 1 (p. 12); the model: J. Engle, R. Pereira, C. Rovelli, E. Livine, *LQG vertex with finite Immirzi parameter*, Nucl. Phys. B 799 (2008) 136-149, arXiv:0711.0146, abstract |
| Card written | 2 Dec 2026, from the arXiv text of Engle–Pereira (read: §3 from eq. (17) to eq. (23), §4 from eq. (24) to the end of the section including footnote 7, Appendix A: the definition (43) of an integrable graph, the statements of the analogues of Lemma 5 and Theorem 2, and Corollary 1) and the abstract of Engle–Pereira–Rovelli–Livine, and the Lean files named below (statements and definitions read, not the proofs) |

## 1. The source, word for word

The regularisation (Engle–Pereira, §3, p. 6), after the change of variables (18)-(21) and the expression (22) of the vertex as an integral over V₁, …, V₄:

> which is manifestly independent of the unintegrated group element V₅. Thus, the last integral, when performed, simply introduces a factor equal to the volume of SL(2, C), which is infinite. We regularize it by simply dropping the last integral. Incorporating the simplicity constraints in the form (12), we thus propose A_v^reg(j_f, i_t) := A_v^reg[2j_f, 2γj_f; j_f, i_t]. (23)

Footnote 5 (p. 6): "which, depending on how the V's are numbered, could be any one of the five integrals."

The finiteness statement (§4, p. 9):

> As was already noted, this in turn is then sufficient to prove that the vertex amplitude (30) is finite for all labels {ρ_f, N_f, k_ft, i_t} on the 4-simplex graph. Note this finiteness of the vertex holds even prior to imposing the simplicity constraints (12); nevertheless it is the case when (12) is satisfied that ultimately concerns us. Note this proves finiteness of the vertex for all finite gamma, as well as for the flipped case.

(The last sentence is footnote 7 in the arXiv text.) The integrability notion (Appendix A, eq. (43)): a labelled graph (Γ, Ξ) "is said to be an integrable graph if the following quantity is finite:", followed by F^Γ(Ξ), the integral over x_1, …, x_N in the hyperboloid H of the product over the links (ij) of the kernels K^{ρ_(ij), N_(ij)}_{k_ij m_ij, k_ji m_ji}(x_i, x_j) of (27). (The text extraction of the PDF used for this card shows no absolute-value bars in (43); the proof of the analogue of Theorem 2 writes the integrand with |·|. Whether (43) has them was not settled from the rendered page.) The conclusion (Appendix A, p. 12):

> Corollary 1. The 4-simplex graph, with any labelling, is integrable.

The model (Engle–Pereira–Rovelli–Livine, abstract): "We extend the definition of the "flipped" loop-quantum-gravity vertex to the case of a finite Immirzi parameter. We cover the Euclidean as well as the Lorentzian case."

## 2. The Lean statements, verbatim

```lean
theorem integrable_eprlIntegrand (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) :
    Integrable (eprlIntegrand γ J ι) haar4

theorem lintegral_enorm_eprlIntegrand_lt_top (γ : ℝ) (J : Sym2 (Fin 5) → ℕ)
    (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) : ∫⁻ x, ‖eprlIntegrand γ J ι x‖ₑ ∂haar4 < ∞

theorem eprlVertex_eq_integral (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) :
    eprlVertex γ J ι = ∫ x, eprlIntegrand γ J ι x ∂haar4

theorem integrable_linkProd_inner (n : Fin 5 → Fin 5 → ℤ) (ρ : Fin 5 → Fin 5 → ℝ)
    (u v : Fin 5 → Fin 5 → L2C) (hu : ∀ a b, ∃ C, DecaysWith C (u a b))
    (hv : ∀ a b, ∃ C, DecaysWith C (v a b)) :
    Integrable (fun x : Fin 4 → SL2C => linkProd fun a b =>
      ⟪u a b, principalSeries (n a b) (ρ a b) ((gauge x a)⁻¹ * gauge x b) (v a b)⟫_ℂ) haar4
```

in `namespace Lightlike.Lorentz`, with (same file, lines 145-214, and `Lightlike/Lorentz/StarBound.lean`, lines 80, 94, 142):

```lean
def eprlRho (γ : ℝ) (J : ℕ) : ℝ := γ * ((J : ℝ) / 2 + 1)
def eprlVertex (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) : ℂ :=
  ∑ m ∈ magBox J, intwCoeff ι m * ∫ x, eprlLinks γ J m x ∂haar4
def eprlIntegrand (γ : ℝ) (J : Sym2 (Fin 5) → ℕ) (ι : Fin 5 → (Fin 4 → ℕ) → ℂ) (x : Fin 4 → SL2C) : ℂ :=
  ∑ m ∈ magBox J, intwCoeff ι m * eprlLinks γ J m x
def gauge (x : Fin 4 → SL2C) : Fin 5 → SL2C := Fin.snoc (α := fun _ => SL2C) x 1
abbrev haar4 : Measure (Fin 4 → SL2C) := Measure.pi fun _ => haarC
def linkProd {M : Type*} [CommMonoid M] (f : Fin 5 → Fin 5 → M) : M := ∏ a : Fin 5, ∏ b ∈ Ioi a, f a b
```

`eprlLinks γ J m x` is `linkProd fun a b => eprlCoeff γ (J s(a, b)) (m a b) (m b a) ((gauge x a)⁻¹ * gauge x b)` and `eprlCoeff γ J m m' g = ⟨Y e_m, π_{J, γ(J/2+1)}(g) Y e_{m'}⟩`, with `Y e_m` (`eprlVec`) the m-th standard vector of spin J/2 in the lowest SU(2) subspace.

## 3. Dictionary

| Lean | Meaning | Engle–Pereira |
|---|---|---|
| `Fin 5`, links `s(a, b)` | the five tetrahedra of the 4-simplex and its ten triangles | the nodes and links of the 4-simplex boundary graph |
| `J s(a, b)` | the doubled SU(2) spin of the triangle `ab` | 2j_f |
| `eprlRho γ J = γ(J/2 + 1)` | the principal-series label `ρ = γ(j + 1)`, in the library's normalisation of `principalSeries n ρ` (`n = 2k`) | ρ_f = 2γj_f in their normalisation, which is `ρ = γj` in the library's (difference 1) |
| `eprlVec γ J m` | `Y e_m`: the vector of the lowest SU(2) subspace `k = j` | the projection to `k_tf = j_f` of the simplicity constraints (12) |
| `ι a : (Fin 4 → ℕ) → ℂ` | an arbitrary array of coefficients on the four legs of tetrahedron `a` | the intertwiners i_t (difference 2) |
| `gauge x`, `haar4` | `V₀, …, V₃ = x`, `V₄ = 1`; the product Haar measure on the four free variables | dropping one of the five integrations (eq. (23), footnote 5) |
| `eprlIntegrand γ J ι` | the contracted integrand `∑_m ι(m) ∏_{a<b} D_{j m_ab, j m_ba}(V_a⁻¹ V_b)` | the integrand of A_v^reg, eqs. (22)-(23) |
| `Integrable … haar4` | the integrand is absolutely integrable | "the vertex amplitude (30) is finite"; F^Γ(Ξ) < ∞ of (43) |
| `integrable_linkProd_inner` | integrability for any labels `(n, ρ)` on the links and any vectors with exponential decay | "finite for all labels {ρ_f, N_f, k_ft, i_t}" (p. 9), Corollary 1 |

## 4. Differences from the source

1. **Labels** (kind: convention). The named theorem uses `ρ = γ(j + 1)` (Ding–Rovelli's form of the EPRL labels; the module docstring of `EPRL.lean` checks that the second Casimir `kρ` is γ j(j + 1)). Engle–Pereira's (23) uses ρ_f = 2γj_f in their normalisation, which is `ρ = γj` in the library's normalisation (module docstring, "Conventions"). The two choices differ link by link, so the named theorem is not Engle–Pereira's labelling. Engle–Pereira's labelling is covered by `integrable_linkProd_inner`, which allows any labels `(n, ρ)` on each link, but the corresponding integrand is not given a name in Lean.
2. **Intertwiners** (kind: weaker in what is identified, as the catalogue note says). Lean contracts the magnetic indices with arbitrary coefficient arrays `ι`, without the ε twist on the bra legs that SU(2)-invariant intertwiners require. Every invariant intertwiner is a special array, so its integrand is covered by `integrable_eprlIntegrand`; but `eprlVertex` is not proved equal to Engle–Pereira's A_v^reg on invariant intertwiners. The coherent-state form of the vertex is related to `eprlVertex` on product arrays (`eprlVertex_eq_lorVertex`, `Lightlike/Asymptotics/Lorentzian/CoherentVertex.lean`); that narrows the gap without closing it.
3. **Only the lowest SU(2) subspace in the named theorem** (kind: scope). Engle–Pereira prove finiteness for all labels {ρ_f, N_f, k_ft, i_t}, "even prior to imposing the simplicity constraints (12)". The named theorem imposes them (`k = j`, vectors in the lowest subspace). The unconstrained case is again within `integrable_linkProd_inner`, whose hypothesis is only the exponential decay of the vectors `u a b`, `v a b` (`DecaysWith`).
4. **Which integration is dropped** (kind: convention). Engle–Pereira drop the integral over V₅; Lean sets `V₄ = 1` (indices from 0). Footnote 5 of the source says any of the five may be dropped.
5. **Every γ** (no difference). Lean: every real γ, including γ = 0. Source: "for all finite gamma, as well as for the flipped case" (γ = 0 is the flipped model, §2 after eq. (16)).
6. **Normalisation** (kind: convention). The amplitude is defined up to the normalisation of the Haar measure `haarC`; finiteness does not depend on it.
7. **Finiteness as integrability** (kind: representation). Engle–Pereira's finiteness is F^Γ(Ξ) < ∞ for the integral (43) over the hyperboloid, to which the group integral reduces (§4); Lean states `Integrable` and, equivalently, `∫⁻ ‖·‖ₑ < ∞`, and `eprlVertex_eq_integral` says that the amplitude is the integral of the integrable integrand (not Lean's junk value 0 for a non-integrable function).

## 5. Why each hypothesis is needed

- **No hypothesis on γ, J or ι.** The statement holds for all of them; the proof uses only the exponential decay of the vectors of the principal series in the lowest SU(2) subspace and the integrability of the link kernel over the 4-simplex graph (Engle–Pereira's adaptation of Baez–Barrett, the analogues of Lemma 5 and Theorem 2).
- **The dropped integration (`V₄ = 1`).** Without it the integral over the fifth group element is the infinite volume of SL(2,ℂ) (source, p. 6); the gauge-fixed integrand is the object that is finite.
- **`DecaysWith` in `integrable_linkProd_inner`.** Vectors without decay can make the link kernel non-integrable; the decay is what Engle–Pereira's bound (42) provides for the lowest-weight vectors.
