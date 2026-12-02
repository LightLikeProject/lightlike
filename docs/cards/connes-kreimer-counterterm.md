# Statement card: the Connes–Kreimer Hopf algebra and the BPHZ counterterm (FT2 m1)

| | |
|---|---|
| Result | not written yet: the milestone FT2 (v2.0), item m1 of `docs/tasks/checklists.yaml` (pieces p1, p2) |
| Files | to be chosen by the stream, on Mathlib's `Mathlib/RingTheory/HopfAlgebra/` (`HopfAlgebra.ofAntipodeOfAdjoin`, `AlgHom.convGroup`) |
| Source | A. Connes, D. Kreimer, arXiv:hep-th/9912092, eqs. (21)–(29) and (48); D. Kreimer, arXiv:q-alg/9707029 |
| Card written | 2 Dec 2026, from the arXiv PDFs (text extracted; the passages below read) |

## 1. The source, word for word

Kreimer (q-alg/9707029), summary of results: "the antipode S[R[X]] coincides with the counterterm Z[X] for a given
graph X".

Connes–Kreimer, the BPHZ recursion with T the minimal-subtraction projection (21)–(23): for a 1PI graph Γ without
subdivergences "C(Γ) = −T(U(Γ))" (25), "R(Γ) = U(Γ) + C(Γ)" (26); with subdivergences "C(Γ) = −T(R̄(Γ))" (27),
"R(Γ) = R̄(Γ) − T(R̄(Γ))" (28), where "R̄(Γ) = U(Γ) + Σ_{γ⊂Γ} C(γ) U(Γ/γ)" (29). And "γ₋(z) = χ_z ∘ C,
γ₊(z) = χ_z ∘ R" (48), the Birkhoff decomposition γ = γ₋^{−1} γ₊.

## 2. The intended Lean statements

- p1: the Hopf algebra H_R of rooted forests over ℚ (or graphs), with the coproduct by admissible cuts
  Δ(t) = t ⊗ 1 + 1 ⊗ t + Σ_c P^c(t) ⊗ R^c(t), coassociative, and the antipode S(t) = −t − Σ_c S(P^c(t)) R^c(t).
- p2: for a commutative algebra A with a Rota–Baxter projection T (T(xy) + T(x)T(y) = T(T(x)y + xT(y))), every
  character φ : H → A factors as φ = φ₋^{*−1} * φ₊, with φ₋ = −T(φ̄) defined recursively, φ₋ = S_T^φ.
- m1: φ₋, the BPHZ counterterm map C, is the antipode twisted by T: on generators,
  C(Γ) = −T(φ(Γ) + Σ C(γ) φ(Γ/γ)).

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| "the antipode S[R[X]]", the antipode twisted by the renormalization map | "the antipode as the BPHZ counterterm map" | **Difference** (reported; the checklist item m1 follows the source). The untwisted antipode composed with the Feynman rules is the inverse of the unrenormalized character, not the counterterm. |
| Feynman graphs (CK 2000) or rooted trees (Kreimer 1998) | trust checks on small rooted trees | The rooted-tree algebra is the universal case; the statement names which one it uses. |

## 4. Conjecture check

Not a conjecture: published theorems (Kreimer 1998; Connes–Kreimer 2000), read at the locations above. The
done-when's wording differs from them as stated in §3.
