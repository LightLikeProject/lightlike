# Statement card: the Parke–Taylor formula from BCFW recursion (TW4)

| | |
|---|---|
| Result | on `main`, conditional: `Lightlike.trueAmp_eq_ptN` (LL-0398), for kinematics in a class `ClosedClass G` closed under the reductions of the induction; with `trueAmp_four` and `Gen5_closed`. The milestone TW4 (v2.0), whose checklist is to be written |
| Files | `Lightlike/GR/MHVInduction.lean` and the files around it (`docs/notes/g3-074-*.md`) |
| Source | R. Britto, F. Cachazo, B. Feng, E. Witten, *Direct proof of tree-level recursion relation in Yang–Mills theory*, arXiv:hep-th/0501052 (cited at the Abstract) |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; the abstract and §1 read) and the Lean file (read) |

## 1. The source, word for word

Abstract: "Recently, by using the known structure of one-loop scattering amplitudes for gluons in Yang-Mills theory, a
recursion relation for tree-level scattering amplitudes has been deduced. Here, we give a short and direct proof of
this recursion relation based on properties of tree-level amplitudes only." §1: "We conclude this paper by using the
BCF recursion relations to show that MHV tree diagrams give the same Yang-Mills tree amplitudes as Feynman diagrams."
The Parke–Taylor formula as a consequence of the recursion is in the BCF paper they prove (Britto–Cachazo–Feng,
arXiv:hep-th/0412308, §3.1, read on 2 Dec): "We show here that the Parke-Taylor formula for MHV amplitudes (1.1) satisfies
the recursion relations. Consider the amplitude A(1⁻, 2⁺, …, (j − 1)⁺, j⁻, (j + 1)⁺, …, (n − 1)⁺, n⁺) and assume that
(1.1) is valid for all MHV amplitudes" with fewer gluons. That is an induction on n with the recursion (1.3) as the step,
the structure of the Lean proof (`trueAmp_eq_ptN`, by induction within a class closed under the reductions). BCF's
recursion is for the amplitude itself and assumes the large-z behaviour that BCFW prove. The Lean statement is for the
colour-ordered Feynman-rule amplitude, with the falloff proved (LL-0394, LL-0329), on the kinematics of the closed class.

## 2. The Lean statement on `main`, verbatim

```lean
theorem trueAmp_eq_ptN (G : ℕ → ℕ → (ℕ → Fin 2 → ℂ) → (ℕ → Fin 2 → ℂ) → Prop) (hG : ClosedClass G) :
    ∀ (m j : ℕ) (l lt : ℕ → Fin 2 → ℂ) (qs qa : Fin 2 → ℂ), G m j l lt →
      (∀ t ≤ m + 2, (t = 0 ∨ t = j) → squareBr qs (l t) ≠ 0) →
      (∀ t ≤ m + 2, ¬ (t = 0 ∨ t = j) → angleBr qa (lt t) ≠ 0) →
      trueAmp m j l lt qs qa = ptN m j lt
```

## 3. Dictionary and differences

| Milestone | Lean | Remark |
|---|---|---|
| "for all n" | for every n = m + 3 and every kinematic point in a class G with `ClosedClass G` | **Conditional**: the theorem holds on any class of kinematics closed under the reductions of the induction. A class covering all generic kinematics for every n would make it the full statement; the catalogue lists LL-0398 as conditional. |
| ⟨ij⟩⁴/(⟨12⟩⟨23⟩⋯⟨n1⟩) | `ptN m j lt`, ⟨0j⟩⁴/(⟨01⟩⋯⟨n0⟩) | Labels from 0. |
| the BCFW recursion with three-point seeds | the Feynman amplitude `trueAmp`, compared by an induction that uses the recursion's factorisation | The trust check "a shift with a boundary term at large z fails" is only prose (`docs/notes/g3-074-true-mhv-plan.md`, line 17). |

## 4. Conjecture check

Not a conjecture: published (BCF 2004; BCFW 2005, read at the abstract and §1). Until a closed class covering
generic kinematics for all n is exhibited, the library's form is conditional; the checklist item counts it as partial.
