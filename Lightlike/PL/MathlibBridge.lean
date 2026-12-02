import Lightlike.PL.PachnerPL

/-!
# Pachner's theorem for Mathlib's abstract simplicial complexes

Mathlib's `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`
(`Mathlib/AlgebraicTopology/SimplicialComplex/Basic.lean`) are families of nonempty finite sets,
given as a `Set`. A finite one becomes an `SComplex` by adding the empty face
(`SComplex.ofPreAbstract`, `SComplex.ofAbstract`, in `Lightlike/PL/Complex.lean`), and the round
trips there show that nothing is lost in either direction. This file states Pachner's theorem, in
its stellar and its PL form, for complexes that come from Mathlib.

The images always contain the empty face, so the hypotheses `∅ ∈ K` and `∅ ∈ L` of
`SComplex.pachner_plHomeomorphic` are not needed here. The Mathlib complex with no faces (`⊥`)
becomes `{∅}`, the `(−1)`-sphere, not the complex with no faces.

## Main results

* `SComplex.pachner_ofPreAbstract`, `SComplex.pachner_ofAbstract`: Pachner's theorem, stellar form.
* `SComplex.pachner_plHomeomorphic_ofPreAbstract`, `SComplex.pachner_plHomeomorphic_ofAbstract`:
  Pachner's theorem, PL form.
-/

namespace Lightlike.PL
namespace SComplex

variable {V : Type*} [DecidableEq V]

/-- **Pachner's theorem for finite Mathlib complexes, stellar form.** If the first of two finite
`PreAbstractSimplicialComplex`es is a closed combinatorial manifold (with the empty face added),
the two are stellar equivalent exactly when they are related by bistellar moves. -/
theorem pachner_ofPreAbstract {n : ℕ} {P Q : PreAbstractSimplicialComplex V} (hP : P.faces.Finite)
    (hQ : Q.faces.Finite) (hK : IsClosedCombManifold n (ofPreAbstract P hP)) :
    StellarEquiv (ofPreAbstract P hP) (ofPreAbstract Q hQ) ↔
      BistellarEquiv (ofPreAbstract P hP) (ofPreAbstract Q hQ) :=
  pachner hK

/-- **Pachner's theorem for finite Mathlib complexes, PL form.** If the first of two finite
`PreAbstractSimplicialComplex`es is a closed combinatorial manifold (with the empty face added),
the two are PL homeomorphic exactly when they are related by bistellar moves. The hypotheses on
the empty face of `pachner_plHomeomorphic` hold automatically. -/
theorem pachner_plHomeomorphic_ofPreAbstract {n : ℕ} {P Q : PreAbstractSimplicialComplex V}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite) (hK : IsClosedCombManifold n (ofPreAbstract P hP)) :
    PLHomeomorphic (ofPreAbstract P hP) (ofPreAbstract Q hQ) ↔
      BistellarEquiv (ofPreAbstract P hP) (ofPreAbstract Q hQ) :=
  pachner_plHomeomorphic hK (empty_mem_ofPreAbstract P hP) (empty_mem_ofPreAbstract Q hQ)

/-- **Pachner's theorem for finite Mathlib `AbstractSimplicialComplex`es, stellar form.** -/
theorem pachner_ofAbstract {n : ℕ} {A B : AbstractSimplicialComplex V} (hA : A.faces.Finite)
    (hB : B.faces.Finite) (hK : IsClosedCombManifold n (ofAbstract A hA)) :
    StellarEquiv (ofAbstract A hA) (ofAbstract B hB) ↔
      BistellarEquiv (ofAbstract A hA) (ofAbstract B hB) :=
  pachner hK

/-- **Pachner's theorem for finite Mathlib `AbstractSimplicialComplex`es, PL form.** -/
theorem pachner_plHomeomorphic_ofAbstract {n : ℕ} {A B : AbstractSimplicialComplex V}
    (hA : A.faces.Finite) (hB : B.faces.Finite) (hK : IsClosedCombManifold n (ofAbstract A hA)) :
    PLHomeomorphic (ofAbstract A hA) (ofAbstract B hB) ↔
      BistellarEquiv (ofAbstract A hA) (ofAbstract B hB) :=
  pachner_plHomeomorphic_ofPreAbstract hA hB hK

/-- **Non-vacuity, `PreAbstractSimplicialComplex`.** The Mathlib images of the boundary of a
triangle and of its subdivision at a new vertex satisfy the hypotheses, and the PL form gives a
bistellar equivalence between them. -/
example :
    let K := boundary ({0, 1, 2} : Finset ℕ)
    let L := K.starAt {0, 1} 3
    BistellarEquiv (ofPreAbstract K.toPreAbstract K.toPreAbstract_faces_finite)
      (ofPreAbstract L.toPreAbstract L.toPreAbstract_faces_finite) := by
  intro K L
  have hA : ({0, 1} : Finset ℕ) ∈ K := by
    simp only [K]; rw [mem_boundary]; decide
  have ha : (3 : ℕ) ∉ K.verts := by
    simp only [K]; rw [verts_boundary (by decide)]; decide
  have h₀ : ∅ ∈ K := empty_mem hA
  have h₀L : ∅ ∈ L := (mem_starAt_of_notMem (by simp)).2 ⟨h₀, by simp⟩
  have hK :
      IsClosedCombManifold 1 (ofPreAbstract K.toPreAbstract K.toPreAbstract_faces_finite) := by
    rw [ofPreAbstract_toPreAbstract h₀]; exact isClosedCombManifold_boundary (by decide)
  refine (pachner_plHomeomorphic_ofPreAbstract _ _ hK).1 ?_
  rw [ofPreAbstract_toPreAbstract h₀, ofPreAbstract_toPreAbstract h₀L]
  exact PLHomeomorphic.starAt hA ⟨0, by simp⟩ ha

/-- **Non-vacuity, `AbstractSimplicialComplex`.** The boundary of the triangle on `Fin 3` has every
vertex as a face; its Mathlib image satisfies the hypotheses of the PL form. -/
example :
    let K := boundary (Finset.univ : Finset (Fin 3))
    ∃ h : ∀ v : Fin 3, {v} ∈ K,
      BistellarEquiv (ofAbstract (K.toAbstract h) K.toPreAbstract_faces_finite)
        (ofAbstract (K.toAbstract h) K.toPreAbstract_faces_finite) := by
  intro K
  have h : ∀ v : Fin 3, {v} ∈ K := fun v => by simp only [K]; rw [mem_boundary]; decide +revert
  refine ⟨h, (pachner_plHomeomorphic_ofAbstract (n := 1) _ _ ?_).1 (PLHomeomorphic.refl _)⟩
  rw [ofAbstract_toAbstract (empty_mem (h 0)) h]
  exact isClosedCombManifold_boundary (by decide)

end SComplex
end Lightlike.PL
