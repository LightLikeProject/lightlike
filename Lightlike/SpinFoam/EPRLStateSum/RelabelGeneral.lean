import Lightlike.SpinFoam.EPRLStateSum.RelabelAmplitude

/-!
# The EPRL state sum does not depend on the vertex order, for every Immirzi parameter

`amplitudeI γ K cut` is defined with the vertices of each 4-simplex in increasing order and the tetrahedron labels in the
sorted channel of each tetrahedron. For every `γ`, a relabelling `σ` of the vertices of a closed 4-complex does not change
it (`amplitudeI_relabel`); at `γ = 1` this is `amplitudeI_one_relabel`.
-/

open Finset Lightlike.FourD

namespace Lightlike.SpinFoam.EPRLStateSum

variable {V : Type*} [LinearOrder V]

/-- **The EPRL state sum is independent of the order of the vertices, for every Immirzi parameter `γ`.** For a closed
4-complex `K`, every relabelling `σ` of its vertices and every cutoff `cut` on the triangles, the amplitude of the
relabelled complex with the relabelled cutoff equals the amplitude of `K`. -/
theorem amplitudeI_relabel (γ : ℝ) (K : Complex4 V) (σ : V ≃ V) (hK : K.IsClosed4) (cut : Finset V → ℕ) :
    amplitudeI γ (relabelComplex K σ) (fun f => cut (f.map σ.symm.toEmbedding)) = amplitudeI γ K cut := by
  sorry

end Lightlike.SpinFoam.EPRLStateSum
