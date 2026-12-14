import Lightlike.SpinFoam.EPRLStateSum.RelabelAmplitude

/-!
# The EPRL state sum does not depend on the vertex order, for every Immirzi parameter

`amplitudeI γ K cut` is defined with the vertices of each 4-simplex in increasing order and the tetrahedron labels in the
sorted channel of each tetrahedron. For `|γ| ≤ 1`, a relabelling `σ` of the vertices of a closed 4-complex does not
change it (`amplitudeI_relabel`); at `γ = 1` this is `amplitudeI_one_relabel`.

The range `|γ| ≤ 1` contains the Euclidean range `0 < γ < 1` of the EPRL model. There the SU(2) spins of the legs of a
node are the triangle spins, `eprlN γ J + eprlM γ J = J` for EPRL-admissible `J`, so the change from the sorted to the
positional tetrahedron label (`nodeT`, a recoupling matrix of the spins `J`) is a change of basis of the invariant
tensors on which the EPRL map acts. `|γ| > 1` is excluded because the leg spins become `|γ| J` (not proven false
here); the EPRL vertex for `γ > 1` uses the lowest component of the EPRL map instead
(`Lightlike/Asymptotics/EPRL/EprlHighMap.lean`), which `amplitudeI` does not.
-/

open Finset Lightlike.FourD

namespace Lightlike.SpinFoam.EPRLStateSum

variable {V : Type*} [LinearOrder V]

/-- **The EPRL state sum is independent of the order of the vertices, for every Immirzi parameter `|γ| ≤ 1`.** For a
closed 4-complex `K`, every relabelling `σ` of its vertices and every cutoff `cut` on the triangles, the amplitude of the
relabelled complex with the relabelled cutoff equals the amplitude of `K`. -/
theorem amplitudeI_relabel (γ : ℝ) (hγ : |γ| ≤ 1) (K : Complex4 V) (σ : V ≃ V) (hK : K.IsClosed4) (cut : Finset V → ℕ) :
    amplitudeI γ (relabelComplex K σ) (fun f => cut (f.map σ.symm.toEmbedding)) = amplitudeI γ K cut := by
  sorry

end Lightlike.SpinFoam.EPRLStateSum
