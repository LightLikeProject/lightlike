import Mathlib
import Lightlike.TuraevViro.CraneYetterRootFour
import Lightlike.TuraevViro.CraneYetterSphereSum

/-!
# The support of the Crane–Yetter weights of `∂Δ⁵` at `q = e^{iπ/4}`

On colourings of the boundary of the 5-simplex by `{0, 1}`, a colouring with nonzero weight at `r = 4` satisfies the
theta parities on every tetrahedron (`tet_parity_of_weight_ne_zero`), hence it is the cone colouring of its own values on
the triangles through the vertex `0` (`cone_of_weight_four_ne_zero`, via `cone_of_ne_zero`).
-/

open Finset Lightlike.Pentagon Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

/-- **A colouring of `∂Δ⁵` with nonzero weight at `r = 4` has nonvanishing tetrahedron models.** -/
lemma tetModel_ne_zero_of_weight_four {o : Finset (Fin 6) → ℤ} {col : Finset (Fin 6) → ℕ} (hc : ∀ f, col f ≤ 1)
    (h : craneYetterWeight 4 sphere6 o col ≠ 0) : ∀ x ∈ tetIdx, tetModel col x.1 x.2 ≠ 0 := by
  intro x hx
  have ht : (univ \ {x.1, x.1.succAbove x.2} : Finset (Fin 6)) ∈ sphere6.tets := by
    rw [tets_sphere6_image]; exact Finset.mem_image_of_mem _ hx
  have h4 := card_tet x.1 x.2
  obtain ⟨p1, p2⟩ := tet_parity_of_weight_ne_zero h ht h4
  simp only [orderEmbOfFin_tet x.1 x.2 h4, erase_tet] at p1 p2
  unfold tetModel
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
  · exact (theta3Z_ne_zero_iff (hc _) (hc _) (hc _)).2 p1
  · exact (theta3Z_ne_zero_iff (hc _) (hc _) (hc _)).2 p2

/-- **A colouring of `∂Δ⁵` by `{0, 1}` with nonzero weight at `r = 4` is a cone colouring.** -/
theorem cone_of_weight_four_ne_zero {o : Finset (Fin 6) → ℤ} (col : Finset (Fin 6) → ℕ) (hc : ∀ f, col f ≤ 1)
    (hz : ∀ f, #f ≠ 3 → #f ≠ 4 → col f = 0) (h : craneYetterWeight 4 sphere6 o col ≠ 0) :
    ∀ f, col f = coneCol col f :=
  cone_of_ne_zero col hc hz (tetModel_ne_zero_of_weight_four hc h)

end Lightlike.TV
