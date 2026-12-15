import Lightlike.GR.MHVGenericAmp

/-!
# The closed class of the Parke-Taylor induction contains generic kinematics

The induction `trueAmp_eq_ptN` proves the Parke-Taylor formula on any class `ClosedClass G` of kinematics that is
closed under the reduction of the BCFW channel `[1, 2]` (the far step `trueAmp_far`, with the data `FarData`) and
under the cyclic relabelling (the data `RotData`). The maximal such class `Gmax` (`closedClass_Gmax`) contains, for
every number `m + 3` of gluons and every position `j` of the second negative gluon, a dense set of the generic
momentum-conserving kinematics (`subset_closure_gmax`), in particular generic kinematics with all angle brackets of
distinct gluons nonzero (`exists_gmax_generic`).
-/

open Set

noncomputable section

namespace Lightlike.SpinorHelicity

/-- **The closed class contains generic kinematics, densely, for every number of gluons**: `Gmax` is a closed class,
and for every `m` and `1 ≤ j ≤ m + 2` the free data whose momentum-conserving kinematics lie in `Gmax m j` are dense
in the generic free data (all angle brackets of distinct gluons nonzero). -/
theorem closedClass_gmax_dense (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) :
    ClosedClass Gmax ∧ Ugen (m + 3) ⊆ closure {x | x ∈ Ugen (m + 3) ∧ Gmax m j (kin m x).1 (kin m x).2} :=
  ⟨closedClass_Gmax, subset_closure_gmax hj hjm⟩

/-- **Generic kinematics in the closed class**: for every `m` and `1 ≤ j ≤ m + 2` there is a momentum-conserving
kinematics of `m + 3` gluons with all angle brackets of distinct gluons nonzero in `Gmax m j`; on it the Berends-Giele
amplitude is the Parke-Taylor amplitude (`trueAmp_eq_ptN`). -/
theorem exists_gmax_generic (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) :
    ∃ l lt : ℕ → Fin 2 → ℂ, Gmax m j l lt ∧ momRange (fun t => nullMom (l t) (lt t)) 0 (m + 2) = 0 ∧
      ∀ a b, a ≤ m + 2 → b ≤ m + 2 → a ≠ b → angleBr (lt a) (lt b) ≠ 0 := by
  have hx : ((0, fun a => wLt a) : Free (m + 3)) ∈ Ugen (m + 3) := fun a b hab =>
    angleBr_wLt_ne fun e => hab (Fin.ext e)
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, subset_closure_gmax hj hjm hx⟩
  have hK := kinOK_kin hy.1
  exact ⟨_, _, hy.2, hK.1, hK.2⟩

end Lightlike.SpinorHelicity
