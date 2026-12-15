import Mathlib
import Lightlike.Lorentz.SL2RGeneratorL2

/-!
# Test functions are dense in `L²(ℝ)`

The smooth compactly supported functions on `ℝ` (`TestFunction`) form a dense subset of
`L²(ℝ)`: their classes `TestFunction.toL2` have dense range, and the topological closure of
their linear span is the whole space.

## Main results

* `TestFunction.dense_range_toL2`: the set of classes of test functions is dense in `L²(ℝ)`.
* `TestFunction.span_toL2_dense`: the topological closure of the linear span of the classes of
  test functions is `L²(ℝ)`.
-/

open MeasureTheory

namespace Lightlike.Lorentz.SL2R

namespace TestFunction

/-- The set of classes of smooth compactly supported functions is dense in `L²(ℝ)`. -/
theorem dense_range_toL2 : Dense (Set.range fun f : TestFunction => f.toL2) := by
  have h := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  refine h.mono ?_
  rintro f ⟨g, hfg, hg, hsm⟩
  refine ⟨⟨g, hsm, hg⟩, ?_⟩
  refine Lp.ext ?_
  exact (TestFunction.coeFn_toL2 ⟨g, hsm, hg⟩).trans hfg.symm

/-- The topological closure of the linear span of the classes of smooth compactly supported
functions is all of `L²(ℝ)`. -/
theorem span_toL2_dense :
    (Submodule.span ℂ (Set.range fun f : TestFunction => f.toL2)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  exact dense_range_toL2.mono Submodule.subset_span

end TestFunction

end Lightlike.Lorentz.SL2R
