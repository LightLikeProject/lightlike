import Mathlib
import Lightlike.Geometry.HeatKernel.SortedEnum

/-!
# Tests: sorting an infinite family with finite sublevel sets

`Lightlike.exists_sorted_enum` on `ι = ℕ × Bool` with `λ (k, b) = k`. Every value has multiplicity two, and the
sorted enumeration still tends to `∞`.
-/

open Set Filter
namespace Lightlike.SortedEnumTests

example : ∃ e : ℕ ≃ ℕ × Bool, Monotone ((fun p : ℕ × Bool => (p.1 : ℝ)) ∘ e) ∧
    Tendsto ((fun p : ℕ × Bool => (p.1 : ℝ)) ∘ e) atTop atTop :=
  exists_sorted_enum (fun p : ℕ × Bool => (p.1 : ℝ)) fun c =>
    ((Set.finite_Iic ⌊c⌋₊).prod (Set.finite_univ (α := Bool))).subset fun p hp =>
      ⟨Nat.le_floor hp, Set.mem_univ _⟩

end Lightlike.SortedEnumTests
