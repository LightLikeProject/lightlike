import Lightlike.RandomGeometry.PlanarMaps.CvsSurj
import Lightlike.RandomGeometry.PlanarMaps.Pointing

/-!
# Tutte's count of rooted planar maps

Le Gall–Miermont, Corollary 5.6: for `n ≥ 1`, the rooted planar maps with `n` edges and the rooted
quadrangulations with `n` faces are equinumerous, and their number is
`#M_n = #Q_n = 2 · 3ⁿ (2n)! / (n! (n + 2)!) = 2 · 3ⁿ Cat_n / (n + 2)` (`card_rootedPlanarMap`). It follows
from the Cori–Vauquelin–Schaeffer bijection (`cvsBijection`), the `n + 2` choices of a pointed vertex
(`cardPointedQuadrangulation`) and Tutte's bijection (`mapsEquivQuadrangulations`).

At `n = 3` this gives `#M_3 = 54` (`card_rootedPlanarMap_three`), so the counts for `n = 1, 2, 3` are
`2, 9, 54` (`card_rootedPlanarMap_one_two_three`), and the rooted maps with `3` edges and Euler
characteristic `2`, with connectivity dropped, are more than the formula's value `54`
(`formula_lt_card_rootedEulerTwo`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

/-- **Tutte's count of rooted planar maps** (Le Gall–Miermont, Corollary 5.6): for `n ≥ 1`,
`#M_n = #Q_n = 2 · 3ⁿ (2n)! / (n! (n + 2)!)`, and `(n + 2) · #M_n = 2 · 3ⁿ Cat_n`. -/
theorem card_rootedPlanarMap (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (RootedPlanarMap n) = Nat.card (RootedQuadrangulation n) ∧
      Nat.card (RootedPlanarMap n) = 2 * 3 ^ n * (2 * n).factorial / (n.factorial * (n + 2).factorial) ∧
      (n + 2) * Nat.card (RootedPlanarMap n) = 2 * 3 ^ n * catalan n := by
  obtain ⟨e⟩ := mapsEquivQuadrangulations n hn
  obtain ⟨e'⟩ := cvsBijection n hn
  have hq := Nat.card_congr e
  refine ⟨hq, ?_, ?_⟩
  · have h := tutteCount n hn
    have hpos : 0 < n.factorial * (n + 2).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    rw [← h, Nat.mul_div_cancel _ hpos]
  · have h1 := Nat.card_congr e'
    rw [Nat.card_prod, card_labelledTree, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      cardPointedQuadrangulation n hn, ← hq] at h1
    linarith

/-- t1 at `n = 3`: **`#M_3 = 54`**, from Tutte's count. -/
theorem card_rootedPlanarMap_three : Nat.card (RootedPlanarMap 3) = 54 := by
  rw [(card_rootedPlanarMap 3 (by norm_num)).2.1]
  decide

/-- t1: **the counts for `n = 1, 2, 3` are `2, 9, 54`**. -/
theorem card_rootedPlanarMap_one_two_three :
    Nat.card (RootedPlanarMap 1) = 2 ∧ Nat.card (RootedPlanarMap 2) = 9 ∧ Nat.card (RootedPlanarMap 3) = 54 :=
  ⟨card_rootedPlanarMap_one_two.1, card_rootedPlanarMap_one_two.2, card_rootedPlanarMap_three⟩

/-- t2: **dropping connectivity overcounts**: with `n = 3` edges, the formula's value is
`2 · 3³ · 6! / (3! · 5!) = 54 = #M_3`, and the rooted maps with Euler characteristic `2`, connectivity
dropped, are more than `54`. -/
theorem formula_lt_card_rootedEulerTwo :
    2 * 3 ^ 3 * (2 * 3).factorial / (Nat.factorial 3 * (3 + 2).factorial) = 54 ∧
      54 < Nat.card (RootedEulerTwo 3) :=
  ⟨by decide, card_rootedPlanarMap_three ▸ card_rootedEulerTwo_gt⟩

end Lightlike.RandomGeometry.PlanarMap
