import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.RingTheory.PowerSeries.Catalan
import Lightlike.GFT.CatalanAsymptotics.CatalanAsymptotics

/-!
# The generating function of plane trees and its square-root singularity

A plane tree is a rooted tree whose children are ordered (`OrderedTree`). Its number of edges is `edges`.

* **Counting.** The first-child/next-sibling encoding is a bijection between plane trees with `n` edges and binary
  trees with `n` internal nodes (`edgesEquiv`), so there are `catalan n` of them (`count_eq_catalan`): `1, 1, 2, 5, 14`
  for `n = 0, …, 4` (`count_small`).
* **The generating function** `T(z) = ∑ₙ #{plane trees with n edges} zⁿ` (`gf`, over `ℂ`):
  - as a formal power series `T = 1 + z T²` (`genSeries_sq_mul_X_add_one`);
  - the series converges absolutely for `‖z‖ < 1/4` and diverges for `‖z‖ > 1/4` (`summable_norm_gf`,
    `not_summable_gf`), so its radius of convergence is `1/4`;
  - on the disc, `z T² − T + 1 = 0` (`gf_quadratic`) and, with the principal branch of the square root,
    `T(z) = (1 − √(1 − 4z)) / (2z)` for `z ≠ 0` (`gf_eq`);
  - **square-root singularity at `1/4`**: near `1/4`, `T = A − B √(1 − 4z)` with `A`, `B` analytic on a complex
    neighbourhood of `1/4` and `B(1/4) ≠ 0` (`gf_sqrt_form`), and `T` has no analytic extension to any neighbourhood of
    `1/4` (`not_analyticExtension_gf`).
* The coefficients are `∼ 4ⁿ n^{−3/2} / √π` (`catalan_isEquivalent`). Everything is collected in
  `planeTree_generatingFunction`.

Source: S. Janson, arXiv:1112.0510 (Otter; Meir–Moon) for the setting; the statements here are classical. The variable
`z` is complex and the square root is the principal branch `w ^ (1/2 : ℂ)`, which is continuous on the slit plane,
which contains `1 − 4z` for `‖z‖ < 1/4`.
-/

open Filter Asymptotics Metric
open scoped Topology

namespace Lightlike.PlaneTree

/-- A **plane tree** (rooted ordered tree): a root with an ordered list of subtrees. -/
inductive OrderedTree : Type
  | node : List OrderedTree → OrderedTree

namespace OrderedTree

/-- The subtrees of the root, in order. -/
def children : OrderedTree → List OrderedTree
  | node cs => cs

mutual
/-- The number of edges of a plane tree. -/
def edges : OrderedTree → ℕ
  | node cs => forestEdges cs

/-- The number of edges of an ordered forest hung from a common root (one edge to each tree, plus their edges). -/
def forestEdges : List OrderedTree → ℕ
  | [] => 0
  | t :: ts => edges t + 1 + forestEdges ts
end

/-- The first-child/next-sibling encoding of an ordered forest as a binary tree: the first tree's subtrees go left, the
remaining trees go right. -/
def toBin : List OrderedTree → BinaryTree Unit
  | [] => .nil
  | node cs :: ts => .node () (toBin cs) (toBin ts)

/-- The decoding of a binary tree as an ordered forest. -/
def ofBin : BinaryTree Unit → List OrderedTree
  | .nil => []
  | .node _ l r => node (ofBin l) :: ofBin r

theorem numNodes_toBin (f : List OrderedTree) : (toBin f).numNodes = forestEdges f := by
  induction f using toBin.induct with
  | case1 => simp [toBin, forestEdges]
  | case2 cs ts ih1 ih2 => simp [toBin, forestEdges, edges, ih1, ih2]; omega

theorem ofBin_toBin (f : List OrderedTree) : ofBin (toBin f) = f := by
  induction f using toBin.induct with
  | case1 => simp [toBin, ofBin]
  | case2 cs ts ih1 ih2 => simp [toBin, ofBin, ih1, ih2]

theorem toBin_ofBin (b : BinaryTree Unit) : toBin (ofBin b) = b := by
  induction b with
  | nil => simp [toBin, ofBin]
  | node u l r ihl ihr => simp [toBin, ofBin, ihl, ihr]

lemma edges_node (cs : List OrderedTree) : (node cs).edges = forestEdges cs := by simp [edges]

/-- **Plane trees with `n` edges are binary trees with `n` internal nodes** (first child, next sibling). -/
def edgesEquiv (n : ℕ) : {t : OrderedTree // t.edges = n} ≃ {b : BinaryTree Unit // b.numNodes = n} where
  toFun t := ⟨toBin t.1.children, by
    obtain ⟨⟨cs⟩, h⟩ := t
    simpa [children, numNodes_toBin, edges_node] using h⟩
  invFun b := ⟨node (ofBin b.1), by rw [edges_node, ← numNodes_toBin, toBin_ofBin]; exact b.2⟩
  left_inv t := by
    obtain ⟨⟨cs⟩, h⟩ := t
    simp [children, ofBin_toBin]
  right_inv b := by
    obtain ⟨b, h⟩ := b
    simp [children, toBin_ofBin]

end OrderedTree

open OrderedTree

/-- The number of plane trees with `n` edges. -/
noncomputable def count (n : ℕ) : ℕ := Nat.card {t : OrderedTree // t.edges = n}

/-- **The number of plane trees with `n` edges is the Catalan number.** -/
theorem count_eq_catalan (n : ℕ) : count n = catalan n := by
  rw [count, Nat.card_congr (edgesEquiv n), ← BinaryTree.treesOfNumNodesEq_card_eq_catalan, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun b => BinaryTree.mem_treesOfNumNodesEq.symm)

/-- **Trust check: the first counts**, `1, 1, 2, 5, 14` plane trees with `0, …, 4` edges. -/
theorem count_small : count 0 = 1 ∧ count 1 = 1 ∧ count 2 = 2 ∧ count 3 = 5 ∧ count 4 = 14 := by
  simp only [count_eq_catalan]
  refine ⟨catalan_zero, catalan_one, catalan_two, catalan_three, ?_⟩
  rw [catalan_eq_centralBinom_div]
  decide

/-- The generating function of plane trees as a formal power series. -/
noncomputable def genSeries : PowerSeries ℕ := PowerSeries.mk count

/-- **`T = 1 + z T²`** for the formal power series of plane trees counted by edges. -/
theorem genSeries_sq_mul_X_add_one : genSeries ^ 2 * PowerSeries.X + 1 = genSeries := by
  have : genSeries = PowerSeries.catalanSeries := by
    simp only [genSeries, PowerSeries.catalanSeries, funext count_eq_catalan]
  rw [this, PowerSeries.catalanSeries_sq_mul_X_add_one]

/-- **The generating function of plane trees** `T(z) = ∑ₙ #{plane trees with n edges} zⁿ`, for complex `z`
(the value `0` outside the disc of convergence is Lean's convention for a non-summable series). -/
noncomputable def gf (z : ℂ) : ℂ := ∑' n, (count n : ℂ) * z ^ n

lemma catalan_le_four_pow (n : ℕ) : (catalan n : ℝ) ≤ 4 ^ n := by
  have h1 : catalan n ≤ Nat.centralBinom n := by
    rw [← succ_mul_catalan_eq_centralBinom]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  exact_mod_cast h1.trans (Nat.centralBinom_le_four_pow n)

lemma four_pow_le_catalan {n : ℕ} (hn : 0 < n) : (4 : ℝ) ^ n ≤ 2 * n * (n + 1) * catalan n := by
  have h := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  rw [← succ_mul_catalan_eq_centralBinom] at h
  have h' : ((4 ^ n : ℕ) : ℝ) ≤ ((2 * n * ((n + 1) * catalan n) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

lemma norm_term (n : ℕ) (z : ℂ) : ‖(count n : ℂ) * z ^ n‖ = catalan n * ‖z‖ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_natCast, count_eq_catalan]

lemma norm_term_le (n : ℕ) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) : ‖(count n : ℂ) * z ^ n‖ ≤ (4 * r) ^ n := by
  rw [norm_term, mul_pow]
  exact mul_le_mul (catalan_le_four_pow n) (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity) (by positivity)

/-- **The series converges absolutely on the disc `‖z‖ < 1/4`.** -/
theorem summable_norm_gf {z : ℂ} (hz : ‖z‖ < 1 / 4) : Summable fun n => ‖(count n : ℂ) * z ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_term_le n le_rfl)
    (summable_geometric_of_lt_one (by positivity) (by linarith))

/-- **The series diverges for `‖z‖ > 1/4`**: its terms do not tend to zero. With `summable_norm_gf`, the radius of
convergence is `1/4`. -/
theorem not_summable_gf {z : ℂ} (hz : 1 / 4 < ‖z‖) : ¬ Summable fun n => (count n : ℂ) * z ^ n := by
  intro h
  have hx : 1 < 4 * ‖z‖ := by linarith
  have h0 := (tendsto_zero_iff_norm_tendsto_zero.mp h.tendsto_atTop_zero).eventually (gt_mem_nhds one_pos)
  have h2 := (tendsto_pow_const_div_const_pow_of_one_lt 2 hx).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨n, hn1, hn2, hn3⟩ := (h0.and (h2.and (eventually_gt_atTop 0))).exists
  have hpos : (0 : ℝ) < (4 * ‖z‖) ^ n := by positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast hn3
  have hlow := four_pow_le_catalan hn3
  rw [norm_term] at hn1
  rw [div_lt_iff₀ hpos] at hn2
  have : (4 * ‖z‖) ^ n ≤ 2 * n * (n + 1) * (catalan n * ‖z‖ ^ n) := by
    have := mul_le_mul_of_nonneg_right hlow (pow_nonneg (norm_nonneg z) n)
    calc (4 * ‖z‖) ^ n = 4 ^ n * ‖z‖ ^ n := mul_pow _ _ _
      _ ≤ 2 * n * (n + 1) * catalan n * ‖z‖ ^ n := this
      _ = 2 * n * (n + 1) * (catalan n * ‖z‖ ^ n) := by ring
  have h3 : 2 * (n : ℝ) * (n + 1) * (catalan n * ‖z‖ ^ n) < 2 * n * (n + 1) :=
    mul_lt_of_lt_one_right (by positivity) hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  have h4 : 2 * (n : ℝ) * (n + 1) ≤ 4 * n ^ 2 := by nlinarith
  linarith

lemma gf_eq_tsum (z : ℂ) : gf z = ∑' n, (catalan n : ℂ) * z ^ n := by
  simp only [gf, count_eq_catalan]

/-- **The quadratic equation on the disc**: `z T(z)² − T(z) + 1 = 0` for `‖z‖ < 1/4` (Cauchy product and the Catalan
recursion). -/
theorem gf_quadratic {z : ℂ} (hz : ‖z‖ < 1 / 4) : z * gf z ^ 2 - gf z + 1 = 0 := by
  set a : ℕ → ℂ := fun n => (catalan n : ℂ) * z ^ n with ha
  have hs : Summable fun n => ‖a n‖ := by
    simpa [ha, count_eq_catalan] using summable_norm_gf hz
  have hsa : Summable a := hs.of_norm
  have hT : gf z = ∑' n, a n := gf_eq_tsum z
  have hcauchy : (∑' n, a n) ^ 2 = ∑' n, (catalan (n + 1) : ℂ) * z ^ n := by
    rw [pow_two, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hs]
    refine tsum_congr fun n => ?_
    rw [catalan_succ, Nat.cast_sum, Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun i => ((catalan i * catalan (n - i) : ℕ) : ℂ) * z ^ n) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ha]
    rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hkn]]
    push_cast
    ring
  have hshift : ∑' n, a n = 1 + ∑' n, a (n + 1) := by
    rw [hsa.tsum_eq_zero_add]
    simp [ha, catalan_zero]
  have hmul : z * ∑' n, (catalan (n + 1) : ℂ) * z ^ n = ∑' n, a (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [ha]
    ring
  rw [hT, hcauchy, hmul, hshift]
  ring

/-- **The generating function is continuous on the disc** `‖z‖ < 1/4`. -/
theorem continuousOn_gf : ContinuousOn gf (ball (0 : ℂ) (1 / 4)) := by
  intro z₀ hz₀
  rw [mem_ball_zero_iff] at hz₀
  obtain ⟨r, hr1, hr2⟩ := exists_between hz₀
  have hc : ContinuousOn gf (ball (0 : ℂ) r) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn)
      (summable_geometric_of_lt_one (by have := norm_nonneg z₀; linarith) (by linarith))
      (fun n x hx => norm_term_le n (le_of_lt (mem_ball_zero_iff.mp hx)))
  exact (hc.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr1))).continuousWithinAt

lemma slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) : 1 - 4 * z ∈ Complex.slitPlane := by
  rw [mem_ball_zero_iff] at hz
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  left
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re]
  norm_num
  linarith

lemma sqrt_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow w 2

/-- **The closed form** `T(z) = (1 − √(1 − 4z)) / (2z)` on the punctured disc `0 < ‖z‖ < 1/4`, with the principal
branch of the square root. -/
theorem gf_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) (hz0 : z ≠ 0) :
    gf z = (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z) := by
  set D := ball (0 : ℂ) (1 / 4)
  let h : ℂ → ℂ := fun z => (1 - 4 * z) ^ (1 / 2 : ℂ)
  let g : ℂ → ℂ := fun z => 2 * z * gf z - 1
  have hh : ContinuousOn h D := fun w hw =>
    (ContinuousAt.comp (g := fun y : ℂ => y ^ (1 / 2 : ℂ)) (f := fun x : ℂ => 1 - 4 * x) (x := w)
      (continuousAt_cpow_const (slitPlane_of_mem_ball hw))
      (by fun_prop : ContinuousAt (fun x : ℂ => 1 - 4 * x) w)).continuousWithinAt
  have hg : ContinuousOn g D :=
    ((continuousOn_const.mul continuousOn_id).mul continuousOn_gf).sub continuousOn_const
  have hsq : Set.EqOn (g ^ 2) (h ^ 2) D := fun w hw => by
    have hq := gf_quadratic (mem_ball_zero_iff.mp hw)
    simp only [Pi.pow_apply, g, h, sqrt_sq]
    linear_combination 4 * w * hq
  have hne : ∀ {w : ℂ}, w ∈ D → h w ≠ 0 := fun {w} hw => by
    have hb : (1 : ℂ) - 4 * w ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_of_mem_ball hw)
    simp only [h, ne_eq, Complex.cpow_eq_zero_iff, hb, false_and, not_false_eq_true]
  have h0 : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  rcases (convex_ball (0 : ℂ) (1 / 4)).isPreconnected.eq_or_eq_neg_of_sq_eq hg hh hsq hne with H | H
  · exfalso
    have := H h0
    simp only [g, h, mul_zero, zero_mul, zero_sub, sub_zero, Complex.one_cpow] at this
    norm_num at this
  · have := H hz
    simp only [g, h, Pi.neg_apply] at this
    field_simp
    linear_combination this

/-- **Square-root singularity at `1/4`**: near `1/4`, `T = A − B √(1 − 4z)` with `A`, `B` analytic on a complex
neighbourhood of `1/4` and `B(1/4) ≠ 0` (here `A = B = 1/(2z)`). -/
theorem gf_sqrt_form : ∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball (1 / 4) (1 / 8)) ∧
    AnalyticOnNhd ℂ B (ball (1 / 4) (1 / 8)) ∧ B (1 / 4) ≠ 0 ∧
    ∀ z ∈ ball (0 : ℂ) (1 / 4) ∩ ball (1 / 4) (1 / 8), gf z = A z - B z * (1 - 4 * z) ^ (1 / 2 : ℂ) := by
  have hne : ∀ z ∈ ball (1 / 4 : ℂ) (1 / 8), z ≠ 0 := fun z hz h0 => by
    rw [h0, mem_ball, dist_eq_norm] at hz
    norm_num at hz
  have hA : AnalyticOnNhd ℂ (fun z : ℂ => (2 * z)⁻¹) (ball (1 / 4) (1 / 8)) := fun z hz =>
    (analyticAt_const.mul analyticAt_id).inv (mul_ne_zero two_ne_zero (hne z hz))
  refine ⟨fun z => (2 * z)⁻¹, fun z => (2 * z)⁻¹, hA, hA, by norm_num, fun z hz => ?_⟩
  rw [gf_eq hz.1 (hne z hz.2), div_eq_mul_inv]
  ring

/-- **No analytic extension at `1/4`**: the generating function does not agree, near `1/4` inside the disc, with any
function analytic on a neighbourhood of `1/4`. So `1/4`, on the circle of convergence, is a singularity. -/
theorem not_analyticExtension_gf : ¬ ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ (1 / 4 : ℂ) ∈ U ∧
    AnalyticOnNhd ℂ F U ∧ Set.EqOn F gf (U ∩ ball (0 : ℂ) (1 / 4)) := by
  rintro ⟨F, U, hU, hq, hF, hFT⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU _ hq
  set δ := min ε (1 / 8) with hδ
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  set V := ball (1 / 4 : ℂ) δ
  have hVU : V ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hεU
  let G : ℂ → ℂ := fun z => 1 - 2 * z * F z
  have hG : AnalyticOnNhd ℂ G V := fun z hz =>
    analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul (hF z (hVU hz)))
  have hP : AnalyticOnNhd ℂ (fun z => G z ^ 2) V := fun z hz => (hG z hz).pow 2
  have hQ : AnalyticOnNhd ℂ (fun z : ℂ => 1 - 4 * z) V := fun z hz =>
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  -- on `V` inside the disc, `G = √(1 − 4z)`
  have hon : ∀ z ∈ V ∩ ball (0 : ℂ) (1 / 4), G z ^ 2 = 1 - 4 * z := fun z hz => by
    have hz0 : z ≠ 0 := by
      rintro rfl
      have := hz.1
      rw [mem_ball, dist_eq_norm] at this
      norm_num at this
      linarith [min_le_right ε (1 / 8 : ℝ)]
    have hTz := gf_eq hz.2 hz0
    have hFz : F z = gf z := hFT ⟨hVU hz.1, hz.2⟩
    have e : 2 * z * ((1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z)) = 1 - (1 - 4 * z) ^ (1 / 2 : ℂ) := by
      field_simp
    simp only [G, hFz, hTz, e, sub_sub_cancel, sqrt_sq]
  set z₀ : ℂ := 1 / 4 - δ / 2
  have hz₀V : z₀ ∈ V := by
    rw [mem_ball, dist_eq_norm]
    simp only [z₀, sub_sub_cancel_left, norm_neg]
    rw [show ((δ : ℂ) / 2) = ((δ / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hz₀D : z₀ ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff]
    rw [show z₀ = ((1 / 4 - δ / 2 : ℝ) : ℂ) by simp only [z₀]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [min_le_right ε (1 / 8 : ℝ)])]
    linarith
  have hev : (fun z => G z ^ 2) =ᶠ[𝓝 z₀] fun z => 1 - 4 * z :=
    Filter.eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz₀V, hz₀D⟩) hon
  have hEq := hP.eqOn_of_preconnected_of_eventuallyEq hQ (convex_ball _ _).isPreconnected hz₀V hev
  have hq' : (1 / 4 : ℂ) ∈ V := mem_ball_self hδpos
  have hev' : (fun z => G z ^ 2) =ᶠ[𝓝 (1 / 4 : ℂ)] fun z => 1 - 4 * z :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hq') hEq
  have hG0 : G (1 / 4) = 0 := by
    have h2 : G (1 / 4) ^ 2 = 0 := by
      have := hEq hq'
      simp only at this
      rw [this]
      norm_num
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hd1 : HasDerivAt (fun z => G z ^ 2) (2 * G (1 / 4) * deriv G (1 / 4)) (1 / 4) := by
    convert ((hG _ hq').differentiableAt.hasDerivAt).pow 2 using 1
    norm_num
  have hd2 : HasDerivAt (fun z => G z ^ 2) (-4) (1 / 4) := by
    have : HasDerivAt (fun z : ℂ => 1 - 4 * z) (-4) (1 / 4) := by
      simpa using ((hasDerivAt_id (1 / 4 : ℂ)).const_mul 4).const_sub 1
    exact this.congr_of_eventuallyEq hev'
  have := hd1.unique hd2
  rw [hG0] at this
  norm_num at this

/-- **The generating function of plane trees and its singularity.** For the number `count n` of plane trees
with `n` edges and `T(z) = ∑ₙ count n · zⁿ`:
* `T = 1 + z T²` as a formal power series;
* the series converges for `‖z‖ < 1/4` and diverges for `‖z‖ > 1/4` (radius of convergence `1/4`);
* `T(z) = (1 − √(1 − 4z)) / (2z)` on the punctured disc, with the principal square root;
* near `1/4`, `T = A − B √(1 − 4z)` with `A`, `B` analytic and `B(1/4) ≠ 0`, and `T` has no analytic extension to any
  neighbourhood of `1/4`: the dominant singularity is at `1/4`, of square-root type;
* `count n = catalan n ∼ 4ⁿ / (√π n^{3/2})`. -/
theorem planeTree_generatingFunction :
    genSeries ^ 2 * PowerSeries.X + 1 = genSeries ∧
    (∀ z : ℂ, ‖z‖ < 1 / 4 → Summable fun n => (count n : ℂ) * z ^ n) ∧
    (∀ z : ℂ, 1 / 4 < ‖z‖ → ¬ Summable fun n => (count n : ℂ) * z ^ n) ∧
    (∀ z ∈ ball (0 : ℂ) (1 / 4), z ≠ 0 → gf z = (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z)) ∧
    (∃ A B : ℂ → ℂ, AnalyticOnNhd ℂ A (ball (1 / 4) (1 / 8)) ∧ AnalyticOnNhd ℂ B (ball (1 / 4) (1 / 8)) ∧
      B (1 / 4) ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) (1 / 4) ∩ ball (1 / 4) (1 / 8), gf z = A z - B z * (1 - 4 * z) ^ (1 / 2 : ℂ)) ∧
    (¬ ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ (1 / 4 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ F U ∧
      Set.EqOn F gf (U ∩ ball (0 : ℂ) (1 / 4))) ∧
    (∀ n, count n = catalan n) ∧
    (fun n : ℕ => (count n : ℝ)) ~[atTop] fun n : ℕ => (4 : ℝ) ^ n / (√Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine ⟨genSeries_sq_mul_X_add_one, fun z hz => (summable_norm_gf hz).of_norm, fun z hz => not_summable_gf hz,
    fun z hz hz0 => gf_eq hz hz0, gf_sqrt_form, not_analyticExtension_gf, count_eq_catalan, ?_⟩
  simpa only [count_eq_catalan] using catalan_isEquivalent

/-! ### Plane trees counted by nodes

Flajolet–Sedgewick (Section I.5.1, (66), (67)) count general plane trees by nodes: `G(z) = z/(1 − G(z))`,
`G(z) = (1 − √(1 − 4z))/2` and `G_n = C_{n−1}`. A tree with `n + 1` nodes has `n` edges (`OrderedTree.nodes_eq`), so
`G = z T` (`nodeSeries_eq`). -/

namespace OrderedTree

mutual
/-- The number of nodes of a plane tree. -/
def nodes : OrderedTree → ℕ
  | node cs => 1 + forestNodes cs

/-- The number of nodes of an ordered forest. -/
def forestNodes : List OrderedTree → ℕ
  | [] => 0
  | t :: ts => nodes t + forestNodes ts
end

mutual
/-- A plane tree has one more node than edges. -/
theorem nodes_eq : ∀ t : OrderedTree, t.nodes = t.edges + 1
  | node cs => by rw [nodes, edges, forestNodes_eq cs]; ring

/-- An ordered forest hung from a common root has as many nodes as edges. -/
theorem forestNodes_eq : ∀ f : List OrderedTree, forestNodes f = forestEdges f
  | [] => by rw [forestNodes, forestEdges]
  | t :: ts => by rw [forestNodes, forestEdges, nodes_eq t, forestNodes_eq ts]
end

end OrderedTree

/-- The number of plane trees with `n` nodes. -/
noncomputable def nodeCount (n : ℕ) : ℕ := Nat.card {t : OrderedTree // t.nodes = n}

/-- **`G_{n+1} = C_n`** (Flajolet–Sedgewick (67)): there are `catalan n` plane trees with `n + 1` nodes, and none with
`0` nodes. -/
theorem nodeCount_succ (n : ℕ) : nodeCount (n + 1) = catalan n := by
  rw [nodeCount, ← count_eq_catalan, count]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun t => by rw [OrderedTree.nodes_eq]; omega)

/-- No plane tree has `0` nodes: `G₀ = 0`. -/
theorem nodeCount_zero : nodeCount 0 = 0 := by
  rw [nodeCount, Nat.card_eq_zero]
  left
  exact ⟨fun ⟨t, ht⟩ => by rw [OrderedTree.nodes_eq] at ht; omega⟩

/-- The generating function of plane trees counted by nodes, `G(z) = Σ G_n zⁿ`. -/
noncomputable def nodeSeries : PowerSeries ℕ := PowerSeries.mk nodeCount

/-- `G = z T`: counting by nodes shifts the count by edges by one. -/
theorem nodeSeries_eq : nodeSeries = PowerSeries.X * genSeries := by
  ext n
  rcases n with _ | n
  · simp [nodeSeries, nodeCount_zero]
  · rw [nodeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, genSeries, PowerSeries.coeff_mk,
      nodeCount_succ, count_eq_catalan]

/-- **`G = z + G²`**, that is `G = z/(1 − G)` (Flajolet–Sedgewick (66)), as formal power series. -/
theorem nodeSeries_sq_add_X : nodeSeries ^ 2 + PowerSeries.X = nodeSeries := by
  have h := genSeries_sq_mul_X_add_one
  rw [nodeSeries_eq]
  calc (PowerSeries.X * genSeries) ^ 2 + PowerSeries.X
      = PowerSeries.X * (genSeries ^ 2 * PowerSeries.X + 1) := by ring
    _ = PowerSeries.X * genSeries := by rw [h]

/-- The node generating function as a complex function, `G(z) = z T(z)`. -/
noncomputable def nodeGf (z : ℂ) : ℂ := z * gf z

/-- **`G(z) = (1 − √(1 − 4z))/2` and `G(z) = z/(1 − G(z))`** on the disc `‖z‖ < 1/4` (Flajolet–Sedgewick (66)), with the
principal square root. -/
theorem nodeGf_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4)) :
    nodeGf z = (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / 2 ∧ nodeGf z = z / (1 - nodeGf z) := by
  have hq : z * gf z ^ 2 - gf z + 1 = 0 := gf_quadratic (by simpa using hz)
  have hG : nodeGf z - nodeGf z ^ 2 = z := by
    simp only [nodeGf]; linear_combination (-z) * hq
  refine ⟨?_, ?_⟩
  · by_cases hz0 : z = 0
    · simp [nodeGf, hz0]
    · rw [nodeGf, gf_eq hz hz0]
      field_simp
  · have h1 : 1 - nodeGf z ≠ 0 := by
      intro h
      have hG1 : nodeGf z = 1 := by linear_combination -h
      have hz0 : z = 0 := by rw [← hG, hG1]; ring
      simp [nodeGf, hz0] at hG1
    rw [eq_div_iff h1]
    linear_combination hG

end Lightlike.PlaneTree
