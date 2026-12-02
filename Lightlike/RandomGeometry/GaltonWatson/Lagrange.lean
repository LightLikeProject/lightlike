import Lightlike.GFT.CatalanAsymptotics.PlaneTreeGeneratingFunction
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The partition function of weighted plane trees (Lagrange inversion)

Give a plane tree `t` (`Lightlike.PlaneTree.OrderedTree`) the weight `∏_v p(outdeg v)` over its vertices, for a
sequence `p : ℕ → ℝ`. The rooted partition function `Z_n = ∑_{t with n nodes} weight t` is
`Z_n = (1/n) [xⁿ⁻¹] Φ(x)ⁿ`, `Φ(x) = ∑ₖ pₖ xᵏ` (`partitionFunction_eq`): for an offspring law `p` this is the
Otter–Dwass formula `P(|T| = n) = (1/n) P(S_n = n − 1)`, with `S_n` a sum of `n` i.i.d. offspring numbers.

The proof is the generalized form for forests: the weighted number of ordered forests of `m` trees with `n` nodes
in all is `(m/n) [x^{n−m}] Φⁿ` (`forestSum_eq`). Both sides satisfy the recursion
`F_m(n) = ∑ₖ pₖ F_{m+k−1}(n − 1)`: on the left by removing the first root (its `k` subtrees join the other trees,
`forestSum_succ`); on the right by `x Φ' Φⁿ⁻¹ = (x/n) (Φⁿ)'` (`sum_mul_coeff_pow`, `sum_mul_mul_coeff_pow`).
-/

open PowerSeries Finset
open Lightlike.PlaneTree

namespace Lightlike.RandomGeometry

/-! ### Nodes and weights of plane trees -/

mutual
/-- The number of nodes of a plane tree. -/
def nodes : OrderedTree → ℕ
  | .node cs => forestNodes cs + 1
/-- The number of nodes of an ordered forest. -/
def forestNodes : List OrderedTree → ℕ
  | [] => 0
  | t :: ts => nodes t + forestNodes ts
end

mutual
/-- The weight `∏_v p(outdeg v)` of a plane tree. -/
def weight (p : ℕ → ℝ) : OrderedTree → ℝ
  | .node cs => p cs.length * forestWeight p cs
/-- The weight of an ordered forest: the product of the weights of its trees. -/
def forestWeight (p : ℕ → ℝ) : List OrderedTree → ℝ
  | [] => 1
  | t :: ts => weight p t * forestWeight p ts
end

lemma forestNodes_append (f g : List OrderedTree) : forestNodes (f ++ g) = forestNodes f + forestNodes g := by
  induction f with
  | nil => simp [forestNodes]
  | cons t ts ih => simp [forestNodes, ih]; omega

lemma forestWeight_append (p : ℕ → ℝ) (f g : List OrderedTree) :
    forestWeight p (f ++ g) = forestWeight p f * forestWeight p g := by
  induction f with
  | nil => simp [forestWeight]
  | cons t ts ih => simp [forestWeight, ih]; ring

lemma one_le_nodes (t : OrderedTree) : 1 ≤ nodes t := by
  cases t; simp [nodes]

lemma length_le_forestNodes (f : List OrderedTree) : f.length ≤ forestNodes f := by
  induction f with
  | nil => simp [forestNodes]
  | cons t ts ih => simp [forestNodes]; have := one_le_nodes t; omega

/-- Plane trees counted by nodes and by edges: `nodes t = edges t + 1`. -/
lemma nodes_eq_edges_add_one (t : OrderedTree) : nodes t = t.edges + 1 := by
  suffices h : ∀ f : List OrderedTree, forestNodes f = OrderedTree.forestEdges f by
    cases t with | node cs => simp [nodes, OrderedTree.edges, h cs]
  intro f
  induction f using OrderedTree.toBin.induct with
  | case1 => simp [forestNodes, OrderedTree.forestEdges]
  | case2 cs ts ih1 ih2 =>
    simp [forestNodes, nodes, OrderedTree.forestEdges, OrderedTree.edges, ih1, ih2]

/-! ### Forests with a given number of trees and nodes -/

open Classical in
/-- The ordered forests of `m` plane trees with `n` nodes in all, built by the first-root decomposition. -/
noncomputable def forests : ℕ → ℕ → Finset (List OrderedTree)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | _ + 1, 0 => ∅
  | m + 1, n + 1 => (range (n + 1)).biUnion fun k =>
      (forests (m + k) n).image fun l => OrderedTree.node (l.take k) :: l.drop k

/-- `forests m n` is the set of all forests of `m` trees with `n` nodes. -/
theorem mem_forests {m n : ℕ} {l : List OrderedTree} : l ∈ forests m n ↔ l.length = m ∧ forestNodes l = n := by
  induction n using Nat.strong_induction_on generalizing m l with
  | _ n ih =>
    match m, n with
    | 0, 0 =>
      simp only [forests, mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp [forestNodes]
      · rintro ⟨rfl, -⟩; rfl
    | 0, n + 1 =>
      simp only [forests, notMem_empty, false_iff, not_and, List.length_eq_zero_iff]
      rintro rfl; simp [forestNodes]
    | m + 1, 0 =>
      simp only [forests, notMem_empty, false_iff, not_and]
      intro hl h0
      have := length_le_forestNodes l; omega
    | m + 1, n + 1 =>
      classical
      simp only [forests, mem_biUnion, mem_range, mem_image]
      constructor
      · rintro ⟨k, hk, l', hl', rfl⟩
        obtain ⟨hlen, hsize⟩ := (ih n (Nat.lt_succ_self n)).1 hl'
        have hkl : k ≤ l'.length := by omega
        refine ⟨by simp; omega, ?_⟩
        have e := forestNodes_append (l'.take k) (l'.drop k)
        rw [List.take_append_drop] at e
        simp only [forestNodes, nodes]
        omega
      · intro ⟨hlen, hsize⟩
        obtain ⟨t, ts, rfl⟩ : ∃ t ts, l = t :: ts := by
          cases l with
          | nil => simp at hlen
          | cons t ts => exact ⟨t, ts, rfl⟩
        obtain ⟨cs⟩ := t
        have hcs := length_le_forestNodes cs
        simp only [forestNodes, nodes, List.length_cons] at hsize hlen
        refine ⟨cs.length, by omega, cs ++ ts, (ih n (Nat.lt_succ_self n)).2 ⟨by simp; omega, ?_⟩, ?_⟩
        · rw [forestNodes_append]; omega
        · simp

lemma length_of_mem_forests {m n : ℕ} {l : List OrderedTree} (h : l ∈ forests m n) : l.length = m :=
  (mem_forests.1 h).1

/-! ### The weighted count of forests -/

/-- The weighted number of forests of `m` trees with `n` nodes. -/
noncomputable def forestSum (p : ℕ → ℝ) (m n : ℕ) : ℝ := ∑ l ∈ forests m n, forestWeight p l

lemma forestSum_zero_zero (p : ℕ → ℝ) : forestSum p 0 0 = 1 := by
  simp [forestSum, forests, forestWeight]

lemma forestSum_zero_succ (p : ℕ → ℝ) (n : ℕ) : forestSum p 0 (n + 1) = 0 := by
  simp [forestSum, forests]

lemma forestSum_succ_zero (p : ℕ → ℝ) (m : ℕ) : forestSum p (m + 1) 0 = 0 := by
  simp [forestSum, forests]

/-- **The first-root recursion**: `F_{m+1}(n+1) = ∑_{k ≤ n} pₖ F_{m+k}(n)`. -/
theorem forestSum_succ (p : ℕ → ℝ) (m n : ℕ) :
    forestSum p (m + 1) (n + 1) = ∑ k ∈ range (n + 1), p k * forestSum p (m + k) n := by
  classical
  rw [forestSum, forests, sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_image]
    · rw [forestSum, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      have hk : k ≤ l.length := by rw [length_of_mem_forests hl]; omega
      have e := forestWeight_append p (l.take k) (l.drop k)
      rw [List.take_append_drop] at e
      simp only [forestWeight, weight, List.length_take, min_eq_left hk, e]
      ring
    · intro l hl l' hl' h
      simp only [List.cons.injEq, OrderedTree.node.injEq] at h
      rw [← List.take_append_drop k l, ← List.take_append_drop k l', h.1, h.2]
  · intro k _ k' _ hkk'
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    simp only [mem_image] at hx hx'
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨l', hl', h⟩ := hx'
    simp only [List.cons.injEq, OrderedTree.node.injEq] at h
    have h1 := congrArg List.length h.1
    rw [List.length_take, List.length_take, length_of_mem_forests hl, length_of_mem_forests hl'] at h1
    omega

/-! ### The coefficient side -/

/-- The generating function `Φ(x) = ∑ₖ pₖ xᵏ` of the weights. -/
noncomputable def phi (p : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk p

lemma sum_mul_coeff_pow (p : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∑ x ∈ antidiagonal j, p x.1 * coeff x.2 (phi p ^ (n - 1)) = coeff j (phi p ^ n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ', coeff_mul]
  simp [phi]

lemma coeff_X_mul_derivative (f : PowerSeries ℝ) (a : ℕ) : coeff a (X * d⁄dX f) = a * coeff a f := by
  rcases a with _ | a
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

/-- `∑ₖ k pₖ [x^{j−k}] Φⁿ⁻¹ = (j/n) [xʲ] Φⁿ`, from `x Φ' Φⁿ⁻¹ = (x/n) (Φⁿ)'`. -/
lemma sum_mul_mul_coeff_pow (p : ℕ → ℝ) (n j : ℕ) :
    (n : ℝ) * ∑ x ∈ antidiagonal j, (x.1 : ℝ) * p x.1 * coeff x.2 (phi p ^ (n - 1)) =
      j * coeff j (phi p ^ n) := by
  have h1 : ∑ x ∈ antidiagonal j, (x.1 : ℝ) * p x.1 * coeff x.2 (phi p ^ (n - 1)) =
      coeff j ((X * d⁄dX (phi p)) * phi p ^ (n - 1)) := by
    rw [coeff_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [coeff_X_mul_derivative]
    simp [phi]
  have h2 : (n : PowerSeries ℝ) * ((X * d⁄dX (phi p)) * phi p ^ (n - 1)) = X * d⁄dX (phi p ^ n) := by
    rw [derivative_pow]; ring
  rw [h1, ← coeff_X_mul_derivative, ← h2]
  rw [show (n : PowerSeries ℝ) = C (n : ℝ) by simp, coeff_C_mul]

/-- The closed form `(m/n) [x^{n−m}] Φⁿ` of the weighted forest count (with its values at `n = 0`). -/
noncomputable def lagrange (p : ℕ → ℝ) (m n : ℕ) : ℝ :=
  if n = 0 then (if m = 0 then 1 else 0) else if m ≤ n then (m : ℝ) / n * coeff (n - m) (phi p ^ n) else 0

lemma lagrange_succ (p : ℕ → ℝ) (m n : ℕ) :
    lagrange p (m + 1) (n + 1) = ∑ k ∈ range (n + 1), p k * lagrange p (m + k) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- one node: only the forest of one leaf
    rw [zero_add, sum_range_one]
    rcases m with _ | m
    · simp [lagrange, phi]
    · simp [lagrange]
  · by_cases hmn : m + 1 ≤ n + 1
    · -- the main case, from the two coefficient identities
      set j := n - m with hjdef
      have hj : n + 1 - (m + 1) = j := by omega
      have hA := sum_mul_coeff_pow p (n := n + 1) (by omega) j
      have hB := sum_mul_mul_coeff_pow p (n + 1) j
      simp only [Nat.add_sub_cancel] at hA hB
      -- the right-hand side as a sum over the antidiagonal of `j`
      have hR : ∑ k ∈ range (n + 1), p k * lagrange p (m + k) n =
          ∑ x ∈ antidiagonal j, p x.1 * (((m + x.1 : ℕ) : ℝ) / n * coeff x.2 (phi p ^ n)) := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hsplit : range (n + 1) = range (j + 1) ∪ (Ico (j + 1) (n + 1)) := by
          ext k; simp only [mem_range, mem_union, mem_Ico]; omega
        rw [hsplit, sum_union (disjoint_left.2 fun k hk hk' => by simp at hk hk'; omega)]
        have hz : ∑ k ∈ Ico (j + 1) (n + 1), p k * lagrange p (m + k) n = 0 :=
          sum_eq_zero fun k hk => by
            simp only [mem_Ico] at hk
            simp only [lagrange, hn.ne', show ¬ m + k ≤ n by omega, ↓reduceIte, mul_zero]
        rw [hz, add_zero]
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_range] at hk
        simp only [lagrange, hn.ne', show m + k ≤ n by omega, ↓reduceIte]
        rw [show n - (m + k) = j - k by omega]
      rw [hR]
      simp only [lagrange, Nat.succ_ne_zero n, hmn, hj, ↓reduceIte]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have e : ∑ x ∈ antidiagonal j, p x.1 * (((m + x.1 : ℕ) : ℝ) / n * coeff x.2 (phi p ^ n)) =
          ((m : ℝ) * ∑ x ∈ antidiagonal j, p x.1 * coeff x.2 (phi p ^ n) +
            ∑ x ∈ antidiagonal j, (x.1 : ℝ) * p x.1 * coeff x.2 (phi p ^ n)) / n := by
        rw [mul_sum, ← sum_add_distrib, sum_div]
        refine sum_congr rfl fun x _ => ?_
        push_cast; field_simp
      rw [e, hA]
      have hB' : ∑ x ∈ antidiagonal j, (x.1 : ℝ) * p x.1 * coeff x.2 (phi p ^ n) =
          j * coeff j (phi p ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
        rw [eq_div_iff hn1, mul_comm]
        exact hB
      rw [hB']
      have hjr : (j : ℝ) = n - m := by
        have : m ≤ n := by omega
        simp only [j]; push_cast [this]; ring
      rw [hjr]
      push_cast
      field_simp
      ring
    · -- too many trees for the nodes: both sides vanish
      simp only [lagrange, Nat.succ_ne_zero n, hmn, ↓reduceIte]
      symm
      refine sum_eq_zero fun k _ => ?_
      simp only [hn.ne', show ¬ m + k ≤ n by omega, ↓reduceIte, mul_zero]

/-- **The weighted forest count**: `F_m(n) = (m/n) [x^{n−m}] Φⁿ` (for `n ≥ 1`). -/
theorem forestSum_eq (p : ℕ → ℝ) (m n : ℕ) : forestSum p m n = lagrange p m n := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    match m, n with
    | 0, 0 => simp [forestSum_zero_zero, lagrange]
    | 0, n + 1 => simp [forestSum_zero_succ, lagrange]
    | m + 1, 0 => simp [forestSum_succ_zero, lagrange]
    | m + 1, n + 1 =>
      rw [forestSum_succ, lagrange_succ]
      exact sum_congr rfl fun k _ => by rw [ih n (Nat.lt_succ_self n)]

/-! ### Trees -/

instance : Inhabited OrderedTree := ⟨.node []⟩

open Classical in
/-- The plane trees with `n` nodes. -/
noncomputable def trees (n : ℕ) : Finset OrderedTree := (forests 1 n).image List.headI

/-- `trees n` is the set of all plane trees with `n` nodes. -/
theorem mem_trees {n : ℕ} {t : OrderedTree} : t ∈ trees n ↔ nodes t = n := by
  classical
  simp only [trees, mem_image, mem_forests]
  constructor
  · rintro ⟨l, ⟨hl, hs⟩, rfl⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hl
    simpa [forestNodes] using hs
  · intro h
    exact ⟨[t], ⟨rfl, by simp [forestNodes, h]⟩, rfl⟩

/-- The rooted partition function `Z_n = ∑_{t with n nodes} ∏_v p(outdeg v)`. -/
noncomputable def partitionFunction (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ t ∈ trees n, weight p t

lemma partitionFunction_eq_forestSum (p : ℕ → ℝ) (n : ℕ) : partitionFunction p n = forestSum p 1 n := by
  classical
  rw [partitionFunction, trees, forestSum, sum_image]
  · refine sum_congr rfl fun l hl => ?_
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 (length_of_mem_forests hl)
    simp [forestWeight]
  · intro l hl l' hl' h
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 (length_of_mem_forests hl)
    obtain ⟨t', rfl⟩ := List.length_eq_one_iff.1 (length_of_mem_forests hl')
    simpa using h

/-- **Lagrange inversion for weighted plane trees** (Otter, Dwass): `Z_n = (1/n) [xⁿ⁻¹] Φ(x)ⁿ` for `n ≥ 1`. -/
theorem partitionFunction_eq (p : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    partitionFunction p n = 1 / n * coeff (n - 1) (phi p ^ n) := by
  rw [partitionFunction_eq_forestSum, forestSum_eq, lagrange]
  simp [show n ≠ 0 by omega, hn]

end Lightlike.RandomGeometry
