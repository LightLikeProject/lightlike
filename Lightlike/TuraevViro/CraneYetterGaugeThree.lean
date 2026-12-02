import Lightlike.TuraevViro.CraneYetterGaugeLocal
import Lightlike.SpinFoam.Vertex

/-!
# Edge-gauge invariance of the Crane–Yetter weight at `r = 3`

On a colouring by `{0, 1}` with the theta parities of every tetrahedron, the weight at `r = 3` is a power of `i`:
`craneYetterWeight 3 K o col = ψ₄ (cyPhase3 K o col)` with `ψ₄ a = i^a` (`craneYetterWeight_three_eq_phase`), the phase
adding `2 col f` over the triangles, `tph3` over the tetrahedra and `vph3` over the 4-simplices.

The **edge move** `gaugeCol e` of an edge `e` adds `1` (mod 2) to the colours of the triangles through `e` and changes
the colour of a tetrahedron as its theta parities require. It keeps the colours in `{0, 1}` and the theta parities
(`gaugeCol_le_one`, `tetParity_gaugeCol`). If `o` is an orientation of `K`, every tetrahedron lies in two 4-simplices,
and the numbers of triangles and of tetrahedra through `e` have an even sum (as when the link of `e` is a triangulated
2-sphere: `V + E = 2 + 2F`), the edge move keeps the phase and hence the weight (`cyPhase3_gaugeCol`,
`craneYetterWeight_three_gaugeCol`). The proof splits the change of each vertex phase over its three tetrahedra through
`e` (`vph3_gauge`) and adds the two terms of each tetrahedron and its own change (`kK_pair`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

/-- `i^a` for `a` in `ℤ/4`. -/
noncomputable def psi4 (a : ZMod 4) : ℂ := Complex.I ^ a.val

lemma psi4_add (a b : ZMod 4) : psi4 (a + b) = psi4 a * psi4 b := by
  unfold psi4
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

lemma psi4_zero : psi4 0 = 1 := by simp [psi4]

lemma psi4_two : psi4 2 = -1 := by
  unfold psi4
  rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

lemma psi4_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) : psi4 (∑ i ∈ s, f i) = ∏ i ∈ s, psi4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi4_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, psi4_add, ih]

/-- `i^z` for an integer `z` through `ℤ/4`. -/
lemma zpow_I_eq_psi4 (z : ℤ) : Complex.I ^ z = psi4 (z : ZMod 4) := by
  unfold psi4
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by rw [zpow_ofNat, Complex.I_pow_four]
  have hv : (((z : ZMod 4).val : ℕ) : ℤ) = z % 4 := ZMod.val_intCast z
  conv_lhs => rw [← Int.emod_add_ediv_mul z 4, zpow_add₀ Complex.I_ne_zero, mul_comm (z / 4) 4, zpow_mul, h4, one_zpow,
    mul_one, ← hv, zpow_natCast]

lemma qHalf_three_pow_three : qHalf 3 ^ 3 = Complex.I := by
  unfold qHalf
  rw [← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (Complex.I * Real.pi / (2 * ((3 : ℕ) : ℂ))) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

variable {V : Type*} [LinearOrder V]

/-! ### Faces, positions and the edge move -/

/-- The colours of the faces of a tetrahedron in its sorted order, as a bit mask. -/
noncomputable def tetCode (col : Finset V → ℕ) (t : Finset V) : ℕ :=
  if h : #t = 4 then ∑ k : Fin 4, 2 ^ (k : ℕ) * col (t.erase (t.orderEmbOfFin h k)) else 0

/-- The positions of `e` among the sorted vertices of a tetrahedron `t`, as a bit mask. -/
noncomputable def tetPos (e t : Finset V) : ℕ :=
  if h : #t = 4 then ∑ k : Fin 4, (if t.orderEmbOfFin h k ∈ e then 2 ^ (k : ℕ) else 0) else 0

/-- **The edge move of `e`**: `+1` (mod 2) on the triangles through `e`; on a tetrahedron `t` with sorted vertices
`v₀ < … < v₃`, the change of `col (t ∖ v₀) + col (t ∖ v₂)`. -/
noncomputable def gaugeCol (e : Finset V) (col : Finset V → ℕ) (x : Finset V) : ℕ :=
  if h : #x = 4 then
    (col x + (if e ⊆ x.erase (x.orderEmbOfFin h 0) then 1 else 0) +
      (if e ⊆ x.erase (x.orderEmbOfFin h 2) then 1 else 0)) % 2
  else if #x = 3 then (col x + if e ⊆ x then 1 else 0) % 2 else col x

lemma gaugeCol_tri (e : Finset V) (col : Finset V → ℕ) {f : Finset V} (hf : #f = 3) :
    gaugeCol e col f = (col f + if e ⊆ f then 1 else 0) % 2 := by
  unfold gaugeCol
  rw [dite_eq_right (by omega), ite_eq_left hf]

lemma gaugeCol_tet (e : Finset V) (col : Finset V → ℕ) {t : Finset V} (ht : #t = 4) :
    gaugeCol e col t = (col t + (if e ⊆ t.erase (t.orderEmbOfFin ht 0) then 1 else 0) +
      (if e ⊆ t.erase (t.orderEmbOfFin ht 2) then 1 else 0)) % 2 := by
  unfold gaugeCol
  rw [dite_eq_left ht]

lemma gaugeCol_le_one (e : Finset V) {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (x : Finset V) :
    gaugeCol e col x ≤ 1 := by
  unfold gaugeCol
  split_ifs <;> first | omega | exact hc x

lemma card_erase_tet {t : Finset V} (ht : #t = 4) (k : Fin 4) : #(t.erase (t.orderEmbOfFin ht k)) = 3 := by
  rw [card_erase_of_mem (orderEmbOfFin_mem t ht k), ht]

/-- A subset of `t` is the image of its positions. -/
lemma eq_map_positions {t e : Finset V} {n : ℕ} (h : #t = n) (he : e ⊆ t) :
    e = (univ.filter fun i => t.orderEmbOfFin h i ∈ e).map (t.orderEmbOfFin h).toEmbedding := by
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · intro hx
    have hxr : x ∈ Set.range (t.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact he hx
    obtain ⟨i, rfl⟩ := hxr
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact hi

/-- The face of `t` opposite the position `k` is the image of `univ.erase k`. -/
lemma erase_eq_map {t : Finset V} {n : ℕ} (h : #t = n) (k : Fin n) :
    t.erase (t.orderEmbOfFin h k) = (univ.erase k).map (t.orderEmbOfFin h).toEmbedding := by
  ext x
  simp only [mem_erase, mem_map, mem_univ, and_true, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨hne, hx⟩
    have hxr : x ∈ Set.range (t.orderEmbOfFin h) := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := hxr
    exact ⟨i, fun hik => hne (by rw [hik]), rfl⟩
  · rintro ⟨i, hik, rfl⟩
    exact ⟨fun he => hik ((t.orderEmbOfFin h).injective he), orderEmbOfFin_mem t h i⟩

lemma subset_erase_iff_positions {t e : Finset V} {n : ℕ} (h : #t = n) (he : e ⊆ t) (k : Fin n) :
    e ⊆ t.erase (t.orderEmbOfFin h k) ↔ k ∉ (univ.filter fun i => t.orderEmbOfFin h i ∈ e) := by
  rw [erase_eq_map h k]
  conv_lhs => rw [eq_map_positions h he]
  rw [map_subset_map]
  constructor
  · intro hs hk
    exact (mem_erase.1 (hs hk)).1 rfl
  · intro hk i hi
    exact mem_erase.2 ⟨fun hik => hk (hik ▸ hi), mem_univ i⟩

lemma card_positions {t e : Finset V} {n : ℕ} (h : #t = n) (he : e ⊆ t) :
    #(univ.filter fun i => t.orderEmbOfFin h i ∈ e) = #e := by
  conv_rhs => rw [eq_map_positions h he]
  rw [card_map]

/-- The faces of a tetrahedron through a 2-subset come in an even number among `t ∖ v₀, t ∖ v₂` and
`t ∖ v₁, t ∖ v₃` together: the edge move keeps the theta parities. -/
lemma tet_flip_parity {t e : Finset V} (ht : #t = 4) (he2 : #e = 2) :
    ((if e ⊆ t.erase (t.orderEmbOfFin ht 0) then 1 else 0) + (if e ⊆ t.erase (t.orderEmbOfFin ht 2) then 1 else 0) +
      (if e ⊆ t.erase (t.orderEmbOfFin ht 1) then 1 else 0) +
        (if e ⊆ t.erase (t.orderEmbOfFin ht 3) then 1 else 0)) % 2 = 0 := by
  by_cases he : e ⊆ t
  · simp only [subset_erase_iff_positions ht he]
    have hc := card_positions ht he
    rw [he2] at hc
    generalize (univ.filter fun i => t.orderEmbOfFin ht i ∈ e) = ε at hc
    revert ε
    decide +kernel
  · have : ∀ k : Fin 4, ¬ e ⊆ t.erase (t.orderEmbOfFin ht k) := fun k hk => he (hk.trans (erase_subset _ _))
    simp [this]

lemma tetParity_gaugeCol {K : Complex4 V} {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col)
    {e : Finset V} (he2 : #e = 2) : TetParity K (gaugeCol e col) := by
  intro t ht h4
  have hp := hpar t ht h4
  have hf := tet_flip_parity h4 he2
  rw [gaugeCol_tet e col h4, gaugeCol_tri e col (card_erase_tet h4 0), gaugeCol_tri e col (card_erase_tet h4 1),
    gaugeCol_tri e col (card_erase_tet h4 2), gaugeCol_tri e col (card_erase_tet h4 3)]
  have := hc t
  have := hc (t.erase (t.orderEmbOfFin h4 0)); have := hc (t.erase (t.orderEmbOfFin h4 1))
  have := hc (t.erase (t.orderEmbOfFin h4 2)); have := hc (t.erase (t.orderEmbOfFin h4 3))
  split_ifs at hf ⊢ <;> omega

/-! ### The phase of a colouring -/

/-- **The phase of a colouring at `r = 3`** in powers of `i`. -/
noncomputable def cyPhase3 (K : Complex4 V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ZMod 4 :=
  ∑ f ∈ K.tris, 2 * (col f : ZMod 4) + ∑ t ∈ K.tets, tph3 (tetCode col t) + ∑ s ∈ K.simps, vph3 (o s) (simpBits col s)

lemma tetCode_four {col : Finset V → ℕ} {t : Finset V} (ht : #t = 4) :
    tetCode col t = col (t.erase (t.orderEmbOfFin ht 0)) + 2 * col (t.erase (t.orderEmbOfFin ht 1)) +
      4 * col (t.erase (t.orderEmbOfFin ht 2)) + 8 * col (t.erase (t.orderEmbOfFin ht 3)) := by
  unfold tetCode
  rw [dite_eq_left ht, Fin.sum_univ_four]
  simp

/-- The tetrahedron factor at `r = 3` is `i^{tph3}` under the theta parities. -/
lemma tetEps3_eq_psi4 {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) {t : Finset V} (ht : #t = 4)
    (hp : (col t + col (t.erase (t.orderEmbOfFin ht 0)) + col (t.erase (t.orderEmbOfFin ht 2))) % 2 = 0 ∧
      (col t + col (t.erase (t.orderEmbOfFin ht 1)) + col (t.erase (t.orderEmbOfFin ht 3))) % 2 = 0) :
    ((tetEps3 col t : ℤ) : ℂ) = psi4 (tph3 (tetCode col t)) := by
  unfold tetEps3
  rw [dite_eq_left ht, tetCode_four ht]
  have h0 := hc t
  have h1 := hc (t.erase (t.orderEmbOfFin ht 0)); have h2 := hc (t.erase (t.orderEmbOfFin ht 1))
  have h3 := hc (t.erase (t.orderEmbOfFin ht 2)); have h4 := hc (t.erase (t.orderEmbOfFin ht 3))
  generalize col t = c at *
  generalize col (t.erase (t.orderEmbOfFin ht 0)) = a0 at *
  generalize col (t.erase (t.orderEmbOfFin ht 1)) = a1 at *
  generalize col (t.erase (t.orderEmbOfFin ht 2)) = a2 at *
  generalize col (t.erase (t.orderEmbOfFin ht 3)) = a3 at *
  interval_cases c <;> interval_cases a0 <;> interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;>
    simp_all (config := { decide := true }) [tph3, theta3Z, psi4_zero, psi4_two]

lemma vtx3_table : ∀ n < 64, 3 ∣ vtx3E n ∧ (vtx3Sg n = 1 ∨ vtx3Sg n = -1) := by decide +kernel

/-- The vertex factor at `r = 3` is `i^{vph3}`. -/
lemma vertex3_eq_psi4 {n : ℕ} (hn : n < 64) (o : ℤ) :
    ((vtx3Sg n : ℤ) : ℂ) * qHalf 3 ^ ((if o = 1 then 1 else -1) * vtx3E n) = psi4 (vph3 o n) := by
  obtain ⟨⟨m, hm⟩, hs⟩ := vtx3_table n hn
  unfold vph3
  rw [hm, ← zpow_I_eq_psi4]
  generalize hu : (if o = 1 then (1 : ℤ) else -1) = u
  have hq : qHalf 3 ^ (u * (3 * m)) = Complex.I ^ (u * m) := by
    rw [show u * (3 * m) = 3 * (u * m) by ring, zpow_mul,
      show qHalf 3 ^ (3 : ℤ) = Complex.I by rw [zpow_ofNat, qHalf_three_pow_three]]
  rw [hq, show u * (3 * m) = 3 * (u * m) by ring]
  generalize u * m = k
  rcases hs with hs | hs
  · rw [hs, ite_eq_left rfl, show ((0 : ℤ) + 3 * k) / 3 = k by omega]
    simp
  · rw [hs, ite_eq_right (by norm_num), show ((6 : ℤ) + 3 * k) / 3 = 2 + k by omega, zpow_add₀ Complex.I_ne_zero]
    simp [Complex.I_sq]

lemma simpBits_lt {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (s : Finset V) : simpBits col s < 64 := by
  unfold simpBits bitIdx
  split_ifs
  · have := hc (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin ‹_›).toEmbedding)
    have := hc (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin ‹_›).toEmbedding)
    have := hc (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin ‹_›).toEmbedding)
    have := hc (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin ‹_›).toEmbedding)
    have := hc (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin ‹_›).toEmbedding)
    have := hc (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin ‹_›).toEmbedding)
    omega
  · omega

/-- **The weight at `r = 3` as a power of `i`**: on a colouring by `{0, 1}` with the theta parities,
`craneYetterWeight 3 K o col = i^{cyPhase3 K o col}`. -/
theorem craneYetterWeight_three_eq_phase (K : Complex4 V) (o : Finset V → ℤ) {col : Finset V → ℕ}
    (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col) : craneYetterWeight 3 K o col = psi4 (cyPhase3 K o col) := by
  rw [craneYetterWeight_three K o col hc]
  unfold cyPhase3
  rw [psi4_add, psi4_add, psi4_sum, psi4_sum, psi4_sum]
  have hv : ∀ s ∈ K.simps, vertexEps3 col s = vtx3Sg (simpBits col s) ∧
      vertexExp3 col s (o s) = (if o s = 1 then 1 else -1) * vtx3E (simpBits col s) := by
    intro s hs
    have h : #s = 5 := K.card_eq s hs
    obtain ⟨e1, e2⟩ := cy3_locJ_of_parity col hc h (fun m h4 => hpar _ (erase_mem_tets hs h m) h4)
    unfold vertexEps3 vertexExp3
    rw [dite_eq_left h, dite_eq_left h, e1, e2]
    exact ⟨rfl, rfl⟩
  have hT : ∀ f ∈ K.tris, (((-1 : ℤ) ^ col f : ℤ) : ℂ) = psi4 (2 * (col f : ZMod 4)) := by
    intro f _
    have := hc f
    interval_cases (col f) <;> norm_num [psi4_zero, psi4_two]
  have hE : ∀ t ∈ K.tets, ((tetEps3 col t : ℤ) : ℂ) = psi4 (tph3 (tetCode col t)) := fun t ht =>
    tetEps3_eq_psi4 hc (K.card_of_mem_faces ht) (hpar t ht (K.card_of_mem_faces ht))
  have hV : ∀ s ∈ K.simps, ((vertexEps3 col s : ℤ) : ℂ) * qHalf 3 ^ vertexExp3 col s (o s) =
      psi4 (vph3 (o s) (simpBits col s)) := by
    intro s hs
    rw [(hv s hs).1, (hv s hs).2]
    exact vertex3_eq_psi4 (simpBits_lt hc s) (o s)
  rw [← prod_congr rfl hT, ← prod_congr rfl hE, ← prod_congr rfl hV, prod_mul_distrib,
    ← prod_zpow_eq_zpow_sum (qHalf 3) (qHalf_ne_zero 3)]
  push_cast
  ring

/-! ### The edge move on one 4-simplex and on one tetrahedron -/

/-- The edge move adds the complement of the positions of `e` to the face mask of a tetrahedron through `e`. -/
lemma flip_eps : ∀ ε : Finset (Fin 4), ∀ a0 < 2, ∀ a1 < 2, ∀ a2 < 2, ∀ a3 < 2,
    (a0 + if (0 : Fin 4) ∉ ε then 1 else 0) % 2 + 2 * ((a1 + if (1 : Fin 4) ∉ ε then 1 else 0) % 2) +
        4 * ((a2 + if (2 : Fin 4) ∉ ε then 1 else 0) % 2) + 8 * ((a3 + if (3 : Fin 4) ∉ ε then 1 else 0) % 2) =
      flipCode ((if (0 : Fin 4) ∈ ε then 2 ^ ((0 : Fin 4) : ℕ) else 0) + (if (1 : Fin 4) ∈ ε then 2 ^ ((1 : Fin 4) : ℕ) else 0) +
          (if (2 : Fin 4) ∈ ε then 2 ^ ((2 : Fin 4) : ℕ) else 0) + (if (3 : Fin 4) ∈ ε then 2 ^ ((3 : Fin 4) : ℕ) else 0))
        (a0 + 2 * a1 + 4 * a2 + 8 * a3) := by
  decide +kernel

lemma tetCode_gaugeCol {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) {e t : Finset V} (ht : #t = 4) (he : e ⊆ t) :
    tetCode (gaugeCol e col) t = flipCode (tetPos e t) (tetCode col t) := by
  rw [tetCode_four ht, tetCode_four ht]
  unfold tetPos
  rw [dite_eq_left ht, Fin.sum_univ_four]
  simp only [gaugeCol_tri e col (card_erase_tet ht _), subset_erase_iff_positions ht he]
  set ε := (univ.filter fun i => t.orderEmbOfFin ht i ∈ e) with hε
  have hm : ∀ k : Fin 4, t.orderEmbOfFin ht k ∈ e ↔ k ∈ ε := by
    intro k; rw [hε]; simp
  simp only [hm]
  exact flip_eps ε _ (Nat.lt_succ_of_le (hc _)) _ (Nat.lt_succ_of_le (hc _)) _ (Nat.lt_succ_of_le (hc _)) _
    (Nat.lt_succ_of_le (hc _))

lemma tetCode_gaugeCol_of_not_subset {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) {e t : Finset V}
    (he : ¬ e ⊆ t) : tetCode (gaugeCol e col) t = tetCode col t := by
  unfold tetCode
  split_ifs with ht
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [gaugeCol_tri e col (card_erase_tet ht k), ite_eq_right (fun h => he (h.trans (erase_subset _ _)))]
    have := hc (t.erase (t.orderEmbOfFin ht k))
    congr 1
    omega
  · rfl

/-! ### One 4-simplex in its sorted frame -/

section Simplex

variable {col : Finset V → ℕ} {s : Finset V}

lemma par_aux {c f0 f1 f2 f3 : ℕ} (_hc : c ≤ 1) (h0 : f0 ≤ 1) (_h1 : f1 ≤ 1) (_h2 : f2 ≤ 1) (_h3 : f3 ≤ 1)
    (e1 : (c + f0 + f2) % 2 = 0) (e2 : (c + f1 + f3) % 2 = 0) : f0 = (f3 + f2 + f1) % 2 := by omega

/-- The four local triangles off the vertex `0` from the six through it, by the theta parities. -/
lemma loc_tris_of_parity (hc : ∀ f, col f ≤ 1) {K : Complex4 V} (hpar : TetParity K col) (hs : s ∈ K.simps) (h : #s = 5) :
    col (({1, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) =
        (col (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)) % 2 ∧
    col (({1, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) =
        (col (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)) % 2 ∧
    col (({1, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) =
        (col (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)) % 2 ∧
    col (({2, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) =
        (col (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) +
          col (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)) % 2 := by
  have p4 := hpar _ (erase_mem_tets hs h 4) (card_erase_five h 4)
  have p3 := hpar _ (erase_mem_tets hs h 3) (card_erase_five h 3)
  have p2 := hpar _ (erase_mem_tets hs h 2) (card_erase_five h 2)
  have p1 := hpar _ (erase_mem_tets hs h 1) (card_erase_five h 1)
  rw [face_map h 4 0, face_map h 4 1, face_map h 4 2, face_map h 4 3, loc_face_4_0, loc_face_4_1, loc_face_4_2,
    loc_face_4_3] at p4
  rw [face_map h 3 0, face_map h 3 1, face_map h 3 2, face_map h 3 3, loc_face_3_0, loc_face_3_1, loc_face_3_2,
    loc_face_3_3] at p3
  rw [face_map h 2 0, face_map h 2 1, face_map h 2 2, face_map h 2 3, loc_face_2_0, loc_face_2_1, loc_face_2_2,
    loc_face_2_3] at p2
  rw [face_map h 1 0, face_map h 1 1, face_map h 1 2, face_map h 1 3, loc_face_1_0, loc_face_1_1, loc_face_1_2,
    loc_face_1_3] at p1
  exact ⟨par_aux (hc _) (hc _) (hc _) (hc _) (hc _) p4.1 p4.2, par_aux (hc _) (hc _) (hc _) (hc _) (hc _) p3.1 p3.2,
    par_aux (hc _) (hc _) (hc _) (hc _) (hc _) p2.1 p2.2, par_aux (hc _) (hc _) (hc _) (hc _) (hc _) p1.1 p1.2⟩

/-- The face mask of the tetrahedron opposite `m` from the six bits (`ldat`), by the theta parities. -/
lemma tetCode_erase_eq_ldat (hc : ∀ f, col f ≤ 1) {K : Complex4 V} (hpar : TetParity K col) (hs : s ∈ K.simps) (h : #s = 5) (m : Fin 5) :
    tetCode col (s.erase (s.orderEmbOfFin h m)) =
      ldat m (col (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
        (col (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
        (col (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
        (col (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
        (col (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
        (col (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)) := by
  obtain ⟨t1, t2, t3, t4⟩ := loc_tris_of_parity hc hpar hs h
  have := hc (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({1, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({1, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({1, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  have := hc (({2, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)
  rw [tetCode_four (card_erase_five h m), face_map h m 0, face_map h m 1, face_map h m 2, face_map h m 3]
  fin_cases m
  · show col ((((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 0)).map _) + 2 * col ((((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 1)).map _) + 4 * col ((((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 2)).map _) + 8 * col ((((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 3)).map _) = _
    rw [loc_face_0_0, loc_face_0_1, loc_face_0_2, loc_face_0_3, t1, t2, t3, t4]; simp only [ldat]; omega
  · show col ((((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 0)).map _) + 2 * col ((((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 1)).map _) + 4 * col ((((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 2)).map _) + 8 * col ((((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 3)).map _) = _
    rw [loc_face_1_0, loc_face_1_1, loc_face_1_2, loc_face_1_3, t4]; simp only [ldat]; omega
  · show col ((((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 0)).map _) + 2 * col ((((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 1)).map _) + 4 * col ((((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 2)).map _) + 8 * col ((((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 3)).map _) = _
    rw [loc_face_2_0, loc_face_2_1, loc_face_2_2, loc_face_2_3, t3]; simp only [ldat]; omega
  · show col ((((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 0)).map _) + 2 * col ((((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 1)).map _) + 4 * col ((((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 2)).map _) + 8 * col ((((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 3)).map _) = _
    rw [loc_face_3_0, loc_face_3_1, loc_face_3_2, loc_face_3_3, t2]; simp only [ldat]; omega
  · show col ((((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 0)).map _) + 2 * col ((((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 1)).map _) + 4 * col ((((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 2)).map _) + 8 * col ((((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 3)).map _) = _
    rw [loc_face_4_0, loc_face_4_1, loc_face_4_2, loc_face_4_3, t1]; simp only [ldat]; omega

/-- The local edges are the 2-subsets of `Fin 5`. -/
lemma exists_lpair : ∀ ε : Finset (Fin 5), #ε = 2 → ∃ j : Fin 10, lpair j = ε := by decide +kernel

lemma lpos_eq : ∀ (j : Fin 10) (m : Fin 5),
    (∑ i : Fin 4, if m.succAbove i ∈ lpair j then 2 ^ (i : ℕ) else 0) = lpos j m := by decide +kernel

lemma lflip_0 : ∀ j : Fin 10, lflip j 0 = if lpair j ⊆ {0, 1, 2} then 1 else 0 := by decide +kernel
lemma lflip_1 : ∀ j : Fin 10, lflip j 1 = if lpair j ⊆ {0, 1, 3} then 1 else 0 := by decide +kernel
lemma lflip_2 : ∀ j : Fin 10, lflip j 2 = if lpair j ⊆ {0, 1, 4} then 1 else 0 := by decide +kernel
lemma lflip_3 : ∀ j : Fin 10, lflip j 3 = if lpair j ⊆ {0, 2, 3} then 1 else 0 := by decide +kernel
lemma lflip_4 : ∀ j : Fin 10, lflip j 4 = if lpair j ⊆ {0, 2, 4} then 1 else 0 := by decide +kernel
lemma lflip_5 : ∀ j : Fin 10, lflip j 5 = if lpair j ⊆ {0, 3, 4} then 1 else 0 := by decide +kernel

/-- The positions of a local edge in the tetrahedron opposite `m`. -/
lemma tetPos_erase (h : #s = 5) (j : Fin 10) (m : Fin 5) :
    tetPos ((lpair j).map (s.orderEmbOfFin h).toEmbedding) (s.erase (s.orderEmbOfFin h m)) = lpos j m := by
  unfold tetPos
  rw [dite_eq_left (card_erase_five h m), ← lpos_eq j m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [orderEmbOfFin_erase_five h m (card_erase_five h m) i]
  simp only [mem_map, RelEmbedding.coe_toEmbedding, (s.orderEmbOfFin h).injective.eq_iff, exists_eq_right]

/-- The edge move of a local edge on the six bits. -/
lemma simpBits_gaugeCol (h : #s = 5) (j : Fin 10) :
    simpBits (gaugeCol ((lpair j).map (s.orderEmbOfFin h).toEmbedding) col) s =
      bitIdx ((col (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) + lflip j 0) % 2)
        ((col (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) + lflip j 1) % 2)
        ((col (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) + lflip j 2) % 2)
        ((col (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) + lflip j 3) % 2)
        ((col (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) + lflip j 4) % 2)
        ((col (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) + lflip j 5) % 2) := by
  have key : ∀ F : Finset (Fin 5), #F = 3 →
      gaugeCol ((lpair j).map (s.orderEmbOfFin h).toEmbedding) col (F.map (s.orderEmbOfFin h).toEmbedding) =
        (col (F.map (s.orderEmbOfFin h).toEmbedding) + if lpair j ⊆ F then 1 else 0) % 2 := by
    intro F hF
    rw [gaugeCol_tri _ col (by rw [card_map, hF])]
    simp only [map_subset_map]
  unfold simpBits
  rw [dite_eq_left h, key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel),
    key _ (by decide +kernel)]
  rw [lflip_0, lflip_1, lflip_2, lflip_3, lflip_4, lflip_5]

lemma simpBits_eq_bitIdx (h : #s = 5) :
    simpBits col s = bitIdx (col (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)) := by
  unfold simpBits; rw [dite_eq_left h]

/-- The tetrahedron term of `t` in the 4-simplex `s` for the edge `e`. -/
noncomputable def gaugeTerm (o : ℤ) (e s t : Finset V) (col : Finset V → ℕ) : ZMod 4 :=
  kK (if o * relSign s t = 1 then 0 else 1) (tetPos e t) (tetCode col t)

/-- The sum over the local positions `m` of the tetrahedra `s ∖ v(m)` not opposite an end of `e` is the sum over the
tetrahedra of `s` through `e`. -/
lemma sum_positions_eq_sum_tets (h : #s = 5) {e : Finset V} (he : e ⊆ s) (G : Finset V → ZMod 4) :
    (∑ m : Fin 5, if s.orderEmbOfFin h m ∈ e then 0 else G (s.erase (s.orderEmbOfFin h m))) =
      ∑ t ∈ (s.powersetCard 4).filter (e ⊆ ·), G t := by
  rw [powersetCard_eq_image_erase (by rw [h] : #s = 4 + 1), filter_image, sum_image]
  · rw [sum_filter]
    have hmap := Finset.sum_map (univ : Finset (Fin 5)) (s.orderEmbOfFin h).toEmbedding
      (fun v => if e ⊆ s.erase v then G (s.erase v) else 0)
    rw [map_orderEmbOfFin_univ s h] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, subset_erase, he, true_and]
    split_ifs <;> rfl
  · intro x hx y hy hxy
    exact erase_injOn s (mem_filter.1 hx).1 (mem_filter.1 hy).1 hxy

/-- **The vertex phase under the edge move of an edge of the 4-simplex** is the sum of the tetrahedron terms of the
three tetrahedra of `s` through `e`. -/
theorem vph3_gaugeCol (hc : ∀ f, col f ≤ 1) {K : Complex4 V} (hpar : TetParity K col) (hs : s ∈ K.simps) (h : #s = 5) {o : ℤ}
    (ho : o = 1 ∨ o = -1) {e : Finset V} (he : e ⊆ s) (he2 : #e = 2) :
    vph3 o (simpBits (gaugeCol e col) s) - vph3 o (simpBits col s) =
      ∑ t ∈ (s.powersetCard 4).filter (e ⊆ ·), gaugeTerm o e s t col := by
  have hε := eq_map_positions h he
  obtain ⟨j, hj⟩ := exists_lpair _ (by rw [card_positions h he, he2])
  rw [← hj] at hε
  rw [← sum_positions_eq_sum_tets h he, hε, simpBits_gaugeCol h j, simpBits_eq_bitIdx h]
  rw [vph3_gauge j ho (Nat.lt_succ_of_le (hc (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))) (Nat.lt_succ_of_le (hc (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))) (Nat.lt_succ_of_le (hc (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))) (Nat.lt_succ_of_le (hc (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))) (Nat.lt_succ_of_le (hc (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))) (Nat.lt_succ_of_le (hc (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold lterm gaugeTerm
  have hmem : s.orderEmbOfFin h m ∈ (lpair j).map (s.orderEmbOfFin h).toEmbedding ↔ m ∈ lpair j := by
    simp only [mem_map, RelEmbedding.coe_toEmbedding, (s.orderEmbOfFin h).injective.eq_iff, exists_eq_right]
  by_cases hm : m ∈ lpair j
  · rw [ite_eq_left hm, ite_eq_left (hmem.2 hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hmem.1 hm), tetPos_erase h j m, ← tetCode_erase_eq_ldat hc hpar hs h m,
      relSign_erase (orderEmbOfFin_mem s h m), Lightlike.SpinFoam.inc_orderEmbOfFin]
    rfl

lemma simpBits_gaugeCol_of_not_subset (hc : ∀ f, col f ≤ 1) {e : Finset V} (he : ¬ e ⊆ s) :
    simpBits (gaugeCol e col) s = simpBits col s := by
  unfold simpBits
  split_ifs with h
  · have key : ∀ F : Finset (Fin 5), #F = 3 →
        gaugeCol e col (F.map (s.orderEmbOfFin h).toEmbedding) = col (F.map (s.orderEmbOfFin h).toEmbedding) := by
      intro F hF
      have hsub : F.map (s.orderEmbOfFin h).toEmbedding ⊆ s := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := mem_map.1 hx
        exact orderEmbOfFin_mem s h i
      rw [gaugeCol_tri e col (by rw [card_map, hF]), ite_eq_right (fun h' => he (h'.trans hsub))]
      have := hc (F.map (s.orderEmbOfFin h).toEmbedding)
      omega
    rw [key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel),
      key _ (by decide +kernel)]
  · rfl

end Simplex

/-! ### The edge move on a closed oriented complex -/

lemma tetPos_mem {e t : Finset V} (ht : #t = 4) (he : e ⊆ t) (he2 : #e = 2) :
    tetPos e t ∈ ({3, 5, 6, 9, 10, 12} : Finset ℕ) := by
  unfold tetPos
  rw [dite_eq_left ht, Fin.sum_univ_four]
  have hcard := card_positions ht he
  rw [he2] at hcard
  set ε := (univ.filter fun i => t.orderEmbOfFin ht i ∈ e) with hε
  have hm : ∀ k : Fin 4, t.orderEmbOfFin ht k ∈ e ↔ k ∈ ε := by
    intro k; rw [hε]; simp
  simp only [hm]
  clear_value ε
  clear hm hε
  revert ε
  decide +kernel

lemma code_parity_fin : ∀ c a0 a1 a2 a3 : Fin 2, ((c : ℕ) + a0 + a2) % 2 = 0 → ((c : ℕ) + a1 + a3) % 2 = 0 →
    (a0 : ℕ) + 2 * a1 + 4 * a2 + 8 * a3 < 16 ∧ (((a0 : ℕ) + 2 * a1 + 4 * a2 + 8 * a3) % 2 +
      ((a0 : ℕ) + 2 * a1 + 4 * a2 + 8 * a3) / 2 % 2 + ((a0 : ℕ) + 2 * a1 + 4 * a2 + 8 * a3) / 4 % 2 +
        ((a0 : ℕ) + 2 * a1 + 4 * a2 + 8 * a3) / 8 % 2) % 2 = 0 := by
  decide +kernel

lemma code_parity (c : ℕ) (hc : c < 2) (a0 : ℕ) (h0 : a0 < 2) (a1 : ℕ) (h1 : a1 < 2) (a2 : ℕ) (h2 : a2 < 2) (a3 : ℕ)
    (h3 : a3 < 2) (e1 : (c + a0 + a2) % 2 = 0) (e2 : (c + a1 + a3) % 2 = 0) :
    a0 + 2 * a1 + 4 * a2 + 8 * a3 < 16 ∧ ((a0 + 2 * a1 + 4 * a2 + 8 * a3) % 2 + (a0 + 2 * a1 + 4 * a2 + 8 * a3) / 2 % 2 +
      (a0 + 2 * a1 + 4 * a2 + 8 * a3) / 4 % 2 + (a0 + 2 * a1 + 4 * a2 + 8 * a3) / 8 % 2) % 2 = 0 :=
  code_parity_fin ⟨c, hc⟩ ⟨a0, h0⟩ ⟨a1, h1⟩ ⟨a2, h2⟩ ⟨a3, h3⟩ e1 e2

lemma tetCode_parity {K : Complex4 V} {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col)
    {t : Finset V} (ht : t ∈ K.tets) :
    tetCode col t < 16 ∧ (tetCode col t % 2 + tetCode col t / 2 % 2 + tetCode col t / 4 % 2 +
      tetCode col t / 8 % 2) % 2 = 0 := by
  have h4 := K.card_of_mem_faces ht
  have hp := hpar t ht h4
  rw [tetCode_four h4]
  exact code_parity _ (Nat.lt_succ_of_le (hc _)) _ (Nat.lt_succ_of_le (hc _)) _ (Nat.lt_succ_of_le (hc _)) _
    (Nat.lt_succ_of_le (hc _)) _ (Nat.lt_succ_of_le (hc _)) hp.1 hp.2

/-- **Edge-gauge invariance of the phase at `r = 3`**: on a complex with an orientation `o` in which every tetrahedron
lies in two 4-simplices, the edge move of an edge `e` through which the numbers of triangles and of tetrahedra have an
even sum keeps the phase of every colouring by `{0, 1}` with the theta parities. -/
theorem cyPhase3_gaugeCol {K : Complex4 V} {o : Finset V → ℤ} (ho : K.IsOrientation o)
    (hcl : ∀ t ∈ K.tets, #(K.star t) = 2) {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col)
    {e : Finset V} (he2 : #e = 2) (hev : Even (#(K.tris.filter (e ⊆ ·)) + #(K.tets.filter (e ⊆ ·)))) :
    cyPhase3 K o (gaugeCol e col) = cyPhase3 K o col := by
  have hA : ∑ f ∈ K.tris, 2 * (gaugeCol e col f : ZMod 4) =
      ∑ f ∈ K.tris, 2 * (col f : ZMod 4) + ∑ f ∈ K.tris.filter (e ⊆ ·), (2 : ZMod 4) := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    rw [gaugeCol_tri e col (K.card_of_mem_faces hf)]
    have := hc f
    split_ifs <;> interval_cases (col f) <;> decide +kernel
  have hB : ∑ t ∈ K.tets, tph3 (tetCode (gaugeCol e col) t) = ∑ t ∈ K.tets, tph3 (tetCode col t) +
      ∑ t ∈ K.tets.filter (e ⊆ ·), (tph3 (flipCode (tetPos e t) (tetCode col t)) - tph3 (tetCode col t)) := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    by_cases he : e ⊆ t
    · rw [ite_eq_left he, tetCode_gaugeCol hc (K.card_of_mem_faces ht) he]; ring
    · rw [ite_eq_right he, tetCode_gaugeCol_of_not_subset hc he]; ring
  have hC : ∑ s ∈ K.simps, vph3 (o s) (simpBits (gaugeCol e col) s) =
      ∑ s ∈ K.simps, vph3 (o s) (simpBits col s) +
        ∑ s ∈ K.simps.filter (e ⊆ ·), ∑ t ∈ (s.powersetCard 4).filter (e ⊆ ·), gaugeTerm (o s) e s t col := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    by_cases he : e ⊆ s
    · rw [ite_eq_left he, ← vph3_gaugeCol hc hpar hs (K.card_eq s hs) (ho.sign s hs) he he2]
      ring
    · rw [ite_eq_right he, simpBits_gaugeCol_of_not_subset hc he]; ring
  have hD : ∑ s ∈ K.simps.filter (e ⊆ ·), ∑ t ∈ (s.powersetCard 4).filter (e ⊆ ·), gaugeTerm (o s) e s t col =
      ∑ t ∈ K.tets.filter (e ⊆ ·), ∑ s ∈ K.star t, gaugeTerm (o s) e s t col := by
    refine sum_comm' fun s t => ?_
    simp only [mem_filter, mem_powersetCard, Complex4.mem_star, Complex4.mem_faces]
    constructor
    · rintro ⟨⟨hs, _⟩, ⟨hts, ht4⟩, het⟩
      exact ⟨⟨hs, hts⟩, ⟨s, hs, hts, ht4⟩, het⟩
    · rintro ⟨⟨hs, hts⟩, ⟨_, _, _, ht4⟩, het⟩
      exact ⟨⟨hs, het.trans hts⟩, ⟨hts, ht4⟩, het⟩
  have hP : ∀ t ∈ K.tets.filter (e ⊆ ·), ∑ s ∈ K.star t, gaugeTerm (o s) e s t col +
      (tph3 (flipCode (tetPos e t) (tetCode col t)) - tph3 (tetCode col t)) = 2 := by
    intro t ht
    obtain ⟨ht, het⟩ := mem_filter.1 ht
    have h4 := K.card_of_mem_faces ht
    obtain ⟨a, b, hab, hst⟩ := card_eq_two.1 (hcl t ht)
    have ha : a ∈ K.star t := hst ▸ mem_insert_self a {b}
    have hb : b ∈ K.star t := hst ▸ mem_insert_of_mem (mem_singleton_self b)
    rw [Complex4.mem_star] at ha hb
    have hco := ho.coherent a ha.1 b hb.1 hab t ht ha.2 hb.2
    obtain ⟨hd, hdp⟩ := tetCode_parity hc hpar ht
    have hkp := kK_pair _ (tetPos_mem h4 het he2) _ hd hdp
    rw [hst, sum_pair hab]
    unfold gaugeTerm
    rcases ho.sign_mul ha.1 ha.2 h4 with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by intro h2; rw [h2] at hco; linarith)]
      linear_combination hkp
    · rw [ite_eq_right (by rw [h1]; norm_num), ite_eq_left (by linarith)]
      linear_combination hkp
  unfold cyPhase3
  rw [hA, hB, hC, hD]
  have hsum : ∑ f ∈ K.tris.filter (e ⊆ ·), (2 : ZMod 4) +
      (∑ t ∈ K.tets.filter (e ⊆ ·), (tph3 (flipCode (tetPos e t) (tetCode col t)) - tph3 (tetCode col t)) +
        ∑ t ∈ K.tets.filter (e ⊆ ·), ∑ s ∈ K.star t, gaugeTerm (o s) e s t col) = 0 := by
    rw [← sum_add_distrib, sum_congr rfl fun t ht => (add_comm _ _).trans (hP t ht), sum_const, sum_const,
      ← add_smul]
    obtain ⟨k, hk⟩ := hev
    rw [hk, nsmul_eq_mul]
    push_cast
    rw [show ((k : ZMod 4) + k) * 2 = 4 * k by ring]
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  linear_combination hsum

/-- **Edge-gauge invariance of the weight at `r = 3`** (under the hypotheses of `cyPhase3_gaugeCol`). -/
theorem craneYetterWeight_three_gaugeCol {K : Complex4 V} {o : Finset V → ℤ} (ho : K.IsOrientation o)
    (hcl : ∀ t ∈ K.tets, #(K.star t) = 2) {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col)
    {e : Finset V} (he2 : #e = 2) (hev : Even (#(K.tris.filter (e ⊆ ·)) + #(K.tets.filter (e ⊆ ·)))) :
    craneYetterWeight 3 K o (gaugeCol e col) = craneYetterWeight 3 K o col := by
  rw [craneYetterWeight_three_eq_phase K o (gaugeCol_le_one e hc) (tetParity_gaugeCol hc hpar he2),
    craneYetterWeight_three_eq_phase K o hc hpar, cyPhase3_gaugeCol ho hcl hc hpar he2 hev]

end Lightlike.TV
