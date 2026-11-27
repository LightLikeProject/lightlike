import Lightlike.TuraevViro.CraneYetterSphere
import Lightlike.TuraevViro.Tests

/-!
# Trust checks for the Crane–Yetter state sum: a wrong `q` breaks the 3-3 move

The state sum of `CraneYetter.lean` is invariant under the 4D Pachner moves because the local sum over the faces that
contain the vertex set `σ` of a move (with the colours of the other faces fixed) is the local sum over the faces that
contain `τ`. This file checks that identity on the 3-3 move `σ = {3, 4, 5}`, `τ = {0, 1, 2}` of the boundary of the
5-simplex, at `r = 3`, on an explicit boundary colouring, and shows that the same local sums with the quantum dimensions
taken at a wrong `q` (`q = e^{iπ/4}` instead of `e^{iπ/3}`), or with the classical dimensions `n + 1`, are different.
-/

open Finset Lightlike.Pentagon Lightlike.FourD Lightlike.FourD.Tests

namespace Lightlike.TV.Test

/-- The three 4-simplices `(σ ∪ τ) \ {v}`, `v ∈ {0, 1, 2}`, containing `σ = {3, 4, 5}`: the left side of a 3-3 move. -/
def moveL : Complex4 (Fin 6) where
  simps := {univ.erase 0, univ.erase 1, univ.erase 2}
  card_eq := by decide

/-- The triangle `σ = {3, 4, 5}` of the 3-3 move. -/
def moveSig : Finset (Fin 6) := {3, 4, 5}

/-- The triangle `τ = {0, 1, 2}` of the 3-3 move. -/
def moveTau : Finset (Fin 6) := {0, 1, 2}

/-- `moveSig`, `moveTau` give a Pachner move of `moveL`: the 3-3 move. -/
lemma moveL_isMove : moveL.IsMove moveSig moveTau := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The right side of the 3-3 move: the three 4-simplices omitting `3, 4, 5`. -/
def moveR : Complex4 (Fin 6) := moveL.move moveL_isMove

lemma moveR_simps : moveR.simps = {univ.erase 3, univ.erase 4, univ.erase 5} := by
  unfold moveR
  decide +kernel


/-! ## The local weights of a move, with the dimension as a parameter -/

section Local

variable {V : Type*} [LinearOrder V]

/-- The weight of a tetrahedron of `cyTetWeight`, with the quantum dimension `Δ_i` replaced by `δ i`. -/
noncomputable def cyTetWeightD (δ : ℕ → ℝ) (r : ℕ) (col : Finset V → ℕ) (t : Finset V) : ℝ :=
  if h : #t = 4 then
    let v := t.orderEmbOfFin h
    δ (col t) / (tlTheta r (col t) (col (t.erase (v 0))) (col (t.erase (v 2))) *
      tlTheta r (col t) (col (t.erase (v 1))) (col (t.erase (v 3))))
  else 0

lemma cyTetWeightD_tlDelta (r : ℕ) (col : Finset V → ℕ) (t : Finset V) :
    cyTetWeightD (tlDelta r) r col t = cyTetWeight r col t := rfl

/-- **A product of weights over given sets of faces**: the triangles `A` with the dimension `δ`, the tetrahedra `B` with
`δ/(θ₁θ₂)` and the 4-simplices `C` with the braided vertex. For `A, B, C` the faces of a complex and `δ = Δ` it is the
weight `craneYetterWeight`. -/
noncomputable def cyLocal (δ : ℕ → ℝ) (r : ℕ) (A B C : Finset (Finset V)) (o : Finset V → ℤ)
    (col : Finset V → ℕ) : ℂ :=
  (∏ f ∈ A, (δ (col f) : ℂ)) * (∏ t ∈ B, (cyTetWeightD δ r col t : ℂ)) * ∏ s ∈ C, cyVertexAt r col s (o s)

lemma craneYetterWeight_eq_cyLocal (r : ℕ) (K : Complex4 V) (o : Finset V → ℤ) (col : Finset V → ℕ) :
    craneYetterWeight r K o col = cyLocal (tlDelta r) r K.tris K.tets K.simps o col := rfl

/-- **The product of weights at `r = 3`** with colours `0, 1`: an integer times a power of `q^{1/2}`. -/
lemma cyLocal_three (A B C : Finset (Finset V)) (o : Finset V → ℤ) (col : Finset V → ℕ) (hc : ∀ f, col f ≤ 1)
    (hB : ∀ t ∈ B, #t = 4) (hC : ∀ s ∈ C, #s = 5) :
    cyLocal (tlDelta 3) 3 A B C o col =
      (((∏ f ∈ A, (-1 : ℤ) ^ col f) * (∏ t ∈ B, tetEps3 col t) * ∏ s ∈ C, vertexEps3 col s : ℤ) : ℂ) *
        qHalf 3 ^ ∑ s ∈ C, vertexExp3 col s (o s) := by
  unfold cyLocal
  have h1 : ∏ f ∈ A, (tlDelta 3 (col f) : ℂ) = (((∏ f ∈ A, (-1 : ℤ) ^ col f : ℤ)) : ℂ) := by
    rw [Int.cast_prod]
    refine Finset.prod_congr rfl fun f _ => ?_
    rw [tlDelta_three (hc f)]
    push_cast; rfl
  have h2 : ∏ t ∈ B, (cyTetWeightD (tlDelta 3) 3 col t : ℂ) = (((∏ t ∈ B, tetEps3 col t : ℤ)) : ℂ) := by
    rw [Int.cast_prod]
    refine Finset.prod_congr rfl fun t ht => ?_
    have h4 : #t = 4 := hB t ht
    rw [cyTetWeightD_tlDelta, cyTetWeight_three col t h4 hc]
    unfold tetEps3
    rw [dif_pos h4]
    push_cast; rfl
  have h3 : ∏ s ∈ C, cyVertexAt 3 col s (o s) =
      (((∏ s ∈ C, vertexEps3 col s : ℤ)) : ℂ) * qHalf 3 ^ ∑ s ∈ C, vertexExp3 col s (o s) := by
    rw [Finset.prod_congr rfl fun s hs => cyVertexAt_three col hc (hC s hs) (o s), Finset.prod_mul_distrib,
      prod_zpow_eq_zpow_sum _ (qHalf_ne_zero 3), Int.cast_prod]
  rw [h1, h2, h3]
  push_cast
  ring

/-- At `q = e^{iπ/4}` the dimension of the colour `n ≤ 1` is `√2^n` times that at `q = e^{iπ/3}`. -/
lemma tlDelta_four_eq {n : ℕ} (hn : n ≤ 1) : tlDelta 4 n = √2 ^ n * tlDelta 3 n := by
  interval_cases n
  · simp [tlDelta_zero]
  · rw [tlDelta_three (le_refl 1)]
    simp [tlDelta, qnum4_two]


/-- With the dimension of the colour `n ≤ 1` scaled by `s ^ n`, the weight of a tetrahedron at `r = 3` is scaled by `s ^ i`. -/
lemma cyTetWeightD_scale {δ : ℕ → ℝ} {s : ℝ} (hδ : ∀ n ≤ 1, δ n = s ^ n * tlDelta 3 n) (col : Finset V → ℕ)
    (hc : ∀ f, col f ≤ 1) (t : Finset V) (ht : #t = 4) :
    cyTetWeightD δ 3 col t = s ^ col t * cyTetWeight 3 col t := by
  unfold cyTetWeightD cyTetWeight
  rw [dif_pos ht, dif_pos ht]
  simp only []
  rw [hδ _ (hc _), mul_div_assoc]

/-- **Scaling the dimensions** `δ n = s ^ n Δ_n` scales the weight of the faces `A, B` by `s` to the number of colour-1
faces. -/
lemma cyLocal_scale {δ : ℕ → ℝ} {s : ℝ} (hδ : ∀ n ≤ 1, δ n = s ^ n * tlDelta 3 n) (A B C : Finset (Finset V))
    (o : Finset V → ℤ) (col : Finset V → ℕ) (hc : ∀ f, col f ≤ 1) (hB : ∀ t ∈ B, #t = 4) :
    cyLocal δ 3 A B C o col = (s : ℂ) ^ ((∑ f ∈ A, col f) + ∑ t ∈ B, col t) * cyLocal (tlDelta 3) 3 A B C o col := by
  unfold cyLocal
  have h1 : ∏ f ∈ A, (δ (col f) : ℂ) = (s : ℂ) ^ (∑ f ∈ A, col f) * ∏ f ∈ A, (tlDelta 3 (col f) : ℂ) := by
    rw [Finset.prod_congr rfl fun f _ => by rw [hδ _ (hc f)]]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h2 : ∏ t ∈ B, (cyTetWeightD δ 3 col t : ℂ) =
      (s : ℂ) ^ (∑ t ∈ B, col t) * ∏ t ∈ B, (cyTetWeightD (tlDelta 3) 3 col t : ℂ) := by
    rw [Finset.prod_congr rfl fun t ht => by rw [cyTetWeightD_scale hδ col hc t (hB t ht)]]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [h1, h2, pow_add]
  ring

end Local

/-! ## The local weights of the 3-3 move on `∂Δ⁵` -/

/-- The faces of `moveL` that contain `σ`: the triangle `σ`. -/
lemma moveL_tris : moveL.tris.filter (moveSig ⊆ ·) = {moveSig} := by
  unfold moveL moveSig
  decide +kernel

/-- The tetrahedra of `moveL` that contain `σ`: `σ ∪ {x}`, `x ∈ {0, 1, 2}`. -/
lemma moveL_tets : moveL.tets.filter (moveSig ⊆ ·) = {{0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}} := by
  unfold moveL moveSig
  decide +kernel

lemma moveL_simps : moveL.simps.filter (moveSig ⊆ ·) = {univ.erase 0, univ.erase 1, univ.erase 2} := by
  unfold moveL moveSig
  decide +kernel

/-- The faces of `moveR` that contain `τ`: the triangle `τ`. -/
lemma moveR_tris : moveR.tris.filter (moveTau ⊆ ·) = {moveTau} := by
  unfold moveR moveTau
  decide +kernel

/-- The tetrahedra of `moveR` that contain `τ`: `τ ∪ {u}`, `u ∈ {3, 4, 5}`. -/
lemma moveR_tets : moveR.tets.filter (moveTau ⊆ ·) = {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}} := by
  unfold moveR moveTau
  decide +kernel

lemma moveR_simps' : moveR.simps.filter (moveTau ⊆ ·) = {univ.erase 3, univ.erase 4, univ.erase 5} := by
  rw [moveR_simps]
  unfold moveTau
  decide +kernel


/-- The part of the weight of a colouring of `moveL` that involves `σ`: the faces and 4-simplices of `moveL` that
contain `σ`, with the orientation of `∂Δ⁵`. -/
noncomputable def localL (δ : ℕ → ℝ) (col : Finset (Fin 6) → ℕ) : ℂ :=
  cyLocal δ 3 (moveL.tris.filter (moveSig ⊆ ·)) (moveL.tets.filter (moveSig ⊆ ·))
    (moveL.simps.filter (moveSig ⊆ ·)) (relSign univ) col

/-- The part of the weight of a colouring of `moveR = moveL.move _` that involves `τ`: the faces and 4-simplices of
`moveR` that contain `τ`, with the orientation opposite to that of `∂Δ⁵` (the one that keeps the orientation of the
boundary of the move). -/
noncomputable def localR (δ : ℕ → ℝ) (col : Finset (Fin 6) → ℕ) : ℂ :=
  cyLocal δ 3 (moveR.tris.filter (moveTau ⊆ ·)) (moveR.tets.filter (moveTau ⊆ ·))
    (moveR.simps.filter (moveTau ⊆ ·)) (fun s => - relSign univ s) col

/-- The integer part of `localL` at `r = 3`. -/
def mL (col : Finset (Fin 6) → ℕ) : ℤ :=
  (-1) ^ col moveSig * (tetModel col 1 1 * (tetModel col 0 1 * tetModel col 0 0)) *
    (cy3Eps (Jp col 0) (Ip col 0) * (cy3Eps (Jp col 1) (Ip col 1) * cy3Eps (Jp col 2) (Ip col 2)))

/-- The exponent of `q^{1/2}` in `localL` at `r = 3`. -/
def eL (col : Finset (Fin 6) → ℕ) : ℤ :=
  (if relSign (univ : Finset (Fin 6)) (univ.erase 0) = 1 then 1 else -1) * cy3Exp (Jp col 0) (Ip col 0) +
    ((if relSign (univ : Finset (Fin 6)) (univ.erase 1) = 1 then 1 else -1) * cy3Exp (Jp col 1) (Ip col 1) +
      (if relSign (univ : Finset (Fin 6)) (univ.erase 2) = 1 then 1 else -1) * cy3Exp (Jp col 2) (Ip col 2))

/-- The integer part of `localR` at `r = 3`. -/
def mR (col : Finset (Fin 6) → ℕ) : ℤ :=
  (-1) ^ col moveTau * (tetModel col 4 4 * tetModel col 3 4 * tetModel col 3 3) *
    (cy3Eps (Jp col 3) (Ip col 3) * cy3Eps (Jp col 4) (Ip col 4) * cy3Eps (Jp col 5) (Ip col 5))

/-- The exponent of `q^{1/2}` in `localR` at `r = 3`. -/
def eR (col : Finset (Fin 6) → ℕ) : ℤ :=
  (if -relSign (univ : Finset (Fin 6)) (univ.erase 3) = 1 then 1 else -1) * cy3Exp (Jp col 3) (Ip col 3) +
    (if -relSign (univ : Finset (Fin 6)) (univ.erase 4) = 1 then 1 else -1) * cy3Exp (Jp col 4) (Ip col 4) +
    (if -relSign (univ : Finset (Fin 6)) (univ.erase 5) = 1 then 1 else -1) * cy3Exp (Jp col 5) (Ip col 5)

lemma localL_three (col : Finset (Fin 6) → ℕ) (hc : ∀ f, col f ≤ 1) :
    localL (tlDelta 3) col = (mL col : ℂ) * qHalf 3 ^ eL col := by
  unfold localL
  rw [moveL_tris, moveL_tets, moveL_simps]
  rw [cyLocal_three _ _ _ _ col hc (by decide +kernel) (by decide +kernel)]
  have e1 : tetEps3 col {0, 3, 4, 5} = tetModel col 1 1 := by
    rw [show ({0, 3, 4, 5} : Finset (Fin 6)) = univ \ {1, (1 : Fin 6).succAbove 1} by decide]
    exact tetEps3_tet col 1 1
  have e2 : tetEps3 col {1, 3, 4, 5} = tetModel col 0 1 := by
    rw [show ({1, 3, 4, 5} : Finset (Fin 6)) = univ \ {0, (0 : Fin 6).succAbove 1} by decide]
    exact tetEps3_tet col 0 1
  have e3 : tetEps3 col {2, 3, 4, 5} = tetModel col 0 0 := by
    rw [show ({2, 3, 4, 5} : Finset (Fin 6)) = univ \ {0, (0 : Fin 6).succAbove 0} by decide]
    exact tetEps3_tet col 0 0
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  simp only [Finset.prod_singleton, Finset.sum_singleton]
  rw [e1, e2, e3, vertexEps3_erase, vertexEps3_erase, vertexEps3_erase, vertexExp3_erase, vertexExp3_erase,
    vertexExp3_erase]
  rfl

end Lightlike.TV.Test
