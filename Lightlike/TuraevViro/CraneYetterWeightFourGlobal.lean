import Mathlib
import Lightlike.TuraevViro.CraneYetterWeightFour
import Lightlike.TuraevViro.CraneYetterVertexFourModel

/-!
# The Crane–Yetter weight at `q = e^{iπ/4}` of a colouring by `{0, 1}` as one monomial

For any complex `K`, an orientation `o` and a colouring by `{0, 1}` satisfying the theta parities on every tetrahedron, the
weight `craneYetterWeight 4 K o col` is `wSign · √2^{wN} · ζ^{wB}` (`craneYetterWeight_four_eq`), with integers computed
from the colouring: the triangles contribute `(-√2)^c`, the tetrahedra `(-√2)^{i - e₁ - e₂}`, and the 4-simplices the
tabulated vertex monomials (`ζ^b`, or `ζ^{31 b}` for orientation `≠ 1`).
-/

open Finset Lightlike.TV Lightlike.FourD

noncomputable section

namespace Lightlike.TV

variable {V : Type*} [LinearOrder V]

lemma prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) {a : ℂ} (ha : a ≠ 0) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ ha]

/-- The exponents `e₁, e₂ ∈ {0, 1}` of the two theta graphs of a tetrahedron. -/
def tetE (col : Finset V → ℕ) (t : Finset V) (k l : Fin 4) : ℤ :=
  if h : #t = 4 then (if col t + col (t.erase (t.orderEmbOfFin h k)) + col (t.erase (t.orderEmbOfFin h l)) = 0
    then 0 else 1) else 0

/-- The power of `-√2` of the tetrahedron factor: `i - e₁ - e₂`. -/
def tetN (col : Finset V → ℕ) (t : Finset V) : ℤ := (col t : ℤ) - tetE col t 0 2 - tetE col t 1 3

/-- The bit index of a 4-simplex: its six colours through the lowest vertex. -/
def simpBits (col : Finset V → ℕ) (s : Finset V) : ℕ :=
  if h : #s = 5 then
    bitIdx (col (({0, 1, 2} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 1, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 1, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 2, 3} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 2, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
      (col (({0, 3, 4} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding))
  else 0

/-- **The sign of the weight at `r = 4`.** -/
def wSign (K : Complex4 V) (col : Finset V → ℕ) : ℤ :=
  (∏ f ∈ K.tris, (-1 : ℤ) ^ col f) * (∏ t ∈ K.tets, (-1 : ℤ) ^ (tetN col t).natAbs) *
    ∏ s ∈ K.simps, vtx4Sg (simpBits col s)

/-- **The power of `√2` of the weight at `r = 4`.** -/
def wN (K : Complex4 V) (col : Finset V → ℕ) : ℤ :=
  (∑ f ∈ K.tris, (col f : ℤ)) + (∑ t ∈ K.tets, tetN col t) + ∑ s ∈ K.simps, (vtx4A (simpBits col s) : ℤ)

/-- **The power of `ζ` of the weight at `r = 4`.** -/
def wB (K : Complex4 V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ℕ :=
  ∑ s ∈ K.simps, (if o s = 1 then 1 else 31) * vtx4B (simpBits col s)

lemma erase_mem_tets {K : Complex4 V} {s : Finset V} (hs : s ∈ K.simps) (h : #s = 5) (m : Fin 5) :
    s.erase (s.orderEmbOfFin h m) ∈ K.tets :=
  Complex4.mem_faces.2 ⟨s, hs, Finset.erase_subset _ _, card_erase_five h m⟩

/-- The triangle factor at `r = 4` as a signed power of `√2`. -/
lemma tri_factor {c : ℕ} (hc : c ≤ 1) :
    ((tlDelta 4 c : ℝ) : ℂ) = (((-1 : ℤ) ^ c : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (c : ℤ) := by
  rw [tlDelta_four_le_one hc, zpow_natCast, neg_pow]; push_cast; ring

/-- The tetrahedron factor at `r = 4` as a signed power of `√2`. -/
lemma tet_factor {col : Finset V → ℕ} {t : Finset V} (h4 : #t = 4) (hc : ∀ f, col f ≤ 1)
    (p1 : (col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2))) % 2 = 0)
    (p2 : (col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3))) % 2 = 0) :
    ((cyTetWeight 4 col t : ℝ) : ℂ) =
      (((-1 : ℤ) ^ (tetN col t).natAbs : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (tetN col t) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [cyTetWeight_four h4 hc p1 p2]
  unfold tetN tetE
  rw [dite_eq_left h4, dite_eq_left h4]
  have hi := hc t
  have ha := hc (t.erase (t.orderEmbOfFin h4 0)); have hb := hc (t.erase (t.orderEmbOfFin h4 2))
  have hc1 := hc (t.erase (t.orderEmbOfFin h4 1)); have hd := hc (t.erase (t.orderEmbOfFin h4 3))
  generalize col t = i at *
  generalize col (t.erase (t.orderEmbOfFin h4 0)) = a at *
  generalize col (t.erase (t.orderEmbOfFin h4 2)) = b at *
  generalize col (t.erase (t.orderEmbOfFin h4 1)) = c at *
  generalize col (t.erase (t.orderEmbOfFin h4 3)) = d at *
  interval_cases i <;> interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    revert p1 p2 <;> norm_num <;> (try field_simp) <;> (try ring_nf) <;> (try rw [h2])

/-- The theta parities of a colouring on every tetrahedron of `K`. -/
def TetParity (K : Complex4 V) (col : Finset V → ℕ) : Prop :=
  ∀ t ∈ K.tets, ∀ h4 : #t = 4, (col t + col (t.erase (t.orderEmbOfFin h4 0)) + col (t.erase (t.orderEmbOfFin h4 2))) % 2 = 0 ∧ (col t + col (t.erase (t.orderEmbOfFin h4 1)) + col (t.erase (t.orderEmbOfFin h4 3))) % 2 = 0

/-- The vertex factor at `r = 4` of a 4-simplex of `K` as a signed power of `√2` times a power of `ζ`. -/
lemma vertex_factor {K : Complex4 V} {col : Finset V → ℕ} (hc : ∀ f, col f ≤ 1) (hpar : TetParity K col)
    {s : Finset V} (hs : s ∈ K.simps) (o : ℤ) :
    cyVertexAt 4 col s o = ((vtx4Sg (simpBits col s) : ℤ) : ℂ) *
      ((Real.sqrt 2 : ℝ) : ℂ) ^ ((vtx4A (simpBits col s) : ℕ) : ℤ) *
        zeta32 ^ ((if o = 1 then 1 else 31) * vtx4B (simpBits col s)) := by
  have h := K.card_eq s hs
  rw [cyVertexAt_four_of_parity col hc h o (fun m h4 => hpar _ (erase_mem_tets hs h m) h4)]
  unfold simpBits
  rw [dite_eq_left h, zpow_natCast]
  by_cases ho : o = 1
  · simp [ho]
  · simp only [ho, ite_false]
    rw [map_mul, map_mul, map_pow, map_pow, conj_zeta32, Complex.conj_ofReal, map_intCast, ← pow_mul]

/-- **The weight at `q = e^{iπ/4}` of a colouring by `{0, 1}` with the theta parities, as one monomial**
`wSign · √2^{wN} · ζ^{wB}`, for any complex `K` and orientation `o`. -/
theorem craneYetterWeight_four_eq (K : Complex4 V) (o : Finset V → ℤ) (col : Finset V → ℕ) (hc : ∀ f, col f ≤ 1)
    (hpar : TetParity K col) :
    craneYetterWeight 4 K o col =
      (wSign K col : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (wN K col) * zeta32 ^ (wB K o col) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  unfold craneYetterWeight
  have e1 : ∏ f ∈ K.tris, ((tlDelta 4 (col f) : ℝ) : ℂ) =
      ∏ f ∈ K.tris, ((((-1 : ℤ) ^ col f : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ ((col f : ℕ) : ℤ)) :=
    Finset.prod_congr rfl fun f _ => tri_factor (hc f)
  have e2 : ∏ t ∈ K.tets, ((cyTetWeight 4 col t : ℝ) : ℂ) =
      ∏ t ∈ K.tets, ((((-1 : ℤ) ^ (tetN col t).natAbs : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) ^ (tetN col t)) :=
    Finset.prod_congr rfl fun t ht =>
      tet_factor (K.card_of_mem_faces ht) hc (hpar t ht _).1 (hpar t ht _).2
  have e3 : ∏ s ∈ K.simps, cyVertexAt 4 col s (o s) =
      ∏ s ∈ K.simps, (((vtx4Sg (simpBits col s) : ℤ) : ℂ) *
        ((Real.sqrt 2 : ℝ) : ℂ) ^ ((vtx4A (simpBits col s) : ℕ) : ℤ) *
          zeta32 ^ ((if o s = 1 then 1 else 31) * vtx4B (simpBits col s))) :=
    Finset.prod_congr rfl fun s hs => vertex_factor hc hpar hs (o s)
  rw [e1, e2, e3]
  simp only [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ _ hs2, Finset.prod_pow_eq_pow_sum]
  unfold wSign wN wB
  push_cast
  rw [zpow_add₀ hs2, zpow_add₀ hs2]
  ring

end Lightlike.TV
