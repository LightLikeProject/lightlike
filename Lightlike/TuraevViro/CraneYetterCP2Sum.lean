import Lightlike.TuraevViro.CraneYetterCP2Support
import Lightlike.TuraevViro.CraneYetterGaugeThree
import Lightlike.TuraevViro.CraneYetterSphereSum
import Lightlike.TuraevViro.CraneYetterCKY

/-!
# The Crane–Yetter invariant of `CP²` at `r = 3`

The state sum of `cp2_9` at `r = 3` is a sum over the free colours `d ∈ ℤ/2²⁹` (`craneYetter_three_cp2_eq_sum`). The edge
moves act on `d` by the vectors `gv e` and keep the weight (`weight_extCol_gauge`, from `craneYetterWeight_three_gaugeCol`:
7 triangles and 15 tetrahedra pass through every edge). Twenty-eight edge moves and one class `zv` form a basis of `ℤ/2²⁹`
(`cp2B`, with inverse `cp2Binv`), so the sum is `2²⁸ (w(0) + w(zv))` (`sum_weight_cp2`). The zero colouring has weight `1`
and the colouring `extCol zv` has phase `3`, weight `-i`, for `oCP2` (kernel `decide`), so
`craneYetter 3 cp2_9 oCP2 = 2⁻²⁷ · 2²⁸ (1 - i) = 2 - 2i`. This is the closed form `N^{χ/2} κ^{σ}` of Crane, Kauffman and
Yetter at `r = 3` for `χ = 3` and `σ = 1`, the complex orientation as in their Proposition 6.2, supplied as input: the
signature is an argument of `ckyValue` and is not computed here (`craneYetter_three_cp2`); the opposite orientation gives `2 + 2i`, the value
at `σ = -1` (`craneYetter_three_cp2_neg`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

lemma colFaces_cp2 : Lightlike.SpinFoam.colFaces cp2_9 = cp2Tris ∪ cp2Tets := by
  unfold Lightlike.SpinFoam.colFaces; rw [tris_cp2, tets_cp2]

lemma n_faces_cp2 : ((cp2_9.faces 0).card : ℤ) - (cp2_9.faces 1).card = -27 := by
  rw [card_verts_cp2, card_edges_cp2]; norm_num

lemma cp2Free_tri : ∀ k < 29, fidx (cp2Free.getD k 0) ∈ cp2Tris := by decide +kernel

set_option maxRecDepth 4000 in
/-- **The state sum of `cp2_9` at `r = 3` as a sum over the free colours.** -/
theorem craneYetter_three_cp2_eq_sum (o : Finset (Fin 9) → ℤ) :
    craneYetter 3 cp2_9 o = (cyN 3 : ℂ) ^ (-27 : ℤ) * ∑ d : Fin 29 → ZMod 2, craneYetterWeight 3 cp2_9 o (extCol d) := by
  unfold craneYetter
  rw [n_faces_cp2]
  refine congrArg (fun z => (cyN 3 : ℂ) ^ (-27 : ℤ) * z) ?_
  have hCSm : ∀ f, f ∈ Lightlike.SpinFoam.colFaces cp2_9 ↔ f ∈ cp2Tris ∪ cp2Tets := fun f => by rw [colFaces_cp2]
  generalize Lightlike.SpinFoam.colFaces cp2_9 = CS at hCSm ⊢
  let _ : DecidableEq (∀ f ∈ CS, ℕ) := Classical.decEq _
  set Φ : (Fin 29 → ZMod 2) → (∀ f ∈ CS, ℕ) := fun d f _ => extCol d f with hΦ
  have hK2 : ∀ d, Lightlike.PR.extS CS (Φ d) = extCol d := by
    intro d; funext f
    by_cases hf : f ∈ CS
    · rw [extS_of_mem_gen (Φ d) hf]
    · rw [extS_of_not_mem_gen _ hf, extCol_of_not_mem d (fun h => hf ((hCSm f).2 h))]
  have hmemΦ : ∀ d, Φ d ∈ CS.pi (fun _ => range (3 - 1)) := by
    intro d; rw [Finset.mem_pi]; intro f _; rw [mem_range]
    have := extCol_le_one d f
    show extCol d f < 3 - 1
    omega
  have hinj : Function.Injective Φ := by
    intro d d' h; funext k
    have hf : fidx (cp2Free.getD k 0) ∈ CS := (hCSm _).2 (mem_union_left _ (cp2Free_tri k k.2))
    have := congrFun (congrFun h (fidx (cp2Free.getD k 0))) hf
    simp only [hΦ, extCol_free] at this
    exact ZMod.val_injective _ this
  have hsupp : ∀ c ∈ CS.pi (fun _ => range (3 - 1)),
      craneYetterWeight 3 cp2_9 o (Lightlike.PR.extS CS c) ≠ 0 → c ∈ (univ : Finset (Fin 29 → ZMod 2)).map ⟨Φ, hinj⟩ := by
    intro c hc hne
    have hc1 : ∀ f, Lightlike.PR.extS CS c f ≤ 1 := fun f => by
      have := extS_lt_gen (by norm_num : 0 < 3 - 1) c hc f; omega
    have hpar : TetParity cp2_9 (Lightlike.PR.extS CS c) := fun t ht h4 => tet_parity_of_weight_ne_zero hne ht h4
    refine mem_map.2 ⟨fun k => (Lightlike.PR.extS CS c (fidx (cp2Free.getD k 0)) : ZMod 2), Finset.mem_univ _, ?_⟩
    funext f hf
    show extCol _ f = c f hf
    rw [← eq_extCol_of_tetParity hc1 hpar ((hCSm f).1 hf), extS_of_mem_gen c hf]
  have himg : (univ : Finset (Fin 29 → ZMod 2)).map ⟨Φ, hinj⟩ ⊆ CS.pi (fun _ => range (3 - 1)) := by
    intro c hc; obtain ⟨d, _, rfl⟩ := mem_map.1 hc; exact hmemΦ d
  rw [← Finset.sum_subset himg (fun c hc hn => by by_contra hne; exact hn (hsupp c hc hne)), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hK2]

/-! ### The edge moves on the free colours -/

/-- The free part of the edge move of `e`. -/
def gv (e : Finset (Fin 9)) (k : Fin 29) : ZMod 2 := if e ⊆ fidx (cp2Free.getD k 0) then 1 else 0

/-- The phase reads a colouring only on the triangles. -/
lemma cyPhase3_congr {V : Type*} [LinearOrder V] {K : Complex4 V} {o : Finset V → ℤ} {col col' : Finset V → ℕ}
    (h : ∀ f ∈ K.tris, col f = col' f) : cyPhase3 K o col = cyPhase3 K o col' := by
  unfold cyPhase3
  have hT : ∀ t ∈ K.tets, tetCode col t = tetCode col' t := by
    intro t ht
    obtain ⟨s, hs, hts, h4⟩ := Complex4.mem_faces.1 ht
    have hf : ∀ k : Fin 4, t.erase (t.orderEmbOfFin h4 k) ∈ K.tris := fun k =>
      Complex4.mem_faces.2 ⟨s, hs, (erase_subset _ _).trans hts, card_erase_tet h4 k⟩
    rw [tetCode_four h4, tetCode_four h4, h _ (hf 0), h _ (hf 1), h _ (hf 2), h _ (hf 3)]
  have hS : ∀ s ∈ K.simps, simpBits col s = simpBits col' s := by
    intro s hs
    have hs5 := K.card_eq s hs
    have key : ∀ F : Finset (Fin 5), #F = 3 →
        col (F.map (s.orderEmbOfFin hs5).toEmbedding) = col' (F.map (s.orderEmbOfFin hs5).toEmbedding) := by
      intro F hF
      refine h _ (Complex4.mem_faces.2 ⟨s, hs, ?_, by rw [card_map, hF]⟩)
      intro x hx; obtain ⟨i, _, rfl⟩ := mem_map.1 hx; exact orderEmbOfFin_mem s hs5 i
    rw [simpBits_eq_bitIdx hs5, simpBits_eq_bitIdx hs5, key _ (by decide +kernel), key _ (by decide +kernel),
      key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel), key _ (by decide +kernel)]
  have e1 : ∑ f ∈ K.tris, 2 * (col f : ZMod 4) = ∑ f ∈ K.tris, 2 * (col' f : ZMod 4) :=
    sum_congr rfl fun f hf => by rw [h f hf]
  have e2 : ∑ t ∈ K.tets, tph3 (tetCode col t) = ∑ t ∈ K.tets, tph3 (tetCode col' t) :=
    sum_congr rfl fun t ht => by rw [hT t ht]
  have e3 : ∑ s ∈ K.simps, vph3 (o s) (simpBits col s) = ∑ s ∈ K.simps, vph3 (o s) (simpBits col' s) :=
    sum_congr rfl fun s hs => by rw [hS s hs]
  rw [e1, e2, e3]

lemma zmod2_val_add_ite (a : ZMod 2) (P : Prop) [Decidable P] :
    (((a.val + if P then 1 else 0) % 2 : ℕ) : ZMod 2) = a + if P then 1 else 0 := by
  fin_cases a <;> split_ifs <;> rfl

/-- **An edge move on the free colours keeps the weight.** -/
theorem weight_extCol_gauge {o : Finset (Fin 9) → ℤ} (ho : cp2_9.IsOrientation o) {e : Finset (Fin 9)}
    (he : e ∈ cp2_9.faces 1) (d : Fin 29 → ZMod 2) :
    craneYetterWeight 3 cp2_9 o (extCol (d + gv e)) = craneYetterWeight 3 cp2_9 o (extCol d) := by
  have he2 : #e = 2 := cp2_9.card_of_mem_faces he
  have hev : Even (#(cp2_9.tris.filter (e ⊆ ·)) + #(cp2_9.tets.filter (e ⊆ ·))) := by
    rw [(edge_cp2 e he).1, (edge_cp2 e he).2]; decide
  have hg1 := gaugeCol_le_one e (extCol_le_one d)
  have hgp := tetParity_gaugeCol (extCol_le_one d) (tetParity_extCol d) he2
  rw [← craneYetterWeight_three_gaugeCol ho star_cp2 (extCol_le_one d) (tetParity_extCol d) he2 hev,
    craneYetterWeight_three_eq_phase _ _ (extCol_le_one _) (tetParity_extCol _),
    craneYetterWeight_three_eq_phase _ _ hg1 hgp]
  refine congrArg psi4 (cyPhase3_congr fun f hf => ?_)
  have hfT : f ∈ cp2Tris ∪ cp2Tets := by rw [← tris_cp2]; exact mem_union_left _ hf
  rw [eq_extCol_of_tetParity hg1 hgp hfT]
  congr 1
  funext k
  have hkm : fidx (cp2Free.getD k 0) ∈ cp2_9.tris := by rw [tris_cp2]; exact cp2Free_tri k k.2
  have hk3 : #(fidx (cp2Free.getD k 0)) = 3 := cp2_9.card_of_mem_faces hkm
  rw [gaugeCol_tri e _ hk3, extCol_free, zmod2_val_add_ite]
  rfl

/-- The basis `zv, gv e₁, …, gv e₂₈` of `ℤ/2²⁹` (columns). -/
def cp2BL : List (List ℕ) := [[1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]

/-- The entry `(i, j)` of the basis matrix over `ℤ/2`. -/
def cp2B (i j : Fin 29) : ZMod 2 := ((cp2BL.getD i []).getD j 0 : ℕ)

/-- Its inverse. -/
def cp2BinvL : List (List ℕ) := [[1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The entry `(i, j)` of the inverse of the basis matrix. -/
def cp2Binv (i j : Fin 29) : ZMod 2 := ((cp2BinvL.getD i []).getD j 0 : ℕ)

/-- The class off the edge moves. -/
def zv (i : Fin 29) : ZMod 2 := (([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD i 0 : ℕ)

/-- The 28 edges of the basis. -/
def cp2EdgeL : List (Finset (Fin 9)) := [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {2, 3}, {2, 4}, {2, 5}, {2, 6}, {2, 7}, {3, 4}, {3, 5}, {3, 6}, {3, 7}, {4, 5}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]

/-- The edge of the basis vector `j + 1`. -/
def cp2Edge (j : Fin 28) : Finset (Fin 9) := cp2EdgeL.getD j ∅

lemma cp2Edge_mem : ∀ j : Fin 28, cp2Edge j ∈ cp2_9.faces 1 := by decide +kernel

lemma cp2B_col0 : ∀ i : Fin 29, cp2B i 0 = zv i := by decide +kernel

lemma cp2B_cols : ∀ j : Fin 28, ∀ i : Fin 29, cp2B i j.succ = gv (cp2Edge j) i := by decide +kernel

lemma cp2B_inv : ∀ i k : Fin 29, ∑ j, cp2B i j * cp2Binv j k = if i = k then 1 else 0 := by decide +kernel

lemma cp2Binv_inv : ∀ i k : Fin 29, ∑ j, cp2Binv i j * cp2B j k = if i = k then 1 else 0 := by decide +kernel

/-- The linear map of a 29 × 29 matrix over `ℤ/2`. -/
def linMap (A : Fin 29 → Fin 29 → ZMod 2) (x : Fin 29 → ZMod 2) : Fin 29 → ZMod 2 := fun i => ∑ j, A i j * x j

lemma linMap_comp {A B : Fin 29 → Fin 29 → ZMod 2} (h : ∀ i k, ∑ j, A i j * B j k = if i = k then 1 else 0)
    (x : Fin 29 → ZMod 2) : linMap A (linMap B x) = x := by
  funext i
  unfold linMap
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h i]
  simp

/-- The change of basis. -/
def cp2Equiv : (Fin 29 → ZMod 2) ≃ (Fin 29 → ZMod 2) :=
  ⟨linMap cp2B, linMap cp2Binv, linMap_comp cp2Binv_inv, linMap_comp cp2B_inv⟩

lemma linMap_cp2B (x : Fin 29 → ZMod 2) :
    linMap cp2B x = x 0 • zv + ∑ j : Fin 28, x j.succ • gv (cp2Edge j) := by
  funext i
  unfold linMap
  rw [Fin.sum_univ_succ, cp2B_col0]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, cp2B_cols]
  rw [mul_comm (zv i)]
  exact congrArg _ (sum_congr rfl fun j _ => mul_comm _ _)

/-- **The sum over the free colours is `2²⁸ (w(0) + w(zv))`.** -/
theorem sum_weight_cp2 {o : Finset (Fin 9) → ℤ} (ho : cp2_9.IsOrientation o) :
    ∑ d : Fin 29 → ZMod 2, craneYetterWeight 3 cp2_9 o (extCol d) =
      2 ^ 28 * (craneYetterWeight 3 cp2_9 o (extCol 0) + craneYetterWeight 3 cp2_9 o (extCol zv)) := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hinv : ∀ (v : Fin 29 → ZMod 2) (c : ZMod 2) (j : Fin 28),
      craneYetterWeight 3 cp2_9 o (extCol (v + c • gv (cp2Edge j))) = craneYetterWeight 3 cp2_9 o (extCol v) := by
    intro v c j
    rcases h01 c with rfl | rfl
    · rw [zero_smul, add_zero]
    · rw [one_smul]; exact weight_extCol_gauge ho (cp2Edge_mem j) v
  have hS : ∀ (u : Fin 29 → ZMod 2) (y : Fin 28 → ZMod 2) (S : Finset (Fin 28)),
      craneYetterWeight 3 cp2_9 o (extCol (u + ∑ j ∈ S, y j • gv (cp2Edge j))) =
        craneYetterWeight 3 cp2_9 o (extCol u) := by
    intro u y S
    induction S using Finset.induction_on with
    | empty => rw [sum_empty, add_zero]
    | insert a S ha ih =>
      rw [sum_insert ha, show u + (y a • gv (cp2Edge a) + ∑ x ∈ S, y x • gv (cp2Edge x)) =
        (u + ∑ x ∈ S, y x • gv (cp2Edge x)) + y a • gv (cp2Edge a) by abel, hinv, ih]
  have hE : ∑ d : Fin 29 → ZMod 2, craneYetterWeight 3 cp2_9 o (extCol d) =
      ∑ x : Fin 29 → ZMod 2, craneYetterWeight 3 cp2_9 o (extCol (linMap cp2B x)) :=
    (Equiv.sum_comp cp2Equiv (fun d => craneYetterWeight 3 cp2_9 o (extCol d))).symm
  rw [hE]
  simp_rw [linMap_cp2B, hS]
  have hC : ∑ x : Fin 29 → ZMod 2, craneYetterWeight 3 cp2_9 o (extCol (x 0 • zv)) =
      ∑ p : ZMod 2 × (Fin 28 → ZMod 2), craneYetterWeight 3 cp2_9 o (extCol (p.1 • zv)) :=
    (Equiv.sum_comp (Fin.consEquiv fun _ => ZMod 2) _).symm.trans (sum_congr rfl fun p _ => by simp [Fin.consEquiv])
  rw [hC, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum, show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide), zero_smul, one_smul]
  norm_num

/-! ### The two colourings -/

lemma extCol_zero : extCol 0 = fun _ => 0 := by
  funext f
  unfold extCol dN
  simp

/-- The colours of the faces in the sorted coordinates `sel9`. -/
def tetCodeS (col : Finset (Fin 9) → ℕ) (t : Finset (Fin 9)) : ℕ :=
  col (t.erase (sel9 t 0)) + 2 * col (t.erase (sel9 t 1)) + 4 * col (t.erase (sel9 t 2)) + 8 * col (t.erase (sel9 t 3))

/-- The six bits of a 4-simplex in the coordinates `sel9`. -/
def simpBitsS (col : Finset (Fin 9) → ℕ) (s : Finset (Fin 9)) : ℕ :=
  bitIdx (col {sel9 s 0, sel9 s 1, sel9 s 2}) (col {sel9 s 0, sel9 s 1, sel9 s 3}) (col {sel9 s 0, sel9 s 1, sel9 s 4})
    (col {sel9 s 0, sel9 s 2, sel9 s 3}) (col {sel9 s 0, sel9 s 2, sel9 s 4}) (col {sel9 s 0, sel9 s 3, sel9 s 4})

lemma map_three {s : Finset (Fin 9)} (h : #s = 5) (a b c : Fin 5) :
    (({a, b, c} : Finset (Fin 5)).map (s.orderEmbOfFin h).toEmbedding) =
      {s.orderEmbOfFin h a, s.orderEmbOfFin h b, s.orderEmbOfFin h c} := by
  simp [Finset.map_insert, Finset.map_singleton]

/-- The phase of a colouring of `cp2_9` in the coordinates `sel9`. -/
lemma cyPhase3_cp2 (o : Finset (Fin 9) → ℤ) (col : Finset (Fin 9) → ℕ) :
    cyPhase3 cp2_9 o col = ∑ f ∈ cp2Tris, 2 * (col f : ZMod 4) + ∑ t ∈ cp2Tets, tph3 (tetCodeS col t) +
      ∑ s ∈ cp2Simps, vph3 (o s) (simpBitsS col s) := by
  unfold cyPhase3
  rw [tris_cp2, tets_cp2]
  have e2 : ∑ t ∈ cp2Tets, tph3 (tetCode col t) = ∑ t ∈ cp2Tets, tph3 (tetCodeS col t) := by
    refine sum_congr rfl fun t ht => ?_
    have h4 : #t = 4 := by rw [← tets_cp2] at ht; exact cp2_9.card_of_mem_faces ht
    rw [tetCode_four h4, oef_cp2_tet ht h4 0, oef_cp2_tet ht h4 1, oef_cp2_tet ht h4 2, oef_cp2_tet ht h4 3]
    rfl
  have e3 : ∑ s ∈ cp2_9.simps, vph3 (o s) (simpBits col s) = ∑ s ∈ cp2Simps, vph3 (o s) (simpBitsS col s) := by
    refine sum_congr rfl fun s hs => ?_
    have h5 : #s = 5 := cp2_9.card_eq s hs
    rw [simpBits_eq_bitIdx h5]
    simp only [map_three h5, oef_cp2_simp hs h5]
    rfl
  rw [e2, e3]

lemma phase_zv_cp2 : cyPhase3 cp2_9 oCP2 (extCol zv) = 3 := by
  rw [cyPhase3_cp2]; decide +kernel

/-- The orientation opposite to `oCP2` (signature `-1`). -/
def oCP2neg (s : Finset (Fin 9)) : ℤ := -oCP2 s

theorem isOrientation_oCP2neg : cp2_9.IsOrientation oCP2neg where
  sign s hs := by unfold oCP2neg; rcases isOrientation_oCP2.sign s hs with h | h <;> simp [h]
  coherent s hs s' hs' hne t ht hts hts' := by
    unfold oCP2neg
    have := isOrientation_oCP2.coherent s hs s' hs' hne t ht hts hts'
    linarith

lemma phase_zv_cp2_neg : cyPhase3 cp2_9 oCP2neg (extCol zv) = 1 := by
  rw [cyPhase3_cp2]; decide +kernel

/-! ### The value and the closed form of Crane, Kauffman and Yetter -/

lemma ckyKappa_three : ckyKappa 3 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  unfold ckyKappa
  have h : Complex.I * Real.pi * (-3 - ((3 : ℕ) : ℂ) ^ 2) / (2 * ((3 : ℕ) : ℂ)) - Complex.I * Real.pi / 4 =
      ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

lemma ckyValue_three_three_one : ckyValue 3 3 1 = 2 * (1 - Complex.I) := by
  unfold ckyValue
  rw [cyN_three, ckyKappa_three, zpow_one]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  push_cast
  linear_combination (1 - Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 2) / 2 * h2

lemma ckyValue_three_three_neg : ckyValue 3 3 (-1) = 2 * (1 + Complex.I) := by
  unfold ckyValue
  rw [cyN_three, ckyKappa_three, zpow_neg_one]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinv : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I))⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    linear_combination (1 / 2 : ℂ) * h2 + (-(((Real.sqrt 2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq
  rw [hinv, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  push_cast
  linear_combination (1 + Complex.I) * (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 2) / 2 * h2

lemma weight_zero_cp2 (o : Finset (Fin 9) → ℤ) : craneYetterWeight 3 cp2_9 o (extCol 0) = 1 := by
  rw [extCol_zero]; exact craneYetterWeight_zero (by norm_num) cp2_9 o

lemma weight_zv_cp2 : craneYetterWeight 3 cp2_9 oCP2 (extCol zv) = -Complex.I := by
  rw [craneYetterWeight_three_eq_phase _ _ (extCol_le_one _) (tetParity_extCol _), phase_zv_cp2]
  unfold psi4
  rw [show (3 : ZMod 4).val = 3 from rfl, pow_three, ← sq, Complex.I_sq]; ring

lemma weight_zv_cp2_neg : craneYetterWeight 3 cp2_9 oCP2neg (extCol zv) = Complex.I := by
  rw [craneYetterWeight_three_eq_phase _ _ (extCol_le_one _) (tetParity_extCol _), phase_zv_cp2_neg]
  unfold psi4
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

/-- **The Crane–Yetter invariant of `CP²` at `r = 3`** (the 9-vertex triangulation `cp2_9` with the orientation `oCP2` of
signature `+1`) is the closed form of Crane, Kauffman and Yetter, `N^{χ/2} κ^{σ}` with `χ = 3`, `σ = 1`: `2 - 2i`. -/
theorem craneYetter_three_cp2 : craneYetter 3 cp2_9 oCP2 = ckyValue 3 cp2_9.euler4 1 := by
  rw [euler4_cp2, ckyValue_three_three_one, craneYetter_three_cp2_eq_sum, sum_weight_cp2 isOrientation_oCP2,
    weight_zero_cp2, weight_zv_cp2, cyN_three]
  norm_num
  ring

/-- **The opposite orientation** (signature `-1`): `2 + 2i = N^{χ/2} κ^{-1}`. -/
theorem craneYetter_three_cp2_neg : craneYetter 3 cp2_9 oCP2neg = ckyValue 3 cp2_9.euler4 (-1) := by
  rw [euler4_cp2, ckyValue_three_three_neg, craneYetter_three_cp2_eq_sum, sum_weight_cp2 isOrientation_oCP2neg,
    weight_zero_cp2, weight_zv_cp2_neg, cyN_three]
  norm_num
  ring

/-- Control: the value of `oCP2` is not the closed form at the wrong signature. -/
example : craneYetter 3 cp2_9 oCP2 ≠ ckyValue 3 cp2_9.euler4 (-1) := by
  rw [craneYetter_three_cp2, euler4_cp2, ckyValue_three_three_one, ckyValue_three_three_neg]
  intro h
  have := congrArg Complex.im h
  norm_num [pow_succ, Complex.mul_im, Complex.mul_re] at this

/-- Control: the value is not `N^χ` (the normalisation without the square root). -/
example : craneYetter 3 cp2_9 oCP2 ≠ (cyN 3 : ℂ) ^ (3 : ℕ) := by
  rw [craneYetter_three_cp2, euler4_cp2, ckyValue_three_three_one, cyN_three]
  intro h
  have := congrArg Complex.im h
  norm_num [pow_succ, Complex.mul_im, Complex.mul_re] at this

end Lightlike.TV
