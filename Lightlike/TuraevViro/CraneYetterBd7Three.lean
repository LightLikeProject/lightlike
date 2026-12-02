import Mathlib
import Lightlike.TuraevViro.CraneYetterSubThree
import Lightlike.TuraevViro.CraneYetterBd7Bridge

/-!
# The weights at `r = 3` of the cone colourings of `∂Δ⁵` on `Fin 7` as integer functions of a code

As `CraneYetterSubThree` for `bd7`: the weight at `q = e^{iπ/3}` of the cone colouring `coneColB (gamB n)` of `bd7`
(orientation `relSign {0, …, 5}`) is `flatM3BB n · (q^{1/2})^{flatE3BB n}` (`weight3_bd7`), and `1` when `flatW3BB n`
holds (`weight3_bd7_one`).
-/

open Finset Lightlike.FourD

noncomputable section

namespace Lightlike.TV

/-- The integer `M` of the weight at `r = 3` of the cone colouring of the code `n`. -/
def flatM3B (n : ℕ) : ℤ :=
  ((triColsFB n).map fun c => (-1 : ℤ) ^ c).prod * ((tetDataFB n).map tetEps3z).prod *
    ((simpDataFB n).map fun d => vtx3Sg d.1).prod

/-- The exponent `E` of `q^{1/2}` of the weight at `r = 3` of the cone colouring of the code `n`. -/
def flatE3B (n : ℕ) : ℤ := ((simpDataFB n).map fun d => (if d.2 = 1 then 1 else -1) * vtx3E d.1).sum

/-- The kernel test that the weight at `r = 3` of the cone colouring of the code `n` is `1`. -/
def flatW3B (n : ℕ) : Bool :=
  decide ((flatM3B n = 1 ∧ flatE3B n % 12 = 0) ∨ (flatM3B n = -1 ∧ flatE3B n % 12 = 6))

lemma tetEps3_bd7 (col : Finset (Fin 7) → ℕ) {t : Finset (Fin 7)} (ht : t ∈ bd7.tets) :
    tetEps3 col t = tetEps3z (tetTup7 col t) := by
  have h4 : #t = 4 := bd7.card_of_mem_faces ht
  unfold tetEps3
  rw [dite_eq_left h4]
  simp only [oef_bd7_tet ht h4]
  rfl

lemma vertex3_bd7 (col : Finset (Fin 7) → ℕ) (hc : ∀ f, col f ≤ 1) (hpar : TetParity bd7 col)
    {s : Finset (Fin 7)} (hs : s ∈ bd7.simps) (o : ℤ) :
    vertexEps3 col s = vtx3Sg (bits7 col s) ∧
      vertexExp3 col s o = (if o = 1 then 1 else -1) * vtx3E (bits7 col s) := by
  have h : #s = 5 := bd7.card_eq s hs
  obtain ⟨e1, e2⟩ := cy3_locJ_of_parity col hc h (fun m h4 => hpar _ (erase_mem_tets hs h m) h4)
  unfold vertexEps3 vertexExp3
  rw [dite_eq_left h, dite_eq_left h, e1, e2, simpBits_bd7 col hs]
  exact ⟨rfl, rfl⟩

/-- **The weight at `r = 3` of the cone colouring of a code** is `flatM3B n · (q^{1/2})^{flatE3B n}`. -/
theorem weight3_bd7 {n : ℕ} (h : flatOKB n = true) :
    craneYetterWeight 3 bd7 (relSign S6in7) (coneColB (gamB n)) = (flatM3B n : ℂ) * qHalf 3 ^ flatE3B n := by
  obtain ⟨hp, _⟩ := flatOKBB_spec h
  have hc := coneColB_le (gamB_le n)
  have hpar : TetParity bd7 (coneColB (gamB n)) := by
    intro t ht h4
    simp only [oef_bd7_tet ht h4]
    exact hp t ht
  set col := coneColB (gamB n) with hcol
  rw [craneYetterWeight_three bd7 (relSign S6in7) col hc]
  have hT : ∏ t ∈ bd7.tets, tetEps3 col t = ∏ t ∈ bd7.tets, tetEps3z (tetTup7 col t) :=
    Finset.prod_congr rfl fun t ht => tetEps3_bd7 col ht
  have hV : ∏ s ∈ bd7.simps, vertexEps3 col s = ∏ s ∈ bd7.simps, vtx3Sg (bits7 col s) :=
    Finset.prod_congr rfl fun s hs => (vertex3_bd7 col hc hpar hs (relSign S6in7 s)).1
  have hE : ∑ s ∈ bd7.simps, vertexExp3 col s (relSign S6in7 s) =
      ∑ s ∈ bd7.simps, (if relSign S6in7 s = 1 then 1 else -1) * vtx3E (bits7 col s) :=
    Finset.sum_congr rfl fun s hs => (vertex3_bd7 col hc hpar hs (relSign S6in7 s)).2
  have hM : (∏ f ∈ bd7.tris, (-1 : ℤ) ^ col f) * (∏ t ∈ bd7.tets, tetEps3z (tetTup7 col t)) *
      ∏ s ∈ bd7.simps, vtx3Sg (bits7 col s) = flatM3B n := by
    unfold flatM3B
    rw [tris_bd7_eq.1, List.prod_toFinset _ tris_bd7_eq.2, tets_bd7_eq.1, List.prod_toFinset _ tets_bd7_eq.2,
      simps_bd7_eq.1, List.prod_toFinset _ simps_bd7_eq.2, ← trisMapB, ← tetsMapB, ← simpsMapB]
    simp only [List.map_map]
    rfl
  have hE' : ∑ s ∈ bd7.simps, (if relSign S6in7 s = 1 then 1 else -1) * vtx3E (bits7 col s) = flatE3B n := by
    unfold flatE3B
    rw [simps_bd7_eq.1, List.sum_toFinset _ simps_bd7_eq.2, ← simpsMapB, List.map_map]
    congr 1
  rw [hT, hV, hE, hM, hE']

/-- **The weight at `r = 3` of the cone colouring of a code passing both kernel tests is `1`.** -/
theorem weight3_bd7_one {n : ℕ} (h : flatOKB n = true) (hw : flatW3B n = true) :
    craneYetterWeight 3 bd7 (relSign S6in7) (coneColB (gamB n)) = 1 := by
  rw [weight3_bd7 h]
  unfold flatW3B at hw
  rw [decide_eq_true_iff] at hw
  rcases hw with ⟨hM, hE⟩ | ⟨hM, hE⟩
  · have : flatE3B n = 12 * (flatE3B n / 12) := by omega
    rw [hM, this, zpow_mul]
    norm_num [qHalf_three_pow_twelve]
  · have : flatE3B n = 12 * (flatE3B n / 12) + 6 := by omega
    rw [hM, this, zpow_add₀ (qHalf_ne_zero 3), zpow_mul]
    norm_num [qHalf_three_pow_twelve, qHalf_three_pow_six]

end Lightlike.TV
