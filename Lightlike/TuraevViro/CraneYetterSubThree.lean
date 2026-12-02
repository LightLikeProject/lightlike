import Mathlib
import Lightlike.TuraevViro.CraneYetterThreeModel
import Lightlike.TuraevViro.CraneYetterSubFourBridge

/-!
# The weights at `r = 3` of the cone colourings of the 1-5 subdivision as integer functions of a code

At the level-3 root of unity `q = e^{iπ/3}`, the weight of a colouring by `{0, 1}` is `M · (q^{1/2})^E` with integers
`M`, `E` (`craneYetterWeight_three`). For the cone colouring `coneCol7 (gam7 n)` of `sub7` (orientation `o7`) they are
the integer functions `flatM3 n`, `flatE3 n` of the code, built from the face colours of `CraneYetterSubFourFlat` and the
vertex table `vtx3Sg`, `vtx3E` (`weight3_sub7`); the weight is `1` when `flatW3 n` holds (`weight3_sub7_one`).
-/

open Finset Lightlike.FourD

noncomputable section

namespace Lightlike.TV

/-- `tetEps3` from the colours of a tetrahedron and of its four triangles. -/
def tetEps3z (d : ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (-1 : ℤ) ^ d.1 * theta3Z d.1 d.2.1 d.2.2.2.1 * theta3Z d.1 d.2.2.1 d.2.2.2.2

/-- The integer `M` of the weight at `r = 3` of the cone colouring of the code `n`. -/
def flatM3 (n : ℕ) : ℤ :=
  ((triColsF n).map fun c => (-1 : ℤ) ^ c).prod * ((tetDataF n).map tetEps3z).prod *
    ((simpDataF n).map fun d => vtx3Sg d.1).prod

/-- The exponent `E` of `q^{1/2}` of the weight at `r = 3` of the cone colouring of the code `n`. -/
def flatE3 (n : ℕ) : ℤ := ((simpDataF n).map fun d => (if d.2 = 1 then 1 else -1) * vtx3E d.1).sum

/-- The kernel test that the weight at `r = 3` of the cone colouring of the code `n` is `1`. -/
def flatW3 (n : ℕ) : Bool :=
  decide ((flatM3 n = 1 ∧ flatE3 n % 12 = 0) ∨ (flatM3 n = -1 ∧ flatE3 n % 12 = 6))

lemma tetEps3_sub7 (col : Finset (Fin 7) → ℕ) {t : Finset (Fin 7)} (ht : t ∈ sub7.tets) :
    tetEps3 col t = tetEps3z (tetTup7 col t) := by
  have h4 : #t = 4 := sub7.card_of_mem_faces ht
  unfold tetEps3
  rw [dite_eq_left h4]
  simp only [oef_sub7_tet ht h4]
  rfl

lemma vertex3_sub7 (col : Finset (Fin 7) → ℕ) (hc : ∀ f, col f ≤ 1) (hpar : TetParity sub7 col)
    {s : Finset (Fin 7)} (hs : s ∈ sub7.simps) (o : ℤ) :
    vertexEps3 col s = vtx3Sg (bits7 col s) ∧
      vertexExp3 col s o = (if o = 1 then 1 else -1) * vtx3E (bits7 col s) := by
  have h : #s = 5 := sub7.card_eq s hs
  obtain ⟨e1, e2⟩ := cy3_locJ_of_parity col hc h (fun m h4 => hpar _ (erase_mem_tets hs h m) h4)
  unfold vertexEps3 vertexExp3
  rw [dite_eq_left h, dite_eq_left h, e1, e2, simpBits_sub7 col hs]
  exact ⟨rfl, rfl⟩

/-- **The weight at `r = 3` of the cone colouring of a code** is `flatM3 n · (q^{1/2})^{flatE3 n}`. -/
theorem weight3_sub7 {n : ℕ} (h : flatOK n = true) :
    craneYetterWeight 3 sub7 o7 (coneCol7 (gam7 n)) = (flatM3 n : ℂ) * qHalf 3 ^ flatE3 n := by
  obtain ⟨hp, _⟩ := flatOK_spec h
  have hc := coneCol7_le (gam7_le n)
  have hpar : TetParity sub7 (coneCol7 (gam7 n)) := by
    intro t ht h4
    simp only [oef_sub7_tet ht h4]
    exact hp t ht
  set col := coneCol7 (gam7 n) with hcol
  rw [craneYetterWeight_three sub7 o7 col hc]
  have hT : ∏ t ∈ sub7.tets, tetEps3 col t = ∏ t ∈ sub7.tets, tetEps3z (tetTup7 col t) :=
    Finset.prod_congr rfl fun t ht => tetEps3_sub7 col ht
  have hV : ∏ s ∈ sub7.simps, vertexEps3 col s = ∏ s ∈ sub7.simps, vtx3Sg (bits7 col s) :=
    Finset.prod_congr rfl fun s hs => (vertex3_sub7 col hc hpar hs (o7 s)).1
  have hE : ∑ s ∈ sub7.simps, vertexExp3 col s (o7 s) =
      ∑ s ∈ sub7.simps, (if o7 s = 1 then 1 else -1) * vtx3E (bits7 col s) :=
    Finset.sum_congr rfl fun s hs => (vertex3_sub7 col hc hpar hs (o7 s)).2
  have hM : (∏ f ∈ sub7.tris, (-1 : ℤ) ^ col f) * (∏ t ∈ sub7.tets, tetEps3z (tetTup7 col t)) *
      ∏ s ∈ sub7.simps, vtx3Sg (bits7 col s) = flatM3 n := by
    unfold flatM3
    rw [tris_sub7_eq.1, List.prod_toFinset _ tris_sub7_eq.2, tets_sub7_eq.1, List.prod_toFinset _ tets_sub7_eq.2,
      simps_sub7_eq.1, List.prod_toFinset _ simps_sub7_eq.2, ← trisMap7, ← tetsMap7, ← simpsMap7]
    simp only [List.map_map]
    rfl
  have hE' : ∑ s ∈ sub7.simps, (if o7 s = 1 then 1 else -1) * vtx3E (bits7 col s) = flatE3 n := by
    unfold flatE3
    rw [simps_sub7_eq.1, List.sum_toFinset _ simps_sub7_eq.2, ← simpsMap7, List.map_map]
    congr 1
  rw [hT, hV, hE, hM, hE']

lemma qHalf_three_pow_twelve : qHalf 3 ^ 12 = 1 := by
  unfold qHalf
  rw [← Complex.exp_nat_mul]
  have : ((12 : ℕ) : ℂ) * (Complex.I * Real.pi / (2 * ((3 : ℕ) : ℂ))) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma qHalf_three_pow_six : qHalf 3 ^ 6 = -1 := by
  unfold qHalf
  rw [← Complex.exp_nat_mul]
  have : ((6 : ℕ) : ℂ) * (Complex.I * Real.pi / (2 * ((3 : ℕ) : ℂ))) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

/-- **The weight at `r = 3` of the cone colouring of a code passing both kernel tests is `1`.** -/
theorem weight3_sub7_one {n : ℕ} (h : flatOK n = true) (hw : flatW3 n = true) :
    craneYetterWeight 3 sub7 o7 (coneCol7 (gam7 n)) = 1 := by
  rw [weight3_sub7 h]
  unfold flatW3 at hw
  rw [decide_eq_true_iff] at hw
  rcases hw with ⟨hM, hE⟩ | ⟨hM, hE⟩
  · have : flatE3 n = 12 * (flatE3 n / 12) := by omega
    rw [hM, this, zpow_mul]
    norm_num [qHalf_three_pow_twelve]
  · have : flatE3 n = 12 * (flatE3 n / 12) + 6 := by omega
    rw [hM, this, zpow_add₀ (qHalf_ne_zero 3), zpow_mul]
    norm_num [qHalf_three_pow_twelve, qHalf_three_pow_six]

end Lightlike.TV
