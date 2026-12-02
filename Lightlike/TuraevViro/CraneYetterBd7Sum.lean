import Mathlib
import Lightlike.TuraevViro.CraneYetterBd7Check
import Lightlike.TuraevViro.CraneYetterSubFourSum
import Lightlike.TuraevViro.CraneYetterFourLow

/-!
# The Crane–Yetter sum over `{0, 1}` at `q = e^{iπ/4}` of `∂Δ⁵` on `Fin 7`

The weights at `q = e^{iπ/4}` of the colourings of `bd7 = sphere {0, …, 5}` (orientation `relSign {0, …, 5}`) by
`{0, 1}` add up to `7835 / 4` (`bd_sum_four`), as for `sphere6` on `Fin 6` (`sphere_sum_four`), now on the complex on
which the 1-5 move `bd7` is performed: the cocycles are the `2¹⁰` cone colourings (`coneB_of_parity`), indexed by codes
(`pi_triB0_eq`), and the sum of their coefficient vectors is the kernel certificate of `CraneYetterBd7Check`. Hence
`craneYetterFourLow bd7 (relSign {0, …, 5}) = 3⁻⁹ · 7835/4` (`craneYetterFourLow_bd7`).
-/

open Finset Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

/-! ### Faces and cone colourings -/

lemma mem_colFaces_bd7 (f : Finset (Fin 7)) :
    f ∈ Lightlike.SpinFoam.colFaces bd7 ↔ (#f = 3 ∨ #f = 4) ∧ (6 : Fin 7) ∉ f := by
  unfold Lightlike.SpinFoam.colFaces
  rw [mem_union, mem_tris_bd7, mem_tets_bd7]
  tauto

lemma mem_triB0 (f : Finset (Fin 7)) : f ∈ triB0 ↔ #f = 3 ∧ (6 : Fin 7) ∉ f ∧ 0 ∈ f := by
  unfold triB0
  rw [mem_filter, mem_tris_bd7]
  tauto

lemma cone_triB0 : ∀ f : Finset (Fin 7), #f = 3 → (6 : Fin 7) ∉ f → 0 ∉ f →
    ∀ x ∈ f, insert 0 (f.erase x) ∈ triB0 ∧ insert 0 f ∈ bd7.tets := by
  intro f h3 h56 h0 x hx
  rw [mem_triB0, mem_tets_bd7]
  revert x
  revert f; decide +kernel

lemma legs_bd7 : ∀ t : Finset (Fin 7), #t = 4 → (6 : Fin 7) ∉ t → ∀ i < 4,
    #(t.erase (sel7 t i)) = 3 ∧ (6 : Fin 7) ∉ t.erase (sel7 t i) := by
  decide +kernel

lemma coneColB_zero_off {γ : Finset (Fin 7) → ℕ} {f : Finset (Fin 7)}
    (hf : f ∉ Lightlike.SpinFoam.colFaces bd7) : coneColB γ f = 0 := by
  rw [mem_colFaces_bd7] at hf
  unfold coneColB
  rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

lemma coneColB_of_mem_triB0 (γ : Finset (Fin 7) → ℕ) {f : Finset (Fin 7)} (hf : f ∈ triB0) : coneColB γ f = γ f := by
  rw [mem_triB0] at hf
  unfold coneColB triCol7
  rw [ite_eq_left ⟨hf.1, hf.2.1⟩, ite_eq_left hf.2.2]

/-- **A colouring of `bd7` by `{0, 1}` with the theta parities is the cone colouring of its values on the triangles
through `0`.** -/
theorem coneB_of_parity (col : Finset (Fin 7) → ℕ) (hc : ∀ f, col f ≤ 1)
    (hz : ∀ f, f ∉ Lightlike.SpinFoam.colFaces bd7 → col f = 0) (hpar : TetParity bd7 col) :
    ∀ f, col f = coneColB (Lightlike.PR.extS triB0 (fun g _ => col g)) f := by
  set γ := Lightlike.PR.extS triB0 (fun g _ => col g) with hγ
  have hγt : ∀ g ∈ triB0, γ g = col g := fun g hg => by rw [hγ, extS_of_mem_gen _ hg]
  have htri : ∀ f, #f = 3 → (6 : Fin 7) ∉ f → triCol7 γ f = col f := by
    intro f h3 h56
    unfold triCol7
    by_cases h0 : (0 : Fin 7) ∈ f
    · rw [ite_eq_left h0, hγt f ((mem_triB0 f).2 ⟨h3, h56, h0⟩)]
    · rw [ite_eq_right h0]
      have hT := (cone_triB0 f h3 h56 h0)
      obtain ⟨x0, hx0⟩ : f.Nonempty := Finset.card_pos.1 (by omega)
      rw [tri_cone_of_parity hc hpar h0 (hT x0 hx0).2]
      rw [Finset.sum_congr rfl fun x hx => hγt _ (hT x hx).1]
  intro f
  unfold coneColB
  by_cases h3 : #f = 3 ∧ (6 : Fin 7) ∉ f
  · rw [ite_eq_left h3, htri f h3.1 h3.2]
  rw [ite_eq_right h3]
  by_cases h4 : #f = 4 ∧ (6 : Fin 7) ∉ f
  · rw [ite_eq_left h4]
    unfold tetCol7
    have hft : f ∈ bd7.tets := (mem_tets_bd7 f).2 h4
    obtain ⟨l0, _⟩ := legs_bd7 f h4.1 h4.2 0 (by norm_num)
    obtain ⟨l2, _⟩ := legs_bd7 f h4.1 h4.2 2 (by norm_num)
    rw [htri _ l0 (by assumption), htri _ l2 (by assumption)]
    have p1 := (hpar f hft h4.1).1
    simp only [oef_bd7_tet hft h4.1] at p1
    have := hc f
    have := hc (f.erase (sel7 f 0))
    have := hc (f.erase (sel7 f 2))
    simp only [Fin.isValue, Fin.val_zero, Fin.val_two] at p1
    omega
  · rw [ite_eq_right h4]
    exact hz f (by rw [mem_colFaces_bd7]; tauto)

attribute [local irreducible] triB0 bd7

/-! ### The codes -/

lemma binexp10_blocks : ∀ a ∈ range 8, ∀ m ∈ range 128,
    ∑ k ∈ range 10, 2 ^ k * bt (a * 128 + m) k = a * 128 + m := by
  unfold bt; decide +kernel

lemma binexp10 : ∀ n ∈ range 1024, ∑ k ∈ range 10, 2 ^ k * bt n k = n := by
  intro n hn
  rw [mem_range] at hn
  have e : n = n / 128 * 128 + n % 128 := (Nat.div_add_mod' n 128).symm
  rw [e]
  exact binexp10_blocks _ (mem_range.2 (by omega)) _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))

lemma triB0L_facts : ∀ k ∈ range 10, triB0L.getD k ∅ ∈ triB0 ∧ idxB (triB0L.getD k ∅) = k := by
  decide +kernel

lemma jcodeB_injOn : Set.InjOn jcodeB (range 1024 : Set ℕ) := by
  intro n hn n' hn' h
  have hb : ∀ k ∈ range 10, bt n k = bt n' k := by
    intro k hk
    obtain ⟨hm, hi⟩ := triB0L_facts k hk
    have := congrFun (congrFun h (triB0L.getD k ∅)) hm
    simp only [jcodeB, hi] at this
    exact this
  rw [← binexp10 n hn, ← binexp10 n' hn']
  exact Finset.sum_congr rfl fun k hk => by rw [hb k hk]

lemma card_triB0 : #triB0 = 10 := by unfold triB0; decide +kernel

/-- **The data on the triangles through `0` are the codes `n < 2¹⁰`.** -/
lemma pi_triB0_eq : triB0.pi (fun _ => range 2) = (range 1024).image jcodeB := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro b hb
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_pi]
    intro f hf
    rw [mem_range]
    exact Nat.mod_lt _ (by norm_num)
  · rw [Finset.card_image_of_injOn jcodeB_injOn, Finset.card_pi, card_range]
    simp [card_triB0]

/-! ### The certificate -/

lemma bdFlat_ok_blocks : ∀ k < 8, ∀ m ∈ range 128, flatOKB (k * 128 + m) = true := by
  intro k hk
  interval_cases k
  exacts [bdFlat_ok_0, bdFlat_ok_1, bdFlat_ok_2, bdFlat_ok_3, bdFlat_ok_4, bdFlat_ok_5, bdFlat_ok_6, bdFlat_ok_7]

lemma bdFlat_ok : ∀ n ∈ range 1024, flatOKB n = true := by
  intro n hn
  rw [mem_range] at hn
  have e : n = n / 128 * 128 + n % 128 := (Nat.div_add_mod' n 128).symm
  rw [e]
  exact bdFlat_ok_blocks _ (by omega) _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))

/-- The coefficient vectors of the 8 blocks of 128 codes (`CraneYetterBd7Check`). -/
def bdVecTab (k : ℕ) : Fin 16 → ℤ := [
  ![9248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7568, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
  ![7616, 0, 0, 0, 0, 0, 0, 0, -224, 0, 0, 0, 0, 0, 0, 0],
  ![9568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6768, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7616, 0, 0, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0, 0, 0, 0],
  ![7568, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0],
  ![6728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]].getD k 0

lemma bdFlat_vec_blocks : ∀ k < 8, ∑ m ∈ range 128, flatVecB (k * 128 + m) = bdVecTab k := by
  intro k hk
  interval_cases k
  exacts [(bdFlat_vec_0).trans (by decide +kernel),
    (bdFlat_vec_1).trans (by decide +kernel),
    (bdFlat_vec_2).trans (by decide +kernel),
    (bdFlat_vec_3).trans (by decide +kernel),
    (bdFlat_vec_4).trans (by decide +kernel),
    (bdFlat_vec_5).trans (by decide +kernel),
    (bdFlat_vec_6).trans (by decide +kernel),
    (bdFlat_vec_7).trans (by decide +kernel)]

lemma bdFlat_vec :
    ∑ n ∈ range 1024, flatVecB n = ![62680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [show (1024 : ℕ) = 8 * 128 from rfl, sum_range_mul_blocks,
    Finset.sum_congr rfl fun k hk => bdFlat_vec_blocks k (mem_range.1 hk)]
  decide +kernel

/-- **The weights at `r = 4` of the cone colourings of `bd7` add up to `62680 / 32`.** -/
theorem bd_cone_sum_four :
    ∑ b ∈ triB0.pi (fun _ => range 2), craneYetterWeight 4 bd7 (relSign S6in7) (coneColB (Lightlike.PR.extS triB0 b)) =
      62680 / 32 := by
  rw [pi_triB0_eq, Finset.sum_image jcodeB_injOn]
  have hw : ∀ n ∈ range 1024, craneYetterWeight 4 bd7 (relSign S6in7) (coneColB (Lightlike.PR.extS triB0 (jcodeB n))) =
      zvEval (flatVecB n) / 32 := fun n hn => weight_bd7_vec (bdFlat_ok n hn)
  rw [Finset.sum_congr rfl hw, ← Finset.sum_div, ← zvEval_sum, bdFlat_vec]
  norm_num [zvEval, Fin.sum_univ_succ]

/-- **The colourings of the 1-5 subdivision of `∂Δ⁵` by `{0, 1}`: their weights at `r = 4` add up to
`62680 / 32`.** -/
theorem bd_sum_four :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces bd7).pi (fun _ => range 2),
      craneYetterWeight 4 bd7 (relSign S6in7) (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces bd7) c) = 62680 / 32 := by
  classical
  have hCSm := mem_colFaces_bd7
  generalize Lightlike.SpinFoam.colFaces bd7 = CS at hCSm ⊢
  have hext_le : ∀ b ∈ triB0.pi (fun _ => range 2), ∀ f, Lightlike.PR.extS triB0 b f ≤ 1 := fun b hb f => by
    have := extS_lt_gen (by norm_num : 0 < 2) b hb f
    omega
  set Φ : (∀ f ∈ triB0, ℕ) → (∀ f ∈ CS, ℕ) := fun b f _ => coneColB (Lightlike.PR.extS triB0 b) f with hΦ
  have hK2 : ∀ b, Lightlike.PR.extS CS (Φ b) = coneColB (Lightlike.PR.extS triB0 b) := by
    intro b
    funext f
    by_cases hf : f ∈ CS
    · rw [extS_of_mem_gen (Φ b) hf]
    · rw [extS_of_not_mem_gen _ hf]
      symm
      refine coneColB_zero_off ?_
      rw [mem_colFaces_bd7, ← hCSm]
      exact hf
  have hmemΦ : ∀ b ∈ triB0.pi (fun _ => range 2), Φ b ∈ CS.pi (fun _ => range 2) := by
    intro b hb
    rw [Finset.mem_pi]
    intro f _
    rw [mem_range]
    have := coneColB_le (hext_le b hb) f
    show coneColB (Lightlike.PR.extS triB0 b) f < 2
    omega
  have hsupp : ∀ c ∈ CS.pi (fun _ => range 2),
      craneYetterWeight 4 bd7 (relSign S6in7) (Lightlike.PR.extS CS c) ≠ 0 → c ∈ (triB0.pi (fun _ => range 2)).image Φ := by
    intro c hc hne
    set col := Lightlike.PR.extS CS c with hcol
    have hc1 : ∀ f, col f ≤ 1 := fun f => by
      show Lightlike.PR.extS CS c f ≤ 1
      have := extS_lt_gen (by norm_num : 0 < 2) c hc f
      omega
    have hz : ∀ f, f ∉ Lightlike.SpinFoam.colFaces bd7 → col f = 0 := fun f hf => by
      show Lightlike.PR.extS CS c f = 0
      apply extS_of_not_mem_gen
      rw [hCSm, ← mem_colFaces_bd7]
      exact hf
    have hpar : TetParity bd7 col := fun t ht h4 => tet_parity_of_weight_ne_zero hne ht h4
    have hcone := coneB_of_parity col hc1 hz hpar
    let b : ∀ f ∈ triB0, ℕ := fun f _ => col f
    have hb : b ∈ triB0.pi (fun _ => range 2) := by
      rw [Finset.mem_pi]
      intro f _
      rw [mem_range]
      have := hc1 f
      show col f < 2
      omega
    refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    funext f hf
    show coneColB (Lightlike.PR.extS triB0 b) f = c f hf
    rw [← hcone f, hcol, extS_of_mem_gen c hf]
  have hinj : Set.InjOn Φ ↑(triB0.pi (fun _ => range 2)) := by
    intro b _ b' _ h
    funext f hf
    have hfC : f ∈ CS := by
      rw [hCSm]
      have := (mem_triB0 f).1 hf
      exact ⟨Or.inl this.1, this.2.1⟩
    have := congrFun (congrFun h f) hfC
    simp only [hΦ] at this
    rw [coneColB_of_mem_triB0 _ hf, coneColB_of_mem_triB0 _ hf, extS_of_mem_gen b hf, extS_of_mem_gen b' hf] at this
    exact this
  have himg : (triB0.pi (fun _ => range 2)).image Φ ⊆ CS.pi (fun _ => range 2) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    exact hmemΦ b hb
  rw [← Finset.sum_subset himg (fun c hc hn => by
    by_contra hne
    exact hn (hsupp c hc hne))]
  rw [Finset.sum_image hinj]
  simp only [hK2]
  exact bd_cone_sum_four

lemma n_faces_bd7 : ((bd7.faces 0).card : ℤ) - (bd7.faces 1).card = -9 := by
  have h0 : (bd7.faces 0).card = 6 := by unfold Complex4.faces; rw [simps_bd7]; decide +kernel
  have h1 : (bd7.faces 1).card = 15 := by unfold Complex4.faces; rw [simps_bd7]; decide +kernel
  rw [h0, h1]; norm_num

/-- **The Crane–Yetter sum over `{0, 1}` at `q = e^{iπ/4}` of `∂Δ⁵` on `Fin 7` is `3⁻⁹ · 7835/4`.** -/
theorem craneYetterFourLow_bd7 :
    craneYetterFourLow bd7 (relSign S6in7) = (3 : ℂ) ^ (-9 : ℤ) * (7835 / 4) := by
  unfold craneYetterFourLow
  rw [bd_sum_four, n_faces_bd7]
  norm_num

/-- The 1-5 move at `{0, 1, 2, 3, 4}` with the new vertex `6` is a Pachner move of `bd7`. -/
lemma isMove_bd7 : bd7.IsMove {0, 1, 2, 3, 4} {6} := by
  with_unfolding_all exact isMove_sub7

/-- `sub7` is the 1-5 Pachner move of `bd7`. -/
lemma sub7_eq_move_bd7 : sub7 = bd7.move isMove_bd7 := by
  with_unfolding_all rfl

/-- **A wrong `q` breaks the invariance of the Crane–Yetter sum under the 1-5 Pachner move.** `sub7` is the 1-5 move
`bd7.move isMove_bd7` of the boundary of the 5-simplex `bd7 = sphere {0, …, 5}` (`sub7_eq_move_bd7`); `relSign {0, …, 5}`
and `o7` are orientations of the two complexes (`isOrientation_sphere`, `isOrientation_sub7`). The sum is the level-3
state sum moved off its root of unity: the colours `{0, 1}` of level `r = 3`, every weight (Δ, θ, the tetrahedron factor,
the braided vertex with its internal colour sum and admissibility) at `q = e^{iπ/4}`, and the normalisation
`N = 1 + [2]² = 3` (`craneYetterFourLow`). It is `3⁻⁹ · 7835/4 ≈ 0.0995` before the move and `3⁻¹³ · 903661/32 ≈ 0.0177`
after it. The normalisation does not rescue the invariance: equality would need `N⁴ = 903661/62680`, i.e.
`N ≈ 1.9486`, so `N = 2, 3, 4` all break it. At the level-3 `q = e^{iπ/3}` the same colour set gives the invariant `2`
on `∂Δ⁵` (`craneYetter_sphere_three`). This is not the level-4 invariant `craneYetter 4`, which sums over `{0, 1, 2}`. -/
theorem craneYetterFourLow_move15_ne :
    craneYetterFourLow bd7 (relSign S6in7) ≠ craneYetterFourLow (bd7.move isMove_bd7) o7 := by
  rw [← sub7_eq_move_bd7, craneYetterFourLow_bd7, craneYetterFourLow_sub7]
  norm_num

/-- `relSign {0, …, 5}` is an orientation of `bd7`. -/
lemma isOrientation_bd7 : bd7.IsOrientation (relSign S6in7) := by
  with_unfolding_all exact Complex4.isOrientation_sphere (S := S6in7) (by decide +kernel)

end Lightlike.TV
