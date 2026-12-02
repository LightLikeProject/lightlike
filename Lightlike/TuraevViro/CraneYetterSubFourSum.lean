import Mathlib
import Lightlike.TuraevViro.CraneYetterSubFourCheck0
import Lightlike.TuraevViro.CraneYetterSubFourCheck1
import Lightlike.TuraevViro.CraneYetterSubFourCheck2
import Lightlike.TuraevViro.CraneYetterSubFourCheck3
import Lightlike.TuraevViro.CraneYetterSubFourCheck4
import Lightlike.TuraevViro.CraneYetterSubFourCheck5
import Lightlike.TuraevViro.CraneYetterSubFourCheck6
import Lightlike.TuraevViro.CraneYetterSubFourCheck7
import Lightlike.TuraevViro.CraneYetterFourLow
import Lightlike.TuraevViro.CraneYetterSphereFourSum

/-!
# The Crane–Yetter sum over `{0, 1}` at `q = e^{iπ/4}` is not invariant under the 1-5 move

The weights at `q = e^{iπ/4}` of the colourings of the 1-5 subdivision `sub7` of `∂Δ⁵` (orientation `o7`,
`isOrientation_sub7`) by `{0, 1}` add up to `903661 / 32` (`sub_sum_four`): the colourings of nonzero weight are the
`2¹⁴` cone colourings (`cone7_of_parity`), indexed by codes `n < 2¹⁴` (`pi_tri07_eq`), and the sum of their coefficient
vectors is the kernel certificate of `CraneYetterSubFourCheck0` to `CraneYetterSubFourCheck7`. Hence
`craneYetterFourLow sub7 o7 = 3⁻¹³ · 903661/32` while `craneYetterFourLow sphere6 (relSign univ) = 3⁻⁹ · 7835/4`
(`craneYetterFourLow_sphere6_ne_sub7`).
-/

open Finset Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

/-! ### The orientation -/

/-- **`o7` is an orientation of the 1-5 subdivision of `∂Δ⁵`.** -/
theorem isOrientation_sub7 : sub7.IsOrientation o7 where
  sign := by rw [simps_sub7]; unfold o7 S6in7; decide +kernel
  coherent := by
    rw [simps_sub7, tets_sub7_eq.1]
    unfold o7 S6in7 tetsL7
    decide +kernel

/-! ### Faces and cone colourings -/

lemma mem_colFaces_sub7 (f : Finset (Fin 7)) :
    f ∈ Lightlike.SpinFoam.colFaces sub7 ↔ (#f = 3 ∨ #f = 4) ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f := by
  unfold Lightlike.SpinFoam.colFaces
  rw [mem_union, mem_tris_sub7, mem_tets_sub7]
  tauto

lemma mem_tri07 (f : Finset (Fin 7)) : f ∈ tri07 ↔ #f = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f ∧ 0 ∈ f := by
  unfold tri07
  rw [mem_filter, mem_tris_sub7]
  tauto

lemma cone_tri07 : ∀ f : Finset (Fin 7), #f = 3 → ¬ ({5, 6} : Finset (Fin 7)) ⊆ f → 0 ∉ f →
    ∀ x ∈ f, insert 0 (f.erase x) ∈ tri07 ∧ insert 0 f ∈ sub7.tets := by
  intro f h3 h56 h0 x hx
  rw [mem_tri07, mem_tets_sub7]
  revert x
  revert f; decide +kernel

lemma legs_sub7 : ∀ t : Finset (Fin 7), #t = 4 → ¬ ({5, 6} : Finset (Fin 7)) ⊆ t → ∀ i < 4,
    #(t.erase (sel7 t i)) = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ t.erase (sel7 t i) := by
  decide +kernel

lemma coneCol7_zero_off {γ : Finset (Fin 7) → ℕ} {f : Finset (Fin 7)}
    (hf : f ∉ Lightlike.SpinFoam.colFaces sub7) : coneCol7 γ f = 0 := by
  rw [mem_colFaces_sub7] at hf
  unfold coneCol7
  rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

lemma coneCol7_of_mem_tri07 (γ : Finset (Fin 7) → ℕ) {f : Finset (Fin 7)} (hf : f ∈ tri07) : coneCol7 γ f = γ f := by
  rw [mem_tri07] at hf
  unfold coneCol7 triCol7
  rw [ite_eq_left ⟨hf.1, hf.2.1⟩, ite_eq_left hf.2.2]

/-- **A colouring of `sub7` by `{0, 1}` with the theta parities is the cone colouring of its values on the triangles
through `0`.** -/
theorem cone7_of_parity (col : Finset (Fin 7) → ℕ) (hc : ∀ f, col f ≤ 1)
    (hz : ∀ f, f ∉ Lightlike.SpinFoam.colFaces sub7 → col f = 0) (hpar : TetParity sub7 col) :
    ∀ f, col f = coneCol7 (Lightlike.PR.extS tri07 (fun g _ => col g)) f := by
  set γ := Lightlike.PR.extS tri07 (fun g _ => col g) with hγ
  have hγt : ∀ g ∈ tri07, γ g = col g := fun g hg => by rw [hγ, extS_of_mem_gen _ hg]
  have htri : ∀ f, #f = 3 → ¬ ({5, 6} : Finset (Fin 7)) ⊆ f → triCol7 γ f = col f := by
    intro f h3 h56
    unfold triCol7
    by_cases h0 : (0 : Fin 7) ∈ f
    · rw [ite_eq_left h0, hγt f ((mem_tri07 f).2 ⟨h3, h56, h0⟩)]
    · rw [ite_eq_right h0]
      have hT := (cone_tri07 f h3 h56 h0)
      obtain ⟨x0, hx0⟩ : f.Nonempty := Finset.card_pos.1 (by omega)
      rw [tri_cone_of_parity hc hpar h0 (hT x0 hx0).2]
      rw [Finset.sum_congr rfl fun x hx => hγt _ (hT x hx).1]
  intro f
  unfold coneCol7
  by_cases h3 : #f = 3 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f
  · rw [ite_eq_left h3, htri f h3.1 h3.2]
  rw [ite_eq_right h3]
  by_cases h4 : #f = 4 ∧ ¬ ({5, 6} : Finset (Fin 7)) ⊆ f
  · rw [ite_eq_left h4]
    unfold tetCol7
    have hft : f ∈ sub7.tets := (mem_tets_sub7 f).2 h4
    obtain ⟨l0, _⟩ := legs_sub7 f h4.1 h4.2 0 (by norm_num)
    obtain ⟨l2, _⟩ := legs_sub7 f h4.1 h4.2 2 (by norm_num)
    rw [htri _ l0 (by assumption), htri _ l2 (by assumption)]
    have p1 := (hpar f hft h4.1).1
    simp only [oef_sub7_tet hft h4.1] at p1
    have := hc f
    have := hc (f.erase (sel7 f 0))
    have := hc (f.erase (sel7 f 2))
    simp only [Fin.isValue, Fin.val_zero, Fin.val_two] at p1
    omega
  · rw [ite_eq_right h4]
    exact hz f (by rw [mem_colFaces_sub7]; tauto)

attribute [local irreducible] tri07 sub7

/-! ### The codes -/

lemma binexp14_blocks : ∀ a ∈ range 128, ∀ m ∈ range 128,
    ∑ k ∈ range 14, 2 ^ k * bt (a * 128 + m) k = a * 128 + m := by
  unfold bt; decide +kernel

lemma binexp14 : ∀ n ∈ range 16384, ∑ k ∈ range 14, 2 ^ k * bt n k = n := by
  intro n hn
  rw [mem_range] at hn
  have e : n = n / 128 * 128 + n % 128 := (Nat.div_add_mod' n 128).symm
  rw [e]
  exact binexp14_blocks _ (mem_range.2 (by omega)) _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))

lemma tri07L_facts : ∀ k ∈ range 14, tri07L.getD k ∅ ∈ tri07 ∧ idx7 (tri07L.getD k ∅) = k := by
  decide +kernel

lemma jcode7_injOn : Set.InjOn jcode7 (range 16384 : Set ℕ) := by
  intro n hn n' hn' h
  have hb : ∀ k ∈ range 14, bt n k = bt n' k := by
    intro k hk
    obtain ⟨hm, hi⟩ := tri07L_facts k hk
    have := congrFun (congrFun h (tri07L.getD k ∅)) hm
    simp only [jcode7, hi] at this
    exact this
  rw [← binexp14 n hn, ← binexp14 n' hn']
  exact Finset.sum_congr rfl fun k hk => by rw [hb k hk]

lemma card_tri07 : #tri07 = 14 := by unfold tri07; decide +kernel

/-- **The data on the triangles through `0` are the codes `n < 2¹⁴`.** -/
lemma pi_tri07_eq : tri07.pi (fun _ => range 2) = (range 16384).image jcode7 := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro b hb
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_pi]
    intro f hf
    rw [mem_range]
    exact Nat.mod_lt _ (by norm_num)
  · rw [Finset.card_image_of_injOn jcode7_injOn, Finset.card_pi, card_range]
    simp [card_tri07]

/-! ### The certificate -/

lemma sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ n ∈ range (a * b), f n = ∑ k ∈ range a, ∑ m ∈ range b, f (k * b + m) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma subFlat_ok_blocks : ∀ k < 128, ∀ m ∈ range 128, flatOK (k * 128 + m) = true := by
  intro k hk
  interval_cases k
  exacts [subFlat_ok_0, subFlat_ok_1, subFlat_ok_2, subFlat_ok_3, subFlat_ok_4, subFlat_ok_5, subFlat_ok_6,
    subFlat_ok_7, subFlat_ok_8, subFlat_ok_9, subFlat_ok_10, subFlat_ok_11, subFlat_ok_12, subFlat_ok_13, subFlat_ok_14,
    subFlat_ok_15, subFlat_ok_16, subFlat_ok_17, subFlat_ok_18, subFlat_ok_19, subFlat_ok_20, subFlat_ok_21,
    subFlat_ok_22, subFlat_ok_23, subFlat_ok_24, subFlat_ok_25, subFlat_ok_26, subFlat_ok_27, subFlat_ok_28,
    subFlat_ok_29, subFlat_ok_30, subFlat_ok_31, subFlat_ok_32, subFlat_ok_33, subFlat_ok_34, subFlat_ok_35,
    subFlat_ok_36, subFlat_ok_37, subFlat_ok_38, subFlat_ok_39, subFlat_ok_40, subFlat_ok_41, subFlat_ok_42,
    subFlat_ok_43, subFlat_ok_44, subFlat_ok_45, subFlat_ok_46, subFlat_ok_47, subFlat_ok_48, subFlat_ok_49,
    subFlat_ok_50, subFlat_ok_51, subFlat_ok_52, subFlat_ok_53, subFlat_ok_54, subFlat_ok_55, subFlat_ok_56,
    subFlat_ok_57, subFlat_ok_58, subFlat_ok_59, subFlat_ok_60, subFlat_ok_61, subFlat_ok_62, subFlat_ok_63,
    subFlat_ok_64, subFlat_ok_65, subFlat_ok_66, subFlat_ok_67, subFlat_ok_68, subFlat_ok_69, subFlat_ok_70,
    subFlat_ok_71, subFlat_ok_72, subFlat_ok_73, subFlat_ok_74, subFlat_ok_75, subFlat_ok_76, subFlat_ok_77,
    subFlat_ok_78, subFlat_ok_79, subFlat_ok_80, subFlat_ok_81, subFlat_ok_82, subFlat_ok_83, subFlat_ok_84,
    subFlat_ok_85, subFlat_ok_86, subFlat_ok_87, subFlat_ok_88, subFlat_ok_89, subFlat_ok_90, subFlat_ok_91,
    subFlat_ok_92, subFlat_ok_93, subFlat_ok_94, subFlat_ok_95, subFlat_ok_96, subFlat_ok_97, subFlat_ok_98,
    subFlat_ok_99, subFlat_ok_100, subFlat_ok_101, subFlat_ok_102, subFlat_ok_103, subFlat_ok_104, subFlat_ok_105,
    subFlat_ok_106, subFlat_ok_107, subFlat_ok_108, subFlat_ok_109, subFlat_ok_110, subFlat_ok_111, subFlat_ok_112,
    subFlat_ok_113, subFlat_ok_114, subFlat_ok_115, subFlat_ok_116, subFlat_ok_117, subFlat_ok_118, subFlat_ok_119,
    subFlat_ok_120, subFlat_ok_121, subFlat_ok_122, subFlat_ok_123, subFlat_ok_124, subFlat_ok_125, subFlat_ok_126,
    subFlat_ok_127]

lemma subFlat_ok : ∀ n ∈ range 16384, flatOK n = true := by
  intro n hn
  rw [mem_range] at hn
  have e : n = n / 128 * 128 + n % 128 := (Nat.div_add_mod' n 128).symm
  rw [e]
  exact subFlat_ok_blocks _ (by omega) _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))

/-- The coefficient vectors of the 128 blocks of 128 codes (`CraneYetterSubFourCheck0` to `7`). -/
def subVecTab (k : ℕ) : Fin 16 → ℤ := [
  ![8384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![9280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![9280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6088, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7872, 0, 0, 0, 0, 0, 0, 0, -320, 0, 0, 0, 0, 0, 0, 0],
  ![7016, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0],
  ![8704, 0, 0, 0, 0, 0, 0, 0, -416, 0, 0, 0, 0, 0, 0, 0],
  ![7848, 0, 0, 0, 0, 0, 0, 0, -104, 0, 0, 0, 0, 0, 0, 0],
  ![7728, 0, 0, 0, 0, 0, 0, 0, -144, 0, 0, 0, 0, 0, 0, 0],
  ![8448, 0, 0, 0, 0, 0, 0, 0, 160, 0, 0, 0, 0, 0, 0, 0],
  ![7072, 0, 0, 0, 0, 0, 0, 0, -176, 0, 0, 0, 0, 0, 0, 0],
  ![7848, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0],
  ![7872, 0, 0, 0, 0, 0, 0, 0, 320, 0, 0, 0, 0, 0, 0, 0],
  ![8704, 0, 0, 0, 0, 0, 0, 0, 416, 0, 0, 0, 0, 0, 0, 0],
  ![7016, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0],
  ![7848, 0, 0, 0, 0, 0, 0, 0, 104, 0, 0, 0, 0, 0, 0, 0],
  ![7728, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0],
  ![7072, 0, 0, 0, 0, 0, 0, 0, 176, 0, 0, 0, 0, 0, 0, 0],
  ![8448, 0, 0, 0, 0, 0, 0, 0, -160, 0, 0, 0, 0, 0, 0, 0],
  ![7848, 0, 0, 0, 0, 0, 0, 0, -104, 0, 0, 0, 0, 0, 0, 0],
  ![8160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7200, 0, 0, 0, 0, 0, 0, 0, 216, 0, 0, 0, 0, 0, 0, 0],
  ![7200, 0, 0, 0, 0, 0, 0, 0, -216, 0, 0, 0, 0, 0, 0, 0],
  ![6636, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![8960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![9904, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0],
  ![9904, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0],
  ![11376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6656, 0, 0, 0, 0, 0, 0, 0, -352, 0, 0, 0, 0, 0, 0, 0],
  ![6544, 0, 0, 0, 0, 0, 0, 0, 336, 0, 0, 0, 0, 0, 0, 0],
  ![7440, 0, 0, 0, 0, 0, 0, 0, -304, 0, 0, 0, 0, 0, 0, 0],
  ![7328, 0, 0, 0, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 0, 0],
  ![6304, 0, 0, 0, 0, 0, 0, 0, 368, 0, 0, 0, 0, 0, 0, 0],
  ![6928, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0],
  ![5744, 0, 0, 0, 0, 0, 0, 0, 400, 0, 0, 0, 0, 0, 0, 0],
  ![6384, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0],
  ![7120, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
  ![7680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7952, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0],
  ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6200, 0, 0, 0, 0, 0, 0, 0, 152, 0, 0, 0, 0, 0, 0, 0],
  ![5380, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0],
  ![5688, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0],
  ![4868, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0, 0, 0, 0],
  ![6496, 0, 0, 0, 0, 0, 0, 0, -80, 0, 0, 0, 0, 0, 0, 0],
  ![6288, 0, 0, 0, 0, 0, 0, 0, 576, 0, 0, 0, 0, 0, 0, 0],
  ![5768, 0, 0, 0, 0, 0, 0, 0, -192, 0, 0, 0, 0, 0, 0, 0],
  ![5528, 0, 0, 0, 0, 0, 0, 0, 328, 0, 0, 0, 0, 0, 0, 0],
  ![7040, 0, 0, 0, 0, 0, 0, 0, 480, 0, 0, 0, 0, 0, 0, 0],
  ![7776, 0, 0, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0, 0, 0, 0],
  ![7792, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0],
  ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6976, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0],
  ![7504, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0],
  ![6224, 0, 0, 0, 0, 0, 0, 0, 168, 0, 0, 0, 0, 0, 0, 0],
  ![6784, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0],
  ![6960, 0, 0, 0, 0, 0, 0, 0, 144, 0, 0, 0, 0, 0, 0, 0],
  ![6096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7648, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0],
  ![6784, 0, 0, 0, 0, 0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 0],
  ![6656, 0, 0, 0, 0, 0, 0, 0, 352, 0, 0, 0, 0, 0, 0, 0],
  ![7440, 0, 0, 0, 0, 0, 0, 0, 304, 0, 0, 0, 0, 0, 0, 0],
  ![6544, 0, 0, 0, 0, 0, 0, 0, -336, 0, 0, 0, 0, 0, 0, 0],
  ![7328, 0, 0, 0, 0, 0, 0, 0, -384, 0, 0, 0, 0, 0, 0, 0],
  ![6304, 0, 0, 0, 0, 0, 0, 0, -368, 0, 0, 0, 0, 0, 0, 0],
  ![5744, 0, 0, 0, 0, 0, 0, 0, -400, 0, 0, 0, 0, 0, 0, 0],
  ![6928, 0, 0, 0, 0, 0, 0, 0, -32, 0, 0, 0, 0, 0, 0, 0],
  ![6384, 0, 0, 0, 0, 0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 0],
  ![6496, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 0, 0, 0, 0],
  ![5768, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0, 0],
  ![6288, 0, 0, 0, 0, 0, 0, 0, -576, 0, 0, 0, 0, 0, 0, 0],
  ![5528, 0, 0, 0, 0, 0, 0, 0, -328, 0, 0, 0, 0, 0, 0, 0],
  ![7040, 0, 0, 0, 0, 0, 0, 0, -480, 0, 0, 0, 0, 0, 0, 0],
  ![7792, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0],
  ![7776, 0, 0, 0, 0, 0, 0, 0, -224, 0, 0, 0, 0, 0, 0, 0],
  ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7120, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0],
  ![7952, 0, 0, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 0],
  ![7680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![8512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6200, 0, 0, 0, 0, 0, 0, 0, -152, 0, 0, 0, 0, 0, 0, 0],
  ![5688, 0, 0, 0, 0, 0, 0, 0, -168, 0, 0, 0, 0, 0, 0, 0],
  ![5380, 0, 0, 0, 0, 0, 0, 0, -20, 0, 0, 0, 0, 0, 0, 0],
  ![4868, 0, 0, 0, 0, 0, 0, 0, -52, 0, 0, 0, 0, 0, 0, 0],
  ![6976, 0, 0, 0, 0, 0, 0, 0, -304, 0, 0, 0, 0, 0, 0, 0],
  ![6224, 0, 0, 0, 0, 0, 0, 0, -168, 0, 0, 0, 0, 0, 0, 0],
  ![7504, 0, 0, 0, 0, 0, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0],
  ![6784, 0, 0, 0, 0, 0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 0],
  ![6960, 0, 0, 0, 0, 0, 0, 0, -144, 0, 0, 0, 0, 0, 0, 0],
  ![7648, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0],
  ![6096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6784, 0, 0, 0, 0, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0, 0],
  ![5976, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![5576, 0, 0, 0, 0, 0, 0, 0, 624, 0, 0, 0, 0, 0, 0, 0],
  ![5576, 0, 0, 0, 0, 0, 0, 0, -624, 0, 0, 0, 0, 0, 0, 0],
  ![5852, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6568, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7320, 0, 0, 0, 0, 0, 0, 0, -256, 0, 0, 0, 0, 0, 0, 0],
  ![7320, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0],
  ![8536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6232, 0, 0, 0, 0, 0, 0, 0, 408, 0, 0, 0, 0, 0, 0, 0],
  ![6752, 0, 0, 0, 0, 0, 0, 0, 496, 0, 0, 0, 0, 0, 0, 0],
  ![5936, 0, 0, 0, 0, 0, 0, 0, -392, 0, 0, 0, 0, 0, 0, 0],
  ![6460, 0, 0, 0, 0, 0, 0, 0, -292, 0, 0, 0, 0, 0, 0, 0],
  ![6532, 0, 0, 0, 0, 0, 0, 0, -188, 0, 0, 0, 0, 0, 0, 0],
  ![5758, 0, 0, 0, 0, 0, 0, 0, -150, 0, 0, 0, 0, 0, 0, 0],
  ![7324, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0],
  ![6614, 0, 0, 0, 0, 0, 0, 0, -46, 0, 0, 0, 0, 0, 0, 0],
  ![6232, 0, 0, 0, 0, 0, 0, 0, -408, 0, 0, 0, 0, 0, 0, 0],
  ![5936, 0, 0, 0, 0, 0, 0, 0, 392, 0, 0, 0, 0, 0, 0, 0],
  ![6752, 0, 0, 0, 0, 0, 0, 0, -496, 0, 0, 0, 0, 0, 0, 0],
  ![6460, 0, 0, 0, 0, 0, 0, 0, 292, 0, 0, 0, 0, 0, 0, 0],
  ![6532, 0, 0, 0, 0, 0, 0, 0, 188, 0, 0, 0, 0, 0, 0, 0],
  ![7324, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0],
  ![5758, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0, 0],
  ![6614, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0],
  ![6896, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7576, 0, 0, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 0, 0, 0],
  ![7576, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0],
  ![8728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![7092, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6232, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0],
  ![6232, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
  ![5753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]].getD k 0

lemma subFlat_vec_blocks : ∀ k < 128, ∑ m ∈ range 128, flatVec (k * 128 + m) = subVecTab k := by
  intro k hk
  interval_cases k
  exacts [(subFlat_vec_0).trans (by decide +kernel),
    (subFlat_vec_1).trans (by decide +kernel),
    (subFlat_vec_2).trans (by decide +kernel),
    (subFlat_vec_3).trans (by decide +kernel),
    (subFlat_vec_4).trans (by decide +kernel),
    (subFlat_vec_5).trans (by decide +kernel),
    (subFlat_vec_6).trans (by decide +kernel),
    (subFlat_vec_7).trans (by decide +kernel),
    (subFlat_vec_8).trans (by decide +kernel),
    (subFlat_vec_9).trans (by decide +kernel),
    (subFlat_vec_10).trans (by decide +kernel),
    (subFlat_vec_11).trans (by decide +kernel),
    (subFlat_vec_12).trans (by decide +kernel),
    (subFlat_vec_13).trans (by decide +kernel),
    (subFlat_vec_14).trans (by decide +kernel),
    (subFlat_vec_15).trans (by decide +kernel),
    (subFlat_vec_16).trans (by decide +kernel),
    (subFlat_vec_17).trans (by decide +kernel),
    (subFlat_vec_18).trans (by decide +kernel),
    (subFlat_vec_19).trans (by decide +kernel),
    (subFlat_vec_20).trans (by decide +kernel),
    (subFlat_vec_21).trans (by decide +kernel),
    (subFlat_vec_22).trans (by decide +kernel),
    (subFlat_vec_23).trans (by decide +kernel),
    (subFlat_vec_24).trans (by decide +kernel),
    (subFlat_vec_25).trans (by decide +kernel),
    (subFlat_vec_26).trans (by decide +kernel),
    (subFlat_vec_27).trans (by decide +kernel),
    (subFlat_vec_28).trans (by decide +kernel),
    (subFlat_vec_29).trans (by decide +kernel),
    (subFlat_vec_30).trans (by decide +kernel),
    (subFlat_vec_31).trans (by decide +kernel),
    (subFlat_vec_32).trans (by decide +kernel),
    (subFlat_vec_33).trans (by decide +kernel),
    (subFlat_vec_34).trans (by decide +kernel),
    (subFlat_vec_35).trans (by decide +kernel),
    (subFlat_vec_36).trans (by decide +kernel),
    (subFlat_vec_37).trans (by decide +kernel),
    (subFlat_vec_38).trans (by decide +kernel),
    (subFlat_vec_39).trans (by decide +kernel),
    (subFlat_vec_40).trans (by decide +kernel),
    (subFlat_vec_41).trans (by decide +kernel),
    (subFlat_vec_42).trans (by decide +kernel),
    (subFlat_vec_43).trans (by decide +kernel),
    (subFlat_vec_44).trans (by decide +kernel),
    (subFlat_vec_45).trans (by decide +kernel),
    (subFlat_vec_46).trans (by decide +kernel),
    (subFlat_vec_47).trans (by decide +kernel),
    (subFlat_vec_48).trans (by decide +kernel),
    (subFlat_vec_49).trans (by decide +kernel),
    (subFlat_vec_50).trans (by decide +kernel),
    (subFlat_vec_51).trans (by decide +kernel),
    (subFlat_vec_52).trans (by decide +kernel),
    (subFlat_vec_53).trans (by decide +kernel),
    (subFlat_vec_54).trans (by decide +kernel),
    (subFlat_vec_55).trans (by decide +kernel),
    (subFlat_vec_56).trans (by decide +kernel),
    (subFlat_vec_57).trans (by decide +kernel),
    (subFlat_vec_58).trans (by decide +kernel),
    (subFlat_vec_59).trans (by decide +kernel),
    (subFlat_vec_60).trans (by decide +kernel),
    (subFlat_vec_61).trans (by decide +kernel),
    (subFlat_vec_62).trans (by decide +kernel),
    (subFlat_vec_63).trans (by decide +kernel),
    (subFlat_vec_64).trans (by decide +kernel),
    (subFlat_vec_65).trans (by decide +kernel),
    (subFlat_vec_66).trans (by decide +kernel),
    (subFlat_vec_67).trans (by decide +kernel),
    (subFlat_vec_68).trans (by decide +kernel),
    (subFlat_vec_69).trans (by decide +kernel),
    (subFlat_vec_70).trans (by decide +kernel),
    (subFlat_vec_71).trans (by decide +kernel),
    (subFlat_vec_72).trans (by decide +kernel),
    (subFlat_vec_73).trans (by decide +kernel),
    (subFlat_vec_74).trans (by decide +kernel),
    (subFlat_vec_75).trans (by decide +kernel),
    (subFlat_vec_76).trans (by decide +kernel),
    (subFlat_vec_77).trans (by decide +kernel),
    (subFlat_vec_78).trans (by decide +kernel),
    (subFlat_vec_79).trans (by decide +kernel),
    (subFlat_vec_80).trans (by decide +kernel),
    (subFlat_vec_81).trans (by decide +kernel),
    (subFlat_vec_82).trans (by decide +kernel),
    (subFlat_vec_83).trans (by decide +kernel),
    (subFlat_vec_84).trans (by decide +kernel),
    (subFlat_vec_85).trans (by decide +kernel),
    (subFlat_vec_86).trans (by decide +kernel),
    (subFlat_vec_87).trans (by decide +kernel),
    (subFlat_vec_88).trans (by decide +kernel),
    (subFlat_vec_89).trans (by decide +kernel),
    (subFlat_vec_90).trans (by decide +kernel),
    (subFlat_vec_91).trans (by decide +kernel),
    (subFlat_vec_92).trans (by decide +kernel),
    (subFlat_vec_93).trans (by decide +kernel),
    (subFlat_vec_94).trans (by decide +kernel),
    (subFlat_vec_95).trans (by decide +kernel),
    (subFlat_vec_96).trans (by decide +kernel),
    (subFlat_vec_97).trans (by decide +kernel),
    (subFlat_vec_98).trans (by decide +kernel),
    (subFlat_vec_99).trans (by decide +kernel),
    (subFlat_vec_100).trans (by decide +kernel),
    (subFlat_vec_101).trans (by decide +kernel),
    (subFlat_vec_102).trans (by decide +kernel),
    (subFlat_vec_103).trans (by decide +kernel),
    (subFlat_vec_104).trans (by decide +kernel),
    (subFlat_vec_105).trans (by decide +kernel),
    (subFlat_vec_106).trans (by decide +kernel),
    (subFlat_vec_107).trans (by decide +kernel),
    (subFlat_vec_108).trans (by decide +kernel),
    (subFlat_vec_109).trans (by decide +kernel),
    (subFlat_vec_110).trans (by decide +kernel),
    (subFlat_vec_111).trans (by decide +kernel),
    (subFlat_vec_112).trans (by decide +kernel),
    (subFlat_vec_113).trans (by decide +kernel),
    (subFlat_vec_114).trans (by decide +kernel),
    (subFlat_vec_115).trans (by decide +kernel),
    (subFlat_vec_116).trans (by decide +kernel),
    (subFlat_vec_117).trans (by decide +kernel),
    (subFlat_vec_118).trans (by decide +kernel),
    (subFlat_vec_119).trans (by decide +kernel),
    (subFlat_vec_120).trans (by decide +kernel),
    (subFlat_vec_121).trans (by decide +kernel),
    (subFlat_vec_122).trans (by decide +kernel),
    (subFlat_vec_123).trans (by decide +kernel),
    (subFlat_vec_124).trans (by decide +kernel),
    (subFlat_vec_125).trans (by decide +kernel),
    (subFlat_vec_126).trans (by decide +kernel),
    (subFlat_vec_127).trans (by decide +kernel)]

lemma subFlat_vec :
    ∑ n ∈ range 16384, flatVec n = ![903661, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [show (16384 : ℕ) = 128 * 128 from rfl, sum_range_mul_blocks,
    Finset.sum_congr rfl fun k hk => subFlat_vec_blocks k (mem_range.1 hk)]
  decide +kernel

/-- **The weights at `r = 4` of the cone colourings of `sub7` add up to `903661 / 32`.** -/
theorem sub_cone_sum_four :
    ∑ b ∈ tri07.pi (fun _ => range 2), craneYetterWeight 4 sub7 o7 (coneCol7 (Lightlike.PR.extS tri07 b)) =
      903661 / 32 := by
  rw [pi_tri07_eq, Finset.sum_image jcode7_injOn]
  have hw : ∀ n ∈ range 16384, craneYetterWeight 4 sub7 o7 (coneCol7 (Lightlike.PR.extS tri07 (jcode7 n))) =
      zvEval (flatVec n) / 32 := fun n hn => weight_sub7_vec (subFlat_ok n hn)
  rw [Finset.sum_congr rfl hw, ← Finset.sum_div, ← zvEval_sum, subFlat_vec]
  norm_num [zvEval, Fin.sum_univ_succ]

/-- **The colourings of the 1-5 subdivision of `∂Δ⁵` by `{0, 1}`: their weights at `r = 4` add up to
`903661 / 32`.** -/
theorem sub_sum_four :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces sub7).pi (fun _ => range 2),
      craneYetterWeight 4 sub7 o7 (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces sub7) c) = 903661 / 32 := by
  classical
  have hCSm := mem_colFaces_sub7
  generalize Lightlike.SpinFoam.colFaces sub7 = CS at hCSm ⊢
  have hext_le : ∀ b ∈ tri07.pi (fun _ => range 2), ∀ f, Lightlike.PR.extS tri07 b f ≤ 1 := fun b hb f => by
    have := extS_lt_gen (by norm_num : 0 < 2) b hb f
    omega
  set Φ : (∀ f ∈ tri07, ℕ) → (∀ f ∈ CS, ℕ) := fun b f _ => coneCol7 (Lightlike.PR.extS tri07 b) f with hΦ
  have hK2 : ∀ b, Lightlike.PR.extS CS (Φ b) = coneCol7 (Lightlike.PR.extS tri07 b) := by
    intro b
    funext f
    by_cases hf : f ∈ CS
    · rw [extS_of_mem_gen (Φ b) hf]
    · rw [extS_of_not_mem_gen _ hf]
      symm
      refine coneCol7_zero_off ?_
      rw [mem_colFaces_sub7, ← hCSm]
      exact hf
  have hmemΦ : ∀ b ∈ tri07.pi (fun _ => range 2), Φ b ∈ CS.pi (fun _ => range 2) := by
    intro b hb
    rw [Finset.mem_pi]
    intro f _
    rw [mem_range]
    have := coneCol7_le (hext_le b hb) f
    show coneCol7 (Lightlike.PR.extS tri07 b) f < 2
    omega
  have hsupp : ∀ c ∈ CS.pi (fun _ => range 2),
      craneYetterWeight 4 sub7 o7 (Lightlike.PR.extS CS c) ≠ 0 → c ∈ (tri07.pi (fun _ => range 2)).image Φ := by
    intro c hc hne
    set col := Lightlike.PR.extS CS c with hcol
    have hc1 : ∀ f, col f ≤ 1 := fun f => by
      show Lightlike.PR.extS CS c f ≤ 1
      have := extS_lt_gen (by norm_num : 0 < 2) c hc f
      omega
    have hz : ∀ f, f ∉ Lightlike.SpinFoam.colFaces sub7 → col f = 0 := fun f hf => by
      show Lightlike.PR.extS CS c f = 0
      apply extS_of_not_mem_gen
      rw [hCSm, ← mem_colFaces_sub7]
      exact hf
    have hpar : TetParity sub7 col := fun t ht h4 => tet_parity_of_weight_ne_zero hne ht h4
    have hcone := cone7_of_parity col hc1 hz hpar
    let b : ∀ f ∈ tri07, ℕ := fun f _ => col f
    have hb : b ∈ tri07.pi (fun _ => range 2) := by
      rw [Finset.mem_pi]
      intro f _
      rw [mem_range]
      have := hc1 f
      show col f < 2
      omega
    refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    funext f hf
    show coneCol7 (Lightlike.PR.extS tri07 b) f = c f hf
    rw [← hcone f, hcol, extS_of_mem_gen c hf]
  have hinj : Set.InjOn Φ ↑(tri07.pi (fun _ => range 2)) := by
    intro b _ b' _ h
    funext f hf
    have hfC : f ∈ CS := by
      rw [hCSm]
      have := (mem_tri07 f).1 hf
      exact ⟨Or.inl this.1, this.2.1⟩
    have := congrFun (congrFun h f) hfC
    simp only [hΦ] at this
    rw [coneCol7_of_mem_tri07 _ hf, coneCol7_of_mem_tri07 _ hf, extS_of_mem_gen b hf, extS_of_mem_gen b' hf] at this
    exact this
  have himg : (tri07.pi (fun _ => range 2)).image Φ ⊆ CS.pi (fun _ => range 2) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    exact hmemΦ b hb
  rw [← Finset.sum_subset himg (fun c hc hn => by
    by_contra hne
    exact hn (hsupp c hc hne))]
  rw [Finset.sum_image hinj]
  simp only [hK2]
  exact sub_cone_sum_four

lemma n_faces_sub7 : ((sub7.faces 0).card : ℤ) - (sub7.faces 1).card = -13 := by
  have h0 : (sub7.faces 0).card = 7 := by unfold Complex4.faces; rw [simps_sub7]; decide +kernel
  have h1 : (sub7.faces 1).card = 20 := by unfold Complex4.faces; rw [simps_sub7]; decide +kernel
  rw [h0, h1]; norm_num

/-- **The Crane–Yetter sum over `{0, 1}` at `q = e^{iπ/4}` of the 1-5 subdivision of `∂Δ⁵` is `3⁻¹³ · 903661/32`.** -/
theorem craneYetterFourLow_sub7 : craneYetterFourLow sub7 o7 = (3 : ℂ) ^ (-13 : ℤ) * (903661 / 32) := by
  unfold craneYetterFourLow
  rw [sub_sum_four, n_faces_sub7]

/-- **The Crane–Yetter sum over the colours `{0, 1}` with every weight at `q = e^{iπ/4}` is not invariant under the
1-5 Pachner move.** The colours are those of level `r = 3`, every weight (Δ, θ, the tetrahedron factor, the braided
vertex with its internal colour sum and admissibility) is at level `r = 4`, i.e. `q = e^{iπ/4}`, and the
normalisation is `N = 1 + [2]² = 3` (`craneYetterFourLow`). For `∂Δ⁵` (orientation `relSign univ`) it is
`3⁻⁹ · 7835/4 ≈ 0.0995`; for its 1-5 subdivision `sub7` (orientation `o7`) it is `3⁻¹³ · 903661/32 ≈ 0.0177`. This is
not the level-4 invariant `craneYetter 4`, which sums over the colours `{0, 1, 2}`; at the level-3 `q = e^{iπ/3}` the
same colour set gives `2` for `∂Δ⁵` (`craneYetter_sphere_three`). -/
theorem craneYetterFourLow_sphere6_ne_sub7 :
    craneYetterFourLow sphere6 (relSign univ) ≠ craneYetterFourLow sub7 o7 := by
  rw [craneYetterFourLow_sphere6, craneYetterFourLow_sub7]
  norm_num

end Lightlike.TV
