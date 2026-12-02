import Mathlib
import Lightlike.TuraevViro.CraneYetterSubThreeCheck0
import Lightlike.TuraevViro.CraneYetterSubThreeCheck1
import Lightlike.TuraevViro.CraneYetterSubFourSum

/-!
# The Crane–Yetter invariant at `r = 3` of the 1-5 subdivision of `∂Δ⁵` is `2`

At the level-3 root of unity the 2¹⁴ cone colourings of `sub7` by `{0, 1}` all have weight `1`
(`weight3_sub7_one`, kernel certificate `CraneYetterSubThreeCheck0`, `1`), the other colourings have weight `0`, and
`N^{n₀ - n₁} = 2⁻¹³`, so `craneYetter 3 sub7 o7 = 2 = N` (`craneYetter_three_sub7`), as for `∂Δ⁵`
(`craneYetter_sphere_three`): the right `q` keeps the 1-5 move invariant on this pair, the wrong one breaks it
(`craneYetterFourLow_move15_ne`).
-/

open Finset Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

attribute [local irreducible] tri07 sub7

lemma subThree_w_blocks : ∀ k < 128, ∀ m ∈ range 128, flatW3 (k * 128 + m) = true := by
  intro k hk
  interval_cases k
  exacts [subThree_w_0,
    subThree_w_1,
    subThree_w_2,
    subThree_w_3,
    subThree_w_4,
    subThree_w_5,
    subThree_w_6,
    subThree_w_7,
    subThree_w_8,
    subThree_w_9,
    subThree_w_10,
    subThree_w_11,
    subThree_w_12,
    subThree_w_13,
    subThree_w_14,
    subThree_w_15,
    subThree_w_16,
    subThree_w_17,
    subThree_w_18,
    subThree_w_19,
    subThree_w_20,
    subThree_w_21,
    subThree_w_22,
    subThree_w_23,
    subThree_w_24,
    subThree_w_25,
    subThree_w_26,
    subThree_w_27,
    subThree_w_28,
    subThree_w_29,
    subThree_w_30,
    subThree_w_31,
    subThree_w_32,
    subThree_w_33,
    subThree_w_34,
    subThree_w_35,
    subThree_w_36,
    subThree_w_37,
    subThree_w_38,
    subThree_w_39,
    subThree_w_40,
    subThree_w_41,
    subThree_w_42,
    subThree_w_43,
    subThree_w_44,
    subThree_w_45,
    subThree_w_46,
    subThree_w_47,
    subThree_w_48,
    subThree_w_49,
    subThree_w_50,
    subThree_w_51,
    subThree_w_52,
    subThree_w_53,
    subThree_w_54,
    subThree_w_55,
    subThree_w_56,
    subThree_w_57,
    subThree_w_58,
    subThree_w_59,
    subThree_w_60,
    subThree_w_61,
    subThree_w_62,
    subThree_w_63,
    subThree_w_64,
    subThree_w_65,
    subThree_w_66,
    subThree_w_67,
    subThree_w_68,
    subThree_w_69,
    subThree_w_70,
    subThree_w_71,
    subThree_w_72,
    subThree_w_73,
    subThree_w_74,
    subThree_w_75,
    subThree_w_76,
    subThree_w_77,
    subThree_w_78,
    subThree_w_79,
    subThree_w_80,
    subThree_w_81,
    subThree_w_82,
    subThree_w_83,
    subThree_w_84,
    subThree_w_85,
    subThree_w_86,
    subThree_w_87,
    subThree_w_88,
    subThree_w_89,
    subThree_w_90,
    subThree_w_91,
    subThree_w_92,
    subThree_w_93,
    subThree_w_94,
    subThree_w_95,
    subThree_w_96,
    subThree_w_97,
    subThree_w_98,
    subThree_w_99,
    subThree_w_100,
    subThree_w_101,
    subThree_w_102,
    subThree_w_103,
    subThree_w_104,
    subThree_w_105,
    subThree_w_106,
    subThree_w_107,
    subThree_w_108,
    subThree_w_109,
    subThree_w_110,
    subThree_w_111,
    subThree_w_112,
    subThree_w_113,
    subThree_w_114,
    subThree_w_115,
    subThree_w_116,
    subThree_w_117,
    subThree_w_118,
    subThree_w_119,
    subThree_w_120,
    subThree_w_121,
    subThree_w_122,
    subThree_w_123,
    subThree_w_124,
    subThree_w_125,
    subThree_w_126,
    subThree_w_127]

lemma subThree_w : ∀ n ∈ range 16384, flatW3 n = true := by
  intro n hn
  rw [mem_range] at hn
  have e : n = n / 128 * 128 + n % 128 := (Nat.div_add_mod' n 128).symm
  rw [e]
  exact subThree_w_blocks _ (by omega) _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))

/-- **The weights at `r = 3` of the cone colourings of `sub7` are all `1`; they add up to `2¹⁴`.** -/
theorem sub_cone_sum_three :
    ∑ b ∈ tri07.pi (fun _ => range 2), craneYetterWeight 3 sub7 o7 (coneCol7 (Lightlike.PR.extS tri07 b)) =
      16384 := by
  rw [pi_tri07_eq, Finset.sum_image jcode7_injOn]
  rw [Finset.sum_congr rfl fun n hn => show craneYetterWeight 3 sub7 o7 (coneCol7 (Lightlike.PR.extS tri07 (jcode7 n))) = 1
    from weight3_sub7_one (subFlat_ok n hn) (subThree_w n hn)]
  simp

/-- **The colourings of the 1-5 subdivision of `∂Δ⁵` by `{0, 1}`: their weights at `r = 3` add up to `2¹⁴`.** -/
theorem sub_sum_three :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces sub7).pi (fun _ => range 2),
      craneYetterWeight 3 sub7 o7 (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces sub7) c) = 16384 := by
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
      craneYetterWeight 3 sub7 o7 (Lightlike.PR.extS CS c) ≠ 0 → c ∈ (tri07.pi (fun _ => range 2)).image Φ := by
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
  exact sub_cone_sum_three

/-- **The Crane–Yetter invariant at `r = 3` of the 1-5 subdivision of `∂Δ⁵` is `2`**, the value on `∂Δ⁵`
(`craneYetter_sphere_three`). -/
theorem craneYetter_three_sub7 : craneYetter 3 sub7 o7 = 2 := by
  unfold craneYetter
  rw [show (3 : ℕ) - 1 = 2 from rfl, sub_sum_three, n_faces_sub7, cyN_three]
  norm_num

end Lightlike.TV
