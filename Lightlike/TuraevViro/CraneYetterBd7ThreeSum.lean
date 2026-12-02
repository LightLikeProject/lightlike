import Mathlib
import Lightlike.TuraevViro.CraneYetterBd7ThreeCheck
import Lightlike.TuraevViro.CraneYetterBd7Sum
import Lightlike.TuraevViro.CraneYetterSubThreeSum

/-!
# The Crane–Yetter invariant at `r = 3` of `∂Δ⁵` on `Fin 7` is `2`

As `CraneYetterSubThreeSum` for `sub7`: the 2¹⁰ cone colourings of `bd7` all have weight `1` at the level-3 root of
unity, so `craneYetter 3 bd7 (relSign {0, …, 5}) = 2` (`craneYetter_three_bd7`), the value on `sub7 = bd7.move`
(`craneYetter_three_sub7`): at the right `q` the 1-5 move keeps the state sum (`craneYetter_three_move15`).
-/

open Finset Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

attribute [local irreducible] triB0 bd7

lemma bdThree_w_blocks : ∀ k < 8, ∀ m ∈ range 128, flatW3B (k * 128 + m) = true := by
  intro k hk
  interval_cases k
  exacts [bdThree_w_0, bdThree_w_1, bdThree_w_2, bdThree_w_3, bdThree_w_4, bdThree_w_5, bdThree_w_6, bdThree_w_7]

lemma bdThree_w : ∀ n ∈ range 1024, flatW3B n = true := by
  intro n hn
  rw [mem_range] at hn
  have e : n = n / 128 * 128 + n % 128 := (Nat.div_add_mod' n 128).symm
  rw [e]
  exact bdThree_w_blocks _ (by omega) _ (mem_range.2 (Nat.mod_lt _ (by norm_num)))

/-- **The weights at `r = 3` of the cone colourings of `bd7` are all `1`; they add up to `2¹⁰`.** -/
theorem bd_cone_sum_three :
    ∑ b ∈ triB0.pi (fun _ => range 2), craneYetterWeight 3 bd7 (relSign S6in7) (coneColB (Lightlike.PR.extS triB0 b)) =
      1024 := by
  rw [pi_triB0_eq, Finset.sum_image jcodeB_injOn]
  rw [Finset.sum_congr rfl fun n hn =>
    show craneYetterWeight 3 bd7 (relSign S6in7) (coneColB (Lightlike.PR.extS triB0 (jcodeB n))) = 1
    from weight3_bd7_one (bdFlat_ok n hn) (bdThree_w n hn)]
  simp

/-- **The colourings of `∂Δ⁵` on `Fin 7` by `{0, 1}`: their weights at `r = 3` add up to `2¹⁰`.** -/
theorem bd_sum_three :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces bd7).pi (fun _ => range 2),
      craneYetterWeight 3 bd7 (relSign S6in7) (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces bd7) c) = 1024 := by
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
      craneYetterWeight 3 bd7 (relSign S6in7) (Lightlike.PR.extS CS c) ≠ 0 → c ∈ (triB0.pi (fun _ => range 2)).image Φ := by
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
  exact bd_cone_sum_three

/-- **The Crane–Yetter invariant at `r = 3` of `∂Δ⁵` on `Fin 7` is `2`.** -/
theorem craneYetter_three_bd7 : craneYetter 3 bd7 (relSign S6in7) = 2 := by
  unfold craneYetter
  rw [show (3 : ℕ) - 1 = 2 from rfl, bd_sum_three, n_faces_bd7, cyN_three]
  norm_num

/-- **At the right `q = e^{iπ/3}` the Crane–Yetter state sum is unchanged by the 1-5 Pachner move** of `bd7`: both
sides are `2`. The same colour set with every weight at `q = e^{iπ/4}` is changed by it
(`craneYetterFourLow_move15_ne`). -/
theorem craneYetter_three_move15 :
    craneYetter 3 bd7 (relSign S6in7) = craneYetter 3 (bd7.move isMove_bd7) o7 := by
  rw [← sub7_eq_move_bd7, craneYetter_three_bd7, craneYetter_three_sub7]

end Lightlike.TV
