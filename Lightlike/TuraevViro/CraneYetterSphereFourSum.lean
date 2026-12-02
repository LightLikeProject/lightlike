import Mathlib
import Lightlike.TuraevViro.CraneYetterSphereFourCheck
import Lightlike.TuraevViro.CraneYetterSphereFour
import Lightlike.TuraevViro.CraneYetterFourLow

/-!
# The sum of the Crane–Yetter weights of `∂Δ⁵` at `q = e^{iπ/4}` over the colourings by `{0, 1}`

The weights at `r = 4` of the colourings of the triangles and tetrahedra of the boundary of the 5-simplex by `{0, 1}`
(orientation `relSign univ`) add up to `7835 / 4` (`sphere_sum_four`). The colourings of nonzero weight are the 1024
cone colourings (`cone_of_weight_four_ne_zero`); each has the monomial weight of `craneYetterWeight_four_eq`, read in the
coordinates of `CraneYetterSphere` (`wSign_sphere6`, `wN_sphere6`, `wB_sphere6`), and the sum of their coefficient vectors
in the basis `1, ζ, …, ζ¹⁵` is the kernel certificate of `CraneYetterSphereFourCheck`. Hence
`craneYetterFourLow sphere6 (relSign univ) = 3⁻⁹ · 7835/4` (`craneYetterFourLow_sphere6`).
-/

open Finset Lightlike.Pentagon Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

/-! ### The monomial weight in coordinates -/

lemma tetParity_sphere6 {col : Finset (Fin 6) → ℕ} (h : ParCoord6 col) : TetParity sphere6 col := by
  intro t ht h4
  rw [tets_sphere6_image] at ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
  simp only [orderEmbOfFin_tet x.1 x.2 h4, erase_tet]
  exact h x hx

lemma tetN_sphere6 (col : Finset (Fin 6) → ℕ) (p : Fin 6) (a : Fin 5) :
    tetN col (univ \ {p, p.succAbove a}) = tetN6 col p a := by
  unfold tetN tetE tetN6 thetaE4
  rw [dite_eq_left (card_tet p a), dite_eq_left (card_tet p a)]
  simp only [orderEmbOfFin_tet p a (card_tet p a), erase_tet]

lemma simpBits_sphere6 (col : Finset (Fin 6) → ℕ) (p : Fin 6) : simpBits col (univ.erase p) = bits6 col p := by
  unfold simpBits bits6 Jp
  rw [dite_eq_left (card_erase_univ p), emb_erase]

lemma wSign_sphere6 (col : Finset (Fin 6) → ℕ) : wSign sphere6 col = sphereSg4 col := by
  unfold wSign sphereSg4
  rw [tets_sphere6_image, Finset.prod_image tetIdx_inj, simps_sphere6_image,
    Finset.prod_image (fun x _ y _ h => erase_inj h)]
  simp only [tetN_sphere6, simpBits_sphere6]

lemma wN_sphere6 (col : Finset (Fin 6) → ℕ) : wN sphere6 col = sphereN4 col := by
  unfold wN sphereN4
  rw [tets_sphere6_image, Finset.sum_image tetIdx_inj, simps_sphere6_image,
    Finset.sum_image (fun x _ y _ h => erase_inj h)]
  simp only [tetN_sphere6, simpBits_sphere6]

lemma wB_sphere6 (col : Finset (Fin 6) → ℕ) : wB sphere6 (relSign univ) col = sphereB4 col := by
  unfold wB sphereB4
  rw [simps_sphere6_image, Finset.sum_image (fun x _ y _ h => erase_inj h)]
  simp only [simpBits_sphere6]

/-- **The weight of a cone colouring of `∂Δ⁵` at `r = 4`** is `2⁻⁵` times the evaluation of its coefficient vector. -/
lemma weight_sphere_vec (γ : Finset (Fin 6) → ℕ) (hc : ∀ f, coneCol γ f ≤ 1) (hpar : ParCoord6 (coneCol γ))
    (hn : -10 ≤ sphereN4 (coneCol γ)) :
    craneYetterWeight 4 sphere6 (relSign univ) (coneCol γ) = zvEval (sphereVec4 γ) / 32 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [craneYetterWeight_four_eq _ _ _ hc (tetParity_sphere6 hpar), wSign_sphere6, wN_sphere6, wB_sphere6,
    sphereVec4, zvEval_mono]
  have e : ((Real.sqrt 2 : ℝ) : ℂ) ^ (sphereN4 (coneCol γ) + 10).toNat =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ sphereN4 (coneCol γ) * 32 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hs2]
    congr 1
    rw [show (10 : ℤ) = ((2 * 5 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, h2]
    norm_num
  rw [e]
  ring

/-! ### The sum over the cone data -/

lemma extS_tri0_le {b : ∀ f ∈ tri0, ℕ} (hb : b ∈ tri0.pi (fun _ => range 2)) (f : Finset (Fin 6)) :
    Lightlike.PR.extS tri0 b f ≤ 1 := by
  have := extS_lt_gen (by norm_num : 0 < 2) b hb f
  omega

lemma key6_lt {b : ∀ f ∈ tri0, ℕ} (hb : b ∈ tri0.pi (fun _ => range 2)) : key6 (Lightlike.PR.extS tri0 b) < 16 := by
  unfold key6
  have h1 := extS_tri0_le hb {0, 1, 2}; have h2 := extS_tri0_le hb {0, 1, 3}
  have h3 := extS_tri0_le hb {0, 1, 4}; have h4 := extS_tri0_le hb {0, 1, 5}
  omega

lemma mem_sphereChunk {b : ∀ f ∈ tri0, ℕ} (hb : b ∈ tri0.pi (fun _ => range 2)) :
    b ∈ sphereChunk (key6 (Lightlike.PR.extS tri0 b)) := by
  unfold sphereChunk
  exact Finset.mem_filter.2 ⟨hb, rfl⟩

lemma sphereChunk_facts : ∀ k < 16, ∀ b ∈ sphereChunk k,
    ParCoord6 (coneCol (Lightlike.PR.extS tri0 b)) ∧ -10 ≤ sphereN4 (coneCol (Lightlike.PR.extS tri0 b)) := by
  intro k hk
  interval_cases k
  exacts [sphereChunk_par_0, sphereChunk_par_1, sphereChunk_par_2, sphereChunk_par_3,
    sphereChunk_par_4, sphereChunk_par_5, sphereChunk_par_6, sphereChunk_par_7, sphereChunk_par_8,
    sphereChunk_par_9, sphereChunk_par_10, sphereChunk_par_11, sphereChunk_par_12, sphereChunk_par_13,
    sphereChunk_par_14, sphereChunk_par_15]

lemma sphereVec4_sum :
    ∑ b ∈ tri0.pi (fun _ => range 2), sphereVec4 (Lightlike.PR.extS tri0 b) =
      ![62680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range 16) (g := fun b => key6 (Lightlike.PR.extS tri0 b))
    (fun b hb => Finset.mem_range.2 (key6_lt hb))]
  have e : ∀ k, ∑ b ∈ (tri0.pi (fun _ => range 2)).filter (fun b => key6 (Lightlike.PR.extS tri0 b) = k),
      sphereVec4 (Lightlike.PR.extS tri0 b) = ∑ b ∈ sphereChunk k, sphereVec4 (Lightlike.PR.extS tri0 b) :=
    fun k => rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e]
  rw [sphereChunk_vec_0, sphereChunk_vec_1, sphereChunk_vec_2, sphereChunk_vec_3, sphereChunk_vec_4,
    sphereChunk_vec_5, sphereChunk_vec_6, sphereChunk_vec_7, sphereChunk_vec_8, sphereChunk_vec_9,
    sphereChunk_vec_10, sphereChunk_vec_11, sphereChunk_vec_12, sphereChunk_vec_13, sphereChunk_vec_14,
    sphereChunk_vec_15]
  decide +kernel

/-- **The weights at `r = 4` of the 1024 cone colourings of `∂Δ⁵` add up to `7835 / 4`.** -/
theorem sphere_cone_sum_four :
    ∑ b ∈ tri0.pi (fun _ => range 2),
      craneYetterWeight 4 sphere6 (relSign univ) (coneCol (Lightlike.PR.extS tri0 b)) = 7835 / 4 := by
  have hw : ∀ b ∈ tri0.pi (fun _ => range 2),
      craneYetterWeight 4 sphere6 (relSign univ) (coneCol (Lightlike.PR.extS tri0 b)) =
        zvEval (sphereVec4 (Lightlike.PR.extS tri0 b)) / 32 := by
    intro b hb
    obtain ⟨hp, hn⟩ := sphereChunk_facts _ (key6_lt hb) b (mem_sphereChunk hb)
    exact weight_sphere_vec _ (coneCol_le (fun f _ _ => extS_tri0_le hb f)) hp hn
  rw [Finset.sum_congr rfl hw, ← Finset.sum_div, ← zvEval_sum, sphereVec4_sum]
  unfold zvEval
  simp [Fin.sum_univ_succ]
  norm_num

/-- **The colourings of `∂Δ⁵` by `{0, 1}`: their weights at `r = 4` add up to `7835 / 4`.** -/
theorem sphere_sum_four :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces sphere6).pi (fun _ => range 2),
      craneYetterWeight 4 sphere6 (relSign univ) (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces sphere6) c) =
        7835 / 4 := by
  classical
  have hCSm := mem_colFaces_s6
  generalize Lightlike.SpinFoam.colFaces sphere6 = CS at hCSm ⊢
  set Φ : (∀ f ∈ tri0, ℕ) → (∀ f ∈ CS, ℕ) := fun b f _ => coneCol (Lightlike.PR.extS tri0 b) f with hΦ
  have hK2 : ∀ b, Lightlike.PR.extS CS (Φ b) = coneCol (Lightlike.PR.extS tri0 b) := by
    intro b
    funext f
    by_cases hf : f ∈ CS
    · rw [extS_of_mem_gen (Φ b) hf]
    · rw [extS_of_not_mem_gen _ hf]
      symm
      exact coneCol_zero_off (fun h3 => hf ((hCSm f).2 (Or.inl h3))) (fun h4 => hf ((hCSm f).2 (Or.inr h4)))
  have hmemΦ : ∀ b ∈ tri0.pi (fun _ => range 2), Φ b ∈ CS.pi (fun _ => range 2) := by
    intro b hb
    rw [Finset.mem_pi]
    intro f hf
    rw [mem_range]
    have := coneCol_le (fun g _ _ => extS_tri0_le hb g) f
    show coneCol (Lightlike.PR.extS tri0 b) f < 2
    omega
  have hsupp : ∀ c ∈ CS.pi (fun _ => range 2),
      craneYetterWeight 4 sphere6 (relSign univ) (Lightlike.PR.extS CS c) ≠ 0 →
        c ∈ (tri0.pi (fun _ => range 2)).image Φ := by
    intro c hc hne
    set col := Lightlike.PR.extS CS c with hcol
    have hc1 : ∀ f, col f ≤ 1 := fun f => by
      show Lightlike.PR.extS CS c f ≤ 1
      have := extS_lt_gen (by norm_num : 0 < 2) c hc f
      omega
    have hz : ∀ f, #f ≠ 3 → #f ≠ 4 → col f = 0 := fun f h3 h4 => by
      show Lightlike.PR.extS CS c f = 0
      apply extS_of_not_mem_gen
      intro h
      rcases (hCSm f).1 h with h | h
      · exact h3 h
      · exact h4 h
    have hcone := cone_of_weight_four_ne_zero col hc1 hz hne
    let b : ∀ f ∈ tri0, ℕ := fun f _ => col f
    have hb : b ∈ tri0.pi (fun _ => range 2) := by
      rw [Finset.mem_pi]
      intro f hf
      rw [mem_range]
      have := hc1 f
      show col f < 2
      omega
    refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    funext f hf
    show coneCol (Lightlike.PR.extS tri0 b) f = c f hf
    have hcongr : coneCol (Lightlike.PR.extS tri0 b) f = coneCol col f :=
      coneCol_congr (fun g hg h0 => by
        have hgT : g ∈ tri0 := (mem_tri0 g).2 ⟨hg, h0⟩
        rw [extS_of_mem_gen b hgT]) f
    rw [hcongr, ← hcone f, hcol, extS_of_mem_gen c hf]
  have hinj : Set.InjOn Φ ↑(tri0.pi (fun _ => range 2)) := by
    intro b hb b' hb' h
    funext f hf
    have hfT := (mem_tri0 f).1 hf
    have e : ∀ b'' : ∀ f ∈ tri0, ℕ, coneCol (Lightlike.PR.extS tri0 b'') f = b'' f hf := by
      intro b''
      unfold coneCol triCol
      rw [ite_eq_left hfT.1, ite_eq_left hfT.2]
      exact extS_of_mem_gen b'' hf
    have := congrFun (congrFun h f) ((hCSm f).2 (Or.inl hfT.1))
    simp only [hΦ] at this
    rw [e b, e b'] at this
    exact this
  have himg : (tri0.pi (fun _ => range 2)).image Φ ⊆ CS.pi (fun _ => range 2) := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    exact hmemΦ b hb
  rw [← Finset.sum_subset himg (fun c hc hn => by
    by_contra hne
    exact hn (hsupp c hc hne))]
  rw [Finset.sum_image hinj]
  simp only [hK2]
  exact sphere_cone_sum_four

/-- **The Crane–Yetter sum over `{0, 1}` at `q = e^{iπ/4}` of `∂Δ⁵` is `3⁻⁹ · 7835/4`.** The colours are those of level
`r = 3`, every weight is at `q = e^{iπ/4}`, and the normalisation is `N = 1 + [2]² = 3` (`craneYetterFourLow`). -/
theorem craneYetterFourLow_sphere6 :
    craneYetterFourLow sphere6 (relSign univ) = (3 : ℂ) ^ (-9 : ℤ) * (7835 / 4) := by
  unfold craneYetterFourLow
  rw [sphere_sum_four, n_faces]

end Lightlike.TV
