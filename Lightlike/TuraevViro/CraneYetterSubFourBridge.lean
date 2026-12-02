import Mathlib
import Lightlike.TuraevViro.CraneYetterSubFourFlat

/-!
# The weights of the cone colourings of the 1-5 subdivision as integer functions of a code

For the code `n` of a datum on the triangles through `0`, the weight at `q = e^{iπ/4}` of the cone colouring
`coneCol7 (gam7 n)` of `sub7` (orientation `o7`) is `flatSg n · √2^{flatN n} · ζ^{flatB n}`, with integer functions of
`n` built from the face colours of `CraneYetterSubFourFlat` (`weight_sub7_vec`), provided the kernel-checkable test
`flatOK n` holds (the theta parities and `flatN n ≥ -10`).
-/

open Finset Lightlike.FourD

noncomputable section

namespace Lightlike.TV

/-- `tetN` from the colours of a tetrahedron and of its four triangles. -/
def tetNz (d : ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (d.1 : ℤ) - thetaE4 d.1 d.2.1 d.2.2.2.1 - thetaE4 d.1 d.2.2.1 d.2.2.2.2

/-- The sign of the weight of the cone colouring of the code `n`. -/
def flatSg (n : ℕ) : ℤ :=
  ((triColsF n).map fun c => (-1 : ℤ) ^ c).prod * ((tetDataF n).map fun d => (-1 : ℤ) ^ (tetNz d).natAbs).prod *
    ((simpDataF n).map fun d => vtx4Sg d.1).prod

/-- The power of `√2` of the weight of the cone colouring of the code `n`. -/
def flatN (n : ℕ) : ℤ :=
  ((triColsF n).map fun c : ℕ => (c : ℤ)).sum + ((tetDataF n).map tetNz).sum +
    ((simpDataF n).map fun d => (vtx4A d.1 : ℤ)).sum

/-- The power of `ζ` of the weight of the cone colouring of the code `n`. -/
def flatB (n : ℕ) : ℕ := ((simpDataF n).map fun d => d.2 * vtx4B d.1).sum

/-- The kernel test of a code: the theta parities of its cone colouring and `flatN n ≥ -10`. -/
def flatOK (n : ℕ) : Bool :=
  (tetDataF n).all (fun d => (d.1 + d.2.1 + d.2.2.2.1) % 2 == 0 && (d.1 + d.2.2.1 + d.2.2.2.2) % 2 == 0) &&
    decide (-10 ≤ flatN n)

/-- The coefficient vector of `2⁵ ×` the weight of the cone colouring of the code `n`. -/
def flatVec (n : ℕ) : Fin 16 → ℤ := zvMono (flatSg n) (flatN n + 10).toNat (flatB n)

/-! ### From the complex to the lists -/

lemma tetN_sub7 (col : Finset (Fin 7) → ℕ) {t : Finset (Fin 7)} (ht : t ∈ sub7.tets) : tetN col t = tetN7 col t := by
  have h4 : #t = 4 := sub7.card_of_mem_faces ht
  unfold tetN tetE tetN7
  rw [dite_eq_left h4, dite_eq_left h4]
  simp only [oef_sub7_tet ht h4]
  rfl

lemma simpBits_sub7 (col : Finset (Fin 7) → ℕ) {s : Finset (Fin 7)} (hs : s ∈ sub7.simps) :
    simpBits col s = bits7 col s := by
  have h5 : #s = 5 := sub7.card_eq s hs
  have e : ∀ F : Finset (Fin 5), F.map (s.orderEmbOfFin h5).toEmbedding = (F.image Fin.val).image (sel7 s) := by
    intro F
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => oef_sub7_simp hs h5 i
  unfold simpBits bits7
  rw [dite_eq_left h5]
  simp only [e]
  rfl

lemma wSign_sub7 (col : Finset (Fin 7) → ℕ) : wSign sub7 col = subSg7 col := by
  unfold wSign subSg7
  have h1 : ∏ t ∈ sub7.tets, (-1 : ℤ) ^ (tetN col t).natAbs = ∏ t ∈ sub7.tets, (-1 : ℤ) ^ (tetN7 col t).natAbs :=
    Finset.prod_congr rfl fun t ht => by rw [tetN_sub7 col ht]
  have h2 : ∏ s ∈ sub7.simps, vtx4Sg (simpBits col s) = ∏ s ∈ sub7.simps, vtx4Sg (bits7 col s) :=
    Finset.prod_congr rfl fun s hs => by rw [simpBits_sub7 col hs]
  rw [h1, h2]

lemma wN_sub7 (col : Finset (Fin 7) → ℕ) : wN sub7 col = subN7 col := by
  unfold wN subN7
  have h1 : ∑ t ∈ sub7.tets, tetN col t = ∑ t ∈ sub7.tets, tetN7 col t :=
    Finset.sum_congr rfl fun t ht => tetN_sub7 col ht
  have h2 : ∑ s ∈ sub7.simps, (vtx4A (simpBits col s) : ℤ) = ∑ s ∈ sub7.simps, (vtx4A (bits7 col s) : ℤ) :=
    Finset.sum_congr rfl fun s hs => by rw [simpBits_sub7 col hs]
  rw [h1, h2]

lemma wB_sub7 (col : Finset (Fin 7) → ℕ) : wB sub7 o7 col = subB7 col := by
  unfold wB subB7
  exact Finset.sum_congr rfl fun s hs => by rw [simpBits_sub7 col hs]

/-! ### From the lists to the code -/

lemma subSg7_gam7 (n : ℕ) : subSg7 (coneCol7 (gam7 n)) = flatSg n := by
  unfold subSg7 flatSg
  rw [tris_sub7_eq.1, List.prod_toFinset _ tris_sub7_eq.2, tets_sub7_eq.1, List.prod_toFinset _ tets_sub7_eq.2,
    simps_sub7_eq.1, List.prod_toFinset _ simps_sub7_eq.2, ← trisMap7, ← tetsMap7, ← simpsMap7]
  simp only [List.map_map]
  rfl

lemma subN7_gam7 (n : ℕ) : subN7 (coneCol7 (gam7 n)) = flatN n := by
  unfold subN7 flatN
  rw [tris_sub7_eq.1, List.sum_toFinset _ tris_sub7_eq.2, tets_sub7_eq.1, List.sum_toFinset _ tets_sub7_eq.2,
    simps_sub7_eq.1, List.sum_toFinset _ simps_sub7_eq.2, ← trisMap7, ← tetsMap7, ← simpsMap7]
  simp only [List.map_map]
  rfl

lemma subB7_gam7 (n : ℕ) : subB7 (coneCol7 (gam7 n)) = flatB n := by
  unfold subB7 flatB
  rw [simps_sub7_eq.1, List.sum_toFinset _ simps_sub7_eq.2, ← simpsMap7]
  simp only [List.map_map]
  rfl

lemma flatOK_spec {n : ℕ} (h : flatOK n = true) :
    ParCoord7 (coneCol7 (gam7 n)) ∧ -10 ≤ subN7 (coneCol7 (gam7 n)) := by
  unfold flatOK at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at h
  refine ⟨fun t ht => ?_, by rw [subN7_gam7]; exact h.2⟩
  have htL : t ∈ tetsL7 := by rw [tets_sub7_eq.1, List.mem_toFinset] at ht; exact ht
  have := h.1 (tetTup7 (coneCol7 (gam7 n)) t) (by rw [← tetsMap7]; exact List.mem_map_of_mem htL)
  simp only [tetTup7, Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-! ### The weight of a cone colouring -/

lemma triCol7_le {γ : Finset (Fin 7) → ℕ} (hγ : ∀ f, γ f ≤ 1) (f : Finset (Fin 7)) : triCol7 γ f ≤ 1 := by
  unfold triCol7
  split_ifs
  · exact hγ f
  · have := Nat.mod_lt (∑ x ∈ f, γ (insert 0 (f.erase x))) (by norm_num : 0 < 2); omega

lemma coneCol7_le {γ : Finset (Fin 7) → ℕ} (hγ : ∀ f, γ f ≤ 1) (f : Finset (Fin 7)) : coneCol7 γ f ≤ 1 := by
  unfold coneCol7 tetCol7
  split_ifs
  · exact triCol7_le hγ f
  · have := Nat.mod_lt (triCol7 γ (f.erase (sel7 f 0)) + triCol7 γ (f.erase (sel7 f 2))) (by norm_num : 0 < 2)
    omega
  · omega

lemma gam7_le (n : ℕ) (f : Finset (Fin 7)) : gam7 n f ≤ 1 := by
  unfold gam7
  by_cases hf : f ∈ tri07
  · rw [extS_of_mem_gen _ hf]
    have := Nat.mod_lt (n / 2 ^ idx7 f) (by norm_num : 0 < 2)
    show bt n (idx7 f) ≤ 1
    unfold bt; omega
  · rw [extS_of_not_mem_gen _ hf]; omega

/-- **The weight of the cone colouring of a code** is `2⁻⁵` times the evaluation of its coefficient vector. -/
theorem weight_sub7_vec {n : ℕ} (h : flatOK n = true) :
    craneYetterWeight 4 sub7 o7 (coneCol7 (gam7 n)) = zvEval (flatVec n) / 32 := by
  obtain ⟨hp, hn⟩ := flatOK_spec h
  have hc := coneCol7_le (gam7_le n)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpar : TetParity sub7 (coneCol7 (gam7 n)) := by
    intro t ht h4
    simp only [oef_sub7_tet ht h4]
    exact hp t ht
  rw [subN7_gam7] at hn
  rw [craneYetterWeight_four_eq _ _ _ hc hpar, wSign_sub7, wN_sub7, wB_sub7, subSg7_gam7, subN7_gam7, subB7_gam7,
    flatVec, zvEval_mono]
  have e : ((Real.sqrt 2 : ℝ) : ℂ) ^ (flatN n + 10).toNat = ((Real.sqrt 2 : ℝ) : ℂ) ^ flatN n * 32 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hs2]
    congr 1
    rw [show (10 : ℤ) = ((2 * 5 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, h2]
    norm_num
  rw [e]
  ring

end Lightlike.TV
