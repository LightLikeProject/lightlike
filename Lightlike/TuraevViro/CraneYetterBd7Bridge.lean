import Mathlib
import Lightlike.TuraevViro.CraneYetterSubFourBridge
import Lightlike.TuraevViro.CraneYetterBd7Flat

/-!
# The weights of the cone colourings of `∂Δ⁵` on `Fin 7` as integer functions of a code

As `CraneYetterSubFourBridge` for `bd7`: the weight at `q = e^{iπ/4}` of the cone colouring `coneColB (gamB n)` of
`bd7` (orientation `relSign {0, …, 5}`) is `flatSgBB n · √2^{flatNBB n} · ζ^{flatBB n}` (`weight_bd7_vec`), provided the
kernel-checkable test `flatOKBB n` holds.
-/

open Finset Lightlike.FourD

noncomputable section

namespace Lightlike.TV

/-- The sign of the weight of the cone colouring of the code `n`. -/
def flatSgB (n : ℕ) : ℤ :=
  ((triColsFB n).map fun c => (-1 : ℤ) ^ c).prod * ((tetDataFB n).map fun d => (-1 : ℤ) ^ (tetNz d).natAbs).prod *
    ((simpDataFB n).map fun d => vtx4Sg d.1).prod

/-- The power of `√2` of the weight of the cone colouring of the code `n`. -/
def flatNB (n : ℕ) : ℤ :=
  ((triColsFB n).map fun c : ℕ => (c : ℤ)).sum + ((tetDataFB n).map tetNz).sum +
    ((simpDataFB n).map fun d => (vtx4A d.1 : ℤ)).sum

/-- The power of `ζ` of the weight of the cone colouring of the code `n`. -/
def flatBB (n : ℕ) : ℕ := ((simpDataFB n).map fun d => d.2 * vtx4B d.1).sum

/-- The kernel test of a code: the theta parities of its cone colouring and `flatNB n ≥ -10`. -/
def flatOKB (n : ℕ) : Bool :=
  (tetDataFB n).all (fun d => (d.1 + d.2.1 + d.2.2.2.1) % 2 == 0 && (d.1 + d.2.2.1 + d.2.2.2.2) % 2 == 0) &&
    decide (-10 ≤ flatNB n)

/-- The coefficient vector of `2⁵ ×` the weight of the cone colouring of the code `n`. -/
def flatVecB (n : ℕ) : Fin 16 → ℤ := zvMono (flatSgB n) (flatNB n + 10).toNat (flatBB n)

/-! ### From the complex to the lists -/

lemma tetN_bd7 (col : Finset (Fin 7) → ℕ) {t : Finset (Fin 7)} (ht : t ∈ bd7.tets) : tetN col t = tetN7 col t := by
  have h4 : #t = 4 := bd7.card_of_mem_faces ht
  unfold tetN tetE tetN7
  rw [dite_eq_left h4, dite_eq_left h4]
  simp only [oef_bd7_tet ht h4]
  rfl

lemma simpBits_bd7 (col : Finset (Fin 7) → ℕ) {s : Finset (Fin 7)} (hs : s ∈ bd7.simps) :
    simpBits col s = bits7 col s := by
  have h5 : #s = 5 := bd7.card_eq s hs
  have e : ∀ F : Finset (Fin 5), F.map (s.orderEmbOfFin h5).toEmbedding = (F.image Fin.val).image (sel7 s) := by
    intro F
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => oef_bd7_simp hs h5 i
  unfold simpBits bits7
  rw [dite_eq_left h5]
  simp only [e]
  rfl

lemma wSign_bd7 (col : Finset (Fin 7) → ℕ) : wSign bd7 col = bdSg7 col := by
  unfold wSign bdSg7
  have h1 : ∏ t ∈ bd7.tets, (-1 : ℤ) ^ (tetN col t).natAbs = ∏ t ∈ bd7.tets, (-1 : ℤ) ^ (tetN7 col t).natAbs :=
    Finset.prod_congr rfl fun t ht => by rw [tetN_bd7 col ht]
  have h2 : ∏ s ∈ bd7.simps, vtx4Sg (simpBits col s) = ∏ s ∈ bd7.simps, vtx4Sg (bits7 col s) :=
    Finset.prod_congr rfl fun s hs => by rw [simpBits_bd7 col hs]
  rw [h1, h2]

lemma wN_bd7 (col : Finset (Fin 7) → ℕ) : wN bd7 col = bdN7 col := by
  unfold wN bdN7
  have h1 : ∑ t ∈ bd7.tets, tetN col t = ∑ t ∈ bd7.tets, tetN7 col t :=
    Finset.sum_congr rfl fun t ht => tetN_bd7 col ht
  have h2 : ∑ s ∈ bd7.simps, (vtx4A (simpBits col s) : ℤ) = ∑ s ∈ bd7.simps, (vtx4A (bits7 col s) : ℤ) :=
    Finset.sum_congr rfl fun s hs => by rw [simpBits_bd7 col hs]
  rw [h1, h2]

lemma wB_bd7 (col : Finset (Fin 7) → ℕ) : wB bd7 (relSign S6in7) col = bdB7 col := by
  unfold wB bdB7
  exact Finset.sum_congr rfl fun s hs => by rw [simpBits_bd7 col hs]

/-! ### From the lists to the code -/

lemma bdSg7_gamB (n : ℕ) : bdSg7 (coneColB (gamB n)) = flatSgB n := by
  unfold bdSg7 flatSgB
  rw [tris_bd7_eq.1, List.prod_toFinset _ tris_bd7_eq.2, tets_bd7_eq.1, List.prod_toFinset _ tets_bd7_eq.2,
    simps_bd7_eq.1, List.prod_toFinset _ simps_bd7_eq.2, ← trisMapB, ← tetsMapB, ← simpsMapB]
  simp only [List.map_map]
  rfl

lemma bdN7_gamB (n : ℕ) : bdN7 (coneColB (gamB n)) = flatNB n := by
  unfold bdN7 flatNB
  rw [tris_bd7_eq.1, List.sum_toFinset _ tris_bd7_eq.2, tets_bd7_eq.1, List.sum_toFinset _ tets_bd7_eq.2,
    simps_bd7_eq.1, List.sum_toFinset _ simps_bd7_eq.2, ← trisMapB, ← tetsMapB, ← simpsMapB]
  simp only [List.map_map]
  rfl

lemma bdB7_gamB (n : ℕ) : bdB7 (coneColB (gamB n)) = flatBB n := by
  unfold bdB7 flatBB
  rw [simps_bd7_eq.1, List.sum_toFinset _ simps_bd7_eq.2, ← simpsMapB]
  simp only [List.map_map]
  rfl

lemma flatOKBB_spec {n : ℕ} (h : flatOKB n = true) :
    ParCoordB7 (coneColB (gamB n)) ∧ -10 ≤ bdN7 (coneColB (gamB n)) := by
  unfold flatOKB at h
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at h
  refine ⟨fun t ht => ?_, by rw [bdN7_gamB]; exact h.2⟩
  have htL : t ∈ tetsLB := by rw [tets_bd7_eq.1, List.mem_toFinset] at ht; exact ht
  have := h.1 (tetTup7 (coneColB (gamB n)) t) (by rw [← tetsMapB]; exact List.mem_map_of_mem htL)
  simp only [tetTup7, Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-! ### The weight of a cone colouring -/

lemma coneColB_le {γ : Finset (Fin 7) → ℕ} (hγ : ∀ f, γ f ≤ 1) (f : Finset (Fin 7)) : coneColB γ f ≤ 1 := by
  unfold coneColB tetCol7
  split_ifs
  · exact triCol7_le hγ f
  · have := Nat.mod_lt (triCol7 γ (f.erase (sel7 f 0)) + triCol7 γ (f.erase (sel7 f 2))) (by norm_num : 0 < 2)
    omega
  · omega

lemma gamB_le (n : ℕ) (f : Finset (Fin 7)) : gamB n f ≤ 1 := by
  unfold gamB
  by_cases hf : f ∈ triB0
  · rw [extS_of_mem_gen _ hf]
    have := Nat.mod_lt (n / 2 ^ idxB f) (by norm_num : 0 < 2)
    show bt n (idxB f) ≤ 1
    unfold bt; omega
  · rw [extS_of_not_mem_gen _ hf]; omega

/-- **The weight of the cone colouring of a code** is `2⁻⁵` times the evaluation of its coefficient vector. -/
theorem weight_bd7_vec {n : ℕ} (h : flatOKB n = true) :
    craneYetterWeight 4 bd7 (relSign S6in7) (coneColB (gamB n)) = zvEval (flatVecB n) / 32 := by
  obtain ⟨hp, hn⟩ := flatOKBB_spec h
  have hc := coneColB_le (gamB_le n)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpar : TetParity bd7 (coneColB (gamB n)) := by
    intro t ht h4
    simp only [oef_bd7_tet ht h4]
    exact hp t ht
  rw [bdN7_gamB] at hn
  rw [craneYetterWeight_four_eq _ _ _ hc hpar, wSign_bd7, wN_bd7, wB_bd7, bdSg7_gamB, bdN7_gamB, bdB7_gamB,
    flatVecB, zvEval_mono]
  have e : ((Real.sqrt 2 : ℝ) : ℂ) ^ (flatNB n + 10).toNat = ((Real.sqrt 2 : ℝ) : ℂ) ^ flatNB n * 32 := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hs2]
    congr 1
    rw [show (10 : ℤ) = ((2 * 5 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, h2]
    norm_num
  rw [e]
  ring

end Lightlike.TV
