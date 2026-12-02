import Lightlike.TuraevViro.MidBandRect

/-!
# The rectangular mid-band identity for every band width

`closedVal_mid_band_eq_mtr_rect` turns a closed word with a word `Z` in a band between legs of widths `n` and `m` into
a trace on the band, for `n, m ≥ 1`. The proof only uses that the band together with the strands before it is not
empty on either side (`closedVal_mid_band_eq_mtr_rect'`), and when it is empty on one side (no strands before the band
and `n = 0` or `m = 0`) the identity is a cyclicity and a partial trace alone. So it holds for every width
(`closedVal_mid_band_eq_mtr_rect_gen`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The rectangular mid-band identity when the band with the strands before it is not empty on either side. -/
theorem closedVal_mid_band_eq_mtr_rect' (a : kˣ) {s n m t : ℕ} (hsn : 1 ≤ s + n) (hsm : 1 ≤ s + m)
    {T B Z : Module.End k (ModelSpace k)} (hT : IsTLWord (a ^ 2) (s + m + t) 0 T)
    (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) (hZ : IsTLWord (a ^ 2) n m Z) :
    closedVal (T * sh s Z * B) = mtr (a ^ 2) n (midBandOpRect a s n m t T B * Z) := by
  set q := a ^ 2 with hq
  have hZs : IsTLWord q (s + n + t) (s + m + t) (sh s Z) := ((hZ.sh s).widen t).cast_counts (by omega) (by omega)
  have e1 : closedVal (T * sh s Z * B) = mtr q 0 (T * sh s Z * B) := by simp [mtr, nestCap, nestCup]
  rw [e1, mtr_mul_comm_word q (hT.mul hZs) hB, mtr_add_nest q (s + n) t]
  have hZs' : IsTLWord q (s + n) (s + m) (sh s Z) := (hZ.sh s).cast_counts (by omega) (by omega)
  have hcup : sh s Z * nestCup q (s + n) t = nestCup q (s + m) t * sh s Z := by
    rw [show (nestCup q (s + n) t : Module.End k (ModelSpace k)) = sh (s + n) (nestCup q 0 t) by
        rw [sh_nestCup, zero_add],
      show (nestCup q (s + m) t : Module.End k (ModelSpace k)) = sh (s + m) (nestCup q 0 t) by
        rw [sh_nestCup, zero_add]]
    exact hZs'.comm_sh _
  have e2 : nestCap q (s + n) t * (B * (T * sh s Z)) * nestCup q (s + n) t =
      nestCap q (s + n) t * (B * T) * nestCup q (s + m) t * sh s Z := by
    simp only [mul_assoc]
    rw [hcup]
  rw [e2, sh_word_eq_bundleX_conj a s hZ]
  set Y := nestCap q (s + n) t * (B * T) * nestCup q (s + m) t with hY
  have hYw : IsTLWord q (s + m) (s + n) Y := by
    have hu1 := isTLWord_nestCup (k := k) q (l := s + m) (m := s + m) le_rfl t
    have hc1 := isTLWord_nestCap (k := k) q (l := s + n) (m := s + n) le_rfl t
    have hBT := (hB.mul hT).widen t
    exact (hc1.mul (hBT.cast_counts (by omega) (by omega))).mul hu1
  have hβ : bundleX (a : k) (eA a) 0 s n ∈ CSub q (s + n - 1) := bundleX_eA_mem a (a : k) 0 s n (by omega)
  have hβ'w : IsTLWord q (s + m) (s + m) (bundleX ((a : k)⁻¹) (eA a) 0 m s) :=
    isTLWord_of_mem (bundleX_eA_mem a ((a : k)⁻¹) 0 m s (by omega))
  have hZw : IsTLWord q (s + n) (s + m) Z := (hZ.widen s).cast_counts (by omega) (by omega)
  have hX : Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z ∈ CSub q (s + n - 1) :=
    ((hYw.mul hβ'w).mul hZw).mem_CSub
  rw [show Y * (bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n) =
      Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n by simp only [mul_assoc],
    mtr_mul_comm q (by omega) hX hβ]
  have e3 := mtr_add_nest q n s (bundleX (a : k) (eA a) 0 s n * (Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z))
  rw [add_comm n s] at e3
  rw [e3]
  congr 1
  have hcz : Z * nestCup q n s = nestCup q m s * Z := by
    rw [show (nestCup q n s : Module.End k (ModelSpace k)) = sh n (nestCup q 0 s) by rw [sh_nestCup, zero_add],
      show (nestCup q m s : Module.End k (ModelSpace k)) = sh m (nestCup q 0 s) by rw [sh_nestCup, zero_add]]
    exact hZ.comm_sh _
  unfold midBandOpRect
  rw [← hq, ← hY]
  simp only [mul_assoc]
  rw [hcz]

/-- **The rectangular mid-band identity for every band width**: for words `T`, `B` above and below and a word `Z` in
the band, `⟨T · sh_s Z · B⟩ = tr_n (midBandOpRect · Z)`, with no condition on the widths. -/
theorem closedVal_mid_band_eq_mtr_rect_gen (a : kˣ) {s n m t : ℕ}
    {T B Z : Module.End k (ModelSpace k)} (hT : IsTLWord (a ^ 2) (s + m + t) 0 T)
    (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) (hZ : IsTLWord (a ^ 2) n m Z) :
    closedVal (T * sh s Z * B) = mtr (a ^ 2) n (midBandOpRect a s n m t T B * Z) := by
  by_cases h : 1 ≤ s + n ∧ 1 ≤ s + m
  · exact closedVal_mid_band_eq_mtr_rect' a h.1 h.2 hT hB hZ
  set q := a ^ 2 with hq
  have hs : s = 0 := by omega
  subst hs
  rcases (show n = 0 ∨ m = 0 by omega) with hn | hm
  · subst hn
    have hTZ : IsTLWord q t 0 (T * Z) := hT.mul (((hZ.widen t)).cast_counts (by omega) (by omega))
    have hcz : Z * nestCup q 0 t = nestCup q m t * Z := by
      have := hZ.comm_sh (nestCup q 0 t)
      rwa [sh_zero_left, sh_nestCup, zero_add] at this
    have e1 : closedVal (T * sh 0 Z * B) = mtr q 0 (T * Z * B) := by simp [mtr, nestCap, nestCup, sh_zero_left]
    rw [e1, mtr_mul_comm_word q hTZ (hB.cast_counts rfl (by omega))]
    unfold midBandOpRect mtr
    simp only [nestCap, nestCup, bundleX, one_mul, mul_one, mul_assoc]
    rw [hcz]
    simp only [zero_add, hq]
  · subst hm
    have hTZ : IsTLWord q (n + t) 0 (T * sh 0 Z) :=
      hT.mul ((((hZ.sh 0).widen t)).cast_counts (by omega) (by omega))
    have hcz : Z * nestCup q n t = nestCup q 0 t * Z := by
      have := hZ.comm_sh (nestCup q 0 t)
      rwa [sh_nestCup, sh_nestCup, zero_add, zero_add] at this
    have e1 : closedVal (T * sh 0 Z * B) = mtr q 0 (T * sh 0 Z * B) := by simp [mtr, nestCap, nestCup]
    rw [e1, mtr_mul_comm_word q hTZ (hB.cast_counts rfl (by omega)), mtr_add_nest q n t, sh_zero_left]
    unfold midBandOpRect
    simp only [nestCap, nestCup, bundleX_zero_block_gen, bundleX, one_mul, mul_one, mul_assoc]
    rw [hcz]
    simp only [zero_add, hq]

end Lightlike.TemperleyLieb
