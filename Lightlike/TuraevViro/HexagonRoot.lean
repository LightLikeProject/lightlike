import Lightlike.TuraevViro.QSixJHexLimit
import Lightlike.TuraevViro.CraneYetter

/-!
# The all-spin hexagon at the root of unity in the Crane–Yetter normalisation

At `q = e^{iπ/r}` the Kauffman–Lins nets of the Temperley–Lieb model are the nets of the Crane–Yetter vertex:
`tetKL_root` (the tetrahedral net is `tlTet`, faces relabelled), `thetaKL_root`, `deltaKL_root`, hence
`klCoef_root` (`klCoef = tlTet · tlDelta / (tlTheta tlTheta)` for indices within the level; `klRoot` is this
coefficient). With `hexagon_root` this gives `hexagon_tl`: the all-spin hexagon with the braiding eigenvalues `Rbr`,
summed over the middle channels within the level.
-/

open Complex Finset Lightlike.Pentagon

namespace Lightlike.TV

open Lightlike.TemperleyLieb

lemma qfac_qE_root_eq (r n : ℕ) : qfac (qE (Real.pi / r)) n = (qfact r n : ℂ) := by
  rw [qfac_qE, qfG_root]

lemma qb_qE_root_eq (r n : ℕ) : qb (qE (Real.pi / r)) n = (qnum r n : ℂ) := by
  rw [qb_qE, qnG_root]

/-- **The tetrahedral net at the root of unity** is the net `tlTet` of the Crane–Yetter vertex (faces relabelled). -/
theorem tetKL_root {r A B E C D F : ℕ}
    (h : qAdm r A D E ∧ qAdm r B C E ∧ qAdm r A B F ∧ qAdm r C D F) :
    tetKL (qE (Real.pi / r)) A D C B E F = (tlTet r A B E C D F : ℂ) := by
  simp only [tetKL, tetPre, tetTerm, tlTet, if_pos h, qfac_qE_root_eq]
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show E + C + B = B + C + E by ring, show D + C + F = C + D + F by ring, show A + F + B = A + B + F by ring,
    show D + B + E + F = B + D + E + F by ring, show A + D + C + B = A + B + C + D by ring,
    max_comm ((C + D + F) / 2) ((A + B + F) / 2), ← min_assoc]
  push_cast
  congr 1
  · ring
  · refine sum_congr rfl fun z _ => ?_
    ring

/-- The theta net at the root of unity is `tlTheta`, for a triad within the level. -/
theorem thetaKL_root {r a b c : ℕ} (h : qAdm r a b c) :
    thetaKL (qE (Real.pi / r)) a b c = (tlTheta r a b c : ℂ) := by
  have ht := h.1
  have e1 : (a + b + c) / 2 - c = (a + b - c) / 2 := by unfold Tri at ht; omega
  have e2 : (a + b + c) / 2 - a = (b + c - a) / 2 := by unfold Tri at ht; omega
  have e3 : (a + b + c) / 2 - b = (a + c - b) / 2 := by unfold Tri at ht; omega
  simp only [thetaKL, tlTheta, if_pos h, e1, e2, e3, qfac_qE_root_eq]
  push_cast
  ring

/-- The loop value at the root of unity is `tlDelta`. -/
theorem deltaKL_root (r n : ℕ) : deltaKL (qE (Real.pi / r)) n = (tlDelta r n : ℂ) := by
  simp only [deltaKL, tlDelta, qb_qE_root_eq]
  push_cast
  ring

lemma qAdm_perm_132 {r a b c : ℕ} (h : qAdm r a b c) : qAdm r a c b := by
  unfold qAdm Tri at *; omega

lemma qAdm_perm_312 {r a b c : ℕ} (h : qAdm r a b c) : qAdm r c a b := by
  unfold qAdm Tri at *; omega

lemma qAdm_perm_321 {r a b c : ℕ} (h : qAdm r a b c) : qAdm r c b a := by
  unfold qAdm Tri at *; omega

/-- **The Kauffman–Lins coefficient at the root of unity** in the Crane–Yetter normalisation: for indices with all
four triads within the level, `klCoef = tlTet · tlDelta_i / (tlTheta(a,b,i) tlTheta(i,c,D))`. -/
theorem klCoef_root {r a b c e d f d' : ℕ} (hA : KLAdm a b c e d f d')
    (h1 : qAdm r a b (a + b - 2 * e)) (h2 : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (h3 : qAdm r b c (b + c - 2 * f)) (h4 : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    klCoef (qE (Real.pi / r)) a b c e d f d' =
      ((tlTet r a (a + b - 2 * e + c - 2 * d) (a + b - 2 * e) c b (b + c - 2 * f) *
        tlDelta r (a + b - 2 * e) /
        (tlTheta r a b (a + b - 2 * e) * tlTheta r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d)) : ℝ) : ℂ) := by
  unfold klCoef
  rw [if_pos hA, tetKL_root ⟨h1, qAdm_perm_321 h2, qAdm_perm_132 h4, qAdm_symm12 h3⟩, deltaKL_root,
    thetaKL_root h1, thetaKL_root h2]
  push_cast
  ring

/-- The recoupling coefficient in the Crane–Yetter normalisation (`0` on non-admissible indices). -/
noncomputable def klRoot (r a b c e d f d' : ℕ) : ℝ :=
  if KLAdm a b c e d f d' then
    tlTet r a (a + b - 2 * e + c - 2 * d) (a + b - 2 * e) c b (b + c - 2 * f) * tlDelta r (a + b - 2 * e) /
      (tlTheta r a b (a + b - 2 * e) * tlTheta r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
  else 0

theorem klCoef_root_eq_klRoot {r a b c e d f d' : ℕ}
    (h1 : qAdm r a b (a + b - 2 * e)) (h2 : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (h3 : qAdm r b c (b + c - 2 * f)) (h4 : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    klCoef (qE (Real.pi / r)) a b c e d f d' = (klRoot r a b c e d f d' : ℂ) := by
  by_cases hA : KLAdm a b c e d f d'
  · rw [klCoef_root hA h1 h2 h3 h4, klRoot, if_pos hA]
  · rw [klCoef_eq_zero_of_not hA, klRoot, if_neg hA, ofReal_zero]

/-- **The all-spin hexagon at the root of unity in the Crane–Yetter normalisation**:
`Σ_{e,d} K(x,y,c; e,d; f,g) R^{X c}_D K(c,x,y; h,l; e,d) = R^{y c}_Y R^{x c}_Z K(x,c,y; h,l; f,g)` over the middle
channels within the level, with `K = tlTet · tlDelta / (tlTheta tlTheta)` and the braiding eigenvalues `Rbr`. -/
theorem hexagon_tl {r : ℕ} (hr : 2 ≤ r) {x y c f g h l : ℕ} (hxy : 1 ≤ x + y) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f)
    (hhc : h ≤ c) (hhx : h ≤ x) (hlZ : l ≤ c + x - 2 * h) (hly : l ≤ y)
    (hDl : x + c - 2 * h + y - 2 * l = x + (y + c - 2 * f) - 2 * g)
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g)) :
    ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
      (if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then
        (klRoot r x y c e d f g : ℂ) * Rbr r (x + y - 2 * e) c (x + (y + c - 2 * f) - 2 * g) *
          (klRoot r c x y h l e d : ℂ) else 0) =
      Rbr r y c (y + c - 2 * f) * Rbr r x c (x + c - 2 * h) * (klRoot r x c y h l f g : ℂ) := by
  have hR := hexagon_root hr hxy hxc hfy hfc hgx hgY hhc hhx hlZ hly hDl hY hD1 hZ hD2
  rw [twistEig_root hr hfy hfc, twistEig_root hr hhx hhc,
    klCoef_root_eq_klRoot hZ (by rw [hDl]; exact hD2) (by rw [add_comm c y]; exact qAdm_symm12 hY)
      (by rw [add_comm c y, hDl]; exact hD1)] at hR
  rw [← hR]
  refine sum_congr rfl fun e he => sum_congr rfl fun d hd => ?_
  have hd' := mem_range.mp hd
  by_cases hin : InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d
  · rw [if_pos hin]
    obtain ⟨i1, i2, i3⟩ := hin
    rw [← i3] at hD1 hD2 hDl i2
    have hdX : d ≤ x + y - 2 * e := by
      have := i2.1; clear * - this hd'; unfold Tri at this; omega
    have hZ' : qAdm r c x (c + x - 2 * h) := by rw [add_comm c x]; exact qAdm_symm12 hZ
    have hDl' : c + x - 2 * h + y - 2 * l = x + y - 2 * e + c - 2 * d := by rw [add_comm c x]; exact hDl
    unfold hexTerm
    rw [twistEig_root hr hdX (by omega), klCoef_root_eq_klRoot i1 i2 hY hD1,
      klCoef_root_eq_klRoot hZ' (by rw [hDl', add_comm c x]; exact hD2) i1
        (by rw [hDl']; exact qAdm_symm12 i2), i3]
  · rw [if_neg hin]
    unfold hexTerm
    by_cases hA : KLAdm x y c e d f g
    · have hA' := hA
      simp only [KLAdm, le_min_iff] at hA'
      obtain ⟨⟨he1, he2⟩, ⟨hd1, hd2⟩, -, -, hAe⟩ := hA'
      have hup : r ≤ (x + y + (x + y - 2 * e)) / 2 + 1 ∨
          r ≤ ((x + y - 2 * e) + c + (x + y - 2 * e + c - 2 * d)) / 2 + 1 := by
        by_contra hc
        push_neg at hc
        apply hin
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hAe⟩ <;> try rw [← hAe]
        · clear * - he1 he2; unfold Tri; omega
        · clear * - hc he1 he2; omega
        · clear * - hd1 hd2; unfold Tri; omega
        · clear * - hc hd1 hd2; omega
      rw [klCoef_root_eq_zero hr hup, zero_mul, zero_mul]
    · rw [klCoef_eq_zero_of_not hA, zero_mul, zero_mul]

end Lightlike.TV
