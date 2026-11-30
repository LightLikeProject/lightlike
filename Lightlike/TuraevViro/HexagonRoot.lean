import Lightlike.TuraevViro.QSixJHexLimit
import Lightlike.TuraevViro.CraneYetter
import Lightlike.TuraevViro.CraneYetterBridge
import Lightlike.TuraevViro.FMatrix

/-!
# The all-spin hexagon at the root of unity in the Crane–Yetter normalisation

At `q = e^{iπ/r}` the Kauffman–Lins nets of the Temperley–Lieb model are the nets of the Crane–Yetter vertex:
`tetKL_root` (the tetrahedral net is `tlTet`, faces relabelled), `thetaKL_root`, `deltaKL_root`, hence
`klCoef_root` (`klCoef = tlTet · tlDelta / (tlTheta tlTheta)` for indices within the level; `klRoot` is this
coefficient). With `hexagon_root` this gives `hexagon_tl`: the all-spin hexagon with the braiding eigenvalues `Rbr`,
summed over the middle channels within the level. Within the level `klRoot` is the F-matrix `fMat` up to the vertex gauge
`klGauge` (`klRoot_eq_fMat`, from `qSixJ_eq_tlTet`); the gauges multiply out along the hexagon (`klGauge_mul`), which
gives `hexagon_fMat`: the all-spin hexagon for `fMat` and `Rbr` at `q = e^{iπ/r}`.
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

lemma tlTheta_swap12 (r x y z : ℕ) : tlTheta r y x z = tlTheta r x y z := by
  unfold tlTheta
  have hq : qAdm r y x z ↔ qAdm r x y z := ⟨qAdm_symm12, qAdm_symm12⟩
  by_cases h : qAdm r x y z
  · have h' := h; unfold qAdm Tri at h'
    rw [if_pos (hq.mpr h), if_pos h, show y + x + z = x + y + z by ring, show (y + x - z) / 2 = (x + y - z) / 2 by omega]
    ring
  · rw [if_neg (fun h' => h (hq.mp h')), if_neg h]

lemma tlTheta_swap23 (r x y z : ℕ) : tlTheta r x z y = tlTheta r x y z := by
  unfold tlTheta
  have hq : qAdm r x z y ↔ qAdm r x y z := ⟨qAdm_perm_132, qAdm_perm_132⟩
  by_cases h : qAdm r x y z
  · have h' := h; unfold qAdm Tri at h'
    rw [if_pos (hq.mpr h), if_pos h, show x + z + y = x + y + z by ring, show (z + y - x) / 2 = (y + z - x) / 2 by omega]
    ring
  · rw [if_neg (fun h' => h (hq.mp h')), if_neg h]

lemma tlTheta_sign {r x y z : ℕ} (hr : 2 ≤ r) (h : qAdm r x y z) :
    tlTheta r x y z = (-1) ^ ((x + y + z) / 2) * |tlTheta r x y z| := by
  have h' := h
  unfold qAdm Tri at h'
  rw [tlTheta_abs hr h]
  unfold tlTheta
  rw [if_pos h, show (x + y - z) / 2 = (x + y + z) / 2 - z by omega, show (y + z - x) / 2 = (x + y + z) / 2 - x by omega,
    show (x + z - y) / 2 = (x + y + z) / 2 - y by omega]
  ring

lemma tlTheta_abs_pos {r x y z : ℕ} (hr : 2 ≤ r) (h : qAdm r x y z) : 0 < |tlTheta r x y z| := by
  have h' := h
  unfold qAdm Tri at h'
  rw [tlTheta_abs hr h]
  have p : ∀ n, n < r → 0 < qfact r n := fun n hn => qfact_pos hr hn
  exact div_pos (mul_pos (p _ (by omega)) (mul_pos (mul_pos (p _ (by omega)) (p _ (by omega))) (p _ (by omega))))
    (mul_pos (mul_pos (p _ (by omega)) (p _ (by omega))) (p _ (by omega)))

lemma neg_one_pow_inv' (n : ℕ) : ((-1 : ℝ) ^ n)⁻¹ = (-1) ^ n := by
  rw [← inv_pow, inv_neg, inv_one]

lemma klRoot_gauge_alg {qS ti tj t1 t2 t3 t4 : ℝ} (σ εi ε1 ε2 : ℝ) (hσ : σ * σ = 1) (h1 : ε1⁻¹ = ε1) (h2 : ε2⁻¹ = ε2)
    (hi : ti ≠ 0) (hj : tj ≠ 0) (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) :
    qS * (t1 * t2 * t3 * t4) * (εi * ti ^ 2) / ((ε1 * t1 ^ 2) * (ε2 * t2 ^ 2)) =
      (σ * (ti * tj) * qS) * (σ * (εi * (ε1 * ε2))) * (ti / (t1 * t2)) * ((t3 * t4) / tj) := by
  rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, h1, h2]
  have : (σ * (ti * tj) * qS) * (σ * (εi * (ε1 * ε2))) * (ti / (t1 * t2)) * ((t3 * t4) / tj) =
      (σ * σ) * (qS * (t1 * t2 * t3 * t4) * (εi * ti ^ 2) * (ε1 * (t1 ^ 2)⁻¹ * (ε2 * (t2 ^ 2)⁻¹))) := by
    field_simp
  rw [this, hσ, one_mul]

/-- The vertex gauge relating the two normalisations. -/
noncomputable def klGauge (r a b c i j D : ℕ) : ℝ :=
  ((-1) ^ ((a + b + c + D) / 2) * ((-1) ^ i * ((-1) ^ ((a + b + i) / 2) * (-1) ^ ((i + c + D) / 2)))) *
    (√(qnum r (i + 1)) / (√|tlTheta r a b i| * √|tlTheta r i c D|)) *
    ((√|tlTheta r b c j| * √|tlTheta r a j D|) / √(qnum r (j + 1)))

/-- **The Crane–Yetter coefficient is a gauge transform of the F-matrix** within the level. -/
theorem klRoot_eq_fMat {r a b c e d f g : ℕ} (hr : 2 ≤ r) (hA : KLAdm a b c e d f g)
    (h1 : qAdm r a b (a + b - 2 * e)) (h2 : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (h3 : qAdm r b c (b + c - 2 * f)) (h4 : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    klRoot r a b c e d f g = fMat r a b c (a + b - 2 * e + c - 2 * d) (a + b - 2 * e) (b + c - 2 * f) *
      klGauge r a b c (a + b - 2 * e) (b + c - 2 * f) (a + b - 2 * e + c - 2 * d) := by
  set i := a + b - 2 * e with hi
  set D := a + b - 2 * e + c - 2 * d with hD
  set j := b + c - 2 * f with hj
  have hb := qSixJ_eq_tlTet hr a D i c b j
  rw [(tlTheta_swap23 r D i c).trans ((tlTheta_swap12 r i D c).trans (tlTheta_swap23 r i c D)),
    tlTheta_swap23 r a j D, tlTheta_swap12 r b c j] at hb
  have p1 := tlTheta_abs_pos hr h1
  have p2 := tlTheta_abs_pos hr h2
  have p3 := tlTheta_abs_pos hr h3
  have p4 := tlTheta_abs_pos hr h4
  have hsq : √|tlTheta r a b i * tlTheta r i c D * tlTheta r a j D * tlTheta r b c j| =
      √|tlTheta r a b i| * √|tlTheta r i c D| * √|tlTheta r b c j| * √|tlTheta r a j D| := by
    rw [abs_mul, abs_mul, abs_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    ring
  have hi1 : 0 < qnum r (i + 1) := qnum_pos hr (by omega) (by have := qAdm_half h1; unfold qAdm Tri at h1; omega)
  have hj1 : 0 < qnum r (j + 1) := qnum_pos hr (by omega) (by have := qAdm_half h3; unfold qAdm Tri at h3; omega)
  unfold klRoot klGauge fMat
  rw [if_pos hA]
  set t1 := √|tlTheta r a b i|
  set t2 := √|tlTheta r i c D|
  set t3 := √|tlTheta r b c j|
  set t4 := √|tlTheta r a j D|
  have ht1 : t1 ≠ 0 := (Real.sqrt_pos.mpr p1).ne'
  have ht2 : t2 ≠ 0 := (Real.sqrt_pos.mpr p2).ne'
  have hT : tlTet r a D i c b j = qSixJ r a b i c D j * (t1 * t2 * t3 * t4) := by
    rw [hb, ← hsq, div_mul_cancel₀]
    rw [hsq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht1 ht2) (Real.sqrt_pos.mpr p3).ne') (Real.sqrt_pos.mpr p4).ne'
  have e1 : tlTheta r a b i = (-1) ^ ((a + b + i) / 2) * t1 ^ 2 := by
    rw [Real.sq_sqrt (abs_nonneg _)]; exact tlTheta_sign hr h1
  have e2 : tlTheta r i c D = (-1) ^ ((i + c + D) / 2) * t2 ^ 2 := by
    rw [Real.sq_sqrt (abs_nonneg _)]; exact tlTheta_sign hr h2
  have eΔ : tlDelta r i = (-1) ^ i * √(qnum r (i + 1)) ^ 2 := by
    rw [Real.sq_sqrt hi1.le]; rfl
  rw [hT, e1, e2, eΔ, Real.sqrt_mul hi1.le]
  refine (klRoot_gauge_alg ((-1) ^ ((a + b + c + D) / 2)) ((-1) ^ i) ((-1) ^ ((a + b + i) / 2))
    ((-1) ^ ((i + c + D) / 2)) (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (neg_one_pow_inv' _) (neg_one_pow_inv' _) (Real.sqrt_pos.mpr hi1).ne' (Real.sqrt_pos.mpr hj1).ne' ht1 ht2).trans ?_
  ring

/-- The gauges of the two coefficients of a hexagon summand multiply to the gauge of the right side. -/
theorem klGauge_mul {r x y c X Y Z D : ℕ} (hr : 2 ≤ r) (hX : qAdm r x y X) (hXD : qAdm r X c D) :
    klGauge r x y c X Y D * klGauge r c x y Z X D = klGauge r x c y Z Y D := by
  have t1 := hX.1; have t2 := hXD.1
  have hb := hX.2
  have hs : (-1 : ℝ) ^ ((x + y + c + D) / 2) * ((-1) ^ X * ((-1) ^ ((x + y + X) / 2) * (-1) ^ ((X + c + D) / 2))) = 1 := by
    simp only [← pow_add]
    unfold Tri at t1 t2
    exact Even.neg_one_pow ⟨(x + y + X) / 2 + (X + c + D) / 2, by omega⟩
  have q1 := tlTheta_abs_pos hr hX
  have q2 := tlTheta_abs_pos hr hXD
  have qX : 0 < qnum r (X + 1) := qnum_pos hr (by omega) (by unfold Tri at t1; omega)
  have n1 := (Real.sqrt_pos.mpr q1).ne'
  have n2 := (Real.sqrt_pos.mpr q2).ne'
  have nX := (Real.sqrt_pos.mpr qX).ne'
  unfold klGauge
  rw [hs, tlTheta_swap12 r c X D, tlTheta_swap12 r c x Z, tlTheta_swap12 r c y Y,
    show c + x + y + D = x + c + y + D by ring, show c + x + Z = x + c + Z by ring]
  rw [tlTheta_swap12 r c X D] at n2
  field_simp

lemma klGauge_ne_zero {r a b c i j D : ℕ} (hr : 2 ≤ r) (h1 : qAdm r a b i) (h2 : qAdm r i c D) (h3 : qAdm r b c j)
    (h4 : qAdm r a j D) : klGauge r a b c i j D ≠ 0 := by
  have hi : 0 < qnum r (i + 1) := qnum_pos hr (by omega) (by have := h1.2; have t := h1.1; unfold Tri at t; omega)
  have hj : 0 < qnum r (j + 1) := qnum_pos hr (by omega) (by have := h3.2; have t := h3.1; unfold Tri at t; omega)
  unfold klGauge
  have s1 : ∀ n : ℕ, (-1 : ℝ) ^ n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (s1 _) (mul_ne_zero (s1 _) (mul_ne_zero (s1 _) (s1 _))))
    (div_ne_zero (Real.sqrt_pos.mpr hi).ne' (mul_ne_zero (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h1)).ne'
      (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h2)).ne')))
    (div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h3)).ne'
      (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h4)).ne') (Real.sqrt_pos.mpr hj).ne')

/-- **The all-spin hexagon at the root of unity for the F-matrix**: with `F^{abc}_d[e, f] = fMat r a b c d e f` and the
braiding eigenvalues `Rbr`, `Σ_X F^{xyc}_D[X, Y] R^{X c}_D F^{cxy}_D[Z, X] = R^{y c}_Y R^{x c}_Z F^{xcy}_D[Z, Y]` over the
middle channels `X = x + y - 2e` within the level (`InLevel`), at `q = e^{iπ/r}`, for external spins within the level. -/
theorem hexagon_fMat {r : ℕ} (hr : 2 ≤ r) {x y c f g h l : ℕ} (hxy : 1 ≤ x + y) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f)
    (hhc : h ≤ c) (hhx : h ≤ x) (hlZ : l ≤ c + x - 2 * h) (hly : l ≤ y)
    (hDl : x + c - 2 * h + y - 2 * l = x + (y + c - 2 * f) - 2 * g)
    (hY : qAdm r y c (y + c - 2 * f)) (hD1 : qAdm r x (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g))
    (hZ : qAdm r x c (x + c - 2 * h)) (hD2 : qAdm r (x + c - 2 * h) y (x + (y + c - 2 * f) - 2 * g)) :
    ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
      (if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then
        (fMat r x y c (x + (y + c - 2 * f) - 2 * g) (x + y - 2 * e) (y + c - 2 * f) : ℂ) *
          Rbr r (x + y - 2 * e) c (x + (y + c - 2 * f) - 2 * g) *
          (fMat r c x y (x + (y + c - 2 * f) - 2 * g) (x + c - 2 * h) (x + y - 2 * e) : ℂ) else 0) =
      Rbr r y c (y + c - 2 * f) * Rbr r x c (x + c - 2 * h) *
        (fMat r x c y (x + (y + c - 2 * f) - 2 * g) (x + c - 2 * h) (y + c - 2 * f) : ℂ) := by
  have hT := hexagon_tl hr hxy hxc hfy hfc hgx hgY hhc hhx hlZ hly hDl hY hD1 hZ hD2
  have hcy : c + y - 2 * f = y + c - 2 * f := by omega
  have hcx : c + x - 2 * h = x + c - 2 * h := by omega
  have hYc : qAdm r c y (y + c - 2 * f) := qAdm_symm12 hY
  have hZc : qAdm r c x (x + c - 2 * h) := qAdm_symm12 hZ
  have hD2' : qAdm r (x + c - 2 * h) y (x + c - 2 * h + y - 2 * l) := by rw [hDl]; exact hD2
  have hgR0 : ((klGauge r x c y (x + c - 2 * h) (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast klGauge_ne_zero hr hZ hD2 hYc hD1
  -- the right side
  have hA3 : KLAdm x c y h l f g := by
    simp only [KLAdm, le_min_iff]; omega
  have hR3 : klRoot r x c y h l f g = fMat r x c y (x + (y + c - 2 * f) - 2 * g) (x + c - 2 * h) (y + c - 2 * f) *
      klGauge r x c y (x + c - 2 * h) (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g) := by
    rw [klRoot_eq_fMat hr hA3 hZ hD2' (by rw [hcy]; exact hYc) (by rw [hcy, hDl]; exact hD1), hcy, hDl]
  rw [hR3] at hT
  -- the summands
  have hterm : ∀ e ∈ range (x + 1), ∀ d ∈ range (c + 1),
      (if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then
        (klRoot r x y c e d f g : ℂ) * Rbr r (x + y - 2 * e) c (x + (y + c - 2 * f) - 2 * g) *
          (klRoot r c x y h l e d : ℂ) else 0) =
      (if InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d then
        (fMat r x y c (x + (y + c - 2 * f) - 2 * g) (x + y - 2 * e) (y + c - 2 * f) : ℂ) *
          Rbr r (x + y - 2 * e) c (x + (y + c - 2 * f) - 2 * g) *
          (fMat r c x y (x + (y + c - 2 * f) - 2 * g) (x + c - 2 * h) (x + y - 2 * e) : ℂ) else 0) *
        ((klGauge r x c y (x + c - 2 * h) (y + c - 2 * f) (x + (y + c - 2 * f) - 2 * g) : ℝ) : ℂ) := by
    intro e he d hd
    have he' := mem_range.mp he; have hd' := mem_range.mp hd
    by_cases hin : InLevel r x y c (x + (y + c - 2 * f) - 2 * g) e d
    · rw [if_pos hin, if_pos hin]
      obtain ⟨i1, i2, i3⟩ := hin
      have tX := i1.1; have tD := i2.1
      have hA1 : KLAdm x y c e d f g := by
        simp only [KLAdm, le_min_iff]; unfold Tri at tX tD; omega
      have hA2 : KLAdm c x y h l e d := by
        simp only [KLAdm, le_min_iff]; unfold Tri at tX tD; omega
      have hcxD : c + x - 2 * h + y - 2 * l = x + y - 2 * e + c - 2 * d := by omega
      have i2' : qAdm r (x + y - 2 * e) c (x + y - 2 * e + c - 2 * d) := by rw [i3]; exact i2
      have hD1' : qAdm r x (y + c - 2 * f) (x + y - 2 * e + c - 2 * d) := by rw [i3]; exact hD1
      have hD2'' : qAdm r (c + x - 2 * h) y (c + x - 2 * h + y - 2 * l) := by rw [hcx]; exact hD2'
      rw [klRoot_eq_fMat hr hA1 i1 i2' hY hD1',
        klRoot_eq_fMat hr hA2 (by rw [hcx]; exact hZc) hD2'' i1 (by rw [hcxD]; exact qAdm_symm12 i2'),
        hcxD, hcx, i3]
      have hg := klGauge_mul (Y := y + c - 2 * f) (Z := x + c - 2 * h) hr i1 i2
      rw [← hg]
      push_cast
      ring
    · rw [if_neg hin, if_neg hin, zero_mul]
  rw [sum_congr rfl fun e he => sum_congr rfl fun d hd => hterm e he d hd] at hT
  simp_rw [← sum_mul] at hT
  apply mul_right_cancel₀ hgR0
  rw [hT]
  push_cast
  ring

end Lightlike.TV
