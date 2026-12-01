import Lightlike.TemperleyLieb.BandSum
import Lightlike.TemperleyLieb.BraidTrees
import Lightlike.TemperleyLieb.QNumbers

/-!
# The Hopf link in the Temperley–Lieb model

`hopfOp a m b`: a loop of colour `b` around the band `m` at `q = a²` (the `b` nested cups at the junction `m`,
`p_m ⊗ p_b`, the band `b` once around the band `m` by two bundle crossings, the caps). On a vertex the two crossings
are the product of the twist eigenvalues (`monodromy_Vop`); closing the second band of a channel gives
`(Δ_c / Δ_m) p_m` (`nestCap_Eop_nestCup`, through `tr_{m+b} = tr_m ∘` caps, `mtr_add_nest`); with the fusion identity
the loop is a scalar on the band (`hopfOp_eq`), and the sum of the eigenvalues telescopes (`hopf_sum`):
**`H(m, b) = (-1)^{m+b} [(m+1)(b+1)] / Δ_m · p_m`** at generic `q` (`hopfOp_eq_qb`). This is the Hopf link entering
the `ω`-loop killing of the Crane–Yetter state sum.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- Closing the last `b` strands of the Markov trace one at a time: `tr_{m+b} Z = tr_m (caps · Z · cups)`. -/
lemma mtr_add_nest (q : kˣ) (m : ℕ) : ∀ b (Z : Module.End k (ModelSpace k)),
    mtr q (m + b) Z = mtr q m (nestCap q m b * Z * nestCup q m b) := by
  intro b
  induction b with
  | zero => intro Z; simp [nestCap, nestCup]
  | succ b ih =>
    intro Z
    rw [← add_assoc, mtr_succ, ih]
    simp only [nestCap, nestCup, mul_assoc]

/-- **Closing the second band of a channel**: `caps · E_i · cups = (Δ_c / Δ_m) p_m`, `c = m + b - 2i`. -/
theorem nestCap_Eop_nestCup (q : kˣ) (hδ : loopVal q ≠ 0) {m b i : ℕ} (hm : 1 ≤ m) (hia : i ≤ m) (hib : i ≤ b)
    (hd : ∀ j, j ≤ m + b → chebD (loopVal q) j ≠ 0) (hq2 : ∀ j, 1 ≤ j → j ≤ m + b + 1 → (q : k) ^ (2 * j) ≠ 1) :
    nestCap q m b * Eop q m b i * nestCup q m b =
      (chebD (loopVal q) (m + b - 2 * i) / chebD (loopVal q) m) • jwAt q 0 m := by
  set Y := nestCap q m b * Eop q m b i * nestCup q m b with hY
  have hE := Eop_mem (k := k) q hδ hia hib
  have hYm : Y ∈ CSub q (m - 1) := by
    have hE' : Eop q m b i ∈ CSub q (m + 2 * b - 1) := tlSub_mono (by omega) hE
    have := nestCap_mul_nestCup_mem q m b (m + 2 * b - 1) hE' (by omega)
    rwa [show m + 2 * b - 1 - 2 * b = m - 1 by omega] at this
  have hdm : ∀ j, j < m → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  -- `Y p_m = Y`
  have hYp : Y * jwAt q 0 m = Y := by
    rw [hY, mul_assoc, ← jwAt_nestCup_comm q m b, ← mul_assoc, mul_assoc (nestCap q m b),
      ← Eop_mul_Qab q m b hd i, mul_assoc (Eop q m b i), Qab_mul_jwAt' q m b hd, Eop_mul_Qab q m b hd i]
  obtain ⟨ε, h1, -⟩ := proj_absorb q hdm hYm
  have hYe : Y = ε • jwAt q 0 m := by rw [← hYp, h1]
  -- the scalar from the traces
  have htr : mtr q m Y = chebD (loopVal q) (m + b - 2 * i) := by
    rw [hY, ← mtr_add_nest, mtr_Eop q hδ hia hib hd hq2]
  rw [hYe, mtr_smul, mtr_jwAt q hdm] at htr
  have hΔ : chebD (loopVal q) m ≠ 0 := hd m (by omega)
  rw [hYe, ← htr]
  congr 1
  field_simp

/-- **The Hopf operator**: a loop of colour `b` around the band `m` (at `q = a²`). The `b` nested cups at the junction
`m` open the loop, `p_m ⊗ p_b` colours the bands, the band `b` goes once around the band `m` (two bundle
crossings, the monodromy) and the caps close the loop. -/
noncomputable def hopfOp (a : kˣ) (m b : ℕ) : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) m b * (bundleX (a : k) (eA a) 0 b m * bundleX (a : k) (eA a) 0 m b) * Qab (a ^ 2) m b *
    nestCup (a ^ 2) m b

/-- The monodromy of the two bands on a vertex is the product of the two twist eigenvalues. -/
theorem monodromy_Vop (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) {N : ℕ}
    (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    bundleX (a : k) (eA a) 0 b m * bundleX (a : k) (eA a) 0 m b * Vop (a ^ 2) m b i =
      (twistEig a m b i * twistEig a b m i) • Vop (a ^ 2) m b i := by
  rw [mul_assoc, twist_Vop' a him hib hd hN, mul_smul_comm, twist_Vop' a hib him hd (by omega), smul_smul]

/-- **The Hopf operator is a scalar on the band** at generic `q = a²`:
`H(m, b) = (Σ_i λ^{mb}_i λ^{bm}_i Δ_{m+b-2i} / Δ_m) p_m`. -/
theorem hopfOp_eq [CharZero k] (a : kˣ) (hδ : loopVal (a ^ 2) ≠ 0) {m b : ℕ} (hm : 1 ≤ m)
    (hd : ∀ j, j ≤ m + b + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ m + b + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1) :
    hopfOp a m b = (∑ i ∈ Finset.range (min m b + 1), twistEig a m b i * twistEig a b m i *
      (chebD (loopVal (a ^ 2)) (m + b - 2 * i) / chebD (loopVal (a ^ 2)) m)) • jwAt (a ^ 2) 0 m := by
  have hd' : ∀ j, j ≤ m + b → chebD (loopVal (a ^ 2)) j ≠ 0 := fun j hj => hd j (by omega)
  unfold hopfOp
  rw [fusion_identity (a ^ 2) m b hd' hq2, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul,
    ← Fin.sum_univ_eq_sum_range (fun i => (twistEig a m b i * twistEig a b m i *
      (chebD (loopVal (a ^ 2)) (m + b - 2 * i) / chebD (loopVal (a ^ 2)) m)) • jwAt (a ^ 2) 0 m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  have hEV : bundleX (a : k) (eA a) 0 b m * bundleX (a : k) (eA a) 0 m b * Eop (a ^ 2) m b i =
      (twistEig a m b i * twistEig a b m i) • Eop (a ^ 2) m b i := by
    unfold Eop
    rw [mul_smul_comm, ← mul_assoc, monodromy_Vop a (by omega) (by omega) (N := m + b + 2)
      (fun j hj => hd j (by omega)) le_rfl, smul_mul_assoc, smul_comm]
  rw [mul_assoc (nestCap (a ^ 2) m b) _ (Eop (a ^ 2) m b i), hEV, mul_smul_comm, smul_mul_assoc,
    nestCap_Eop_nestCup (a ^ 2) hδ hm (by omega) (by omega) hd' hq2, smul_smul]

/-- The product of the two twist eigenvalues of a vertex, with the inverse powers cleared. -/
lemma twistEig_mul_twistEig (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) :
    twistEig a m b i * twistEig a b m i * (a : k) ^ (4 * i * (m + b + 1)) = (a : k) ^ (2 * m * b + 4 * i * i) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = i + m' := ⟨m - i, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = i + b' := ⟨b - i, by omega⟩
  have ha : (a : k) ≠ 0 := a.ne_zero
  have t1 : twistEig a (i + m') (i + b') i * (a : k) ^ ((i + m' + 2) * i + i * b') = (-1) ^ i * (a : k) ^ (m' * b') := by
    unfold twistEig
    rw [show i + m' - i = m' by omega, show i + b' - i = b' by omega, neg_pow, mul_pow, inv_pow, ← pow_mul,
      ← pow_mul]
    simp only [inv_pow]
    rw [pow_add]
    field_simp
    rw [← pow_add, ← pow_mul, ← pow_add]
  have t2 : twistEig a (i + b') (i + m') i * (a : k) ^ ((i + b' + 2) * i + i * m') = (-1) ^ i * (a : k) ^ (b' * m') := by
    unfold twistEig
    rw [show i + m' - i = m' by omega, show i + b' - i = b' by omega, neg_pow, mul_pow, inv_pow, ← pow_mul,
      ← pow_mul]
    simp only [inv_pow]
    rw [pow_add]
    field_simp
    rw [← pow_add, ← pow_mul, ← pow_add]
  have hs : ((-1 : k) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
  rw [show 4 * i * (i + m' + (i + b') + 1) = ((i + m' + 2) * i + i * b') + ((i + b' + 2) * i + i * m') +
      (6 * i * i + 2 * i * m' + 2 * i * b') by ring, pow_add, pow_add]
  calc twistEig a (i + m') (i + b') i * twistEig a (i + b') (i + m') i *
        ((a : k) ^ ((i + m' + 2) * i + i * b') * (a : k) ^ ((i + b' + 2) * i + i * m') *
          (a : k) ^ (6 * i * i + 2 * i * m' + 2 * i * b'))
      = (twistEig a (i + m') (i + b') i * (a : k) ^ ((i + m' + 2) * i + i * b')) *
          (twistEig a (i + b') (i + m') i * (a : k) ^ ((i + b' + 2) * i + i * m')) *
          (a : k) ^ (6 * i * i + 2 * i * m' + 2 * i * b') := by ring
    _ = ((-1) ^ i * (-1) ^ i) * ((a : k) ^ (m' * b') * (a : k) ^ (b' * m') *
          (a : k) ^ (6 * i * i + 2 * i * m' + 2 * i * b')) := by rw [t1, t2]; ring
    _ = (a : k) ^ (2 * (i + m') * (i + b') + 4 * i * i) := by
          rw [hs, one_mul, ← pow_add, ← pow_add]; congr 1; ring

/-- **The Hopf sum**: `Σ_i λ^{mb}_i λ^{bm}_i Δ_{m+b-2i} = (-1)^{m+b} [(m+1)(b+1)]` at `q = a²`. -/
theorem hopf_sum (a : kˣ) (hD : ((a ^ 2 : kˣ) : k) - ((a ^ 2 : kˣ) : k)⁻¹ ≠ 0) (m b : ℕ) :
    ∑ i ∈ Finset.range (min m b + 1), twistEig a m b i * twistEig a b m i * chebD (loopVal (a ^ 2)) (m + b - 2 * i) =
      (-1) ^ (m + b) * qb (a ^ 2) ((m + 1) * (b + 1)) := by
  set A : k := (a : k) with hA
  have hA0 : A ≠ 0 := a.ne_zero
  have hq : ((a ^ 2 : kˣ) : k) = A ^ 2 := by simp [hA]
  set D := ((a ^ 2 : kˣ) : k) - ((a ^ 2 : kˣ) : k)⁻¹ with hDdef
  -- the telescoping function
  set g : ℕ → ℤ := fun i => ((m + 1 + (b + 1) : ℤ) - 2 * i) ^ 2 - (m + 1 : ℤ) ^ 2 - (b + 1 : ℤ) ^ 2 with hg
  have hterm : ∀ i ∈ Finset.range (min m b + 1),
      twistEig a m b i * twistEig a b m i * chebD (loopVal (a ^ 2)) (m + b - 2 * i) * D =
        (-1) ^ (m + b) * (A ^ (g i) - A ^ (g (i + 1))) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have him : i ≤ m := by omega
    have hib : i ≤ b := by omega
    have htw := twistEig_mul_twistEig a him hib
    have htw' : twistEig a m b i * twistEig a b m i =
        A ^ (((2 * m * b + 4 * i * i : ℕ) : ℤ) - ((4 * i * (m + b + 1) : ℕ) : ℤ)) := by
      rw [zpow_sub₀ hA0, zpow_natCast, zpow_natCast, ← htw, hA]
      field_simp
    rw [chebD_eq_qb _ hD, htw']
    have hsign : (-1 : k) ^ (m + b - 2 * i) = (-1) ^ (m + b) := by
      rw [show m + b = (m + b - 2 * i) + 2 * i by omega, pow_add, pow_mul]; norm_num
    rw [hsign]
    have hqb : qb (a ^ 2) (m + b - 2 * i + 1) * D =
        A ^ (((2 * (m + b - 2 * i + 1) : ℕ) : ℤ)) - A ^ (-((2 * (m + b - 2 * i + 1) : ℕ) : ℤ)) := by
      unfold qb
      rw [div_mul_cancel₀ _ hD, hq, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
    have hc : (((m + b - 2 * i : ℕ)) : ℤ) = (m : ℤ) + b - 2 * i := by push_cast [show 2 * i ≤ m + b by omega]; ring
    calc A ^ (((2 * m * b + 4 * i * i : ℕ) : ℤ) - ((4 * i * (m + b + 1) : ℕ) : ℤ)) *
          ((-1) ^ (m + b) * qb (a ^ 2) (m + b - 2 * i + 1)) * D
        = (-1) ^ (m + b) * (A ^ (((2 * m * b + 4 * i * i : ℕ) : ℤ) - ((4 * i * (m + b + 1) : ℕ) : ℤ)) *
            (qb (a ^ 2) (m + b - 2 * i + 1) * D)) := by ring
      _ = (-1) ^ (m + b) * (A ^ (g i) - A ^ (g (i + 1))) := by
          rw [hqb, mul_sub, ← zpow_add₀ hA0, ← zpow_add₀ hA0]
          congr 3
          · simp only [hg]; push_cast; rw [hc]; ring
          · simp only [hg]; push_cast; rw [hc]; ring
  refine mul_right_cancel₀ hD ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub' (fun i => A ^ (g i)),
    mul_assoc]
  congr 1
  unfold qb
  rw [div_mul_cancel₀ _ hD, hq, inv_pow, ← pow_mul]
  have h0 : g 0 = ((2 * ((m + 1) * (b + 1)) : ℕ) : ℤ) := by simp only [hg]; push_cast; ring
  have h1 : g (min m b + 1) = -((2 * ((m + 1) * (b + 1)) : ℕ) : ℤ) := by
    simp only [hg]
    rcases le_total m b with h | h
    · rw [min_eq_left h]; push_cast; ring
    · rw [min_eq_right h]; push_cast; ring
  rw [h0, h1, zpow_neg, zpow_natCast]

/-- **The Hopf link in the model**: at generic `q = a²` a loop of colour `b` around the band `m` is
`(-1)^{m+b} [(m+1)(b+1)] / Δ_m` times `p_m`. -/
theorem hopfOp_eq_qb [CharZero k] (a : kˣ) (hδ : loopVal (a ^ 2) ≠ 0) {m b : ℕ} (hm : 1 ≤ m)
    (hd : ∀ j, j ≤ m + b + 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ m + b + 1 → ((a ^ 2 : kˣ) : k) ^ (2 * j) ≠ 1) :
    hopfOp a m b = ((-1) ^ (m + b) * qb (a ^ 2) ((m + 1) * (b + 1)) / chebD (loopVal (a ^ 2)) m) •
      jwAt (a ^ 2) 0 m := by
  have hD : ((a ^ 2 : kˣ) : k) - ((a ^ 2 : kˣ) : k)⁻¹ ≠ 0 := by
    have h1 := hq2 1 le_rfl (by omega)
    have hq0 : ((a ^ 2 : kˣ) : k) ≠ 0 := Units.ne_zero _
    intro h; apply h1
    have : ((a ^ 2 : kˣ) : k) = ((a ^ 2 : kˣ) : k)⁻¹ := sub_eq_zero.mp h
    calc ((a ^ 2 : kˣ) : k) ^ (2 * 1) = ((a ^ 2 : kˣ) : k) * ((a ^ 2 : kˣ) : k) := by ring
      _ = ((a ^ 2 : kˣ) : k) * ((a ^ 2 : kˣ) : k)⁻¹ := by rw [← this]
      _ = 1 := mul_inv_cancel₀ hq0
  rw [hopfOp_eq a hδ hm hd hq2, ← hopf_sum a hD m b, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Lightlike.TemperleyLieb
