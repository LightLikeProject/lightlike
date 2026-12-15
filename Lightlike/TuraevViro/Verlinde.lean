import Lightlike.TuraevViro.CraneYetterDims

/-!
# The Verlinde formula and the associativity of the SU(2)_k fusion ring

For SU(2) at level `r - 2` (doubled spins, colours `0, …, r - 2`):

* `sum_qAdm_chi`, `fusion_chi`: the truncated fusion count of `QNumber.lean` holds at every angle
  `θ_n = (n + 1)π/r`, not only at `π/r`: with the character `χ_n(a + 1) = sin((a + 1)θ_n)/sin θ_n`,
  `Σ_c N_{ab}^c χ_n(c + 1) = χ_n(a + 1) χ_n(b + 1)`.
* `verlinde`: the Verlinde formula `N_{ab}^c = Σ_n S_{an} S_{bn} S_{cn} / S_{0n}` (Ginsparg, Les Houches 1988,
  eq. (9.57)), from `S_{an} = S_{0n} χ_n(a + 1)` and `S² = 1` (`sMat_mul_self`).
* `fusion_assoc`: the fusion ring is associative at every level, `Σ_e N_{ab}^e N_{ec}^d = Σ_f N_{bc}^f N_{af}^d`
  (`fusion_assoc_small` checks `r = 3, 4, 5, 6` by `decide`).
* `sum_hopf_mul_hopf`: the Hopf-link matrix `H_{jk} = (-1)^{j+k} [(j+1)(k+1)]` squares to `N · 1`
  (Barrett–García-Islas–Martins, §4.4); `sum_tlDelta_hopf` is its row `j = 0`.

They are in their own file, downstream of the Crane–Yetter computations, so that those are not rebuilt.
The entries of the fusion ring, the S matrix and the Crane–Yetter ω-loop point here, together with the statements
they rest on upstream, all imported by this file: `Lightlike.TV.fusionN`, `Lightlike.TV.fusionN_comm₁₂`,
`Lightlike.TV.fusionN_comm₂₃`, `Lightlike.TV.fusionN_zero_left`, `Lightlike.TV.fusion_dim` and
`Lightlike.TV.fusion_assoc_small`
(`Lightlike/TuraevViro/FusionRing.lean`); `Lightlike.TV.sMat`, `Lightlike.TV.sMat_comm`, `Lightlike.TV.sMat_zero_left`,
`Lightlike.TV.sMat_zero_zero_pos` and `Lightlike.TV.verlinde_zero` (the Verlinde formula on the unit-object row,
`Lightlike/TuraevViro/SMatrix.lean`); `Lightlike.TV.sum_tlDelta_hopf` (the encircling lemma) and
`Lightlike.TV.sum_tlDelta_sq` (`Σ_i Δ_i² = N`,
`Lightlike/TuraevViro/CraneYetterDims.lean`).
-/

open Finset Real Lightlike.Pentagon

namespace Lightlike.TV


/-- The character `χ_n(k) = sin(k (n+1) π / r) / sin((n+1) π / r)` of the `(n+1)`-dimensional representation of
`U_q(sl₂)` at `q = e^{iπ/r}`, evaluated at the quantum integer `k`; for `n = 0` it is the quantum integer `[k]`
(`chi_zero`). -/
noncomputable def chi (r n k : ℕ) : ℝ :=
  sin ((k : ℝ) * (((n + 1 : ℕ) : ℝ) * π / r)) / sin (((n + 1 : ℕ) : ℝ) * π / r)

/-- At `n = 0` the character is the quantum integer. -/
lemma chi_zero (r : ℕ) : chi r 0 = qnum r := by
  funext k
  unfold chi qnum
  simp only [zero_add, Nat.cast_one, one_mul]
  rw [show (k : ℝ) * (π / r) = k * π / r by ring]

/-- The sum of `sin(k θ)/sin θ` over the admissible colours, when they are `l, l + 2, …, l + 2m` (the telescoping step
of `sum_qnum_of_image` at a general angle `θ`). -/
lemma sum_sin_div_of_image {r p d l m : ℕ} {θ : ℝ} (hs : sin θ ≠ 0)
    (himg : (range (r - 1)).filter (fun b => qAdm r p b d) = (range (m + 1)).image (· * 2 + l)) :
    ∑ b ∈ range (r - 1), (if qAdm r p b d then sin (((b + 1 : ℕ) : ℝ) * θ) / sin θ else 0) =
      (cos ((l : ℝ) * θ) - cos (((l + 2 * m + 2 : ℕ) : ℝ) * θ)) / (2 * sin θ ^ 2) := by
  rw [← sum_filter, himg, sum_image (fun k _ k' _ (h : k * 2 + l = k' * 2 + l) => by omega)]
  have := sum_sin_mul_sin θ l m
  have hq : ∀ k : ℕ, sin (((k * 2 + l + 1 : ℕ) : ℝ) * θ) / sin θ =
      sin (((l + 2 * k + 1 : ℕ) : ℝ) * θ) * sin θ / sin θ ^ 2 := by
    intro k
    rw [show ((k * 2 + l + 1 : ℕ) : ℝ) = ((l + 2 * k + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp
  rw [sum_congr rfl fun k _ => hq k, ← sum_div, this]
  field_simp

/-- The product `sin(A)/sin θ · sin(B)/sin θ` at the colours `p + 1`, `d + 1` in cosines (`qsum_target` at a general
angle `θ`). -/
lemma sin_div_mul_target {p d : ℕ} {θ : ℝ} (hs : sin θ ≠ 0) :
    sin (((p + 1 : ℕ) : ℝ) * θ) / sin θ * (sin (((d + 1 : ℕ) : ℝ) * θ) / sin θ) =
      (cos (((d : ℝ) - p) * θ) - cos (((p + d + 2 : ℕ) : ℝ) * θ)) / (2 * sin θ ^ 2) := by
  rw [div_mul_div_comm, ← pow_two, sin_mul_sin']
  have e1 : ((p + 1 : ℕ) : ℝ) * θ - ((d + 1 : ℕ) : ℝ) * θ = -(((d : ℝ) - p) * θ) := by push_cast; ring
  have e2 : ((p + 1 : ℕ) : ℝ) * θ + ((d + 1 : ℕ) : ℝ) * θ = ((p + d + 2 : ℕ) : ℝ) * θ := by push_cast; ring
  rw [e1, e2, cos_neg]
  field_simp

/-- The truncated fusion count for `p ≤ d` at an angle `θ` with `sin θ ≠ 0` and `cos(2rθ - x) = cos x`
(`sum_qAdm_qnum_of_le` at a general angle). -/
lemma sum_qAdm_sin_div_of_le {r p d : ℕ} {θ : ℝ} (hr : 2 ≤ r) (hs : sin θ ≠ 0)
    (hθ : ∀ x : ℝ, cos (2 * r * θ - x) = cos x) (hpd : p ≤ d) (hd : d ≤ r - 2) :
    ∑ b ∈ range (r - 1), (if qAdm r p b d then sin (((b + 1 : ℕ) : ℝ) * θ) / sin θ else 0) =
      sin (((p + 1 : ℕ) : ℝ) * θ) / sin θ * (sin (((d + 1 : ℕ) : ℝ) * θ) / sin θ) := by
  rw [sin_div_mul_target hs]
  by_cases htr : p + d ≤ r - 2
  · -- no truncation: b = d - p, …, d + p
    rw [sum_sin_div_of_image (l := d - p) (m := p) hs]
    · congr 2
      · congr 1; push_cast [Nat.cast_sub hpd]; ring
      · rw [show d - p + 2 * p + 2 = p + d + 2 by omega]
    · ext b
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hb, hadm⟩
        unfold qAdm Tri at hadm
        exact ⟨(b - (d - p)) / 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        unfold qAdm Tri
        omega
  · -- truncated: b = d - p, …, 2(r-2) - p - d
    rw [sum_sin_div_of_image (l := d - p) (m := r - 2 - d) hs]
    · congr 2
      · congr 1; push_cast [Nat.cast_sub hpd]; ring
      · have he : (((d - p + 2 * (r - 2 - d) + 2 : ℕ)) : ℝ) * θ =
            2 * r * θ - ((p + d + 2 : ℕ) : ℝ) * θ := by
          rw [show d - p + 2 * (r - 2 - d) + 2 = 2 * r - (p + d + 2) by omega,
            Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [he, hθ]
    · ext b
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hb, hadm⟩
        unfold qAdm Tri at hadm
        exact ⟨(b - (d - p)) / 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        unfold qAdm Tri
        omega

/-- The truncated fusion count at a general angle, for all `p, d ≤ r - 2`. -/
lemma sum_qAdm_sin_div {r p d : ℕ} {θ : ℝ} (hr : 2 ≤ r) (hs : sin θ ≠ 0) (hθ : ∀ x : ℝ, cos (2 * r * θ - x) = cos x)
    (hp : p ≤ r - 2) (hd : d ≤ r - 2) :
    ∑ b ∈ range (r - 1), (if qAdm r p b d then sin (((b + 1 : ℕ) : ℝ) * θ) / sin θ else 0) =
      sin (((p + 1 : ℕ) : ℝ) * θ) / sin θ * (sin (((d + 1 : ℕ) : ℝ) * θ) / sin θ) := by
  rcases le_total p d with h | h
  · exact sum_qAdm_sin_div_of_le hr hs hθ h hd
  · have hsymm : ∀ b, qAdm r p b d ↔ qAdm r d b p := fun b => by unfold qAdm Tri; omega
    simp only [hsymm]
    rw [sum_qAdm_sin_div_of_le hr hs hθ h hp, mul_comm]

/-- `sin((n+1)π/r) > 0` for `n ≤ r - 2`. -/
lemma sin_succ_div_pos {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) : 0 < sin (((n + 1 : ℕ) : ℝ) * π / r) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hn' : ((n + 1 : ℕ) : ℝ) < r := by exact_mod_cast (by omega : n + 1 < r)
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hr']
  nlinarith [pi_pos]

/-- **The truncated fusion count for the characters**: `Σ_{b adm} χ_n(b + 1) = χ_n(p + 1) χ_n(d + 1)` for
`p, d, n ≤ r - 2` (`sum_qAdm_qnum` is the case `n = 0`). -/
theorem sum_qAdm_chi {r n p d : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) (hp : p ≤ r - 2) (hd : d ≤ r - 2) :
    ∑ b ∈ range (r - 1), (if qAdm r p b d then chi r n (b + 1) else 0) =
      chi r n (p + 1) * chi r n (d + 1) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hs := (sin_succ_div_pos hr hn).ne'
  have hθ : ∀ x : ℝ, cos (2 * r * (((n + 1 : ℕ) : ℝ) * π / r) - x) = cos x := by
    intro x
    have : 2 * (r : ℝ) * (((n + 1 : ℕ) : ℝ) * π / r) = ((n + 1 : ℕ) : ℝ) * (2 * π) := by
      field_simp
    rw [this, cos_nat_mul_two_pi_sub]
  have := sum_qAdm_sin_div hr hs hθ hp hd
  simp only [chi]
  rw [← this]

/-- **Fusion of the characters**: `Σ_c N_{ab}^c χ_n(c + 1) = χ_n(a + 1) χ_n(b + 1)` (`fusion_dim` is the case
`n = 0`). -/
theorem fusion_chi {r n a b : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) (ha : a ≤ r - 2) (hb : b ≤ r - 2) :
    ∑ c ∈ range (r - 1), (fusionN r a b c : ℝ) * chi r n (c + 1) = chi r n (a + 1) * chi r n (b + 1) := by
  rw [← sum_qAdm_chi hr hn ha hb]
  refine sum_congr rfl fun c _ => ?_
  unfold fusionN
  by_cases h : qAdm r a c b
  · have h' : qAdm r a b c := (qAdm_comm23 r a b c).mpr h
    simp [h, h']
  · have h' : ¬ qAdm r a b c := fun h' => h ((qAdm_comm23 r a b c).mp h')
    simp [h, h']

/-- The row `a` of the S matrix is the row `0` times the character: `S_{an} = S_{0n} χ_n(a + 1)`. -/
lemma sMat_eq_mul_chi {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) (a : ℕ) : sMat r a n = sMat r 0 n * chi r n (a + 1) := by
  have hs := (sin_succ_div_pos hr hn).ne'
  unfold sMat chi
  simp only [zero_add, Nat.cast_one, one_mul]
  rw [show ((a + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * π / r) = ((a + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * π / r by ring]
  field_simp

/-- `S_{0n} > 0` for `n ≤ r - 2`. -/
lemma sMat_zero_pos {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) : 0 < sMat r 0 n := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  unfold sMat
  have := sin_succ_div_pos hr hn
  simp only [zero_add, Nat.cast_one, one_mul]
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (by simpa [mul_comm] using this)

/-- **The Verlinde formula** (Ginsparg, *Applied conformal field theory*, Les Houches 1988, eq. (9.57)):
the fusion coefficients of `SU(2)` at level `r - 2` are diagonalised by the S matrix,
`N_{ab}^c = Σ_n S_{an} S_{bn} S_{cn} / S_{0n}`, for every triple of colours. -/
theorem verlinde {r a b c : ℕ} (hr : 2 ≤ r) (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2) :
    (fusionN r a b c : ℝ) = ∑ n ∈ range (r - 1), sMat r a n * sMat r b n * sMat r c n / sMat r 0 n := by
  have hterm : ∀ n ∈ range (r - 1), sMat r a n * sMat r b n * sMat r c n / sMat r 0 n =
      ∑ d ∈ range (r - 1), (fusionN r a b d : ℝ) * (sMat r d n * sMat r n c) := by
    intro n hn
    have hn' : n ≤ r - 2 := by have := mem_range.mp hn; omega
    have h0 := (sMat_zero_pos hr hn').ne'
    have hsum : ∑ d ∈ range (r - 1), (fusionN r a b d : ℝ) * (sMat r d n * sMat r n c) =
        sMat r 0 n * (∑ d ∈ range (r - 1), (fusionN r a b d : ℝ) * chi r n (d + 1)) * sMat r n c := by
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [sMat_eq_mul_chi hr hn' d]; ring
    rw [hsum, fusion_chi hr hn' ha hb, sMat_comm r n c, sMat_eq_mul_chi hr hn' a, sMat_eq_mul_chi hr hn' b]
    field_simp
  rw [sum_congr rfl hterm, sum_comm]
  have hd : ∀ d ∈ range (r - 1), ∑ n ∈ range (r - 1), (fusionN r a b d : ℝ) * (sMat r d n * sMat r n c) =
      if d = c then (fusionN r a b d : ℝ) else 0 := by
    intro d hd
    have hd' : d ≤ r - 2 := by have := mem_range.mp hd; omega
    rw [← mul_sum, sMat_mul_self hr hd' hc]
    split_ifs <;> simp
  have hc' : c ∈ range (r - 1) := mem_range.mpr (by omega)
  rw [sum_congr rfl hd, sum_ite_eq' (range (r - 1)) c]
  simp [hc']

/-- The columns of the S matrix are orthonormal: `Σ_e S_{en} S_{em} = δ_{nm}`. -/
lemma sum_sMat_mul_sMat {r n m : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) (hm : m ≤ r - 2) :
    ∑ e ∈ range (r - 1), sMat r e n * sMat r e m = if n = m then 1 else 0 := by
  rw [← sMat_mul_self hr hn hm]
  exact sum_congr rfl fun e _ => by rw [sMat_comm r e n]

/-- Two sums over the columns of the S matrix: `Σ_e (Σ_n u_n S_{en}) (Σ_m v_m S_{em}) = Σ_n u_n v_n`. -/
lemma sum_mul_sum_sMat {r : ℕ} (hr : 2 ≤ r) (u v : ℕ → ℝ) :
    ∑ e ∈ range (r - 1), (∑ n ∈ range (r - 1), u n * sMat r e n) * (∑ m ∈ range (r - 1), v m * sMat r e m) =
      ∑ n ∈ range (r - 1), u n * v n := by
  have h : ∀ e ∈ range (r - 1), (∑ n ∈ range (r - 1), u n * sMat r e n) * (∑ m ∈ range (r - 1), v m * sMat r e m) =
      ∑ n ∈ range (r - 1), ∑ m ∈ range (r - 1), u n * v m * (sMat r e n * sMat r e m) := by
    intro e _
    rw [sum_mul_sum]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ r - 2 := by have := mem_range.mp hn; omega
  rw [sum_comm]
  have h2 : ∀ m ∈ range (r - 1), ∑ e ∈ range (r - 1), u n * v m * (sMat r e n * sMat r e m) =
      u n * v m * (if n = m then 1 else 0) := by
    intro m hm
    have hm' : m ≤ r - 2 := by have := mem_range.mp hm; omega
    rw [← mul_sum, sum_sMat_mul_sMat hr hn' hm']
  rw [sum_congr rfl h2]
  simp [mul_ite, hn]

/-- **Associativity of the fusion ring at every level**: `Σ_e N_{ab}^e N_{ec}^d = Σ_f N_{bc}^f N_{af}^d`
(`fusion_assoc_small` is the check at `r = 3, …, 6`). Both sides are `Σ_n S_{an} S_{bn} S_{cn} S_{dn} / S_{0n}²`,
by `verlinde` and the orthogonality `S² = 1`. -/
theorem fusion_assoc {r a b c d : ℕ} (hr : 2 ≤ r) (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2)
    (hd : d ≤ r - 2) :
    ∑ e ∈ range (r - 1), fusionN r a b e * fusionN r e c d =
      ∑ f ∈ range (r - 1), fusionN r b c f * fusionN r a f d := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  have e1 : ∀ e ∈ range (r - 1), (fusionN r a b e : ℝ) * fusionN r e c d =
      (∑ n ∈ range (r - 1), (sMat r a n * sMat r b n / sMat r 0 n) * sMat r e n) *
        (∑ m ∈ range (r - 1), (sMat r c m * sMat r d m / sMat r 0 m) * sMat r e m) := by
    intro e he
    have he' : e ≤ r - 2 := by have := mem_range.mp he; omega
    rw [verlinde hr ha hb he', verlinde hr he' hc hd]
    congr 1 <;> exact sum_congr rfl fun n _ => by ring
  have e2 : ∀ f ∈ range (r - 1), (fusionN r b c f : ℝ) * fusionN r a f d =
      (∑ n ∈ range (r - 1), (sMat r b n * sMat r c n / sMat r 0 n) * sMat r f n) *
        (∑ m ∈ range (r - 1), (sMat r a m * sMat r d m / sMat r 0 m) * sMat r f m) := by
    intro f hf
    have hf' : f ≤ r - 2 := by have := mem_range.mp hf; omega
    rw [verlinde hr hb hc hf', verlinde hr ha hf' hd]
    congr 1 <;> exact sum_congr rfl fun n _ => by ring
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_mul_sum_sMat hr, sum_mul_sum_sMat hr]
  exact sum_congr rfl fun n _ => by ring

/-- **The Hopf-link matrix squares to `N`**: `H² = N · 1` for `H_{jk} = (-1)^{j+k} [(j+1)(k+1)]`
(Barrett–García-Islas–Martins), all rows `j`, `l ≤ r - 2`; `sum_tlDelta_hopf` is the row `j = 0`. -/
theorem sum_hopf_mul_hopf {r j l : ℕ} (hr : 2 ≤ r) (hj : j ≤ r - 2) (hl : l ≤ r - 2) :
    ∑ k ∈ range (r - 1), ((-1) ^ (j + k) * qnum r ((j + 1) * (k + 1))) *
        ((-1) ^ (k + l) * qnum r ((k + 1) * (l + 1))) =
      if j = l then cyN r else 0 := by
  have hs := (sin_pi_div_pos hr).ne'
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsq : Real.sqrt (2 / r) * Real.sqrt (2 / r) = 2 / r := Real.mul_self_sqrt (by positivity)
  have hterm : ∀ k : ℕ, ((-1) ^ (j + k) * qnum r ((j + 1) * (k + 1))) *
        ((-1) ^ (k + l) * qnum r ((k + 1) * (l + 1))) =
      (-1) ^ (j + l) * (sMat r j k * sMat r k l) * (r / (2 * sin (π / r) ^ 2)) := by
    intro k
    have hk : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h1 : ((-1) ^ (j + k) * qnum r ((j + 1) * (k + 1))) * ((-1) ^ (k + l) * qnum r ((k + 1) * (l + 1))) =
        ((-1) ^ k * (-1) ^ k) * ((-1) ^ j * (-1) ^ l * (qnum r ((j + 1) * (k + 1)) * qnum r ((k + 1) * (l + 1)))) := by
      rw [pow_add, pow_add]; ring
    rw [h1, hk, one_mul, pow_add]
    have hq : ∀ a b : ℕ, qnum r ((a + 1) * (b + 1)) = sMat r a b / (Real.sqrt (2 / r) * sin (π / r)) := by
      intro a b
      have hsr : Real.sqrt (2 / r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      unfold qnum sMat
      push_cast
      field_simp
    rw [hq j k, hq k l]
    have hsr : Real.sqrt (2 / r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hden : (Real.sqrt (2 / r) * sin (π / r)) * (Real.sqrt (2 / r) * sin (π / r)) = 2 / r * sin (π / r) ^ 2 := by
      rw [show (Real.sqrt (2 / r) * sin (π / r)) * (Real.sqrt (2 / r) * sin (π / r)) =
        (Real.sqrt (2 / r) * Real.sqrt (2 / r)) * sin (π / r) ^ 2 by ring, hsq]
    rw [div_mul_div_comm, hden]
    field_simp
  rw [sum_congr rfl fun k _ => hterm k, ← sum_mul, ← mul_sum, sMat_mul_self hr hj hl]
  by_cases hjl : j = l
  · subst hjl
    have : (-1 : ℝ) ^ (j + j) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp [this, cyN]
  · simp [hjl]

end Lightlike.TV
