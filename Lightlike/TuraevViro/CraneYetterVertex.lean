import Lightlike.TuraevViro.HexagonRoot

/-!
# The Crane–Yetter vertex in 6j form

`tlTet_eq_qSixJ_mul`: `tlTet = qSixJ · √|θθθθ|` with no hypotheses. Around the cycle of the five tetrahedra of the vertex
the square roots of the theta nets of the middle triads cancel to signs (`prod_tlTet_div`), which gives the vertex in
6j form: `cyVertexLoc_eq_sixJ` (`cyVertexLoc = cyVertexSixJ`, the sum over the middle channel `x` of
`Δ_x λ^{a₀ b₀}_x Π_t (-1)^{(a_t+b_t+x)/2} qSixJ`, times the `x`-independent square roots of the outer theta nets).
-/

open Complex Finset Lightlike.Pentagon

namespace Lightlike.TV

lemma tlTheta_eq_zero_of_not {r a b c : ℕ} (h : ¬ qAdm r a b c) : tlTheta r a b c = 0 := by
  unfold tlTheta; rw [if_neg h]

/-- `tlTet = qSixJ · √|θθθθ|` without hypotheses (both sides vanish off the admissible range). -/
theorem tlTet_eq_qSixJ_mul {r : ℕ} (hr : 2 ≤ r) (A B E C D F : ℕ) :
    tlTet r A B E C D F = qSixJ r A D E C B F *
      (√|tlTheta r A D E| * √|tlTheta r B C E| * √|tlTheta r A B F| * √|tlTheta r C D F|) := by
  have hsq : √|tlTheta r A D E * tlTheta r B C E * tlTheta r A B F * tlTheta r C D F| =
      √|tlTheta r A D E| * √|tlTheta r B C E| * √|tlTheta r A B F| * √|tlTheta r C D F| := by
    rw [abs_mul, abs_mul, abs_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
  by_cases h : qAdm r A D E ∧ qAdm r B C E ∧ qAdm r A B F ∧ qAdm r C D F
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hne : √|tlTheta r A D E * tlTheta r B C E * tlTheta r A B F * tlTheta r C D F| ≠ 0 := by
      rw [hsq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h1)).ne'
        (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h2)).ne') (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h3)).ne')
        (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h4)).ne'
    rw [qSixJ_eq_tlTet hr, ← hsq, div_mul_cancel₀ _ hne]
  · have h0 : tlTet r A B E C D F = 0 := by unfold tlTet; rw [if_neg h]
    have hz : √|tlTheta r A D E| * √|tlTheta r B C E| * √|tlTheta r A B F| * √|tlTheta r C D F| = 0 := by
      simp only [not_and_or] at h
      rcases h with h | h | h | h <;> simp [tlTheta_eq_zero_of_not h]
    rw [h0, hz, mul_zero]

lemma qSixJ_zero_of_BC {r : ℕ} (hr : 2 ≤ r) {A D E C B F : ℕ} (h : ¬ qAdm r B C E) : qSixJ r A D E C B F = 0 := by
  rw [qSixJ_eq_tlTet hr]
  unfold tlTet
  rw [if_neg (fun h' => h h'.2.1), zero_div]

private lemma cycle_alg (q0 q1 q2 q3 q4 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 e0 e1 e2 e3 e4 : ℝ)
    (h0 : e0⁻¹ = e0) (h1 : e1⁻¹ = e1) (h2 : e2⁻¹ = e2) (h3 : e3⁻¹ = e3) (h4 : e4⁻¹ = e4)
    (n0 : u0 ≠ 0) (n1 : u1 ≠ 0) (n2 : u2 ≠ 0) (n3 : u3 ≠ 0) (n4 : u4 ≠ 0) :
    q0 * (u0 * u1 * v0 * w0) / (e1 * u1 ^ 2) * (q1 * (u1 * u2 * v1 * w1) / (e2 * u2 ^ 2)) *
      (q2 * (u2 * u3 * v2 * w2) / (e3 * u3 ^ 2)) * (q3 * (u3 * u4 * v3 * w3) / (e4 * u4 ^ 2)) *
      (q4 * (u4 * u0 * v4 * w4) / (e0 * u0 ^ 2)) =
    v0 * w0 * (v1 * w1) * (v2 * w2) * (v3 * w3) * (v4 * w4) *
      (e0 * q0 * (e1 * q1) * (e2 * q2) * (e3 * q3) * (e4 * q4)) := by
  have F : ∀ (q u u' v w e : ℝ), e⁻¹ = e → u' ≠ 0 →
      q * (u * u' * v * w) / (e * u' ^ 2) = e * q * (v * w) * (u / u') := by
    intro q u u' v w e he hu
    rw [div_eq_mul_inv, mul_inv, he]
    field_simp
  rw [F _ _ _ _ _ _ h1 n1, F _ _ _ _ _ _ h2 n2, F _ _ _ _ _ _ h3 n3, F _ _ _ _ _ _ h4 n4, F _ _ _ _ _ _ h0 n0]
  have tel : u0 / u1 * (u1 / u2) * (u2 / u3) * (u3 / u4) * (u4 / u0) = 1 := by field_simp
  calc _ = e1 * q0 * (v0 * w0) * (e2 * q1 * (v1 * w1)) * (e3 * q2 * (v2 * w2)) * (e4 * q3 * (v3 * w3)) *
        (e0 * q4 * (v4 * w4)) * (u0 / u1 * (u1 / u2) * (u2 / u3) * (u3 / u4) * (u4 / u0)) := by ring
    _ = _ := by rw [tel]; ring

/-- **The tetrahedra of the vertex in 6j form**: around the cycle `(a₀, b₀), …, (a₅, b₅) = (b₀, a₀)` the square roots of
the theta nets of the triads `(a_t, b_t, x)` cancel, leaving the signs of these theta nets. -/
theorem prod_tlTet_div {r : ℕ} (hr : 2 ≤ r) (x : ℕ) (a b : Fin 6 → ℕ) (c : Fin 5 → ℕ) (h5a : a 5 = b 0)
    (h5b : b 5 = a 0) :
    ∏ t : Fin 5, tlTet r (a t.castSucc) (a t.succ) x (b t.succ) (b t.castSucc) (c t) / tlTheta r (a t.succ) (b t.succ) x =
      (∏ t : Fin 5, (√|tlTheta r (a t.castSucc) (a t.succ) (c t)| * √|tlTheta r (b t.succ) (b t.castSucc) (c t)|)) *
        ∏ t : Fin 5, ((-1) ^ ((a t.castSucc + b t.castSucc + x) / 2) *
          qSixJ r (a t.castSucc) (b t.castSucc) x (b t.succ) (a t.succ) (c t)) := by
  simp only [Fin.prod_univ_five, tlTet_eq_qSixJ_mul hr]
  simp only [show (Fin.castSucc (0 : Fin 5)) = 0 from rfl, show (Fin.castSucc (1 : Fin 5)) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 5)) = 2 from rfl, show (Fin.castSucc (3 : Fin 5)) = 3 from rfl,
    show (Fin.castSucc (4 : Fin 5)) = 4 from rfl, show (Fin.succ (0 : Fin 5)) = 1 from rfl,
    show (Fin.succ (1 : Fin 5)) = 2 from rfl, show (Fin.succ (2 : Fin 5)) = 3 from rfl,
    show (Fin.succ (3 : Fin 5)) = 4 from rfl, show (Fin.succ (4 : Fin 5)) = 5 from rfl]
  rw [h5a, h5b, tlTheta_swap12 r (a 0) (b 0) x]
  by_cases hall : qAdm r (a 0) (b 0) x ∧ qAdm r (a 1) (b 1) x ∧ qAdm r (a 2) (b 2) x ∧ qAdm r (a 3) (b 3) x ∧
      qAdm r (a 4) (b 4) x
  · obtain ⟨k0, k1, k2, k3, k4⟩ := hall
    have sg : ∀ {u v : ℕ}, qAdm r u v x → tlTheta r u v x = (-1) ^ ((u + v + x) / 2) * √|tlTheta r u v x| ^ 2 :=
      fun h => by rw [Real.sq_sqrt (abs_nonneg _)]; exact tlTheta_sign hr h
    have nz : ∀ {u v : ℕ}, qAdm r u v x → √|tlTheta r u v x| ≠ 0 :=
      fun h => (Real.sqrt_pos.mpr (tlTheta_abs_pos hr h)).ne'
    have s0 := sg k0; have s1 := sg k1; have s2 := sg k2; have s3 := sg k3; have s4 := sg k4
    have m0 := nz k0; have m1 := nz k1; have m2 := nz k2; have m3 := nz k3; have m4 := nz k4
    set u0 := √|tlTheta r (a 0) (b 0) x|
    set u1 := √|tlTheta r (a 1) (b 1) x|
    set u2 := √|tlTheta r (a 2) (b 2) x|
    set u3 := √|tlTheta r (a 3) (b 3) x|
    set u4 := √|tlTheta r (a 4) (b 4) x|
    rw [s1, s2, s3, s4, s0]
    exact cycle_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (neg_one_pow_inv' _) (neg_one_pow_inv' _)
      (neg_one_pow_inv' _) (neg_one_pow_inv' _) (neg_one_pow_inv' _) m0 m1 m2 m3 m4
  · simp only [not_and_or] at hall
    rcases hall with h | h | h | h | h
    · have := qSixJ_zero_of_BC hr (A := a 4) (D := b 4) (F := c 4) (fun h' => h (qAdm_symm12 h'))
      simp [this]
    · have := qSixJ_zero_of_BC hr (A := a 0) (D := b 0) (F := c 0) h
      simp [this]
    · have := qSixJ_zero_of_BC hr (A := a 1) (D := b 1) (F := c 1) h
      simp [this]
    · have := qSixJ_zero_of_BC hr (A := a 2) (D := b 2) (F := c 2) h
      simp [this]
    · have := qSixJ_zero_of_BC hr (A := a 3) (D := b 3) (F := c 3) h
      simp [this]

/-- **The vertex in 6j form**: the closed form `cyVertexLoc` with each tetrahedral net `tlTet / tlTheta` replaced by the
quantum 6j symbol `qSixJ` and the sign of the theta net of its middle triad, times the `x`-independent square roots of the
theta nets of the outer triads. -/
noncomputable def cyVertexSixJ (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : ℂ :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let a : Fin 6 → ℕ := ![j 2 3 4, I 0, j 1 2 3, I 4, j 0 1 2, I 3]
  let b : Fin 6 → ℕ := ![I 3, j 0 1 4, I 2, j 0 3 4, I 1, j 2 3 4]
  let c : Fin 5 → ℕ := ![j 1 2 4, j 1 3 4, j 0 1 3, j 0 2 3, j 0 2 4]
  let pr : ℕ → ℤ := fun x => ((x * (x + 2) : ℕ) : ℤ)
  let P : ℤ := (-pr (I 4) + pr (I 3) - pr (I 2) - pr (I 0) + pr (j 0 1 3) + pr (j 1 2 3) + pr (j 1 3 4) +
    pr (j 2 3 4)) / 2
  let s : ℤ := (((j 1 2 3 : ℕ) + j 1 3 4 - I 0 : ℤ) + ((j 0 3 4 : ℕ) + j 0 2 3 - I 1 : ℤ) +
    ((j 2 3 4 : ℕ) + j 0 2 4 - I 1 : ℤ) + ((j 0 1 3 : ℕ) + j 0 3 4 - I 2 : ℤ) +
    ((j 0 2 4 : ℕ) + j 0 1 2 - I 3 : ℤ) + ((j 0 1 2 : ℕ) + j 0 2 3 - I 4 : ℤ)) / 2
  (-1 : ℂ) ^ s * qHalf r ^ P *
    (((∏ t : Fin 5, (√|tlTheta r (a t.castSucc) (a t.succ) (c t)| * √|tlTheta r (b t.succ) (b t.castSucc) (c t)|) : ℝ) :
      ℂ) *
    ∑ x ∈ range (2 * (r - 2) + 1),
      if qAdm r (a 0) (b 0) x then
        (tlDelta r x : ℂ) * Rbr r (a 0) (b 0) x *
          ((∏ t : Fin 5, ((-1) ^ ((a t.castSucc + b t.castSucc + x) / 2) *
            qSixJ r (a t.castSucc) (b t.castSucc) x (b t.succ) (a t.succ) (c t)) : ℝ) : ℂ)
      else 0)

/-- **The Crane–Yetter vertex in 6j form**: for `r ≥ 2` and every colouring, the closed form `cyVertexLoc` equals
`cyVertexSixJ`, the sum over the middle channel `x` of five quantum 6j symbols with the quantum dimension `Δ_x`, the
braiding eigenvalue and signs, times the `x`-independent square roots of the outer theta nets. -/
theorem cyVertexLoc_eq_sixJ {r : ℕ} (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    cyVertexLoc r J I = cyVertexSixJ r J I := by
  unfold cyVertexLoc cyVertexSixJ
  extract_lets j a b c pr P s
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · have key := prod_tlTet_div hr x a b c rfl rfl
    have : (∏ t : Fin 5, ((tlTet r (a t.castSucc) (a t.succ) x (b t.succ) (b t.castSucc) (c t) : ℝ) : ℂ) /
        (tlTheta r (a t.succ) (b t.succ) x : ℂ)) =
        ((∏ t : Fin 5, tlTet r (a t.castSucc) (a t.succ) x (b t.succ) (b t.castSucc) (c t) /
          tlTheta r (a t.succ) (b t.succ) x : ℝ) : ℂ) := by push_cast; rfl
    rw [this, key]
    push_cast
    ring
  · simp

end Lightlike.TV
