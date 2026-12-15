import Lightlike.Asymptotics.SaddleAssembly

/-!
# The Ponzano–Regge formula for half-integer base spins

`PR.PonzanoReggeFormula` scales integer base spins `j` as `2λj` (doubled units). Here the base
tuple is given in doubled units, `k = 2j`, so that half-integer spins are included: the 6j symbol
is `sixJSym (λk₀) … (λk₅)`, the lengths are `λ (k_e/2) + ½` (`PR.lengthsD`), and the hypotheses
are that the four faces are admissible (`Adm6`: even perimeter and the triangle inequalities) and
`V² (k/2) > 0` (`PR.PonzanoReggeFormulaD`). The proof, `ponzanoReggeFormulaD`, is the proof of
`ponzanoReggeFormula` run on the real lengths `l = k/2`, whose face sums `Aᵢ = faceN k i / 2`
and quadrilateral sums `Bⱼ = quadN k j / 2` are naturals because the perimeters are even:

* Racah's formula at `λk` is `triD … · racahSumAB (λA) (λB)` (`sixJSym_scaled_eq`);
* the saddle-point asymptotics of `racahSumAB` is `racahSumAB_asymptotics`;
* the prefactor is Stirling's formula for each face, with the sides `u + v, u + w, v + w`
  of a doubled triangle (`tendsto_triD_mul_exp`), which gives `(2π)²`
  (`tendsto_racahDeltaD_mul_exp`).
-/

open Real Filter Topology PhyslibAlpha.Sl2 Lightlike.Pentagon

namespace Lightlike.PR

/-- Edge lengths `λ (k_e/2) + ½` for base spins `k_e/2` given in doubled units `k_e`. -/
noncomputable def lengthsD (k : Fin 6 → ℕ) (lam : ℕ) : Fin 6 → ℝ :=
  fun e => (lam : ℝ) * ((k e : ℝ) / 2) + 1 / 2

/-- **The Ponzano–Regge asymptotic formula for doubled base spins.** For `k` in doubled units
(so half-integer base spins `k/2` are allowed) whose four faces are admissible (`Adm6`: even
perimeter and the triangle inequalities) and with `V²(k/2) > 0`,
`√(12π √V²(ℓ)) {λk/2 …} − cos(S_Regge(ℓ) + π/4) → 0` with `ℓ = λ k/2 + ½`. The 6j symbol is
Physlib's `sixJSym` at the doubled spins `λ k_e`. -/
def PonzanoReggeFormulaD : Prop :=
  ∀ k : Fin 6 → ℕ, Lightlike.Asymptotics.Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) →
    0 < vol2 ((k 0 : ℝ) / 2) ((k 1 : ℝ) / 2) ((k 2 : ℝ) / 2) ((k 3 : ℝ) / 2) ((k 4 : ℝ) / 2)
      ((k 5 : ℝ) / 2) →
    Tendsto (fun lam : ℕ =>
      Real.sqrt (12 * π * Real.sqrt (vol2 (lengthsD k lam 0) (lengthsD k lam 1)
          (lengthsD k lam 2) (lengthsD k lam 3) (lengthsD k lam 4) (lengthsD k lam 5))) *
        sixJSym (lam * k 0) (lam * k 1) (lam * k 2) (lam * k 3) (lam * k 4) (lam * k 5) -
        Real.cos (reggeAction (lengthsD k lam) + π / 4)) atTop (𝓝 0)

end Lightlike.PR

namespace Lightlike.Asymptotics

/-! ## Racah's formula at `λk` -/

/-- Racah's alternating sum at face sums `a` and quadrilateral sums `b`, as `rsum` of the
integers `a`, `b`. -/
lemma rsum_natCast (a : Fin 4 → ℕ) (b : Fin 3 → ℕ) :
    rsum (fun i => (a i : ℤ)) (fun k => (b k : ℤ)) = racahSumAB a b := by
  rw [← sum_range_rterm_eq_rsum (N := b 0 + 1) (fun k => by positivity) 0 (by simp)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [rterm]; ring

/-- The scaling of an admissible triad by `λ` is admissible. -/
lemma tri_mul {x y z : ℕ} (h : Tri x y z) (lam : ℕ) : Tri (lam * x) (lam * y) (lam * z) := by
  obtain ⟨hp, h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ : 2 ∣ x + y + z := Nat.dvd_of_mod_eq_zero hp
    have : lam * x + lam * y + lam * z = 2 * (lam * m) := by
      rw [← Nat.mul_add, ← Nat.mul_add, hm]; ring
    rw [this]; exact Nat.mul_mod_right _ _
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h1
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h2
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h3

/-- The scaling of admissible faces by `λ` is admissible. -/
lemma adm6_mul {k : Fin 6 → ℕ} (h : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (lam : ℕ) :
    Adm6 (lam * k 0) (lam * k 1) (lam * k 2) (lam * k 3) (lam * k 4) (lam * k 5) :=
  ⟨tri_mul h.1 lam, tri_mul h.2.1 lam, tri_mul h.2.2.1 lam, tri_mul h.2.2.2 lam⟩

/-- The halved face sums `faceD` at the doubled spins `λk` are `λ` times the halved face sums
of `k` (the perimeters are even). -/
lemma faceD_mul {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (lam : ℕ) :
    faceD (lam * k 0) (lam * k 1) (lam * k 2) (lam * k 3) (lam * k 4) (lam * k 5) =
      fun i => ((lam * (faceN k i / 2) : ℕ) : ℤ) := by
  obtain ⟨⟨p0, -⟩, ⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := hadm
  funext i
  fin_cases i
  · show (((lam * k 0 + lam * k 1 + lam * k 2) / 2 : ℕ) : ℤ) =
      ((lam * ((k 0 + k 1 + k 2) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero p0)]
  · show (((lam * k 0 + lam * k 4 + lam * k 5) / 2 : ℕ) : ℤ) =
      ((lam * ((k 0 + k 4 + k 5) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero p1)]
  · show (((lam * k 3 + lam * k 1 + lam * k 5) / 2 : ℕ) : ℤ) =
      ((lam * ((k 3 + k 1 + k 5) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero p2)]
  · show (((lam * k 3 + lam * k 4 + lam * k 2) / 2 : ℕ) : ℤ) =
      ((lam * ((k 3 + k 4 + k 2) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero p3)]

/-- The halved quadrilateral sums `quadD` at the doubled spins `λk` are `λ` times the halved
quadrilateral sums of `k`. -/
lemma quadD_mul {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (lam : ℕ) :
    quadD (lam * k 0) (lam * k 1) (lam * k 2) (lam * k 3) (lam * k 4) (lam * k 5) =
      fun j => ((lam * (quadN k j / 2) : ℕ) : ℤ) := by
  obtain ⟨⟨p0, -⟩, ⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := hadm
  have q0 : (k 0 + k 1 + k 3 + k 4) % 2 = 0 := by omega
  have q1 : (k 1 + k 2 + k 4 + k 5) % 2 = 0 := by omega
  have q2 : (k 2 + k 0 + k 5 + k 3) % 2 = 0 := by omega
  funext j
  fin_cases j
  · show (((lam * k 0 + lam * k 1 + lam * k 3 + lam * k 4) / 2 : ℕ) : ℤ) =
      ((lam * ((k 0 + k 1 + k 3 + k 4) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero q0)]
  · show (((lam * k 1 + lam * k 2 + lam * k 4 + lam * k 5) / 2 : ℕ) : ℤ) =
      ((lam * ((k 1 + k 2 + k 4 + k 5) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero q1)]
  · show (((lam * k 2 + lam * k 0 + lam * k 5 + lam * k 3) / 2 : ℕ) : ℤ) =
      ((lam * ((k 2 + k 0 + k 5 + k 3) / 2) : ℕ) : ℤ)
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero q2)]

/-- Racah's prefactor `Δ(λk₀ λk₁ λk₂) Δ(λk₀ λk₄ λk₅) Δ(λk₃ λk₁ λk₅) Δ(λk₃ λk₄ λk₂)` at the
doubled spins `λk`. -/
noncomputable def racahDeltaD (k : Fin 6 → ℕ) (lam : ℕ) : ℝ :=
  triD (lam * k 0) (lam * k 1) (lam * k 2) * triD (lam * k 0) (lam * k 4) (lam * k 5) *
    triD (lam * k 3) (lam * k 1) (lam * k 5) * triD (lam * k 3) (lam * k 4) (lam * k 2)

/-- **Racah's formula at the doubled spins `λk`**: for admissible faces,
`{λk} = Δ(λk) · racahSumAB (λA) (λB)` with `Aᵢ = faceN k i / 2`, `Bⱼ = quadN k j / 2`. -/
theorem sixJSym_scaled_eq {k : Fin 6 → ℕ}
    (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (lam : ℕ) :
    sixJSym (lam * k 0) (lam * k 1) (lam * k 2) (lam * k 3) (lam * k 4) (lam * k 5) =
      racahDeltaD k lam *
        racahSumAB (fun i => lam * (faceN k i / 2)) (fun j => lam * (quadN k j / 2)) := by
  rw [sixJSym_eq_racahW, racahW_of_adm (adm6_mul hadm lam), faceD_mul hadm lam,
    quadD_mul hadm lam, rsum_natCast]
  rfl

/-! ## The half-integer prefactor -/

/-- `faceRate` at the lengths `λ(u+v)/2 + ½`, `λ(u+w)/2 + ½`, `λ(v+w)/2 + ½` in terms of the
integers `U = λu`, `V = λv`, `W = λw`, `N = λ(u+v+w) + 1`. -/
lemma faceRate_half (u v w lam : ℕ) :
    faceRate ((lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2)
      ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2)
      ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) =
      (((lam * (u + v + w) + 1 : ℕ) : ℝ) + 1 / 2) *
          Real.log (((lam * (u + v + w) + 1 : ℕ) : ℝ) + 1 / 2) -
        (((lam * w : ℕ) : ℝ) + 1 / 2) * Real.log (((lam * w : ℕ) : ℝ) + 1 / 2) -
        (((lam * v : ℕ) : ℝ) + 1 / 2) * Real.log (((lam * v : ℕ) : ℝ) + 1 / 2) -
        (((lam * u : ℕ) : ℝ) + 1 / 2) * Real.log (((lam * u : ℕ) : ℝ) + 1 / 2) := by
  have h1 : (lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2 +
      ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2) +
      ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) =
      ((lam * (u + v + w) + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  have h2 : -((lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2) +
      ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2) +
      ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) = ((lam * w : ℕ) : ℝ) + 1 / 2 := by
    push_cast; ring
  have h3 : (lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2 -
      ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2) +
      ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) = ((lam * v : ℕ) : ℝ) + 1 / 2 := by
    push_cast; ring
  have h4 : (lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2 +
      ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2) -
      ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) = ((lam * u : ℕ) : ℝ) + 1 / 2 := by
    push_cast; ring
  unfold faceRate
  rw [h1, h2, h3, h4]

/-- **The prefactor of one face, in terms of the parts `u, v, w`**: for a doubled triangle with
sides `u + v, u + w, v + w` (`u, v, w > 0`),
`Δ(λ(u+v), λ(u+w), λ(v+w)) · exp(½ faceRate(λ(u+v)/2 + ½, …)) → √(2π)`. -/
theorem tendsto_triD_mul_exp_uvw {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun lam : ℕ => triD (lam * (u + v)) (lam * (u + w)) (lam * (v + w)) *
      Real.exp (faceRate ((lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2)
        ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2)
        ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) / 2)) atTop (𝓝 √(2 * π)) := by
  have key : ∀ lam : ℕ, triD (lam * (u + v)) (lam * (u + w)) (lam * (v + w)) *
      Real.exp (faceRate ((lam : ℝ) * (((u + v : ℕ) : ℝ) / 2) + 1 / 2)
        ((lam : ℝ) * (((u + w : ℕ) : ℝ) / 2) + 1 / 2)
        ((lam : ℝ) * (((v + w : ℕ) : ℝ) / 2) + 1 / 2) / 2) =
      √(2 * π * (stirRatio (lam * u) * stirRatio (lam * v) * stirRatio (lam * w) /
        stirRatio (lam * (u + v + w) + 1))) := by
    intro lam
    have hN : lam * u + lam * v + lam * w + 1 = lam * (u + v + w) + 1 := by ring
    have hNN : lam * w + lam * v + lam * u + 1 = lam * (u + v + w) + 1 := by ring
    have hT : triSq (lam * (u + v)) (lam * (u + w)) (lam * (v + w)) =
        ((lam * u).factorial * (lam * v).factorial * (lam * w).factorial : ℝ) /
          (lam * (u + v + w) + 1).factorial := by
      rw [triSq_eq (lam * w) (lam * v) (lam * u) (by ring) (by ring) (by ring), hNN,
        Nat.cast_mul, Nat.cast_mul]
    unfold triD
    rw [hT, exp_half_eq_sqrt, faceRate_half u v w lam, ← Real.sqrt_mul (by positivity),
      face_identity _ _ _ _ hN]
  simp_rw [key]
  have hlim : Tendsto (fun lam : ℕ => 2 * π * (stirRatio (lam * u) * stirRatio (lam * v) *
      stirRatio (lam * w) / stirRatio (lam * (u + v + w) + 1))) atTop
      (𝓝 (2 * π * (1 * 1 * 1 / 1))) := by
    refine tendsto_const_nhds.mul ((((tendsto_factorial_div_midStirling_mul hu).mul
      (tendsto_factorial_div_midStirling_mul hv)).mul
        (tendsto_factorial_div_midStirling_mul hw)).div
          (tendsto_factorial_div_midStirling_mul_add_one (by omega)) one_ne_zero)
  simp only [mul_one, div_one] at hlim
  exact (Real.continuous_sqrt.tendsto _).comp hlim

/-- **The prefactor of one face** for a doubled triangle `(p, q, r)` with even perimeter and
strict triangle inequalities:
`Δ(λp, λq, λr) · exp(½ faceRate(λp/2 + ½, λq/2 + ½, λr/2 + ½)) → √(2π)`. -/
theorem tendsto_triD_mul_exp {p q r : ℕ} (hpar : (p + q + r) % 2 = 0) (h1 : r < p + q)
    (h2 : q < p + r) (h3 : p < q + r) :
    Tendsto (fun lam : ℕ => triD (lam * p) (lam * q) (lam * r) *
      Real.exp (faceRate ((lam : ℝ) * ((p : ℝ) / 2) + 1 / 2) ((lam : ℝ) * ((q : ℝ) / 2) + 1 / 2)
        ((lam : ℝ) * ((r : ℝ) / 2) + 1 / 2) / 2)) atTop (𝓝 √(2 * π)) := by
  obtain ⟨u, v, w, hu, hv, hw, rfl, rfl, rfl⟩ : ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      p = u + v ∧ q = u + w ∧ r = v + w :=
    ⟨(p + q - r) / 2, (p + r - q) / 2, (q + r - p) / 2, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  exact tendsto_triD_mul_exp_uvw hu hv hw

/-- **The prefactor**: `Δ(λk) · e^{D(ℓ)} → (2π)²` for the lengths `ℓ = λ k/2 + ½` of a Euclidean
tetrahedron with admissible faces. -/
theorem tendsto_racahDeltaD_mul_exp {k : Fin 6 → ℕ}
    (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (h : IsEuclid (toReal k)) :
    Tendsto (fun lam : ℕ => racahDeltaD k lam * Real.exp (prefactorRate (PR.lengthsD k lam)))
      atTop (𝓝 ((2 * π) ^ 2)) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩⟩ := h.strict_nat
  obtain ⟨⟨p0, -⟩, ⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := hadm
  have f0 := tendsto_triD_mul_exp p0 a1 a2 a3
  have f1 := tendsto_triD_mul_exp p1 b1 b2 b3
  have f2 := tendsto_triD_mul_exp p2 c1 c2 c3
  have f3 := tendsto_triD_mul_exp p3 d1 d2 d3
  have hlim := ((f0.mul f1).mul f2).mul f3
  have hval : √(2 * π) * √(2 * π) * √(2 * π) * √(2 * π) = (2 * π) ^ 2 := by
    rw [← sq, sq_sqrt (by positivity)]; ring_nf; rw [sq_sqrt (by positivity)]; ring
  rw [hval] at hlim
  refine hlim.congr fun lam => ?_
  have hsplit : ∀ a b c d : ℝ, Real.exp (1 / 2 * (a + b + c + d)) =
      Real.exp (a / 2) * Real.exp (b / 2) * Real.exp (c / 2) * Real.exp (d / 2) := by
    intro a b c d
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [racahDeltaD, prefactorRate_eq_faces, PR.lengthsD, hsplit]
  ring

/-! ## The Euclidean geometry of `l = k/2` -/

/-- A natural number with even value is twice its half: `((n/2 : ℕ) : ℝ) = n/2`. -/
lemma natCast_half {n : ℕ} (h : n % 2 = 0) : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; ring

/-- The face sums `faceN k i` of admissible doubled spins are even. -/
lemma faceN_even {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (i : Fin 4) :
    faceN k i % 2 = 0 := by
  obtain ⟨⟨p0, -⟩, ⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := hadm
  fin_cases i
  · exact p0
  · exact p1
  · exact p2
  · exact p3

/-- The quadrilateral sums `quadN k j` of admissible doubled spins are even. -/
lemma quadN_even {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (j : Fin 3) :
    quadN k j % 2 = 0 := by
  obtain ⟨⟨p0, -⟩, ⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := hadm
  fin_cases j
  · show (k 0 + k 1 + k 3 + k 4) % 2 = 0
    omega
  · show (k 1 + k 2 + k 4 + k 5) % 2 = 0
    omega
  · show (k 2 + k 0 + k 5 + k 3) % 2 = 0
    omega

/-- The face sums of `l = k/2` are the naturals `faceN k i / 2`. -/
lemma faceSum_half {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)) (i : Fin 4) :
    faceSum (fun e => (k e : ℝ) / 2) i = ((faceN k i / 2 : ℕ) : ℝ) := by
  rw [natCast_half (faceN_even hadm i)]
  fin_cases i
  · show (k 0 : ℝ) / 2 + (k 1 : ℝ) / 2 + (k 2 : ℝ) / 2 = ((k 0 + k 1 + k 2 : ℕ) : ℝ) / 2
    push_cast; ring
  · show (k 0 : ℝ) / 2 + (k 4 : ℝ) / 2 + (k 5 : ℝ) / 2 = ((k 0 + k 4 + k 5 : ℕ) : ℝ) / 2
    push_cast; ring
  · show (k 3 : ℝ) / 2 + (k 1 : ℝ) / 2 + (k 5 : ℝ) / 2 = ((k 3 + k 1 + k 5 : ℕ) : ℝ) / 2
    push_cast; ring
  · show (k 3 : ℝ) / 2 + (k 4 : ℝ) / 2 + (k 2 : ℝ) / 2 = ((k 3 + k 4 + k 2 : ℕ) : ℝ) / 2
    push_cast; ring

/-- The quadrilateral sums of `l = k/2` are the naturals `quadN k j / 2`. -/
lemma quadSum_half {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5))
    (j : Fin 3) : quadSum (fun e => (k e : ℝ) / 2) j = ((quadN k j / 2 : ℕ) : ℝ) := by
  rw [natCast_half (quadN_even hadm j)]
  fin_cases j
  · show (k 0 : ℝ) / 2 + (k 1 : ℝ) / 2 + (k 3 : ℝ) / 2 + (k 4 : ℝ) / 2 =
      ((k 0 + k 1 + k 3 + k 4 : ℕ) : ℝ) / 2
    push_cast; ring
  · show (k 1 : ℝ) / 2 + (k 2 : ℝ) / 2 + (k 4 : ℝ) / 2 + (k 5 : ℝ) / 2 =
      ((k 1 + k 2 + k 4 + k 5 : ℕ) : ℝ) / 2
    push_cast; ring
  · show (k 2 : ℝ) / 2 + (k 0 : ℝ) / 2 + (k 5 : ℝ) / 2 + (k 3 : ℝ) / 2 =
      ((k 2 + k 0 + k 5 + k 3 : ℕ) : ℝ) / 2
    push_cast; ring

/-- **The geometry of the hypotheses of `PR.PonzanoReggeFormulaD`**: admissible doubled spins
`k` with `V²(k/2) > 0` give a Euclidean tetrahedron, both with the doubled edges `k` and with the
edges `k/2`. -/
theorem isEuclid_half {k : Fin 6 → ℕ} (hadm : Adm6 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5))
    (hv : 0 < vol2l (fun e => (k e : ℝ) / 2)) :
    IsEuclid (toReal k) ∧ IsEuclid (fun e => (k e : ℝ) / 2) := by
  have h2 : toReal k = (2 : ℝ) • (fun e => (k e : ℝ) / 2) := by
    funext e; simp only [toReal, Pi.smul_apply, smul_eq_mul]; ring
  have hvk : 0 < vol2l (toReal k) := by
    rw [h2, vol2l_smul]; positivity
  have hE : IsEuclid (toReal k) :=
    isEuclid_toReal hadm.1.2 hadm.2.1.2 hadm.2.2.1.2 hadm.2.2.2.2 hvk
  exact ⟨hE, (isEuclid_smul_iff _ (by norm_num : (0 : ℝ) < 2)).mp (h2 ▸ hE)⟩

/-! ## The formula -/

/-- **The Ponzano–Regge asymptotic formula for doubled base spins** (half-integer base spins
included): for `k` in doubled units whose four faces are admissible and with `V²(k/2) > 0`,
`√(12π √V²(ℓ)) {λk/2 …} − cos(S_Regge(ℓ) + π/4) → 0` with `ℓ = λ k/2 + ½`. -/
theorem ponzanoReggeFormulaD : PR.PonzanoReggeFormulaD := by
  intro k hadm hv
  obtain ⟨hEk, hE⟩ := isEuclid_half hadm hv
  have hX : Tendsto (fun lam : ℕ =>
      √(√(vol2l (PR.lengthsD k lam))) * Real.exp (-prefactorRate (PR.lengthsD k lam)) *
          racahSumAB (fun i => lam * (faceN k i / 2)) (fun j => lam * (quadN k j / 2)) -
        Real.cos (PR.reggeAction (PR.lengthsD k lam) + π / 4) /
          (√(12 * π) * (2 * π) ^ 2)) atTop (𝓝 0) :=
    racahSumAB_asymptotics (fun e => (k e : ℝ) / 2) (fun i => faceN k i / 2)
      (fun j => quadN k j / 2) (faceSum_half hadm) (quadSum_half hadm) hE
  have hW := tendsto_racahDeltaD_mul_exp hadm hEk
  set K : ℝ := √(12 * π) * (2 * π) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  have t1 : Tendsto (fun lam : ℕ => √(12 * π) * (racahDeltaD k lam *
      Real.exp (prefactorRate (PR.lengthsD k lam))) *
      (√(√(vol2l (PR.lengthsD k lam))) * Real.exp (-prefactorRate (PR.lengthsD k lam)) *
          racahSumAB (fun i => lam * (faceN k i / 2)) (fun j => lam * (quadN k j / 2)) -
        Real.cos (PR.reggeAction (PR.lengthsD k lam) + π / 4) / K)) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := √(12 * π))).mul hW).mul hX
    simpa using this
  have t2 : Tendsto (fun lam : ℕ => Real.cos (PR.reggeAction (PR.lengthsD k lam) + π / 4) *
      (√(12 * π) * (racahDeltaD k lam * Real.exp (prefactorRate (PR.lengthsD k lam))) / K
        - 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun lam : ℕ => √(12 * π) * (racahDeltaD k lam *
        Real.exp (prefactorRate (PR.lengthsD k lam))) / K - 1) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := √(12 * π))).mul hW).div_const K |>.sub_const 1
      rwa [← hK, div_self hKpos.ne', sub_self] at this
    have hb : IsBoundedUnder (· ≤ ·) atTop
        (norm ∘ fun lam : ℕ => Real.cos (PR.reggeAction (PR.lengthsD k lam) + π / 4)) :=
      isBoundedUnder_of ⟨1, fun lam => by simpa using Real.abs_cos_le_one _⟩
    have := hlim.zero_mul_isBoundedUnder_le hb
    refine this.congr fun lam => ?_
    ring
  have t12 := t1.add t2
  rw [add_zero] at t12
  refine t12.congr fun lam => ?_
  rw [sixJSym_scaled_eq hadm lam]
  have hsq : √(12 * π * √(PR.vol2 (PR.lengthsD k lam 0) (PR.lengthsD k lam 1)
      (PR.lengthsD k lam 2) (PR.lengthsD k lam 3) (PR.lengthsD k lam 4)
      (PR.lengthsD k lam 5))) =
      √(12 * π) * √(√(vol2l (PR.lengthsD k lam))) := Real.sqrt_mul (by positivity) _
  rw [hsq]
  have he : Real.exp (prefactorRate (PR.lengthsD k lam)) *
      Real.exp (-prefactorRate (PR.lengthsD k lam)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp
  linear_combination (√(12 * π) * racahDeltaD k lam * √(√(vol2l (PR.lengthsD k lam))) *
    racahSumAB (fun i => lam * (faceN k i / 2)) (fun j => lam * (quadN k j / 2)) * K) * he

end Lightlike.Asymptotics
