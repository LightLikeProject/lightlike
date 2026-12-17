import Lightlike.Asymptotics.SaddleAssembly
import Lightlike.Regge.Schlaefli

/-!
# The Ponzano–Regge formula in Roberts' unshifted form

`ponzanoReggeFormula` states the asymptotics of the 6j symbol in the Ponzano–Regge form: the volume
and the dihedral angles are those of the tetrahedron with edge lengths `λ j + ½`. Roberts
(arXiv:math-ph/9812013, Theorem 1, eq. (2)) states it with the tetrahedron of edge lengths `j`:
`{6j}(λ j) ~ (12 π λ³ V)^{-1/2} cos(π/4 + Σ_e (λ j_e + ½) θ_e)`, with `V` and `θ_e` the volume and the
exterior dihedral angles of the tetrahedron `j`. The two forms agree by his Section 6.1: the Regge action
`S(ℓ) = Σ_e ℓ_e θ_e(ℓ)` is homogeneous of degree one and, by Schläfli's identity, its gradient is
`θ` (`Lightlike.Regge.hasDerivAt_reggeAction_tet`), so
`S(λ j + ½) = λ S(j + 1/(2λ)) = λ S(j) + ½ Σ_e θ_e(j) + o(1)`; and the volume of `λ j + ½` is
`λ³ V (1 + o(1))`.

The non-degeneracy needed by Schläfli's identity (positive lengths and non-degenerate faces) follows
from the four triangle inequalities and `vol2 > 0` (`tetNondeg_of_triad`).
-/

open Real Filter Topology
open Lightlike.PR

namespace Lightlike.Asymptotics

/-- `heron` (sixteen times the squared area) as a product of the four Heron factors. -/
lemma heron_eq_prod (a b c : ℝ) :
    Regge.heron a b c = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  unfold Regge.heron; ring

lemma heron_nonneg_of {a b c : ℝ} (h1 : c ≤ a + b) (h2 : a ≤ b + c) (h3 : b ≤ a + c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ Regge.heron a b c := by
  rw [heron_eq_prod]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)

lemma pos_of_mul_pos_of_nonneg {a b : ℝ} (hab : 0 < a * b) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a := by
  by_contra h
  push_neg at h
  nlinarith

/-- **Spins forming a Euclidean tetrahedron give a non-degenerate tetrahedron**: the four triangle
inequalities and a positive squared volume force positive edge lengths and non-degenerate faces. -/
theorem tetNondeg_of_triad (j : Fin 6 → ℕ)
    (t1 : IsTriad (j 0) (j 1) (j 2)) (t2 : IsTriad (j 0) (j 4) (j 5))
    (t3 : IsTriad (j 3) (j 1) (j 5)) (t4 : IsTriad (j 3) (j 4) (j 2))
    (hV : 0 < vol2 (j 0) (j 1) (j 2) (j 3) (j 4) (j 5)) :
    Regge.TetNondeg (fun e => (j e : ℝ)) := by
  unfold IsTriad at t1 t2 t3 t4
  obtain ⟨a1, a2, a3⟩ := t1
  obtain ⟨b1, b2, b3⟩ := t2
  obtain ⟨c1, c2, c3⟩ := t3
  obtain ⟨d1, d2, d3⟩ := t4
  -- a zero edge forces a flat tetrahedron
  have p0 : 0 < j 0 := by
    by_contra h
    have h0 : j 0 = 0 := by omega
    have e1 : j 2 = j 1 := by omega
    have e2 : j 5 = j 4 := by omega
    have : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) = 0 := by
      rw [h0, e1, e2]; unfold vol2; push_cast; ring
    linarith
  have p1 : 0 < j 1 := by
    by_contra h
    have h0 : j 1 = 0 := by omega
    have e1 : j 2 = j 0 := by omega
    have e2 : j 5 = j 3 := by omega
    have : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) = 0 := by
      rw [h0, e1, e2]; unfold vol2; push_cast; ring
    linarith
  have p2 : 0 < j 2 := by
    by_contra h
    have h0 : j 2 = 0 := by omega
    have e1 : j 1 = j 0 := by omega
    have e2 : j 4 = j 3 := by omega
    have : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) = 0 := by
      rw [h0, e1, e2]; unfold vol2; push_cast; ring
    linarith
  have p3 : 0 < j 3 := by
    by_contra h
    have h0 : j 3 = 0 := by omega
    have e1 : j 5 = j 1 := by omega
    have e2 : j 2 = j 4 := by omega
    have : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) = 0 := by
      rw [h0, e1, e2]; unfold vol2; push_cast; ring
    linarith
  have p4 : 0 < j 4 := by
    by_contra h
    have h0 : j 4 = 0 := by omega
    have e1 : j 5 = j 0 := by omega
    have e2 : j 2 = j 3 := by omega
    have : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) = 0 := by
      rw [h0, e1, e2]; unfold vol2; push_cast; ring
    linarith
  have p5 : 0 < j 5 := by
    by_contra h
    have h0 : j 5 = 0 := by omega
    have e1 : j 4 = j 0 := by omega
    have e2 : j 1 = j 3 := by omega
    have : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) = 0 := by
      rw [h0, e1, e2]; unfold vol2; push_cast; ring
    linarith
  -- real forms of the triangle inequalities
  have ra1 : ((j 2 : ℕ) : ℝ) ≤ j 0 + j 1 := by exact_mod_cast a1
  have ra2 : ((j 0 : ℕ) : ℝ) ≤ j 1 + j 2 := by exact_mod_cast a2
  have ra3 : ((j 1 : ℕ) : ℝ) ≤ j 0 + j 2 := by exact_mod_cast a3
  have rb1 : ((j 5 : ℕ) : ℝ) ≤ j 0 + j 4 := by exact_mod_cast b1
  have rb2 : ((j 0 : ℕ) : ℝ) ≤ j 4 + j 5 := by exact_mod_cast b2
  have rb3 : ((j 4 : ℕ) : ℝ) ≤ j 0 + j 5 := by exact_mod_cast b3
  have rc1 : ((j 5 : ℕ) : ℝ) ≤ j 3 + j 1 := by exact_mod_cast c1
  have rc2 : ((j 3 : ℕ) : ℝ) ≤ j 1 + j 5 := by exact_mod_cast c2
  have rc3 : ((j 1 : ℕ) : ℝ) ≤ j 3 + j 5 := by exact_mod_cast c3
  have rd1 : ((j 2 : ℕ) : ℝ) ≤ j 3 + j 4 := by exact_mod_cast d1
  have rd2 : ((j 3 : ℕ) : ℝ) ≤ j 4 + j 2 := by exact_mod_cast d2
  have rd3 : ((j 4 : ℕ) : ℝ) ≤ j 3 + j 2 := by exact_mod_cast d3
  have q0 : (0 : ℝ) < j 0 := by exact_mod_cast p0
  have q1 : (0 : ℝ) < j 1 := by exact_mod_cast p1
  have q2 : (0 : ℝ) < j 2 := by exact_mod_cast p2
  have q3 : (0 : ℝ) < j 3 := by exact_mod_cast p3
  have q4 : (0 : ℝ) < j 4 := by exact_mod_cast p4
  have q5 : (0 : ℝ) < j 5 := by exact_mod_cast p5
  -- the faces ABC, ABD (around the edge AB) and ACD, BCD (around CD)
  have hABC : 0 ≤ Regge.heron (j 0 : ℝ) (j 2) (j 1) :=
    heron_nonneg_of (by linarith) (by linarith) (by linarith) q0.le q2.le q1.le
  have hABD : 0 ≤ Regge.heron (j 0 : ℝ) (j 4) (j 5) :=
    heron_nonneg_of (by linarith) (by linarith) (by linarith) q0.le q4.le q5.le
  have hACD : 0 ≤ Regge.heron (j 3 : ℝ) (j 2) (j 4) :=
    heron_nonneg_of (by linarith) (by linarith) (by linarith) q3.le q2.le q4.le
  have hBCD : 0 ≤ Regge.heron (j 3 : ℝ) (j 1) (j 5) :=
    heron_nonneg_of (by linarith) (by linarith) (by linarith) q3.le q1.le q5.le
  have k1 := Regge.heron_mul_sub_numN_sq (j 0 : ℝ) (j 2) (j 1) (j 4) (j 5) (j 3)
  have k2 := Regge.heron_mul_sub_numN_sq (j 3 : ℝ) (j 2) (j 4) (j 1) (j 5) (j 0)
  have hV1 : vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) =
      vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) := rfl
  have hV2 : vol2 (j 3 : ℝ) (j 4) (j 2) (j 0) (j 1) (j 5) =
      vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) := by unfold vol2; ring
  rw [hV2] at k2
  have m1 : 0 < Regge.heron (j 0 : ℝ) (j 2) (j 1) * Regge.heron (j 0 : ℝ) (j 4) (j 5) := by
    have : 0 < 576 * (j 0 : ℝ) ^ 2 * vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) := by positivity
    nlinarith [sq_nonneg (Regge.numN (j 0 : ℝ) (j 2) (j 1) (j 4) (j 5) (j 3))]
  have m2 : 0 < Regge.heron (j 3 : ℝ) (j 2) (j 4) * Regge.heron (j 3 : ℝ) (j 1) (j 5) := by
    have : 0 < 576 * (j 3 : ℝ) ^ 2 * vol2 (j 0 : ℝ) (j 1) (j 2) (j 3) (j 4) (j 5) := by positivity
    nlinarith [sq_nonneg (Regge.numN (j 3 : ℝ) (j 2) (j 4) (j 1) (j 5) (j 0))]
  have f1 := pos_of_mul_pos_of_nonneg m1 hABC hABD
  have f2 := pos_of_mul_pos_of_nonneg (by rwa [mul_comm] at m1) hABD hABC
  have f3 := pos_of_mul_pos_of_nonneg m2 hACD hBCD
  have f4 := pos_of_mul_pos_of_nonneg (by rwa [mul_comm] at m2) hBCD hACD
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hV⟩
  · fin_cases i
    · exact q0
    · exact q1
    · exact q2
    · exact q3
    · exact q4
    · exact q5
  · have : Regge.heron (j 0 : ℝ) (j 1) (j 2) = Regge.heron (j 0 : ℝ) (j 2) (j 1) := by
      unfold Regge.heron; ring
    simpa [this] using f1
  · have : Regge.heron (j 0 : ℝ) (j 5) (j 4) = Regge.heron (j 0 : ℝ) (j 4) (j 5) := by
      unfold Regge.heron; ring
    simpa [this] using f2
  · have : Regge.heron (j 2 : ℝ) (j 3) (j 4) = Regge.heron (j 3 : ℝ) (j 2) (j 4) := by
      unfold Regge.heron; ring
    simpa [this] using f3
  · have : Regge.heron (j 1 : ℝ) (j 3) (j 5) = Regge.heron (j 3 : ℝ) (j 1) (j 5) := by
      unfold Regge.heron; ring
    simpa [this] using f4

/-! ## Homogeneity -/

/-- The exterior dihedral angles are invariant under scaling all lengths. -/
lemma extAngles_smul {c : ℝ} (hc : 0 < c) (l : Fin 6 → ℝ) :
    extAngles (fun i => c * l i) = extAngles l := by
  funext e
  simp only [extAngles, Regge.dihedral_smul hc]

/-- The Regge action is homogeneous of degree one. -/
lemma reggeAction_smul' {c : ℝ} (hc : 0 < c) (l : Fin 6 → ℝ) :
    reggeAction (fun i => c * l i) = c * reggeAction l := by
  unfold reggeAction
  rw [extAngles_smul hc l, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The squared volume is homogeneous of degree six. -/
lemma vol2_smul (c a b d e f g : ℝ) :
    vol2 (c * a) (c * b) (c * d) (c * e) (c * f) (c * g) = c ^ 6 * vol2 a b d e f g := by
  unfold vol2; ring

/-- `λ j + ½ = λ (j + τ)` with `τ = (1/2)/λ`. -/
lemma lengths_eq (j : Fin 6 → ℕ) {lam : ℕ} (hlam : lam ≠ 0) :
    lengths j lam = fun i => (lam : ℝ) * ((j i : ℝ) + (1 / 2 / lam) * 1) := by
  have : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam
  funext i
  simp only [lengths]
  field_simp

/-! ## The phase -/

/-- **The Ponzano–Regge phase is Roberts' unshifted phase up to `o(1)`**: at a non-degenerate
tetrahedron `j`, `S(λ j + ½) − Σ_e (λ j_e + ½) θ_e(j) → 0`. -/
theorem tendsto_reggeAction_lengths_sub (j : Fin 6 → ℕ)
    (h : Regge.TetNondeg (fun e => (j e : ℝ))) :
    Tendsto (fun lam : ℕ => reggeAction (lengths j lam) -
      ∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles (fun e => (j e : ℝ)) e) atTop (𝓝 0) := by
  set l : Fin 6 → ℝ := fun e => (j e : ℝ) with hl
  set S : ℝ → ℝ := fun τ => reggeAction (fun i => l i + τ * 1) with hS
  set D : ℝ := ∑ e, 1 * extAngles l e with hD
  have hd : HasDerivAt S D 0 := Regge.hasDerivAt_reggeAction_tet l (fun _ => 1) h
  have hslope := hd.tendsto_slope_zero_right
  -- τ = (1/2)/λ → 0⁺
  have hτ : Tendsto (fun lam : ℕ => (1 / 2 : ℝ) / lam) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with lam hlam
    have : (0 : ℝ) < lam := by exact_mod_cast hlam
    exact div_pos (by norm_num) this
  have hlim := (hslope.comp hτ).const_mul (1 / 2 : ℝ) |>.sub_const ((1 / 2 : ℝ) * D)
  rw [show (1 / 2 : ℝ) * D - (1 / 2 : ℝ) * D = 0 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with lam hlam
  have hlam0 : lam ≠ 0 := by omega
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hS0 : S 0 = ∑ e, l e * extAngles l e := by
    simp [hS, reggeAction]
  have hsum : ∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles l e =
      lam * ∑ e, l e * extAngles l e + 1 / 2 * D := by
    rw [hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp only [hl]; ring
  rw [Function.comp_apply, lengths_eq j hlam0, reggeAction_smul' hlamR, hsum, ← hS0,
    show reggeAction (fun i => (j i : ℝ) + 1 / 2 / (lam : ℝ) * 1) = S (1 / 2 / lam) from rfl]
  simp only [smul_eq_mul, zero_add]
  have : (lam : ℝ) ≠ 0 := hlamR.ne'
  field_simp
  ring

/-! ## The formula -/

/-- **The Ponzano–Regge asymptotic formula in Roberts' unshifted form** (Roberts, Theorem 1, eq. (2)):
for spins `j` whose four faces satisfy the triangle inequalities and that form a non-degenerate
Euclidean tetrahedron (`vol2 > 0`), with `V = √vol2` the volume and `θ_e` the exterior dihedral
angles of the tetrahedron with edge lengths `j`,
`√(12 π λ³ V) {6j}(λ j) − cos(Σ_e (λ j_e + ½) θ_e + π/4) → 0`. -/
def PonzanoReggeFormulaUnshifted : Prop :=
  ∀ j : Fin 6 → ℕ,
    IsTriad (j 0) (j 1) (j 2) → IsTriad (j 0) (j 4) (j 5) → IsTriad (j 3) (j 1) (j 5) →
    IsTriad (j 3) (j 4) (j 2) →
    0 < vol2 (j 0) (j 1) (j 2) (j 3) (j 4) (j 5) →
    Tendsto (fun lam : ℕ =>
      Real.sqrt (12 * π * ((lam : ℝ) ^ 3 * Real.sqrt (vol2 (j 0) (j 1) (j 2) (j 3) (j 4) (j 5)))) *
          sixJScaled j lam -
        Real.cos (∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles (fun e => (j e : ℝ)) e + π / 4))
      atTop (𝓝 0)

lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h1 := Real.abs_sin_le_one ((x + y) / 2)
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at h2
  have h3 : 0 ≤ |Real.sin ((x - y) / 2)| := abs_nonneg _
  have h4 : 0 ≤ |Real.sin ((x + y) / 2)| := abs_nonneg _
  norm_num
  nlinarith

/-- **Roberts' unshifted form follows from the Ponzano–Regge form.** -/
theorem ponzanoReggeFormulaUnshifted_of (hPR : PonzanoReggeFormula) :
    PonzanoReggeFormulaUnshifted := by
  intro j t1 t2 t3 t4 hV
  have hND := tetNondeg_of_triad j t1 t2 t3 t4 hV
  have hA := hPR j t1 t2 t3 t4 hV
  have hph := tendsto_reggeAction_lengths_sub j hND
  set v : ℝ := vol2 (j 0) (j 1) (j 2) (j 3) (j 4) (j 5) with hv
  -- the shifted squared volume, rescaled: vτ(λ) = vol2 (j + (1/2)/λ)
  set vt : ℕ → ℝ := fun lam => vol2 ((j 0 : ℝ) + (1 / 2 / lam) * 1) ((j 1 : ℝ) + (1 / 2 / lam) * 1)
    ((j 2 : ℝ) + (1 / 2 / lam) * 1) ((j 3 : ℝ) + (1 / 2 / lam) * 1) ((j 4 : ℝ) + (1 / 2 / lam) * 1)
    ((j 5 : ℝ) + (1 / 2 / lam) * 1) with hvt
  have hvt_lim : Tendsto vt atTop (𝓝 v) := by
    have hc : Continuous fun t : ℝ => vol2 ((j 0 : ℝ) + t * 1) ((j 1 : ℝ) + t * 1)
        ((j 2 : ℝ) + t * 1) ((j 3 : ℝ) + t * 1) ((j 4 : ℝ) + t * 1) ((j 5 : ℝ) + t * 1) := by
      unfold vol2; fun_prop
    have h0 := (hc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
    convert h0 using 2
    · rw [hvt]; funext n; simp [Function.comp_def]
    · simp [hv]
  -- the prefactor function `x ↦ √(12 π √x)`
  set pf : ℝ → ℝ := fun x => Real.sqrt (12 * π * Real.sqrt x) with hpf
  have hpf_c : Continuous pf := by rw [hpf]; fun_prop
  have hpf_pos : 0 < pf v := by
    rw [hpf]; positivity
  have hρ : Tendsto (fun lam => pf v / pf (vt lam)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := pf v)).div ((hpf_c.tendsto v).comp hvt_lim) hpf_pos.ne'
    rwa [div_self hpf_pos.ne'] at this
  -- name the pieces
  set A : ℕ → ℝ := fun lam => Real.sqrt (12 * π * Real.sqrt (vol2 (lengths j lam 0)
    (lengths j lam 1) (lengths j lam 2) (lengths j lam 3) (lengths j lam 4) (lengths j lam 5))) *
      sixJScaled j lam with hAdef
  set B : ℕ → ℝ := fun lam => Real.cos (reggeAction (lengths j lam) + π / 4) with hBdef
  set C : ℕ → ℝ := fun lam => Real.cos (∑ e, ((lam : ℝ) * j e + 1 / 2) *
    extAngles (fun e => (j e : ℝ)) e + π / 4) with hCdef
  set ρ : ℕ → ℝ := fun lam => pf v / pf (vt lam) with hρdef
  have hAB : Tendsto (fun lam => A lam - B lam) atTop (𝓝 0) := hA
  have hphn : Tendsto (fun lam : ℕ => ‖reggeAction (lengths j lam) -
      ∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles (fun e => (j e : ℝ)) e‖) atTop (𝓝 0) := by
    simpa using hph.norm
  have hBC : Tendsto (fun lam => B lam - C lam) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun lam => ?_) hphn
    simp only [hBdef, hCdef, Real.norm_eq_abs]
    calc |Real.cos (reggeAction (lengths j lam) + π / 4) -
          Real.cos (∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles (fun e => (j e : ℝ)) e + π / 4)|
        ≤ |reggeAction (lengths j lam) + π / 4 -
          (∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles (fun e => (j e : ℝ)) e + π / 4)| :=
          abs_cos_sub_cos_le _ _
      _ = |reggeAction (lengths j lam) -
          ∑ e, ((lam : ℝ) * j e + 1 / 2) * extAngles (fun e => (j e : ℝ)) e| := by ring_nf
  have hB1 : Tendsto (fun lam => B lam * (ρ lam - 1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun lam => ρ lam - 1) atTop (𝓝 0) := by
      simpa using hρ.sub_const 1
    have hrn : Tendsto (fun lam => ‖ρ lam - 1‖) atTop (𝓝 0) := by simpa using hr.norm
    refine squeeze_zero_norm (fun lam => ?_) hrn
    rw [norm_mul]
    have : ‖B lam‖ ≤ 1 := by simp only [hBdef, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hsum := ((hAB.mul hρ).add hB1).add hBC
  simp only [zero_mul, add_zero, mul_one] at hsum
  refine hsum.congr' ?_
  -- for large λ, the three pieces add up to the unshifted expression
  have hvt_pos : ∀ᶠ lam in atTop, 0 < vt lam := hvt_lim.eventually (lt_mem_nhds (hv ▸ hV))
  filter_upwards [hvt_pos, eventually_ge_atTop 1] with lam hvl hlam
  have hlam0 : lam ≠ 0 := by omega
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hpfv : 0 < pf (vt lam) := by rw [hpf]; positivity
  -- the shifted volume is λ⁶ times the rescaled one
  have hvol : vol2 (lengths j lam 0) (lengths j lam 1) (lengths j lam 2) (lengths j lam 3)
      (lengths j lam 4) (lengths j lam 5) = (lam : ℝ) ^ 6 * vt lam := by
    rw [lengths_eq j hlam0]
    exact vol2_smul _ _ _ _ _ _ _
  have hsq : ∀ x : ℝ, 0 ≤ x → Real.sqrt (12 * π * ((lam : ℝ) ^ 3 * Real.sqrt x)) =
      Real.sqrt ((lam : ℝ) ^ 3) * pf x := by
    intro x _
    rw [hpf, ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hA' : A lam = Real.sqrt ((lam : ℝ) ^ 3) * pf (vt lam) * sixJScaled j lam := by
    simp only [hAdef]
    rw [hvol, Real.sqrt_mul (x := (lam : ℝ) ^ 6) (by positivity) (vt lam),
      show (lam : ℝ) ^ 6 = ((lam : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity), hsq _ hvl.le]
  rw [hsq v hV.le]
  simp only [hρdef, hCdef]
  rw [hA']
  field_simp
  ring

/-- **The Ponzano–Regge asymptotic formula in Roberts' unshifted form**, without hypotheses. -/
theorem ponzanoReggeFormulaUnshifted : PonzanoReggeFormulaUnshifted :=
  ponzanoReggeFormulaUnshifted_of ponzanoReggeFormula

end Lightlike.Asymptotics
