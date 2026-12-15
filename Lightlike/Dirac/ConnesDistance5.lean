import Mathlib
import Lightlike.Dirac.ConnesDistance4

/-!
# Connes' distance on the circle: the general formula

Extends `circConnesDist_eq` (short arcs, `|p - q| ≤ L/2`) to all pairs of points:
the spectral distance on `ℝ / Lℤ` is the geodesic distance `⨅ m : ℤ, |p - q - m L|`
(`= min (|p-q|, L - |p-q|)` after reduction to `|p - q| ≤ L`).

Only `Lightlike.Dirac.circConnesDist` of `ConnesDistance4.lean` is used.
-/

open Real

namespace Lightlike.Dirac

/-- The circle distance is invariant under translating the first point by a period. -/
lemma circConnesDist_add_int_mul (L p q : ℝ) (m : ℤ) :
    circConnesDist L (p + m * L) q = circConnesDist L p q := by
  unfold circConnesDist
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, by rw [hf.1.int_mul m p]⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, by rw [hf.1.int_mul m p]⟩

/-- The circle distance is invariant under translating the second point by a period. -/
lemma circConnesDist_add_int_mul' (L p q : ℝ) (m : ℤ) :
    circConnesDist L p (q + m * L) = circConnesDist L p q := by
  rw [circConnesDist_comm, circConnesDist_add_int_mul, circConnesDist_comm]

/-- Any two points can be brought within `L / 2` by an integer period shift. -/
lemma exists_int_abs_le_half {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    ∃ m : ℤ, |p - q - m * L| ≤ L / 2 := by
  refine ⟨round ((p - q) / L), ?_⟩
  have h := abs_sub_round ((p - q) / L)
  have e : p - q - (round ((p - q) / L) : ℝ) * L = ((p - q) / L - round ((p - q) / L)) * L := by
    field_simp
  rw [e, abs_mul, abs_of_pos hL]
  nlinarith

/-- **Connes' distance on the circle, all pairs**: the spectral distance on `ℝ / Lℤ` (Dirac operator
`D = γ d/dx`) is the geodesic distance `⨅ m : ℤ, |p - q - m L|`. -/
theorem circConnesDist_eq_iInf {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    circConnesDist L p q = ⨅ m : ℤ, |p - q - m * L| := by
  obtain ⟨m, hm⟩ := exists_int_abs_le_half hL p q
  have hshift : circConnesDist L p q = |p - q - m * L| := by
    have h1 := circConnesDist_add_int_mul L (p - m * L) q m
    have e : p - m * L + m * L = p := by ring
    rw [e] at h1
    have h2 : |p - m * L - q| ≤ L / 2 := by rwa [sub_right_comm]
    rw [h1, circConnesDist_eq hL h2, sub_right_comm]
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun m' => circConnesDist_le p q m'
  · rw [hshift]
    exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩ m

/-- Corollary: the circle distance is attained and is at most `L / 2`. -/
theorem circConnesDist_le_half {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    circConnesDist L p q ≤ L / 2 := by
  obtain ⟨m, hm⟩ := exists_int_abs_le_half hL p q
  exact (circConnesDist_le p q m).trans hm

/-! ## The spectral distance with the commutator norm on `L²(ℝ/Lℤ)`

Martinetti (arXiv:1604.00499, eqs. (2.7)-(2.10)) defines the spectral distance as the supremum of
`|f(p) - f(q)|` over the elements `f` of the algebra with `‖[D, f]‖ ≤ 1`, in the operator norm on the Hilbert
space. Here the algebra is the smooth `L`-periodic complex functions, the Hilbert space is `L²(ℝ/Lℤ)` (`circL2`:
the `L²` norm over one period), and `D = -i d/dx` (`circDirac`) acts on the dense domain of smooth `L`-periodic
functions (`CircDom`). `[D, f]` is multiplication by `-i f'`, a bounded operator, so its operator norm is the
supremum of `‖[D, f] ψ‖` over the unit ball of the dense domain (`circCommNorm`). That norm is `sup ‖f'‖`
(`circCommNorm_eq`), and the spectral distance is the geodesic distance (`circSpecDist_eq_iInf`).
-/

open scoped ContDiff

/-- The `L²` norm over one period `[0, L]`. -/
noncomputable def circL2 (L : ℝ) (ψ : ℝ → ℂ) : ℝ := √(∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2)

/-- Smooth `L`-periodic complex functions: the algebra, and the dense domain of `D`. -/
def CircDom (L : ℝ) (ψ : ℝ → ℂ) : Prop := Function.Periodic ψ L ∧ ContDiff ℝ ∞ ψ

/-- The Dirac operator `D = -i d/dx` of the circle. -/
noncomputable def circDirac (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => -Complex.I * deriv ψ x

/-- The commutator `[D, f] ψ = D (f ψ) - f D ψ`. -/
noncomputable def circComm (f ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun x => circDirac (fun y => f y * ψ y) x - f x * circDirac ψ x

/-- The operator norm of `[D, f]` on `L²(ℝ/Lℤ)`: the supremum of `‖[D, f] ψ‖` over the unit ball of the dense
domain. -/
noncomputable def circCommNorm (L : ℝ) (f : ℝ → ℂ) : ℝ :=
  sSup {r | ∃ ψ, CircDom L ψ ∧ circL2 L ψ ≤ 1 ∧ r = circL2 L (circComm f ψ)}

/-- Martinetti's spectral distance (2.7) between the points `p, q` of the circle: the supremum of
`‖f p - f q‖` over the smooth `L`-periodic complex `f` with `‖[D, f]‖ ≤ 1`. -/
noncomputable def circSpecDist (L p q : ℝ) : ℝ :=
  sSup {r | ∃ f : ℝ → ℂ, CircDom L f ∧ circCommNorm L f ≤ 1 ∧ r = ‖f p - f q‖}

lemma deriv_periodic_of_periodic {L : ℝ} {f : ℝ → ℂ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x => by
  rw [← deriv_comp_add_const]
  congr 1
  funext y
  exact hf y

lemma CircDom.differentiable {L : ℝ} {ψ : ℝ → ℂ} (h : CircDom L ψ) : Differentiable ℝ ψ :=
  h.2.differentiable (by simp)

lemma CircDom.continuous_deriv {L : ℝ} {ψ : ℝ → ℂ} (h : CircDom L ψ) : Continuous (deriv ψ) :=
  h.2.continuous_deriv (by simp)

/-- `[D, f] = -i f'` (Leibniz). -/
lemma circComm_apply {f ψ : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hψ : DifferentiableAt ℝ ψ x) :
    circComm f ψ x = -Complex.I * deriv f x * ψ x := by
  have h := hf.hasDerivAt.mul hψ.hasDerivAt
  simp only [circComm, circDirac]
  rw [show deriv (fun y => f y * ψ y) x = _ from h.deriv]
  ring

lemma norm_circComm_sq {L : ℝ} {f ψ : ℝ → ℂ} (hf : CircDom L f) (hψ : CircDom L ψ) (x : ℝ) :
    ‖circComm f ψ x‖ ^ 2 = ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  rw [circComm_apply (hf.differentiable x) (hψ.differentiable x), norm_mul, norm_mul, norm_neg,
    Complex.norm_I, one_mul, mul_pow]

lemma bddAbove_norm_deriv {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : CircDom L f) :
    BddAbove (Set.range fun x => ‖deriv f x‖) := by
  have hp : Function.Periodic (fun x => ‖deriv f x‖) L := fun x => by
    simp only [deriv_periodic_of_periodic hf.1 x]
  exact (hp.compact_of_continuous hL.ne' (continuous_norm.comp hf.continuous_deriv)).bddAbove

lemma circL2_circComm {L : ℝ} {f ψ : ℝ → ℂ} (hf : CircDom L f) (hψ : CircDom L ψ) :
    circL2 L (circComm f ψ) = √(∫ x in (0 : ℝ)..L, ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  unfold circL2
  congr 1
  exact intervalIntegral.integral_congr fun x _ => norm_circComm_sq hf hψ x

/-- Upper bound: `‖[D, f] ψ‖ ≤ (sup ‖f'‖) ‖ψ‖`. -/
lemma circL2_circComm_le {L : ℝ} (hL : 0 < L) {f ψ : ℝ → ℂ} (hf : CircDom L f) (hψ : CircDom L ψ) :
    circL2 L (circComm f ψ) ≤ (⨆ x, ‖deriv f x‖) * circL2 L ψ := by
  set B := ⨆ x, ‖deriv f x‖
  have hB : ∀ x, ‖deriv f x‖ ≤ B := fun x => le_ciSup (bddAbove_norm_deriv hL hf) x
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc1 : Continuous fun x => ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2 :=
    ((continuous_norm.comp hf.continuous_deriv).pow 2).mul ((continuous_norm.comp hψ.2.continuous).pow 2)
  have hc2 : Continuous fun x => B ^ 2 * ‖ψ x‖ ^ 2 :=
    continuous_const.mul ((continuous_norm.comp hψ.2.continuous).pow 2)
  have hmono : ∫ x in (0 : ℝ)..L, ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..L, B ^ 2 * ‖ψ x‖ ^ 2 :=
    intervalIntegral.integral_mono_on hL.le (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
      fun x _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (by positivity)
  rw [circL2_circComm hf hψ, circL2, intervalIntegral.integral_const_mul] at *
  calc √(∫ x in (0 : ℝ)..L, ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2)
      ≤ √(B ^ 2 * ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2) := Real.sqrt_le_sqrt hmono
    _ = B * √(∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0]

lemma circCommNorm_bdd {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : CircDom L f) :
    BddAbove {r | ∃ ψ, CircDom L ψ ∧ circL2 L ψ ≤ 1 ∧ r = circL2 L (circComm f ψ)} := by
  refine ⟨⨆ x, ‖deriv f x‖, ?_⟩
  rintro r ⟨ψ, hψ, h1, rfl⟩
  have hB0 : 0 ≤ ⨆ x, ‖deriv f x‖ := (norm_nonneg _).trans (le_ciSup (bddAbove_norm_deriv hL hf) 0)
  exact (circL2_circComm_le hL hf hψ).trans (by simpa using mul_le_mul_of_nonneg_left h1 hB0)

/-- A smooth periodic bump: positive within `δ` of `x₀` (mod `L`), zero elsewhere. -/
noncomputable def circBump (L x₀ δ : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition (cos (2 * π * (x - x₀) / L) - cos (2 * π * δ / L))

lemma circBump_periodic {L : ℝ} (hL : 0 < L) (x₀ δ : ℝ) : Function.Periodic (circBump L x₀ δ) L := fun x => by
  unfold circBump
  rw [show 2 * π * (x + L - x₀) / L = 2 * π * (x - x₀) / L + 2 * π by field_simp; ring, cos_add_two_pi]

lemma contDiff_circBump (L x₀ δ : ℝ) : ContDiff ℝ ∞ (circBump L x₀ δ) := by
  unfold circBump
  exact Real.smoothTransition.contDiff.comp ((by fun_prop : ContDiff ℝ ∞ fun x : ℝ =>
    cos (2 * π * (x - x₀) / L)).sub contDiff_const)

/-- Where the bump is nonzero, `x` is within `δ` of `x₀` modulo `L`. -/
lemma exists_near_of_circBump_ne {L : ℝ} (hL : 0 < L) {x₀ δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ L / 2)
    (h : circBump L x₀ δ x ≠ 0) : ∃ m : ℤ, |x - x₀ - m * L| < δ := by
  have hpos : cos (2 * π * δ / L) < cos (2 * π * (x - x₀) / L) := by
    by_contra hle
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hle]))
  obtain ⟨m, hm⟩ := exists_int_abs_le_half hL x x₀
  refine ⟨m, ?_⟩
  by_contra hge
  push_neg at hge
  have e : cos (2 * π * (x - x₀) / L) = cos (2 * π * |x - x₀ - m * L| / L) := by
    rw [show 2 * π * |x - x₀ - m * L| / L = |2 * π * (x - x₀ - m * L) / L| by
      simp only [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hL], Real.cos_abs,
      show 2 * π * (x - x₀ - m * L) / L = 2 * π * (x - x₀) / L - (m : ℤ) * (2 * π) by field_simp,
      Real.cos_sub_int_mul_two_pi]
  have hle : cos (2 * π * |x - x₀ - m * L| / L) ≤ cos (2 * π * δ / L) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (by positivity) hL.le)
      (by rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos])
      (by gcongr)
  linarith

/-- Lower bound: `sup ‖f'‖ ≤ ‖[D, f]‖`. -/
lemma le_circCommNorm {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : CircDom L f) (x₀ : ℝ) :
    ‖deriv f x₀‖ ≤ circCommNorm L f := by
  have hbdd := circCommNorm_bdd hL hf
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.le.trans (le_csSup hbdd ⟨0, ⟨fun _ => rfl, contDiff_const⟩, by simp [circL2],
      by simp [circL2, circComm, circDirac]⟩)
  -- `δ`: `c < ‖f'‖` within `δ` of `x₀`
  have hev : ∀ᶠ y in nhds x₀, c < ‖deriv f y‖ :=
    ((continuous_norm.comp hf.continuous_deriv).tendsto x₀).eventually (lt_mem_nhds hc)
  obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min ε (L / 4) with hδdef
  have hδ0 : 0 < δ := lt_min hε (by positivity)
  have hδL : δ ≤ L / 4 := min_le_right _ _
  set b := circBump L x₀ δ
  have hbc : Continuous b := (contDiff_circBump L x₀ δ).continuous
  -- the bump has positive `L²` mass
  set J := ∫ x in (0 : ℝ)..L, b x ^ 2 with hJ
  have hJpos : 0 < J := by
    have hper : Function.Periodic (fun x => b x ^ 2) L := fun x => by
      simp only [b, circBump_periodic hL x₀ δ x]
    have e : J = ∫ x in (x₀ - L / 2)..(x₀ - L / 2 + L), b x ^ 2 := by
      have h := hper.intervalIntegral_add_eq 0 (x₀ - L / 2)
      rw [zero_add] at h
      rw [hJ, h]
    have hin : 0 < ∫ x in (x₀ - δ)..(x₀ + δ), b x ^ 2 := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hbc.pow 2).intervalIntegrable _ _)
        (fun x hx => pow_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)) 2) (by linarith)
      have hx' : |x - x₀| < δ := abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have e2 : cos (2 * π * (x - x₀) / L) = cos (2 * π * |x - x₀| / L) := by
        rw [← Real.cos_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hL]
      rw [e2]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (by rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos]) (by gcongr)
    rw [e]
    refine hin.trans_le (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x => by positivity) ((hbc.pow 2).intervalIntegrable _ _))
  -- the normalised bump
  set ψ : ℝ → ℂ := fun x => ((√J)⁻¹ * b x : ℝ) with hψdef
  have hψ : CircDom L ψ := ⟨fun x => by simp only [hψdef, b, circBump_periodic hL x₀ δ x],
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_circBump L x₀ δ))⟩
  have hnorm : ∀ x, ‖ψ x‖ ^ 2 = J⁻¹ * b x ^ 2 := fun x => by
    simp only [hψdef, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt hJpos.le]
  have hψ1 : circL2 L ψ = 1 := by
    rw [circL2, intervalIntegral.integral_congr (fun x _ => hnorm x), intervalIntegral.integral_const_mul,
      ← hJ, inv_mul_cancel₀ hJpos.ne', Real.sqrt_one]
  -- `‖[D, f] ψ‖ ≥ c`
  have hpt : ∀ x, c ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
    by_cases hb : b x = 0
    · simp [hψdef, hb]
    obtain ⟨m, hm⟩ := exists_near_of_circBump_ne hL hδ0.le (hδL.trans (by linarith)) hb
    have hd : deriv f x = deriv f (x - m * L) := ((deriv_periodic_of_periodic hf.1).sub_int_mul_eq m).symm
    have hlt : c < ‖deriv f (x - m * L)‖ :=
      hεc (by rw [Real.dist_eq, show x - m * L - x₀ = x - x₀ - m * L by ring]; exact hm.trans_le (min_le_left _ _))
    rw [hd]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hlt.le 2) (by positivity)
  have hcomm : c ≤ circL2 L (circComm f ψ) := by
    rw [circL2_circComm hf hψ]
    have hc1 : Continuous fun x => c ^ 2 * ‖ψ x‖ ^ 2 :=
      continuous_const.mul ((continuous_norm.comp hψ.2.continuous).pow 2)
    have hc2 : Continuous fun x => ‖deriv f x‖ ^ 2 * ‖ψ x‖ ^ 2 :=
      ((continuous_norm.comp hf.continuous_deriv).pow 2).mul ((continuous_norm.comp hψ.2.continuous).pow 2)
    have h := intervalIntegral.integral_mono_on hL.le
      (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
      (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
      fun x _ => hpt x
    rw [intervalIntegral.integral_const_mul] at h
    have h1 : ∫ x in (0 : ℝ)..L, ‖ψ x‖ ^ 2 = 1 := by
      have := hψ1; rw [circL2, Real.sqrt_eq_one] at this; exact this
    rw [h1, mul_one] at h
    calc c = √(c ^ 2) := (Real.sqrt_sq hc0).symm
      _ ≤ _ := Real.sqrt_le_sqrt h
  exact hcomm.trans (le_csSup hbdd ⟨ψ, hψ, hψ1.le, rfl⟩)

/-- **The commutator norm is the supremum of `‖f'‖`.** -/
theorem circCommNorm_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : CircDom L f) :
    circCommNorm L f = ⨆ x, ‖deriv f x‖ := by
  refine le_antisymm (csSup_le ⟨0, 0, ⟨fun _ => rfl, contDiff_const⟩, by simp [circL2],
      by simp [circL2, circComm, circDirac]⟩ ?_) (ciSup_le fun x => le_circCommNorm hL hf x)
  rintro r ⟨ψ, hψ, h1, rfl⟩
  have hB0 : 0 ≤ ⨆ x, ‖deriv f x‖ := (norm_nonneg _).trans (le_ciSup (bddAbove_norm_deriv hL hf) 0)
  exact (circL2_circComm_le hL hf hψ).trans (by simpa using mul_le_mul_of_nonneg_left h1 hB0)

lemma circCommNorm_le_one_iff {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : CircDom L f) :
    circCommNorm L f ≤ 1 ↔ ∀ x, ‖deriv f x‖ ≤ 1 := by
  rw [circCommNorm_eq hL hf]
  exact ciSup_le_iff (bddAbove_norm_deriv hL hf)

/-- Upper bound: a test function moves by at most `|p - q - m L|`. -/
lemma norm_sub_le_of_circ {L : ℝ} {f : ℝ → ℂ} (hf : CircDom L f) (h1 : ∀ x, ‖deriv f x‖ ≤ 1)
    (p q : ℝ) (m : ℤ) : ‖f p - f q‖ ≤ |p - q - m * L| := by
  have hper : f (q + m * L) = f q := by simpa [add_comm] using hf.1.int_mul m q
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1)
    (fun x _ => hf.differentiable x) (fun x _ => h1 x) (Set.mem_univ (q + m * L)) (Set.mem_univ p)
  rw [hper] at h
  have e : p - (q + m * L) = p - q - m * L := by ring
  simpa [Real.norm_eq_abs, e] using h

lemma circSpecDist_bdd {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    BddAbove {r | ∃ f : ℝ → ℂ, CircDom L f ∧ circCommNorm L f ≤ 1 ∧ r = ‖f p - f q‖} :=
  ⟨|p - q|, by
    rintro r ⟨f, hf, h1, rfl⟩
    simpa using norm_sub_le_of_circ hf ((circCommNorm_le_one_iff hL hf).1 h1) p q 0⟩

lemma contDiff_top_circFn (w : ℝ) {k : ℝ} (hk : 1 < k) : ContDiff ℝ ∞ (circFn w k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ => cos (w * x) / k) x :=
    ((contDiff_const.mul contDiff_id).cos.div_const k).contDiffAt
  have h2 : ContDiffAt ℝ ∞ arcsin ((fun x : ℝ => cos (w * x) / k) x) :=
    contDiffAt_arcsin (cos_div_ne_neg_one hk (w * x)) (cos_div_ne_one hk (w * x))
  exact contDiffAt_const.mul (ContDiffAt.comp (g := arcsin) x h2 h1)

/-- The smooth approximants `circFn`, translated and cast to `ℂ`, are test functions. -/
lemma circDom_circFn {L : ℝ} (hL : 0 < L) {k : ℝ} (hk : 1 < k) (q : ℝ) :
    CircDom L (fun x => (circFn (2 * π / L) k (x - q) : ℂ)) ∧
      circCommNorm L (fun x => (circFn (2 * π / L) k (x - q) : ℂ)) ≤ 1 := by
  have hl := lipCirc_circFn hL hk q
  have hd : CircDom L (fun x => (circFn (2 * π / L) k (x - q) : ℂ)) :=
    ⟨fun x => by simp only [hl.1 x],
      Complex.ofRealCLM.contDiff.comp ((contDiff_top_circFn _ hk).comp (contDiff_id.sub contDiff_const))⟩
  refine ⟨hd, (circCommNorm_le_one_iff hL hd).2 fun x => ?_⟩
  have hdiff : DifferentiableAt ℝ (fun y => circFn (2 * π / L) k (y - q)) x :=
    ((contDiff_top_circFn _ hk).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x
  have hdx : HasDerivAt (fun y => (circFn (2 * π / L) k (y - q) : ℂ))
      ((deriv (fun y => circFn (2 * π / L) k (y - q)) x : ℝ) : ℂ) x :=
    hdiff.hasDerivAt.ofReal_comp
  rw [hdx.deriv, Complex.norm_real, Real.norm_eq_abs]
  exact hl.2.2 x

lemma circSpecDist_shift {L : ℝ} (p q : ℝ) (m : ℤ) : circSpecDist L (p - m * L) q = circSpecDist L p q := by
  unfold circSpecDist
  congr 1
  ext r
  constructor <;> rintro ⟨f, hf, h1, rfl⟩ <;> exact ⟨f, hf, h1, by rw [hf.1.sub_int_mul_eq m]⟩

lemma circSpecDist_comm (L p q : ℝ) : circSpecDist L p q = circSpecDist L q p := by
  unfold circSpecDist
  congr 1
  ext r
  constructor <;> rintro ⟨f, hf, h1, rfl⟩ <;> exact ⟨f, hf, h1, norm_sub_rev _ _⟩

lemma le_circSpecDist_aux {L : ℝ} (hL : 0 < L) (q : ℝ) {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ L / 2) :
    d ≤ circSpecDist L (q + d) q := by
  have hω : 0 < 2 * π / L := by positivity
  have h1 : 0 ≤ 2 * π / L * d := by positivity
  have h2 : 2 * π / L * d ≤ π := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    nlinarith [Real.pi_pos]
  have hT := (circFn_gap_tendsto hω h1 h2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  refine le_of_tendsto hT (eventually_nhdsWithin_of_forall fun k hk => ?_)
  have hk' : 1 < k := hk
  obtain ⟨hd', h1'⟩ := circDom_circFn hL hk' q
  have hmem := le_csSup (circSpecDist_bdd hL (q + d) q) ⟨_, hd', h1', rfl⟩
  refine le_trans ?_ hmem
  have : circFn (2 * π / L) k (q + d - q) = circFn (2 * π / L) k d := by rw [add_sub_cancel_left]
  simp only [sub_self, this, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← neg_sub]
  exact neg_le_abs _ |>.trans' (le_refl _)

/-- **Connes' distance on the circle with the commutator norm** (Martinetti (2.7), (2.10)): the spectral
distance on `L²(ℝ/Lℤ)` with `D = -i d/dx` and the smooth periodic complex functions is the geodesic distance
`⨅ m : ℤ, |p - q - m L|`. -/
theorem circSpecDist_eq_iInf {L : ℝ} (hL : 0 < L) (p q : ℝ) :
    circSpecDist L p q = ⨅ m : ℤ, |p - q - m * L| := by
  have hne : Nonempty ℤ := ⟨0⟩
  have hbdd : BddBelow (Set.range fun m : ℤ => |p - q - m * L|) := ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  refine le_antisymm (le_ciInf fun m => csSup_le ⟨_, 0, ⟨fun _ => rfl, contDiff_const⟩,
      (circCommNorm_le_one_iff hL ⟨fun _ => rfl, contDiff_const⟩).2 fun x => by simp, rfl⟩
    (by rintro r ⟨f, hf, h1, rfl⟩; exact norm_sub_le_of_circ hf ((circCommNorm_le_one_iff hL hf).1 h1) p q m)) ?_
  obtain ⟨m, hm⟩ := exists_int_abs_le_half hL p q
  refine (ciInf_le hbdd m).trans ?_
  rw [← circSpecDist_shift p q m]
  set p' := p - m * L
  have hp' : p - q - m * L = p' - q := by ring
  rw [hp'] at hm ⊢
  rcases le_total q p' with hqp | hpq
  · have := le_circSpecDist_aux hL q (sub_nonneg.mpr hqp) (by rwa [abs_of_nonneg (sub_nonneg.mpr hqp)] at hm)
    rw [show q + (p' - q) = p' by ring] at this
    rwa [abs_of_nonneg (sub_nonneg.mpr hqp)]
  · rw [circSpecDist_comm, abs_sub_comm] at *
    have := le_circSpecDist_aux hL p' (sub_nonneg.mpr hpq) (by rwa [abs_of_nonneg (sub_nonneg.mpr hpq)] at hm)
    rw [show p' + (q - p') = q by ring] at this
    rwa [abs_of_nonneg (sub_nonneg.mpr hpq)]

end Lightlike.Dirac
