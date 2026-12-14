import Lightlike.Spacetime.OpenCoordMetric
import Lightlike.Spacetime.Causal.TimeOrientation
import Lightlike.Spacetime.Causal.Ladder
import Lightlike.Spacetime.Causal.OpenSegment
import Lightlike.Spacetime.Causal.BasicRelations

/-!
# Anti-de Sitter space in every dimension as a manifold, and its time orientation

Global `AdS_{d+1}` of radius `1` (the universal cover) in the coordinates `(t, y₁, …, y_d)`, `t ∈ ℝ`, with `y` in the
open unit ball `r² = Σ y_i² < 1` of `ℝ^d`: an open subset `ℝ × B^d` of `ℝ^{d+1}` with the metric
`-((1 + r²)/(1 - r²))² dt² + (4/(1 - r²)²) Σ dy_i²`. With `r_hyp = 2r/(1 - r²) = sinh ρ`, `cosh ρ = (1 + r²)/(1 - r²)`
this is `-cosh²ρ dt² + dρ² + sinh²ρ dΩ²`, the spatial part being the Poincaré ball metric of hyperbolic space `H^d`.
`adsBallMetric d` is the Lorentzian metric of the manifold `adsBallOpen d` (`openMetric`) and `adsBallOrientation d` the
time orientation `∂_t`. For `d ≥ 1` the space is not globally hyperbolic (`adsBall_not_globallyHyperbolic`): the causal
diamond from `(0, 0)` to `(4, 0)` contains the points `(2, R e₁)` for every `|R| < 1`, so the continuous function `y₁`
has no maximum on it.
-/

open Matrix Real Set Filter Topology Manifold Bundle
open scoped ContDiff

noncomputable section

namespace Lightlike

/-- The squared radius `r² = y₁² + ⋯ + y_d²` of the spatial part of a point `(t, y₁, …, y_d)` of `ℝ^{d+1}`. -/
def adsBallRadSq (d : ℕ) (y : Fin (d + 1) → ℝ) : ℝ := ∑ i : Fin d, y i.succ ^ 2

/-- The squared radius is nonnegative. -/
lemma adsBallRadSq_nonneg (d : ℕ) (y : Fin (d + 1) → ℝ) : 0 ≤ adsBallRadSq d y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared radius is a smooth function of the coordinates. -/
lemma contDiff_adsBallRadSq (d : ℕ) : ContDiff ℝ ∞ (adsBallRadSq d) := by
  unfold adsBallRadSq
  refine ContDiff.sum fun i _ => ?_
  exact (by fun_prop : ContDiff ℝ ∞ fun y : Fin (d + 1) → ℝ => y i.succ).pow 2

/-- The region `ℝ × {r² < 1}` of `ℝ^{d+1}`: any time, spatial part in the open unit ball. -/
def adsBallU (d : ℕ) : Set (Fin (d + 1) → ℝ) := {y | adsBallRadSq d y < 1}

/-- The region `ℝ × {r² < 1}` is open. -/
theorem isOpen_adsBallU (d : ℕ) : IsOpen (adsBallU d) :=
  isOpen_lt (contDiff_adsBallRadSq d).continuous continuous_const

/-- On the region `1 - r²` is positive. -/
lemma one_sub_pos_of_mem_adsBallU {d : ℕ} {y : Fin (d + 1) → ℝ} (hy : y ∈ adsBallU d) :
    0 < 1 - adsBallRadSq d y :=
  sub_pos.2 hy

/-- On the region `1 + r²` is positive. -/
lemma one_add_pos_adsBallRadSq (d : ℕ) (y : Fin (d + 1) → ℝ) : 0 < 1 + adsBallRadSq d y := by
  have := adsBallRadSq_nonneg d y
  linarith

/-- Each spatial coordinate of a point of the region has absolute value less than `1`, as `y_i² ≤ r² < 1`. -/
lemma abs_coord_lt_one_of_mem_adsBallU {d : ℕ} {y : Fin (d + 1) → ℝ} (hy : y ∈ adsBallU d) (i : Fin d) :
    |y i.succ| < 1 := by
  have h1 : y i.succ ^ 2 ≤ adsBallRadSq d y :=
    Finset.single_le_sum (f := fun j : Fin d => y j.succ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_lt_one_iff_abs_lt_one _).1 (lt_of_le_of_lt h1 hy)

/-- The diagonal of the `AdS_{d+1}` metric: `-((1 + r²)/(1 - r²))²` for the time coordinate and `4/(1 - r²)²` for each
spatial coordinate. -/
def adsBallDiag (d : ℕ) (y : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  if (i : ℕ) = 0 then -(((1 + adsBallRadSq d y) / (1 - adsBallRadSq d y)) ^ 2)
  else 4 / (1 - adsBallRadSq d y) ^ 2

/-- The time component of the metric is `-((1 + r²)/(1 - r²))² = -cosh²ρ`. -/
lemma adsBallDiag_zero (d : ℕ) (y : Fin (d + 1) → ℝ) :
    adsBallDiag d y 0 = -(((1 + adsBallRadSq d y) / (1 - adsBallRadSq d y)) ^ 2) := by
  simp [adsBallDiag]

/-- Each spatial component of the metric is `4/(1 - r²)²`. -/
lemma adsBallDiag_succ (d : ℕ) (y : Fin (d + 1) → ℝ) (j : Fin d) :
    adsBallDiag d y j.succ = 4 / (1 - adsBallRadSq d y) ^ 2 := by
  simp [adsBallDiag]

/-- The metric of global `AdS_{d+1}` of radius `1` (universal cover) in the coordinates `(t, y)`:
`diag(-((1 + r²)/(1 - r²))², 4/(1 - r²)², …, 4/(1 - r²)²)`, that is `-cosh²ρ dt² + dρ² + sinh²ρ dΩ²` with
`sinh ρ = 2r/(1 - r²)`, `cosh ρ = (1 + r²)/(1 - r²)`; its spatial part is the Poincaré ball metric of `H^d`. -/
def adsBallCMetric (d : ℕ) (y : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  diagonal (adsBallDiag d y)

/-- The `AdS_{d+1}` metric is a smooth, symmetric, nondegenerate coordinate metric on `ℝ × B^d`. -/
theorem isCoordMetric_adsBall (d : ℕ) : IsCoordMetric (adsBallCMetric d) (adsBallU d) := by
  have hr : ContDiffOn ℝ ∞ (adsBallRadSq d) (adsBallU d) := (contDiff_adsBallRadSq d).contDiffOn
  have hne : ∀ y ∈ adsBallU d, 1 - adsBallRadSq d y ≠ 0 := fun y hy => (one_sub_pos_of_mem_adsBallU hy).ne'
  have hden : ContDiffOn ℝ ∞ (fun y => 1 - adsBallRadSq d y) (adsBallU d) := contDiffOn_const.sub hr
  refine isCoordMetric_diagonal (adsBallDiag d) (isOpen_adsBallU d) (fun i => ?_) fun y hy i => ?_
  · induction i using Fin.cases with
    | zero =>
      simp only [adsBallDiag_zero]
      exact (((contDiffOn_const.add hr).div hden hne).pow 2).neg
    | succ j =>
      simp only [adsBallDiag_succ]
      exact contDiffOn_const.div (hden.pow 2) fun y hy => pow_ne_zero 2 (hne y hy)
  · have hp := one_sub_pos_of_mem_adsBallU hy
    have hq := one_add_pos_adsBallRadSq d y
    induction i using Fin.cases with
    | zero =>
      rw [adsBallDiag_zero]
      exact neg_ne_zero.2 (pow_pos (div_pos hq hp) 2).ne'
    | succ j =>
      rw [adsBallDiag_succ]
      exact (div_pos (by norm_num) (pow_pos hp 2)).ne'

/-- The square root of the metric: `(1 + r²)/(1 - r²)` for the time coordinate and `2/(1 - r²)` for each spatial
coordinate, so that the metric is `Pᵀ η P` with `P` diagonal and `η = diag(-1, 1, …, 1)`. -/
def adsBallScale (d : ℕ) (y : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  if (i : ℕ) = 0 then (1 + adsBallRadSq d y) / (1 - adsBallRadSq d y) else 2 / (1 - adsBallRadSq d y)

/-- The time entry of the square root of the metric is `(1 + r²)/(1 - r²)`. -/
lemma adsBallScale_zero (d : ℕ) (y : Fin (d + 1) → ℝ) :
    adsBallScale d y 0 = (1 + adsBallRadSq d y) / (1 - adsBallRadSq d y) := by
  simp [adsBallScale]

/-- Each spatial entry of the square root of the metric is `2/(1 - r²)`. -/
lemma adsBallScale_succ (d : ℕ) (y : Fin (d + 1) → ℝ) (j : Fin d) :
    adsBallScale d y j.succ = 2 / (1 - adsBallRadSq d y) := by
  simp [adsBallScale]

/-- **The `AdS_{d+1}` metric has Lorentzian signature** on `ℝ × B^d`: it is `Pᵀ η P` with `P` the invertible diagonal
matrix with entries `(1 + r²)/(1 - r²)` and `2/(1 - r²)`. -/
theorem adsBall_isLorentzian (d : ℕ) : IsLorentzianCoordMetric (adsBallCMetric d) (adsBallU d) :=
  ⟨isCoordMetric_adsBall d, fun y hy => by
    have hp := one_sub_pos_of_mem_adsBallU hy
    have hq := one_add_pos_adsBallRadSq d y
    refine ⟨diagonal (adsBallScale d y), ?_, ?_⟩
    · rw [Matrix.det_diagonal]
      refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_).isUnit
      induction i using Fin.cases with
      | zero => rw [adsBallScale_zero]; exact (div_pos hq hp).ne'
      | succ j => rw [adsBallScale_succ]; exact (div_pos (by norm_num) hp).ne'
    · rw [adsBallCMetric, eta, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i => ?_)
      induction i using Fin.cases with
      | zero =>
        have he : etaDiag (0 : Fin (d + 1)) = -1 := by simp [etaDiag]
        rw [adsBallDiag_zero, adsBallScale_zero, he]
        ring
      | succ j =>
        have he : etaDiag j.succ = 1 := by simp [etaDiag]
        rw [adsBallDiag_succ, adsBallScale_succ, he]
        field_simp
        ring⟩

/-- Global `AdS_{d+1}` as an open subset of `ℝ^{d+1}`. -/
def adsBallOpen (d : ℕ) : TopologicalSpace.Opens (Fin (d + 1) → ℝ) := ⟨adsBallU d, isOpen_adsBallU d⟩

/-- **Global anti-de Sitter space in `d + 1` dimensions** (radius `1`, universal cover): the Lorentzian metric
`-cosh²ρ dt² + dρ² + sinh²ρ dΩ²` on `ℝ × B^d`, in the ball coordinates `r = tanh (ρ/2)`. -/
def adsBallMetric (d : ℕ) : LorentzianMetric 𝓘(ℝ, Fin (d + 1) → ℝ) (adsBallOpen d) (d + 1) :=
  openMetric (adsBallOpen d) (adsBallCMetric d) (adsBall_isLorentzian d)

/-- The `AdS_{d+1}` metric on two vectors `v`, `w` at a point with squared radius `r²`:
`-((1 + r²)/(1 - r²))² v₀ w₀ + (4/(1 - r²)²) Σ_i v_i w_i`. -/
lemma adsBallCMetric_form (d : ℕ) (y v w : Fin (d + 1) → ℝ) :
    matForm (adsBallCMetric d y) v w = -(((1 + adsBallRadSq d y) / (1 - adsBallRadSq d y)) ^ 2 * (v 0 * w 0)) +
      4 / (1 - adsBallRadSq d y) ^ 2 * ∑ i : Fin d, v i.succ * w i.succ := by
  rw [matForm_apply]
  simp only [adsBallCMetric, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ, adsBallDiag_zero, Finset.mul_sum]
  have h : ∑ i : Fin d, v i.succ * adsBallDiag d y i.succ * w i.succ =
      ∑ i : Fin d, 4 / (1 - adsBallRadSq d y) ^ 2 * (v i.succ * w i.succ) :=
    Finset.sum_congr rfl fun i _ => by rw [adsBallDiag_succ]; ring
  rw [h]
  ring

/-- The orientation vector field `∂_t` has negative squared norm `-((1 + r²)/(1 - r²))²` at every point. -/
lemma adsBallCMetric_time_neg (d : ℕ) {y : Fin (d + 1) → ℝ} (hy : y ∈ adsBallU d) :
    matForm (adsBallCMetric d y) (Pi.single 0 1) (Pi.single 0 1) < 0 := by
  have hp := one_sub_pos_of_mem_adsBallU hy
  have hq := one_add_pos_adsBallRadSq d y
  rw [adsBallCMetric_form]
  have h0 : ∀ i : Fin d, (Pi.single 0 1 : Fin (d + 1) → ℝ) i.succ = 0 := fun i =>
    Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
  simp only [h0, mul_zero, Finset.sum_const_zero, Pi.single_eq_same, mul_one, add_zero]
  exact neg_neg_of_pos (pow_pos (div_pos hq hp) 2)

/-- **The time orientation `∂_t` of `AdS_{d+1}`.** -/
def adsBallOrientation (d : ℕ) : Causal.TimeOrientation (adsBallMetric d) where
  X _ := Pi.single 0 1
  contMDiff := by
    intro x
    refine (contMDiffAt_section (IB := 𝓘(ℝ, Fin (d + 1) → ℝ)) (F := Fin (d + 1) → ℝ)
      (E := TangentSpace 𝓘(ℝ, Fin (d + 1) → ℝ)) (s := fun _ => Pi.single 0 1) x).2 ?_
    have e : ∀ y : adsBallOpen d,
        ((trivializationAt (Fin (d + 1) → ℝ) (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℝ)) x)
          ⟨y, (Pi.single 0 1 : Fin (d + 1) → ℝ)⟩).2 = Pi.single 0 1 := fun y => by
      have hb : y ∈ (trivializationAt (Fin (d + 1) → ℝ) (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℝ)) x).baseSet := by
        simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_source]
      have h1 : (trivializationAt (Fin (d + 1) → ℝ) (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℝ)) x).continuousLinearMapAt
          ℝ y (Pi.single 0 1 : Fin (d + 1) → ℝ) =
          ((trivializationAt (Fin (d + 1) → ℝ) (TangentSpace 𝓘(ℝ, Fin (d + 1) → ℝ)) x)
            ⟨y, (Pi.single 0 1 : Fin (d + 1) → ℝ)⟩).2 := by
        rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb]
      rw [opens_continuousLinearMapAt] at h1
      exact h1.symm
    exact (contMDiffAt_const (c := (Pi.single 0 1 : Fin (d + 1) → ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => e y)
  timelike x := adsBallCMetric_time_neg d x.2

/-- A segment whose endpoints are in `ℝ × B^d` lies in `ℝ × B^d`: the squared radius is convex along it, as
`(1 - t) a² + t b² - ((1 - t) a + t b)² = t (1 - t) (a - b)² ≥ 0`. -/
lemma mem_adsBallU_segment {d : ℕ} {p v : Fin (d + 1) → ℝ} (hp : p ∈ adsBallU d) (hq : p + v ∈ adsBallU d) :
    ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ adsBallU d := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  have hle : adsBallRadSq d (p + t • v) ≤ (1 - t) * adsBallRadSq d p + t * adsBallRadSq d (p + v) := by
    unfold adsBallRadSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sq_nonneg (v i.succ))]
  have hp' : adsBallRadSq d p < 1 := hp
  have hq' : adsBallRadSq d (p + v) < 1 := hq
  show adsBallRadSq d (p + t • v) < 1
  by_cases h0 : t = 0
  · subst h0
    simpa using hp'
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hp'.le), mul_pos htpos (sub_pos.2 hq')]

/-- **Straight segments in `AdS_{d+1}` that are inside the cone are chronological.** If the segment `p → p + v` has
endpoints in `ℝ × B^d`, `v₀ > 0`, and at every point `p + t v` of it `4 |v_spatial|² < (1 + r²)² v₀²` (that is,
`g(v, v) < 0`), then `p + v` is in the chronological future of `p`. -/
theorem adsBall_segment_chron {d : ℕ} {p v : Fin (d + 1) → ℝ} (hp : p ∈ adsBallU d) (hq : p + v ∈ adsBallU d)
    (hv0 : 0 < v 0)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      4 * adsBallRadSq d v < (1 + adsBallRadSq d (p + t • v)) ^ 2 * v 0 ^ 2) :
    (⟨p + v, hq⟩ : adsBallOpen d) ∈ Causal.chronFuture (adsBallOrientation d) ⟨p, hp⟩ := by
  have hseg := mem_adsBallU_segment hp hq
  refine Causal.mem_chronFuture_of_segment hseg (adsBallOrientation d) fun t ht => ?_
  have hc := one_sub_pos_of_mem_adsBallU (hseg t ht)
  have hq1 := one_add_pos_adsBallRadSq d (p + t • v)
  have hX : (adsBallOrientation d).X (Causal.segCurve (adsBallOpen d) p v hseg t) = Pi.single 0 1 := rfl
  rw [hX, adsBallCMetric_form, adsBallCMetric_form]
  have h0 : ∀ i : Fin d, (Pi.single 0 1 : Fin (d + 1) → ℝ) i.succ = 0 := fun i =>
    Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
  constructor
  · have hS : ∑ i : Fin d, v i.succ * v i.succ = adsBallRadSq d v := by
      unfold adsBallRadSq
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [hS]
    have key : -(((1 + adsBallRadSq d (p + t • v)) / (1 - adsBallRadSq d (p + t • v))) ^ 2 * (v 0 * v 0)) +
        4 / (1 - adsBallRadSq d (p + t • v)) ^ 2 * adsBallRadSq d v =
        (4 * adsBallRadSq d v - (1 + adsBallRadSq d (p + t • v)) ^ 2 * v 0 ^ 2) /
          (1 - adsBallRadSq d (p + t • v)) ^ 2 := by
      field_simp
      ring
    rw [key]
    exact div_neg_of_neg_of_pos (sub_neg.2 (hv t ht)) (pow_pos hc 2)
  · simp only [h0, mul_zero, Finset.sum_const_zero, Pi.single_eq_same, mul_one, add_zero]
    exact neg_neg_of_pos (mul_pos (pow_pos (div_pos hq1 hc) 2) hv0)

/-- **Straight segments with `2 |v_spatial| < v₀` are chronological in `AdS_{d+1}`**: the cone of the metric is
at least as wide as the cone of Minkowski space, as `(1 + r²)² ≥ 1`. -/
theorem adsBall_segment_chron_of_lt {d : ℕ} {p v : Fin (d + 1) → ℝ} (hp : p ∈ adsBallU d)
    (hq : p + v ∈ adsBallU d) (hv0 : 0 < v 0) (hv : 4 * adsBallRadSq d v < v 0 ^ 2) :
    (⟨p + v, hq⟩ : adsBallOpen d) ∈ Causal.chronFuture (adsBallOrientation d) ⟨p, hp⟩ := by
  refine adsBall_segment_chron hp hq hv0 fun t _ => lt_of_lt_of_le hv ?_
  have h1 : 1 ≤ (1 + adsBallRadSq d (p + t • v)) ^ 2 := by
    have := adsBallRadSq_nonneg d (p + t • v)
    nlinarith
  nlinarith [sq_nonneg (v 0)]

/-- The point `(t, R, 0, …, 0)` of `ℝ^{d+2}`: time coordinate `t`, first spatial coordinate `R`, other spatial
coordinates zero. -/
def adsBallPt (d : ℕ) (t R : ℝ) : Fin (d + 1 + 1) → ℝ := Pi.single 0 t + Pi.single 1 R

/-- The time coordinate of `(t, R, 0, …, 0)` is `t`. -/
lemma adsBallPt_zero (d : ℕ) (t R : ℝ) : adsBallPt d t R 0 = t := by
  simp [adsBallPt]

/-- The first spatial coordinate of `(t, R, 0, …, 0)` is `R`. -/
lemma adsBallPt_one (d : ℕ) (t R : ℝ) : adsBallPt d t R 1 = R := by
  simp [adsBallPt]

/-- The spatial coordinates of `(t, R, 0, …, 0)` other than the first vanish. -/
lemma adsBallPt_succ_succ (d : ℕ) (t R : ℝ) (j : Fin d) : adsBallPt d t R j.succ.succ = 0 := by
  simp [adsBallPt, Fin.succ_ne_zero, Fin.succ_succ_ne_one]

/-- The squared radius of `(t, R, 0, …, 0)` is `R²`. -/
lemma adsBallRadSq_pt (d : ℕ) (t R : ℝ) : adsBallRadSq (d + 1) (adsBallPt d t R) = R ^ 2 := by
  unfold adsBallRadSq
  rw [Fin.sum_univ_succ]
  simp [adsBallPt_succ_succ, Fin.succ_zero_eq_one, adsBallPt_one]

/-- Points `(t, R, 0, …, 0)` add coordinatewise. -/
lemma adsBallPt_add (d : ℕ) (t R t' R' : ℝ) :
    adsBallPt d t R + adsBallPt d t' R' = adsBallPt d (t + t') (R + R') := by
  unfold adsBallPt
  rw [Pi.single_add, Pi.single_add]
  abel

/-- The point `(t, R, 0, …, 0)` lies in `ℝ × B^{d+1}` exactly when `|R| < 1`. -/
lemma adsBallPt_mem (d : ℕ) (t : ℝ) {R : ℝ} (hR : |R| < 1) : adsBallPt d t R ∈ adsBallU (d + 1) := by
  show adsBallRadSq (d + 1) (adsBallPt d t R) < 1
  rw [adsBallRadSq_pt]
  exact (sq_lt_one_iff_abs_lt_one R).2 hR

/-- **`AdS_{d+1}` is not globally hyperbolic for `d ≥ 1`**: the causal diamond `J⁺(0, 0) ∩ J⁻(4, 0)` contains the
point `(2, R e₁)` for every `|R| < 1` (it is reached from `(0, 0)` by the segment of direction `(2, R e₁)` and reaches
`(4, 0)` by the segment of direction `(2, -R e₁)`, both timelike since `4 R² < 4 ≤ (1 + r²)² · 4`), so the continuous
function `y₁` has no maximum on it, though a compact set has one and `y₁ < 1` on the region. -/
theorem adsBall_not_globallyHyperbolic (d : ℕ) (hd : 1 ≤ d) :
    ¬ Causal.IsGloballyHyperbolic (adsBallOrientation d) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro hGH
  have h0 : adsBallPt e 0 0 ∈ adsBallU (e + 1) := adsBallPt_mem e 0 (by simp)
  set x : adsBallOpen (e + 1) := ⟨adsBallPt e 0 0, h0⟩ with hx
  have h4 : adsBallPt e 4 0 ∈ adsBallU (e + 1) := adsBallPt_mem e 4 (by simp)
  set z : adsBallOpen (e + 1) := ⟨adsBallPt e 4 0, h4⟩ with hz
  have hK := hGH.2 x z
  -- the point (2, R e₁) is in the diamond
  have hmem : ∀ R : ℝ, |R| < 1 → ∃ q : adsBallOpen (e + 1), q ∈ Causal.causalFuture (adsBallOrientation (e + 1)) x ∩
      Causal.causalPast (adsBallOrientation (e + 1)) z ∧ (q : Fin (e + 1 + 1) → ℝ) 1 = R := by
    intro R hR
    have hR2 : R ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one R).2 hR
    have hnR : |-R| < 1 := by rwa [abs_neg]
    have hq0 : adsBallPt e 0 0 + adsBallPt e 2 R ∈ adsBallU (e + 1) := by
      rw [adsBallPt_add]; exact adsBallPt_mem e _ (by simpa using hR)
    have hq1 : adsBallPt e 0 0 + adsBallPt e 2 R + adsBallPt e 2 (-R) ∈ adsBallU (e + 1) := by
      rw [adsBallPt_add, adsBallPt_add]; exact adsBallPt_mem e _ (by simp)
    have c1 := adsBall_segment_chron_of_lt (p := adsBallPt e 0 0) (v := adsBallPt e 2 R) h0 hq0
      (by rw [adsBallPt_zero]; norm_num)
      (by rw [adsBallRadSq_pt, adsBallPt_zero]; nlinarith)
    have c2 := adsBall_segment_chron_of_lt (p := adsBallPt e 0 0 + adsBallPt e 2 R)
      (v := adsBallPt e 2 (-R)) hq0 hq1 (by rw [adsBallPt_zero]; norm_num)
      (by rw [adsBallRadSq_pt, adsBallPt_zero]; nlinarith)
    have ez : (⟨adsBallPt e 0 0 + adsBallPt e 2 R + adsBallPt e 2 (-R), hq1⟩ : adsBallOpen (e + 1)) = z :=
      Subtype.ext (by
        simp only [hz]
        rw [adsBallPt_add, adsBallPt_add]
        congr 1 <;> ring)
    rw [ez] at c2
    refine ⟨⟨adsBallPt e 0 0 + adsBallPt e 2 R, hq0⟩,
      ⟨Causal.chron_subset_causal _ _ c1, Causal.chron_subset_causal _ _ c2⟩, ?_⟩
    show (adsBallPt e 0 0 + adsBallPt e 2 R) 1 = R
    rw [Pi.add_apply, adsBallPt_one, adsBallPt_one]
    ring
  obtain ⟨q₀, hq₀, -⟩ := hmem 0 (by simp)
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨q₀, hq₀⟩
    (f := fun q : adsBallOpen (e + 1) => (q : Fin (e + 1 + 1) → ℝ) 1)
    (by exact (continuous_apply 1).comp continuous_subtype_val |>.continuousOn)
  have hm1 := abs_coord_lt_one_of_mem_adsBallU m.2 0
  rw [Fin.succ_zero_eq_one] at hm1
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hm1
  obtain ⟨q, hq, hqR⟩ := hmem (((m : Fin (e + 1 + 1) → ℝ) 1 + 1) / 2) (by
    rw [abs_lt]; constructor <;> linarith)
  have h2 : (q : Fin (e + 1 + 1) → ℝ) 1 ≤ (m : Fin (e + 1 + 1) → ℝ) 1 := hmax hq
  rw [hqR] at h2
  linarith

end Lightlike
