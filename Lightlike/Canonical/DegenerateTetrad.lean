import Lightlike.Canonical.HolstFieldEquations

/-!
# The degenerate tetrad `e = 0` solves the Palatini equations

The library's Palatini density `det e · e^α_I e^β_J F_αβ^{IJ}` uses the inverse tetrad, so at a degenerate tetrad it
only has Lean's junk value. Its polynomial (first-order) form

`palatiniPoly e ω = ¼ Σ ε_{IJKL} ε^{αβγδ} e^K_γ e^L_δ (F_αβ η)_{IJ}`,

the coordinate expression of `ε_{IJKL} e^I ∧ e^J ∧ F^{KL}` up to normalisation, is defined for every `e`. It is the
Palatini density wherever `det e ≠ 0` (`palatiniPoly_eq`), by the identity
`Σ ε_{IJKL} ε_{αβγδ} e^K_γ e^L_δ = 2 det e (e^α_I e^β_J − e^α_J e^β_I)` between the 2×2 minors of a matrix and those
of its inverse (`epsMinor_eq`, Jacobi's complementary-minor identity; a NumPy check before the proof: the
residual is 4·10⁻¹⁵ for random matrices, and 4.3 for the transposed matrix as a wrong-input control).

Since `palatiniPoly` is quadratic in `e`, the degenerate tetrad `e = 0` with **any** smooth connection `ω` is a
critical point of it (`palatiniPoly_critical_zero`), while it defines no metric: no `g` with `eᵀ η e = g` on a
nonempty `U` is a coordinate metric (`not_isCoordMetric_of_isTetrad_zero`). So the first-order Palatini equations
have solutions that are not solutions of general relativity; the equivalence of `palatini_critical_iff` needs
`det e ≠ 0`.
-/

open Matrix MeasureTheory
open scoped ContDiff

noncomputable section

namespace Lightlike.Canonical

/-! ## The polynomial Palatini density -/

/-- The contracted 2×2 minors `Σ_{KLγδ} ε_{IJKL} ε_{αβγδ} A_{Kγ} A_{Lδ}` of a 4×4 matrix. -/
def epsMinor (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) : ℝ :=
  ∑ K, ∑ L, ∑ γ, ∑ δ, eps4 I J K L * eps4 α β γ δ * A K γ * A L δ

/-- The polynomial Palatini form at a point: `¼ Σ epsMinor(A)_{IJαβ} (F_αβ η)_{IJ}`, for a tetrad `A` at the point and
curvature matrices `F`. -/
def palatiniPolyAt (A : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / 4) * ∑ α, ∑ β, ∑ I, ∑ J, epsMinor A I J α β * (F α β * etaI) I J

/-- The **polynomial Palatini density** `¼ ε_{IJKL} ε^{αβγδ} e^K_γ e^L_δ F_αβ^{IJ}`: a polynomial of degree two in the
tetrad, defined for every tetrad. Where `det e ≠ 0` it is `palatiniDensity` (`palatiniPoly_eq`). -/
def palatiniPoly (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  palatiniPolyAt (e x) (gaugeCurv om x)

/-- The contracted minors are quadratic: `epsMinor (t A) = t² epsMinor A`. -/
lemma epsMinor_smul (t : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) :
    epsMinor (t • A) I J α β = t ^ 2 * epsMinor A I J α β := by
  simp only [epsMinor, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => by ring

/-- `palatiniPolyAt (t A) F = t² palatiniPolyAt A F`. -/
lemma palatiniPolyAt_smul (t : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) :
    palatiniPolyAt (t • A) F = t ^ 2 * palatiniPolyAt A F := by
  have e2 : ∀ α β I J : Fin 4, epsMinor (t • A) I J α β * (F α β * etaI) I J =
      t ^ 2 * (epsMinor A I J α β * (F α β * etaI) I J) := fun α β I J => by
    rw [epsMinor_smul]; ring
  unfold palatiniPolyAt
  simp only [e2, ← Finset.mul_sum]
  ring

/-- `palatiniPolyAt A` is linear in the curvature. -/
lemma palatiniPolyAt_lin (t : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (F G H : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) :
    palatiniPolyAt A (fun α β => F α β + t • G α β + t ^ 2 • H α β) =
      palatiniPolyAt A F + t * palatiniPolyAt A G + t ^ 2 * palatiniPolyAt A H := by
  have e1 : ∀ α β I J : Fin 4, epsMinor A I J α β * ((F α β + t • G α β + t ^ 2 • H α β) * etaI) I J =
      epsMinor A I J α β * (F α β * etaI) I J + t * (epsMinor A I J α β * (G α β * etaI) I J) +
        t ^ 2 * (epsMinor A I J α β * (H α β * etaI) I J) := fun α β I J => by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold palatiniPolyAt
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ## The bridge to the Palatini density -/

/-- `epsMinor` with the two `ε` sums separated. -/
lemma epsMinor_split (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) :
    epsMinor A I J α β = ∑ K, ∑ L, eps4 I J K L * ∑ γ, ∑ δ, eps4 α β γ δ * (A K γ * A L δ) := by
  simp only [epsMinor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => by ring

/-- `epsMinor` is antisymmetric in its internal pair. -/
lemma epsMinor_swap12 (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) :
    epsMinor A J I α β = -epsMinor A I J α β := by
  simp only [epsMinor, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => by rw [eps4_swap12 J I]; ring

/-- `epsMinor` is antisymmetric in its coordinate pair. -/
lemma epsMinor_swap34 (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) :
    epsMinor A I J β α = -epsMinor A I J α β := by
  simp only [epsMinor, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => by rw [eps4_swap12 β α]; ring

set_option maxHeartbeats 4000000 in
/-- Jacobi's complementary-minor identity for `I < J`, `α < β`: the 36 cases, each a polynomial identity of degree six
in the entries. -/
lemma epsMinor_mul_det_of_lt (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) (hIJ : I < J) (hab : α < β) :
    epsMinor A I J α β * A.det =
      2 * (A.adjugate α I * A.adjugate β J - A.adjugate α J * A.adjugate β I) := by
  rw [epsMinor_split]
  fin_cases I <;> fin_cases J <;> fin_cases α <;> fin_cases β <;> simp (config := {decide := true}) at hIJ hab ⊢ <;>
  simp only [adjugate_fin_succ_eq_det_submatrix, det_succ_row_zero, Fin.sum_univ_succ,
    Fin.sum_univ_zero, submatrix_apply, eps4] <;> norm_num [Fin.succAbove, Fin.succ, Fin.castSucc] <;> ring

/-- **Jacobi's complementary-minor identity** in the form used here: `epsMinor(A) det A = 2 (adj_{αI} adj_{βJ} −
adj_{αJ} adj_{βI})`, for every 4×4 matrix. -/
lemma epsMinor_mul_det (A : Matrix (Fin 4) (Fin 4) ℝ) (I J α β : Fin 4) :
    epsMinor A I J α β * A.det =
      2 * (A.adjugate α I * A.adjugate β J - A.adjugate α J * A.adjugate β I) := by
  have d12 : ∀ I α β, epsMinor A I I α β = 0 := fun I α β => by
    have := epsMinor_swap12 A I I α β; linarith
  have d34 : ∀ I J α, epsMinor A I J α α = 0 := fun I J α => by
    have := epsMinor_swap34 A I J α α; linarith
  rcases lt_trichotomy I J with h1 | rfl | h1 <;> rcases lt_trichotomy α β with h2 | rfl | h2
  · exact epsMinor_mul_det_of_lt A I J α β h1 h2
  · rw [d34]; ring
  · have h := epsMinor_mul_det_of_lt A I J β α h1 h2
    rw [epsMinor_swap34] at h; linear_combination -h
  · rw [d12]; ring
  · rw [d12]; ring
  · rw [d12]; ring
  · have h := epsMinor_mul_det_of_lt A J I α β h1 h2
    rw [epsMinor_swap12] at h; linear_combination -h
  · rw [d34]; ring
  · have h := epsMinor_mul_det_of_lt A J I β α h1 h2
    rw [epsMinor_swap12, epsMinor_swap34] at h; linear_combination h

/-- **The contracted minors of an invertible matrix**: `Σ ε_{IJKL} ε_{αβγδ} A_{Kγ} A_{Lδ} =
2 det A ((A⁻¹)_{αI} (A⁻¹)_{βJ} − (A⁻¹)_{αJ} (A⁻¹)_{βI})`. -/
lemma epsMinor_eq (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0) (I J α β : Fin 4) :
    epsMinor A I J α β = 2 * A.det * (A⁻¹ α I * A⁻¹ β J - A⁻¹ α J * A⁻¹ β I) := by
  have hadj : ∀ i j, A.adjugate i j = A.det * A⁻¹ i j := fun i j => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', ← mul_assoc, mul_inv_cancel₀ hA,
      one_mul]
  have h := epsMinor_mul_det A I J α β
  rw [hadj, hadj, hadj, hadj] at h
  apply mul_right_cancel₀ hA
  rw [h]; ring

/-- The curvature is antisymmetric in its two coordinate indices. -/
lemma gaugeCurv_antisymm (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (α β : Fin 4) :
    gaugeCurv om x α β = -gaugeCurv om x β α := by
  unfold gaugeCurv; abel

/-- The summation step of the bridge: for `G` antisymmetric in its first two indices,
`¼ Σ 2d (f_αI f_βJ − f_αJ f_βI) G_αβIJ = d Σ f_αI f_βJ G_αβIJ`. -/
lemma sum_bridge (d : ℝ) (f : Matrix (Fin 4) (Fin 4) ℝ) (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hGa : ∀ α β I J, G β α I J = -G α β I J) :
    (1 / 4) * ∑ α, ∑ β, ∑ I, ∑ J, 2 * d * (f α I * f β J - f α J * f β I) * G α β I J =
      d * ∑ α, ∑ β, ∑ I, ∑ J, f α I * f β J * G α β I J := by
  have hsw : ∑ α, ∑ β, ∑ I, ∑ J, f α J * f β I * G α β I J =
      -∑ α, ∑ β, ∑ I, ∑ J, f α I * f β J * G α β I J := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun I _ =>
      Finset.sum_congr rfl fun J _ => ?_
    rw [hGa]; ring
  have e1 : ∀ α β I J : Fin 4, 2 * d * (f α I * f β J - f α J * f β I) * G α β I J =
      2 * d * (f α I * f β J * G α β I J) - 2 * d * (f α J * f β I * G α β I J) :=
    fun α β I J => by ring
  simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsw]
  ring

/-- **The polynomial Palatini density is the Palatini density where the tetrad is non-degenerate.** -/
theorem palatiniPoly_eq (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (hx : (e x).det ≠ 0) :
    palatiniPoly e om x = palatiniDensity e om x := by
  unfold palatiniPoly palatiniPolyAt palatiniDensity
  simp only [epsMinor_eq (e x) hx]
  exact sum_bridge (e x).det (e x)⁻¹ (fun α β I J => (gaugeCurv om x α β * etaI) I J) fun α β I J => by
    show (gaugeCurv om x β α * etaI) I J = -(gaugeCurv om x α β * etaI) I J
    rw [gaugeCurv_antisymm om x β α, Matrix.neg_mul, Matrix.neg_apply]

/-! ## The degenerate tetrad -/

/-- **The degenerate tetrad defines no metric**: if `eᵀ η e = g` on a nonempty `U` for `e = 0`, then `g` is not a
coordinate metric on `U` (its determinant vanishes). -/
theorem not_isCoordMetric_of_isTetrad_zero {g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : U.Nonempty) (hT : IsTetrad (fun _ => 0) g U) : ¬ Lightlike.IsCoordMetric g U := by
  intro hg
  obtain ⟨y, hy⟩ := hU
  have h := hg.isUnit_det y hy
  rw [← hT y hy] at h
  simp at h

/-- The entries of the curvature of a smooth connection are continuous on the (open) domain. -/
lemma continuousOn_gaugeCurv {om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) (α β i j : Fin 4) :
    ContinuousOn (fun x => gaugeCurv om x α β i j) U := by
  have hc := fun μ i j => (hom μ i j).continuousOn
  have hp := fun ν μ i j => (Lightlike.contDiffOn_pd (hom μ i j) hU ν).continuousOn
  simp only [gaugeCurv, Matrix.add_apply, Matrix.sub_apply, pdMat, Matrix.of_apply, Matrix.mul_apply]
  exact (((hp α β i j).sub (hp β α i j)).add (continuousOn_finsetSum _ fun k _ => (hc α i k).mul (hc β k j))).sub
    (continuousOn_finsetSum _ fun k _ => (hc β i k).mul (hc α k j))

/-- `palatiniPolyAt` of continuous data is continuous. -/
lemma continuousOn_palatiniPolyAt {S : Set (Fin 4 → ℝ)} {A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContinuousOn (fun x => A x i j) S) (hF : ∀ α β i j, ContinuousOn (fun x => F x α β i j) S) :
    ContinuousOn (fun x => palatiniPolyAt (A x) (F x)) S := by
  unfold palatiniPolyAt epsMinor
  simp only [Matrix.mul_apply]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun β _ =>
    continuousOn_finsetSum _ fun I _ => continuousOn_finsetSum _ fun J _ => ?_)
  refine ContinuousOn.mul (continuousOn_finsetSum _ fun K _ => continuousOn_finsetSum _ fun L _ =>
    continuousOn_finsetSum _ fun γ _ => continuousOn_finsetSum _ fun δ _ =>
      (continuousOn_const.mul (hA K γ)).mul (hA L δ))
    (continuousOn_finsetSum _ fun k _ => (hF α β I k).mul continuousOn_const)

/-- **The degenerate tetrad `e = 0` with any smooth connection is a critical point of the polynomial Palatini
action** on an open `U`: the density is quadratic in `e`, so its first variation at `e = 0` vanishes. -/
theorem palatiniPoly_critical_zero {om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) :
    IsActionCritical palatiniPoly (fun _ => 0) om U := by
  intro de dom hde hdom _ T hT hTU _ _
  have hdomc : ∀ μ i j, ContinuousOn (fun y => dom y μ i j) U := fun μ i j => (hdom μ i j).continuous.continuousOn
  have hdec : ∀ i j, ContinuousOn (fun y => de y i j) U := fun i j => (hde i j).continuous.continuousOn
  have hpdom : ∀ ν μ i j, ContinuousOn (fun y => Lightlike.pd ν (fun z => dom z μ i j) y) U := fun ν μ i j =>
    (Lightlike.contDiffOn_pd (hdom μ i j).contDiffOn hU ν).continuousOn
  have hcov : ∀ α β i j, ContinuousOn (fun y => covVar om dom y α β i j) U := fun α β i j => by
    simp only [covVar, Matrix.add_apply, Matrix.sub_apply, pdMat, Matrix.of_apply, Matrix.mul_apply]
    exact (hpdom α β i j).add ((continuousOn_finsetSum _ fun k _ => ((hom α i k).continuousOn).mul (hdomc β k j)).sub
      (continuousOn_finsetSum _ fun k _ => (hdomc β i k).mul ((hom α k j).continuousOn)))
  -- the three coefficient functions
  set P0 : (Fin 4 → ℝ) → ℝ := fun x => palatiniPolyAt (de x) (gaugeCurv om x) with hP0
  set P1 : (Fin 4 → ℝ) → ℝ := fun x =>
    palatiniPolyAt (de x) (fun α β => covVar om dom x α β - covVar om dom x β α) with hP1
  set P2 : (Fin 4 → ℝ) → ℝ := fun x =>
    palatiniPolyAt (de x) (fun α β => dom x α * dom x β - dom x β * dom x α) with hP2
  have c0 : ContinuousOn P0 U := continuousOn_palatiniPolyAt hdec (continuousOn_gaugeCurv hU hom)
  have c1 : ContinuousOn P1 U := continuousOn_palatiniPolyAt hdec fun α β i j => by
    simp only [Matrix.sub_apply]; exact (hcov α β i j).sub (hcov β α i j)
  have c2 : ContinuousOn P2 U := continuousOn_palatiniPolyAt hdec fun α β i j => by
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    exact (continuousOn_finsetSum _ fun k _ => (hdomc α i k).mul (hdomc β k j)).sub
      (continuousOn_finsetSum _ fun k _ => (hdomc β i k).mul (hdomc α k j))
  have i0 : IntegrableOn P0 T := (c0.mono hTU).integrableOn_compact hT
  have i1 : IntegrableOn P1 T := (c1.mono hTU).integrableOn_compact hT
  have i2 : IntegrableOn P2 T := (c2.mono hTU).integrableOn_compact hT
  -- the density along the variation is `t² (P0 + t P1 + t² P2)` on `T`
  have hpt : ∀ t : ℝ, ∀ x ∈ T, palatiniPoly (fun y => (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) y + t • de y)
      (fun y μ => om y μ + t • dom y μ) x = t ^ 2 * (P0 x + t * P1 x + t ^ 2 * P2 x) := by
    intro t x hx
    have hxU := hTU hx
    have hcurv : gaugeCurv (fun y μ => om y μ + t • dom y μ) x =
        fun α β => gaugeCurv om x α β + t • (covVar om dom x α β - covVar om dom x β α) +
          t ^ 2 • (dom x α * dom x β - dom x β * dom x α) := by
      funext α β
      exact gaugeCurv_add_smul (fun μ i j => Lightlike.differentiableAt_of_contDiffOn (hom μ i j) hU hxU)
        (fun μ i j => ((hdom μ i j).differentiable (by simp)) x) t α β
    simp only [palatiniPoly, zero_add]
    rw [hcurv, palatiniPolyAt_smul, palatiniPolyAt_lin]
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hφ : ∀ t : ℝ, ∫ x in T, palatiniPoly (fun y => (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) y + t • de y)
      (fun y μ => om y μ + t • dom y μ) x =
        t ^ 2 * ((∫ x in T, P0 x) + t * (∫ x in T, P1 x) + t ^ 2 * (∫ x in T, P2 x)) := fun t => by
    rw [setIntegral_congr_fun hTm (fun x hx => hpt t x hx), integral_const_mul,
      integral_add (f := fun a => P0 a + t * P1 a) (g := fun a => t ^ 2 * P2 a) (i0.add (i1.const_mul t))
        (i2.const_mul _),
      integral_add (f := P0) (g := fun a => t * P1 a) i0 (i1.const_mul t), integral_const_mul, integral_const_mul]
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 * ((∫ x in T, P0 x) + t * (∫ x in T, P1 x) +
      t ^ 2 * (∫ x in T, P2 x))) 0 0 := by
    have := (hasDerivAt_pow 2 (0 : ℝ)).fun_mul ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x in T, P1 x)).const_add
      (∫ x in T, P0 x)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x in T, P2 x)))
    simpa using this
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hφ)

/-- **The degenerate tetrad solves the Palatini equations without defining a metric**: on a nonempty open `U`,
`e = 0` with any smooth connection is a critical point of the polynomial Palatini action (the Palatini density
where `det e ≠ 0`, `palatiniPoly_eq`), and no `g` with `eᵀ η e = g` on `U` is a coordinate metric. -/
theorem zero_tetrad_palatini {om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hom : ∀ μ i j, ContDiffOn ℝ ∞ (fun y => om y μ i j) U) :
    IsActionCritical palatiniPoly (fun _ => 0) om U ∧
      ∀ g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, IsTetrad (fun _ => 0) g U → ¬ Lightlike.IsCoordMetric g U :=
  ⟨palatiniPoly_critical_zero hU hom, fun _ hT => not_isCoordMetric_of_isTetrad_zero hne hT⟩

end Lightlike.Canonical
