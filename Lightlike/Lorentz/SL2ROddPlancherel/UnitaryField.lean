import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelNormalized

/-!
# A measurable field of unitary matrices acting on `ℓ²(ℤ × ℤ; L²(0, ∞))`

A field `ρ ↦ M(ρ)` of `ℤ × ℤ` matrices, measurable in each entry and acting isometrically on `ℓ²(ℤ)` for every `ρ`
(`IsUnitaryField`), acts on a family `C = (C_{(c,b)})` of functions in `L²(0, ∞)` with `Σ ‖C_{(c,b)}‖² < ∞` by matrix
multiplication on the first index, `ρ`-wise: `(M C)_{(a,b)}(ρ) = Σ_c M(ρ)_{ac} C_{(c,b)}(ρ)` (`fieldOut`). For almost
every `ρ` the columns `c ↦ C_{(c,b)}(ρ)` are square summable (`ae_summable_sq`), so the sums converge; the outputs are
measurable (limits of the symmetric partial sums) and square integrable, and the total norm is preserved
(`tsum_ofReal_norm_sq_fieldOutLp`, Tonelli in `ℝ≥0∞`). This gives a linear isometry of `ℓ²(ℤ × ℤ; L²(0, ∞))`
(`fieldOp`) with the `ρ`-wise matrix formula almost everywhere (`fieldOp_apply_ae`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-- **A measurable field of matrices acting isometrically on `ℓ²(ℤ)`.** -/
structure IsUnitaryField (M : ℝ → ℤ → ℤ → ℂ) : Prop where
  meas : ∀ a c, Measurable fun ρ => M ρ a c
  summ : ∀ ρ (v : ℤ → ℂ), Summable (fun c => ‖v c‖ ^ 2) → ∀ a, Summable fun c => M ρ a c * v c
  summ_out : ∀ ρ (v : ℤ → ℂ), Summable (fun c => ‖v c‖ ^ 2) → Summable fun a => ‖∑' c, M ρ a c * v c‖ ^ 2
  isom : ∀ ρ (v : ℤ → ℂ), Summable (fun c => ‖v c‖ ^ 2) →
    ∑' a, ‖∑' c, M ρ a c * v c‖ ^ 2 = ∑' c, ‖v c‖ ^ 2

/-- The square-summable families in `L²(0, ∞)` indexed by `ℤ × ℤ`. -/
abbrev PFam : Type := lp (fun _ : ℤ × ℤ => L2Ioi) 2

lemma summable_norm_sq_PFam (C : PFam) : Summable fun p => ‖C p‖ ^ 2 := by
  have h := (lp.memℓp C).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h

lemma lintegral_ofReal_norm_sq (v : L2Ioi) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (‖(v : ℝ → ℂ) ρ‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [norm_sq_L2Ioi, ofReal_integral_eq_lintegral_ofReal ((Lp.memLp v).integrable_norm_pow two_ne_zero)
    (Eventually.of_forall fun _ => by positivity)]

/-- **Tonelli for a square-summable family**: `∫ Σ_p |H_p(ρ)|² = Σ_p ‖H_p‖²`. -/
lemma lintegral_tsum_ofReal_norm_sq {κ : Type*} [Countable κ] (H : κ → L2Ioi) (hs : Summable fun p => ‖H p‖ ^ 2) :
    ∫⁻ ρ in Ioi (0 : ℝ), ∑' p, ENNReal.ofReal (‖(H p : ℝ → ℂ) ρ‖ ^ 2) = ENNReal.ofReal (∑' p, ‖H p‖ ^ 2) := by
  have hmeas : ∀ p, AEMeasurable (fun ρ => ENNReal.ofReal (‖(H p : ℝ → ℂ) ρ‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := fun p =>
    ((Lp.aestronglyMeasurable (H p)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [lintegral_tsum hmeas, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact tsum_congr fun p => lintegral_ofReal_norm_sq (H p)

/-- **Almost every `ρ` sees a square-summable family.** -/
lemma ae_summable_sq (C : PFam) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), Summable fun p => ‖(C p : ℝ → ℂ) ρ‖ ^ 2 := by
  have hfin := lintegral_tsum_ofReal_norm_sq (fun p => C p) (summable_norm_sq_PFam C)
  have hm : AEMeasurable (fun ρ => ∑' p, ENNReal.ofReal (‖(C p : ℝ → ℂ) ρ‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    AEMeasurable.tsum fun p => ((Lp.aestronglyMeasurable (C p)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hlt := ae_lt_top' hm (by rw [hfin]; exact ENNReal.ofReal_ne_top)
  filter_upwards [hlt] with ρ hρ
  exact (ENNReal.summable_toReal hρ.ne).congr fun p => ENNReal.toReal_ofReal (by positivity)

/-- The output of the field on a family, `ρ`-wise: `Σ_c M(ρ)_{ac} C_{(c,b)}(ρ)`. -/
def fieldOut (M : ℝ → ℤ → ℤ → ℂ) (C : PFam) (p : ℤ × ℤ) (ρ : ℝ) : ℂ :=
  ∑' c, M ρ p.1 c * (C (c, p.2) : ℝ → ℂ) ρ

variable {M : ℝ → ℤ → ℤ → ℂ}

lemma summable_col {C : PFam} {ρ : ℝ} (hρ : Summable fun p => ‖(C p : ℝ → ℂ) ρ‖ ^ 2) (b : ℤ) :
    Summable fun c => ‖(C (c, b) : ℝ → ℂ) ρ‖ ^ 2 :=
  hρ.comp_injective (i := fun c : ℤ => (c, b)) fun _ _ h => (Prod.ext_iff.1 h).1

/-- **The norm identity at one `ρ`**, column by column. -/
lemma tsum_ofReal_fieldOut (hM : IsUnitaryField M) {C : PFam} {ρ : ℝ}
    (hρ : Summable fun p => ‖(C p : ℝ → ℂ) ρ‖ ^ 2) (b : ℤ) :
    ∑' a, ENNReal.ofReal (‖fieldOut M C (a, b) ρ‖ ^ 2) = ∑' c, ENNReal.ofReal (‖(C (c, b) : ℝ → ℂ) ρ‖ ^ 2) := by
  have hc := summable_col hρ b
  simp only [fieldOut]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hM.summ_out ρ _ hc),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hc]
  exact congrArg ENNReal.ofReal (hM.isom ρ _ hc)

/-- The outputs are measurable: limits of the symmetric partial sums. -/
lemma aestronglyMeasurable_fieldOut (hM : IsUnitaryField M) (C : PFam) (p : ℤ × ℤ) :
    AEStronglyMeasurable (fieldOut M C p) (volume.restrict (Ioi (0 : ℝ))) := by
  set S : ℕ → ℝ → ℂ := fun n ρ => ∑ c ∈ Finset.Icc (-(n : ℤ)) n, M ρ p.1 c * (C (c, p.2) : ℝ → ℂ) ρ
  have hS : ∀ n, AEStronglyMeasurable (S n) (volume.restrict (Ioi (0 : ℝ))) := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun c _ =>
      (hM.meas p.1 c).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hmono : Monotone fun n : ℕ => Finset.Icc (-(n : ℤ)) n := fun m n hmn =>
    Finset.Icc_subset_Icc (by omega) (by omega)
  have htop : Tendsto (fun n : ℕ => Finset.Icc (-(n : ℤ)) n) atTop atTop :=
    tendsto_atTop_finset_of_monotone hmono fun x => ⟨x.natAbs, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop hS ?_
  filter_upwards [ae_summable_sq C] with ρ hρ
  exact ((hM.summ ρ _ (summable_col hρ p.2) p.1).hasSum.comp htop)

/-- The outputs are square integrable. -/
lemma memLp_fieldOut (hM : IsUnitaryField M) (C : PFam) (p : ℤ × ℤ) :
    MemLp (fieldOut M C p) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  refine (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_fieldOut hM C p)).2
    ⟨(aestronglyMeasurable_fieldOut hM C p).norm.pow 2, ?_⟩
  have hfin := lintegral_tsum_ofReal_norm_sq (fun q => C q) (summable_norm_sq_PFam C)
  unfold HasFiniteIntegral
  calc ∫⁻ ρ in Ioi (0 : ℝ), ‖‖fieldOut M C p ρ‖ ^ 2‖ₑ
      ≤ ∫⁻ ρ in Ioi (0 : ℝ), ∑' q, ENNReal.ofReal (‖(C q : ℝ → ℂ) ρ‖ ^ 2) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_summable_sq C] with ρ hρ
        rw [Real.enorm_eq_ofReal (by positivity)]
        calc ENNReal.ofReal (‖fieldOut M C p ρ‖ ^ 2)
            ≤ ∑' a, ENNReal.ofReal (‖fieldOut M C (a, p.2) ρ‖ ^ 2) :=
              ENNReal.le_tsum (f := fun a => ENNReal.ofReal (‖fieldOut M C (a, p.2) ρ‖ ^ 2)) p.1
          _ = ∑' c, ENNReal.ofReal (‖(C (c, p.2) : ℝ → ℂ) ρ‖ ^ 2) := tsum_ofReal_fieldOut hM hρ p.2
          _ ≤ ∑' q, ENNReal.ofReal (‖(C q : ℝ → ℂ) ρ‖ ^ 2) :=
              ENNReal.tsum_comp_le_tsum_of_injective (f := fun c : ℤ => (c, p.2))
                (fun _ _ h => (Prod.ext_iff.1 h).1) (fun q => ENNReal.ofReal (‖(C q : ℝ → ℂ) ρ‖ ^ 2))
    _ < ⊤ := by rw [hfin]; exact ENNReal.ofReal_lt_top

/-- The outputs as elements of `L²(0, ∞)`. -/
def fieldOutLp (hM : IsUnitaryField M) (C : PFam) (p : ℤ × ℤ) : L2Ioi :=
  (memLp_fieldOut hM C p).toLp (fieldOut M C p)

lemma coeFn_fieldOutLp (hM : IsUnitaryField M) (C : PFam) (p : ℤ × ℤ) :
    (fieldOutLp hM C p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fieldOut M C p :=
  MemLp.coeFn_toLp _

lemma tsum_prod_swap_ennreal (F : ℤ × ℤ → ℝ≥0∞) : ∑' p, F p = ∑' b, ∑' a, F (a, b) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]

/-- **The total norm is preserved**, in `ℝ≥0∞`. -/
theorem tsum_ofReal_norm_sq_fieldOutLp (hM : IsUnitaryField M) (C : PFam) :
    ∑' p, ENNReal.ofReal (‖fieldOutLp hM C p‖ ^ 2) = ENNReal.ofReal (∑' p, ‖C p‖ ^ 2) := by
  have hmeas : ∀ p, AEMeasurable (fun ρ => ENNReal.ofReal (‖fieldOut M C p ρ‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := fun p =>
    ((aestronglyMeasurable_fieldOut hM C p).norm.aemeasurable.pow_const 2).ennreal_ofReal
  calc ∑' p, ENNReal.ofReal (‖fieldOutLp hM C p‖ ^ 2)
      = ∑' p, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (‖fieldOut M C p ρ‖ ^ 2) := by
        refine tsum_congr fun p => ?_
        rw [← lintegral_ofReal_norm_sq]
        refine lintegral_congr_ae ?_
        filter_upwards [coeFn_fieldOutLp hM C p] with ρ hρ
        rw [hρ]
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∑' p, ENNReal.ofReal (‖fieldOut M C p ρ‖ ^ 2) := (lintegral_tsum hmeas).symm
    _ = ∫⁻ ρ in Ioi (0 : ℝ), ∑' q, ENNReal.ofReal (‖(C q : ℝ → ℂ) ρ‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_summable_sq C] with ρ hρ
        rw [tsum_prod_swap_ennreal, tsum_prod_swap_ennreal (fun q => ENNReal.ofReal (‖(C q : ℝ → ℂ) ρ‖ ^ 2))]
        exact tsum_congr fun b => tsum_ofReal_fieldOut hM hρ b
    _ = ENNReal.ofReal (∑' q, ‖C q‖ ^ 2) := lintegral_tsum_ofReal_norm_sq (fun q => C q) (summable_norm_sq_PFam C)

lemma summable_norm_sq_fieldOutLp (hM : IsUnitaryField M) (C : PFam) :
    Summable fun p => ‖fieldOutLp hM C p‖ ^ 2 := by
  have h := tsum_ofReal_norm_sq_fieldOutLp hM C
  exact (ENNReal.summable_toReal (by rw [h]; exact ENNReal.ofReal_ne_top)).congr fun p =>
    ENNReal.toReal_ofReal (by positivity)

lemma tsum_norm_sq_fieldOutLp (hM : IsUnitaryField M) (C : PFam) :
    ∑' p, ‖fieldOutLp hM C p‖ ^ 2 = ∑' p, ‖C p‖ ^ 2 := by
  have h := tsum_ofReal_norm_sq_fieldOutLp hM C
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_norm_sq_fieldOutLp hM C)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => by positivity)
    (tsum_nonneg fun _ => by positivity)).1 h

lemma memℓp_PFam_of_summable {f : ℤ × ℤ → L2Ioi} (h : Summable fun p => ‖f p‖ ^ 2) : Memℓp f 2 :=
  (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).2 (by
    simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h)

lemma norm_sq_PFam (C : PFam) : ‖C‖ ^ 2 = ∑' p, ‖C p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) C
  simpa [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h

/-- The family `p ↦ C (c, p.2)` evaluated `ρ`-wise is almost everywhere the sum of the two families. -/
lemma ae_coe_add (C D : PFam) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ q, ((C + D) q : ℝ → ℂ) ρ = (C q : ℝ → ℂ) ρ + (D q : ℝ → ℂ) ρ :=
  ae_all_iff.2 fun q => by
    rw [lp.coeFn_add, Pi.add_apply]
    exact Lp.coeFn_add (C q) (D q)

lemma ae_coe_smul (z : ℂ) (C : PFam) :
    ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ q, ((z • C) q : ℝ → ℂ) ρ = z * (C q : ℝ → ℂ) ρ :=
  ae_all_iff.2 fun q => by
    rw [lp.coeFn_smul, Pi.smul_apply]
    filter_upwards [Lp.coeFn_smul z (C q)] with ρ hρ
    rw [hρ, Pi.smul_apply, smul_eq_mul]

lemma fieldOutLp_add (hM : IsUnitaryField M) (C D : PFam) (p : ℤ × ℤ) :
    fieldOutLp hM (C + D) p = fieldOutLp hM C p + fieldOutLp hM D p := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldOutLp hM (C + D) p, coeFn_fieldOutLp hM C p, coeFn_fieldOutLp hM D p,
    Lp.coeFn_add (fieldOutLp hM C p) (fieldOutLp hM D p), ae_coe_add C D, ae_summable_sq C, ae_summable_sq D]
    with ρ h1 h2 h3 h4 h5 hC hD
  rw [h1, h4, Pi.add_apply, h2, h3]
  simp only [fieldOut, h5, mul_add]
  exact (hM.summ ρ _ (summable_col hC p.2) p.1).tsum_add (hM.summ ρ _ (summable_col hD p.2) p.1)

lemma fieldOutLp_smul (hM : IsUnitaryField M) (z : ℂ) (C : PFam) (p : ℤ × ℤ) :
    fieldOutLp hM (z • C) p = z • fieldOutLp hM C p := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldOutLp hM (z • C) p, coeFn_fieldOutLp hM C p, Lp.coeFn_smul z (fieldOutLp hM C p),
    ae_coe_smul z C] with ρ h1 h2 h3 h5
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]
  simp only [fieldOut, h5]
  rw [← tsum_mul_left]
  exact tsum_congr fun c => by ring

/-- **The field as a linear isometry of `ℓ²(ℤ × ℤ; L²(0, ∞))`**, acting on the first index. -/
def fieldOp (hM : IsUnitaryField M) : PFam →ₗᵢ[ℂ] PFam where
  toFun C := ⟨fun p => fieldOutLp hM C p, memℓp_PFam_of_summable (summable_norm_sq_fieldOutLp hM C)⟩
  map_add' C D := lp.ext (funext fun p => fieldOutLp_add hM C D p)
  map_smul' z C := lp.ext (funext fun p => fieldOutLp_smul hM z C p)
  norm_map' C := by
    show ‖(⟨fun p => fieldOutLp hM C p, memℓp_PFam_of_summable (summable_norm_sq_fieldOutLp hM C)⟩ : PFam)‖ = ‖C‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_PFam, norm_sq_PFam]
    exact tsum_norm_sq_fieldOutLp hM C

/-- **The matrix formula of the field**, almost everywhere. -/
theorem fieldOp_apply_ae (hM : IsUnitaryField M) (C : PFam) (p : ℤ × ℤ) :
    ((fieldOp hM C) p : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun ρ =>
      ∑' c, M ρ p.1 c * (C (c, p.2) : ℝ → ℂ) ρ :=
  coeFn_fieldOutLp hM C p

/-- **Composition of fields**: if `M(ρ) N(ρ) = P(ρ)` on `ℓ²(ℤ)`, then the operators compose. -/
theorem fieldOp_comp {N P : ℝ → ℤ → ℤ → ℂ} (hM : IsUnitaryField M) (hN : IsUnitaryField N)
    (hP : IsUnitaryField P)
    (hcomp : ∀ ρ (v : ℤ → ℂ), Summable (fun c => ‖v c‖ ^ 2) →
      ∀ a, ∑' c, M ρ a c * ∑' d, N ρ c d * v d = ∑' d, P ρ a d * v d) (C : PFam) :
    fieldOp hM (fieldOp hN C) = fieldOp hP C := by
  refine lp.ext (funext fun p => Lp.ext ?_)
  have hall : ∀ᵐ ρ ∂(volume.restrict (Ioi (0 : ℝ))), ∀ q,
      ((fieldOp hN C) q : ℝ → ℂ) ρ = ∑' d, N ρ q.1 d * (C (d, q.2) : ℝ → ℂ) ρ :=
    ae_all_iff.2 fun q => fieldOp_apply_ae hN C q
  filter_upwards [fieldOp_apply_ae hM (fieldOp hN C) p, fieldOp_apply_ae hP C p, hall, ae_summable_sq C]
    with ρ h1 h2 h3 hC
  rw [h1, h2]
  simp only [h3]
  exact hcomp ρ _ (summable_col hC p.2) p.1

/-- **The identity field** acts as the identity. -/
theorem fieldOp_eq_self (hM : IsUnitaryField M) (hid : ∀ ρ a c, M ρ a c = if a = c then 1 else 0) (C : PFam) :
    fieldOp hM C = C := by
  refine lp.ext (funext fun p => Lp.ext ?_)
  filter_upwards [fieldOp_apply_ae hM C p] with ρ h1
  rw [h1]
  simp only [hid, ite_mul, one_mul, zero_mul]
  rw [tsum_eq_single p.1 (fun c hc => by simp [Ne.symm hc])]
  simp

end Lightlike.Lorentz.SL2ROddPlancherel
