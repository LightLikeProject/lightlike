import Lightlike.OperatorAlgebras.FockKernel
import Lightlike.OperatorAlgebras.GramUnitary
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Existence of the Fock representation

Helper lemmas for `T-OP2-P1` (`Tasks/OP/T_OP2_P1.lean`).
-/

open scoped InnerProductSpace ComplexOrder ComplexConjugate

universe u

namespace Lightlike.OperatorAlgebras

variable {h : Type u} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

/-- The Fock kernel as a matrix with entries in `ℂ →L[ℂ] ℂ`, for Mathlib's reproducing kernel Hilbert
spaces. -/
noncomputable def fockKer (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    Matrix h h (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun f g => fockGram f g • ContinuousLinearMap.id ℂ ℂ

lemma fockGram_conj' (f g : h) : fockGram g f = (starRingEnd ℂ) (fockGram f g) := by
  have h3 : (⟪g, f⟫_ℂ).im = -(⟪f, g⟫_ℂ).im := by
    have := inner_conj_symm (𝕜 := ℂ) g f
    rw [← this, Complex.conj_im]
  have h1 : symp h (-g) f = -symp h (-f) g := by
    simp only [symp, inner_neg_left, Complex.neg_im, h3]
  have h2 : ‖-g + f‖ = ‖-f + g‖ := by
    rw [← norm_neg]; congr 1; abel
  unfold fockGram
  rw [h1, h2]
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, Complex.ofReal_neg]
  congr 2
  push_cast
  ring

theorem posSemidef_fockKer : (fockKer h).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, fockKer, Matrix.of_apply, star_smul, star_one]
    have hs : star (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.id ℂ ℂ :=
      star_one (ℂ →L[ℂ] ℂ)
    simp only [hs, RCLike.star_def]
    rw [← fockGram_conj' j i]
  · have hq := (posSemidef_fockMat (h := h)).2 vv
    have : (vv.sum fun x w => vv.sum fun x' w' => ⟪fockKer h x' x w, w'⟫_ℂ) =
        vv.sum fun i a => vv.sum fun j b => star a * fockMat h i j * b := by
      refine Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun x' _ => ?_
      simp only [fockKer, fockMat, Matrix.of_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, RCLike.inner_apply, smul_eq_mul, map_mul, RCLike.star_def]
      rw [fockGram_conj' x x']
      simp only [starRingEnd_self_apply]
      ring
    rw [this]
    exact (Complex.nonneg_iff.1 hq).1

instance fockFact : Fact (fockKer h).PosSemidef := ⟨posSemidef_fockKer⟩

/-- **The Fock space**: the reproducing kernel Hilbert space of the Fock kernel (Mathlib: `RKHS.OfKernel`). -/
abbrev FockSpace (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] : Type u :=
  RKHS.OfKernel (fockKer h)

noncomputable example : NormedAddCommGroup (FockSpace h) := inferInstance
noncomputable example : InnerProductSpace ℂ (FockSpace h) := inferInstance
example : CompleteSpace (FockSpace h) := inferInstance

/-- The kernel vector `k_f`, the image of `f` in the Fock space (`W f Ω` in the Fock representation). -/
noncomputable def kf (f : h) : FockSpace h := RKHS.kerFun (FockSpace h) f (1 : ℂ)

lemma inner_kf (f g : h) : ⟪kf f, kf g⟫_ℂ = fockGram f g := by
  have := RKHS.kernel_inner (FockSpace h) g f 1 1
  rw [RKHS.OfKernel.kernel_ofKernel] at this
  simp only [fockKer, Matrix.of_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, map_one, mul_one, one_mul] at this
  have h2 : ⟪kf f, kf g⟫_ℂ = (starRingEnd ℂ) (fockGram g f) := by
    rw [kf, kf]; exact this.symm
  rw [h2, ← fockGram_conj']

/-- The Weyl phase `exp (-i σ(g, f) / 2)`. -/
noncomputable def fockPhase (g f : h) : ℂ := Complex.exp (-(Complex.I * (symp h g f / 2 : ℝ)))

lemma symp_add_left (f f' g : h) : symp h (f + f') g = symp h f g + symp h f' g := by
  simp [symp, inner_add_left]

lemma symp_add_right (f g g' : h) : symp h f (g + g') = symp h f g + symp h f g' := by
  simp [symp, inner_add_right]

lemma symp_zero_left (g : h) : symp h 0 g = 0 := by simp [symp]

lemma symp_zero_right (f : h) : symp h f 0 = 0 := by simp [symp]

lemma symp_antisymm (f g : h) : symp h f g = -symp h g f := by
  have := inner_conj_symm (𝕜 := ℂ) f g
  simp only [symp]
  rw [← this, Complex.conj_im]

/-- **The Weyl phase is a cocycle**: `ω(g, x) ω(f, x + g) = exp (-i σ(f, g) / 2) ω(f + g, x)`. -/
lemma fockPhase_cocycle (f g x : h) :
    fockPhase g x * fockPhase f (x + g) =
      Complex.exp (-(Complex.I * (symp h f g / 2 : ℝ))) * fockPhase (f + g) x := by
  unfold fockPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [symp_add_right, symp_add_left]
  push_cast
  ring

/-- **The Gram matrix is invariant under the Weyl shift**:
`conj ω(g, f) ω(g, f') ⟪k_{f+g}, k_{f'+g}⟫ = ⟪k_f, k_{f'}⟫`. -/
lemma fockGram_shift (g f f' : h) :
    (starRingEnd ℂ) (fockPhase g f) * fockPhase g f' * fockGram (f + g) (f' + g) = fockGram f f' := by
  rw [fockGram_eq, fockGram_eq]
  unfold fockPhase gaussE
  rw [← Complex.exp_conj]
  simp only [Complex.ofReal_exp]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 1
  have e1 : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + 2 * (⟪f, g⟫_ℂ).re + ‖g‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) f g
    simpa using this
  have e2 : ‖f' + g‖ ^ 2 = ‖f'‖ ^ 2 + 2 * (⟪g, f'⟫_ℂ).re + ‖g‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) f' g
    have h3 : RCLike.re ⟪f', g⟫_ℂ = (⟪g, f'⟫_ℂ).re := by rw [inner_re_symm]; rfl
    simpa [h3] using this
  have e6 : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
    rw [this]; push_cast; rfl
  have e3 : ⟪f + g, f' + g⟫_ℂ = ⟪f, f'⟫_ℂ + ⟪f, g⟫_ℂ + ⟪g, f'⟫_ℂ + ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, e6]; ring
  have e4 : symp h g f = -(⟪f, g⟫_ℂ).im := by rw [symp_antisymm]; simp [symp]
  have e5 : symp h g f' = (⟪g, f'⟫_ℂ).im := rfl
  rw [e3, e4, e5, e1, e2]
  generalize ⟪f, g⟫_ℂ = a
  generalize ⟪g, f'⟫_ℂ = b
  generalize ⟪f, f'⟫_ℂ = c
  obtain ⟨x1, y1⟩ := a
  obtain ⟨x2, y2⟩ := b
  have ha : (⟨x1, y1⟩ : ℂ) = (x1 : ℂ) + (y1 : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hb : (⟨x2, y2⟩ : ℂ) = (x2 : ℂ) + (y2 : ℂ) * Complex.I := by apply Complex.ext <;> simp
  dsimp only
  push_cast
  rw [ha, hb]
  ring_nf
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  ring

/-- The linear map `c ↦ ∑ c f • k_f` from finitely supported coefficients to the Fock space. -/
noncomputable def fockPhi (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    (h →₀ ℂ) →ₗ[ℂ] FockSpace h := Finsupp.linearCombination ℂ kf

lemma fockPhi_single (f : h) : fockPhi h (Finsupp.single f 1) = kf f := by
  simp [fockPhi]

/-- The kernel vectors span a dense subspace of the Fock space. -/
lemma dense_range_fockPhi : Dense ((LinearMap.range (fockPhi h) : Submodule ℂ (FockSpace h)) : Set (FockSpace h)) := by
  have hd := RKHS.kerFun_dense (FockSpace h)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine eq_top_iff.2 (hd ▸ Submodule.topologicalClosure_mono ?_)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, v, rfl⟩
  have : RKHS.kerFun (FockSpace h) x v = v • kf x := by
    rw [kf, ← map_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ ⟨Finsupp.single x 1, fockPhi_single x⟩

/-- The Weyl shift on finitely supported coefficients: `e_f ↦ ω(g, f) e_{f+g}`. -/
noncomputable def fockTau (g : h) : (h →₀ ℂ) →ₗ[ℂ] (h →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun f => fockPhase g f • Finsupp.single (f + g) (1 : ℂ)

lemma fockTau_single (g f : h) :
    fockTau g (Finsupp.single f 1) = fockPhase g f • Finsupp.single (f + g) (1 : ℂ) := by
  simp [fockTau]

lemma fockPhi_tau_single (g f : h) :
    fockPhi h (fockTau g (Finsupp.single f 1)) = fockPhase g f • kf (f + g) := by
  rw [fockTau_single, map_smul, fockPhi_single]

lemma fockPhase_ne_zero (g f : h) : fockPhase g f ≠ 0 := Complex.exp_ne_zero _

lemma dense_range_fockPhi_tau (g : h) :
    Dense ((LinearMap.range ((fockPhi h).comp (fockTau g)) : Submodule ℂ (FockSpace h)) : Set (FockSpace h)) := by
  refine (dense_range_fockPhi (h := h)).mono ?_
  have hsub : LinearMap.range (fockPhi h) ≤ LinearMap.range ((fockPhi h).comp (fockTau g)) := by
    have hr : LinearMap.range (fockPhi h) = Submodule.span ℂ (Set.range kf) :=
      Finsupp.range_linearCombination _
    rw [hr, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine ⟨(fockPhase g (x - g))⁻¹ • Finsupp.single (x - g) (1 : ℂ), ?_⟩
    simp only [LinearMap.comp_apply, map_smul, fockTau_single, fockPhi_single, smul_smul, sub_add_cancel]
    rw [inv_mul_cancel₀ (fockPhase_ne_zero g _), one_smul]
  exact fun x hx => hsub hx

/-- **The Weyl unitary** `W g`: the unitary of the Fock space with `W g k_f = ω(g, f) k_{f+g}`. -/
theorem exists_fockWeyl (g : h) :
    ∃ U : FockSpace h ≃ₗᵢ[ℂ] FockSpace h, ∀ c, U (fockPhi h c) = fockPhi h (fockTau g c) := by
  refine exists_unitary_of_gram_eq (Φ₁ := fockPhi h) (Φ₂ := (fockPhi h).comp (fockTau g)) ?_
    dense_range_fockPhi (dense_range_fockPhi_tau g)
  intro f f'
  simp only [LinearMap.comp_apply, fockPhi_single, fockPhi_tau_single, inner_smul_left,
    inner_smul_right, inner_kf]
  rw [← fockGram_shift g f f']
  ring

/-- The Weyl unitary of `g` (a choice). -/
noncomputable def fockW (g : h) : FockSpace h ≃ₗᵢ[ℂ] FockSpace h := Classical.choose (exists_fockWeyl g)

lemma fockW_phi (g : h) (c : h →₀ ℂ) : fockW g (fockPhi h c) = fockPhi h (fockTau g c) :=
  Classical.choose_spec (exists_fockWeyl g) c

lemma fockW_kf (g f : h) : fockW g (kf f) = fockPhase g f • kf (f + g) := by
  rw [← fockPhi_single, fockW_phi, fockPhi_tau_single]

lemma fockPhase_zero_left (f : h) : fockPhase 0 f = 1 := by simp [fockPhase, symp_zero_left]

lemma fockPhase_zero_right (g : h) : fockPhase g 0 = 1 := by simp [fockPhase, symp_zero_right]

lemma fockTau_zero : fockTau (0 : h) = LinearMap.id := by
  refine Finsupp.lhom_ext fun f a => ?_
  rw [← Finsupp.smul_single_one, map_smul, fockTau_single, fockPhase_zero_left]
  simp

lemma fockTau_comp (f g : h) :
    (fockTau f).comp (fockTau g) =
      Complex.exp (-(Complex.I * (symp h f g / 2 : ℝ))) • fockTau (f + g) := by
  refine Finsupp.lhom_ext fun x a => ?_
  rw [← Finsupp.smul_single_one]
  simp only [LinearMap.comp_apply, map_smul, fockTau_single, LinearMap.smul_apply]
  simp only [smul_smul]
  rw [fockPhase_cocycle f g x, show x + (f + g) = x + g + f by abel]

lemma fockW_zero : fockW (0 : h) = LinearIsometryEquiv.refl ℂ (FockSpace h) := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  have hc1 : Continuous fun x : FockSpace h => fockW (0 : h) x := (fockW 0).continuous
  have := Continuous.ext_on (dense_range_fockPhi (h := h)) hc1 continuous_id (fun x hx => by
    obtain ⟨c, rfl⟩ := hx
    simp only [fockW_phi, fockTau_zero, LinearMap.id_apply, id_eq])
  exact congrFun this ψ

lemma fockW_weyl (f g : h) (ψ : FockSpace h) :
    fockW f (fockW g ψ) = Complex.exp (-(Complex.I * (symp h f g / 2 : ℝ))) • fockW (f + g) ψ := by
  have hc1 : Continuous fun x : FockSpace h => fockW f (fockW g x) :=
    (fockW f).continuous.comp (fockW g).continuous
  have hc2 : Continuous fun x : FockSpace h =>
      Complex.exp (-(Complex.I * (symp h f g / 2 : ℝ))) • fockW (f + g) x :=
    (fockW (f + g)).continuous.const_smul (Complex.exp (-(Complex.I * (symp h f g / 2 : ℝ))))
  have := Continuous.ext_on (dense_range_fockPhi (h := h)) hc1 hc2 (fun x hx => by
    obtain ⟨c, rfl⟩ := hx
    have h1 : fockTau f (fockTau g c) =
        Complex.exp (-(Complex.I * (symp h f g / 2 : ℝ))) • fockTau (f + g) c := by
      have := congrArg (fun L => L c) (fockTau_comp f g)
      simpa using this
    simp only [fockW_phi, map_smul, h1])
  exact congrFun this ψ

lemma fockW_kf_zero (f : h) : fockW f (kf 0) = kf f := by
  rw [fockW_kf, fockPhase_zero_right, one_smul, zero_add]

lemma fockGram_self (a : h) : fockGram a a = 1 := by
  unfold fockGram
  rw [symp_neg_self]
  simp

lemma continuous_fockGram : Continuous fun p : h × h => fockGram p.1 p.2 := by
  unfold fockGram symp
  fun_prop

lemma norm_sq_kf_sub (a b : h) : ‖kf a - kf b‖ ^ 2 = 2 - 2 * (fockGram a b).re := by
  have h1 : ⟪kf a - kf b, kf a - kf b⟫_ℂ =
      fockGram a a + fockGram b b - fockGram a b - fockGram b a := by
    simp only [inner_sub_left, inner_sub_right, inner_kf]; ring
  have h2 : ‖kf a - kf b‖ ^ 2 = (⟪kf a - kf b, kf a - kf b⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h2, h1, fockGram_self, fockGram_self, fockGram_conj' b a]
  simp; ring

lemma continuous_kf : Continuous (kf : h → FockSpace h) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun b : h => Real.sqrt (2 - 2 * (fockGram b a).re) := by
    have := continuous_fockGram.comp (continuous_id.prodMk (continuous_const (y := a)))
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp this))).sqrt
  have h0 : Real.sqrt (2 - 2 * (fockGram a a).re) = 0 := by simp [fockGram_self]
  have := hc.tendsto a
  rw [h0] at this
  refine this.congr fun b => ?_
  rw [← Real.sqrt_sq (norm_nonneg (kf b - kf a)), norm_sq_kf_sub]

/-- A family of isometries that is continuous on a dense set is strongly continuous. -/
lemma continuous_of_dense_isometries {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type*} [TopologicalSpace ι] (U : ι → K ≃ₗᵢ[ℂ] K) {D : Set K} (hd : Dense D)
    (hc : ∀ ψ ∈ D, Continuous fun t => U t ψ) (ψ : K) : Continuous fun t => U t ψ := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hd ψ)
  refine TendstoUniformly.continuous (F := fun n t => U t (u n)) (p := Filter.atTop)
    ?_ (Filter.Eventually.of_forall fun n => hc _ (hu n)).frequently
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have := (Metric.tendsto_nhds.1 hlim) ε hε
  filter_upwards [this] with n hn t
  rw [dist_comm, LinearIsometryEquiv.dist_map]
  exact hn

lemma continuous_fockPhase_left (x : h) : Continuous fun g : h => fockPhase g x := by
  unfold fockPhase symp
  fun_prop

lemma continuous_fockW_line_kf (f x : h) : Continuous fun t : ℝ => fockW ((t : ℂ) • f) (kf x) := by
  simp only [fockW_kf]
  have hl : Continuous fun t : ℝ => (t : ℂ) • f := Complex.continuous_ofReal.smul continuous_const
  exact ((continuous_fockPhase_left x).comp hl).smul (continuous_kf.comp (continuous_const.add hl))

lemma continuous_fockW_line (f : h) (ψ : FockSpace h) : Continuous fun t : ℝ => fockW ((t : ℂ) • f) ψ := by
  refine continuous_of_dense_isometries (fun t : ℝ => fockW ((t : ℂ) • f))
    (dense_range_fockPhi (h := h)) (fun ψ hψ => ?_) ψ
  have hr : LinearMap.range (fockPhi h) = Submodule.span ℂ (Set.range kf) :=
    Finsupp.range_linearCombination _
  have hψ' : ψ ∈ Submodule.span ℂ (Set.range kf) := hr ▸ hψ
  clear hψ
  induction hψ' using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact continuous_fockW_line_kf f y
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul]; exact hx.const_smul a

lemma norm_kf_zero : ‖kf (0 : h)‖ = 1 := by
  have h1 : ‖kf (0 : h)‖ ^ 2 = 1 := by
    have := inner_kf (0 : h) 0
    rw [fockGram_self, inner_self_eq_norm_sq_to_K] at this
    have h2 : ((‖kf (0 : h)‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← this]; push_cast; rfl
    exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- **The Fock representation**: the Weyl unitaries `fockW` on the reproducing kernel Hilbert space of the Fock
kernel, with vacuum `k_0`. -/
noncomputable def fockRepOf (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    FockRep h (FockSpace h) where
  W := fockW
  W_zero := fockW_zero
  weyl := fun f g ψ => fockW_weyl f g ψ
  continuous_line := continuous_fockW_line
  Ω := kf 0
  norm_Ω := norm_kf_zero
  cyclic := by
    have hr : LinearMap.range (fockPhi h) = Submodule.span ℂ (Set.range kf) :=
      Finsupp.range_linearCombination _
    have hrange : (Set.range fun f : h => fockW f (kf 0)) = Set.range kf := by
      ext x; simp only [Set.mem_range, fockW_kf_zero]
    rw [hrange, ← hr, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact dense_range_fockPhi
  vacuum_expectation := fun f => by
    rw [fockW_kf_zero, inner_kf]
    unfold fockGram
    simp [symp]

end Lightlike.OperatorAlgebras

namespace Lightlike.OperatorAlgebras

variable {h : Type u} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

/-- **The Fock representation is regular** (Dereziński, Theorem 21, with the definition of a regular
representation before it: `t ↦ W(t y)` is strongly continuous for every `y`). -/
theorem fockRepOf_regular (f : h) (ψ : FockSpace h) :
    Continuous fun t : ℝ => (fockRepOf h).W ((t : ℂ) • f) ψ :=
  continuous_fockW_line f ψ

/-- **The Fock representation is strongly continuous** on all of `h`: `f ↦ W(f) ψ` is continuous for every `ψ`
(stronger than regularity, which asks for continuity along real lines only). -/
theorem fockRepOf_strongContinuous (ψ : FockSpace h) :
    Continuous fun f : h => (fockRepOf h).W f ψ := by
  refine continuous_of_dense_isometries (fun g : h => fockW g) (dense_range_fockPhi (h := h)) (fun ψ hψ => ?_) ψ
  have hr : LinearMap.range (fockPhi h) = Submodule.span ℂ (Set.range kf) :=
    Finsupp.range_linearCombination _
  have hψ' : ψ ∈ Submodule.span ℂ (Set.range kf) := hr ▸ hψ
  clear hψ
  induction hψ' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    simp only [fockW_kf]
    exact (continuous_fockPhase_left y).smul (continuous_kf.comp (continuous_const.add continuous_id))
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul]; exact hx.const_smul a

end Lightlike.OperatorAlgebras
/-!
# Irreducibility of the Fock representation

Helper lemmas for `T-OP2-P4` (`Tasks/OP/T_OP2_P4.lean`): every nonzero vector of a Fock representation is
cyclic for the Weyl unitaries. The route is in the plan note: for a bounded operator `C` commuting with all
`W f`, the function `F_χ(x) = ⟪W x Ω, χ⟫ / exp (-‖x‖² / 4)` of `χ = C Ω` is antiholomorphic along complex
lines, and so is that of `C* Ω`; but `F_χ(-b) = conj (F_{C* Ω}(b))`, so `F_χ` is holomorphic and antiholomorphic
along complex lines, hence constant, hence `C Ω` is a multiple of `Ω` and `C` is a scalar.
-/

open scoped InnerProductSpace ComplexConjugate
open Filter Topology


namespace Lightlike.OperatorAlgebras

/-- **A function on `ℂ` that is holomorphic and antiholomorphic is constant.** -/
lemma const_of_holo_antiholo {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ fun z => (starRingEnd ℂ) (f z)) : ∀ z w, f z = f w := by
  have hd : ∀ z, deriv f z = 0 := by
    intro z
    set a := deriv f z with ha
    have h1 : HasDerivAt f a (z + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]; exact (hf z).hasDerivAt
    set b := deriv (fun z => (starRingEnd ℂ) (f z)) z with hb
    have h2 : HasDerivAt (fun z => (starRingEnd ℂ) (f z)) b (z + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]; exact (hg z).hasDerivAt
    have hr : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add z
    have hi : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul Complex.I).const_add z
    have hi1 : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := hi
    -- real direction
    have r1 : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) a 0 := by
      have := h1.scomp (0 : ℝ) hr
      rw [one_smul] at this
      exact this
    have r2 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (f (z + (t : ℂ)))) b 0 := by
      have := h2.scomp (0 : ℝ) hr
      rw [one_smul] at this
      exact this
    have r3 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (f (z + (t : ℂ)))) ((starRingEnd ℂ) a) 0 :=
      r1.star
    have hba : b = (starRingEnd ℂ) a := r2.unique r3
    -- imaginary direction
    have h1i : HasDerivAt f a (z + Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact (hf z).hasDerivAt
    have h2i : HasDerivAt (fun z => (starRingEnd ℂ) (f z)) b (z + Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact (hg z).hasDerivAt
    have i1 : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (Complex.I * a) 0 := by
      have := h1i.scomp (0 : ℝ) hi1
      rw [smul_eq_mul] at this
      exact this
    have i2 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (f (z + Complex.I * (t : ℂ)))) (Complex.I * b) 0 := by
      have := h2i.scomp (0 : ℝ) hi1
      rw [smul_eq_mul] at this
      exact this
    have i3 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (f (z + Complex.I * (t : ℂ))))
        ((starRingEnd ℂ) (Complex.I * a)) 0 := i1.star
    have hba' : Complex.I * b = (starRingEnd ℂ) (Complex.I * a) := i2.unique i3
    rw [map_mul, Complex.conj_I, hba] at hba'
    have : (starRingEnd ℂ) a = 0 := by
      have h3 : Complex.I * (starRingEnd ℂ) a = -Complex.I * (starRingEnd ℂ) a := hba'
      have h4 : (2 * Complex.I) * (starRingEnd ℂ) a = 0 := by linear_combination h3
      have h5 : (2 * Complex.I) ≠ 0 := by simp
      exact (mul_eq_zero.1 h4).resolve_left h5
    simpa using this
  intro z w
  exact is_const_of_deriv_eq_zero hf hd z w

variable {h : Type u} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The vectors `k_f = W f Ω` of a Fock representation. -/
def kv (R : FockRep h K) (f : h) : K := R.W f R.Ω

lemma inner_kv (R : FockRep h K) (a b : h) : ⟪kv R a, kv R b⟫_ℂ = fockGram a b := R.inner_W_Ω a b

/-- The function `F_χ(x) = ⟪k_x, χ⟫ / exp (-‖x‖² / 4)`. -/
noncomputable def FF (R : FockRep h K) (χ : K) (x : h) : ℂ := ⟪kv R x, χ⟫_ℂ / (gaussE x : ℂ)

omit [InnerProductSpace ℂ h] in
lemma gaussE_pos (x : h) : 0 < gaussE x := Real.exp_pos _

lemma gaussE_ne (x : h) : (gaussE x : ℂ) ≠ 0 := by
  have := (gaussE_pos x).ne'
  exact_mod_cast this

/-- For `χ = k_f`: `F_χ(x) = e(f) exp (⟪x, f⟫ / 2)`. -/
lemma FF_kv (R : FockRep h K) (f x : h) :
    FF R (kv R f) x = (gaussE f : ℂ) * Complex.exp (⟪x, f⟫_ℂ / 2) := by
  unfold FF
  rw [inner_kv, fockGram_eq]
  field_simp [gaussE_ne x]

/-- **`F_{k_f}` is antiholomorphic along complex lines.** -/
lemma differentiable_conj_FF_kv (R : FockRep h K) (f x v : h) :
    Differentiable ℂ fun z : ℂ => (starRingEnd ℂ) (FF R (kv R f) (x + z • v)) := by
  have : (fun z : ℂ => (starRingEnd ℂ) (FF R (kv R f) (x + z • v))) =
      fun z : ℂ => (gaussE f : ℂ) * Complex.exp ((⟪f, x⟫_ℂ + z * ⟪f, v⟫_ℂ) / 2) := by
    funext z
    rw [FF_kv, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [map_div₀, inner_add_left, inner_smul_left]
    simp [inner_conj_symm, map_ofNat]
  rw [this]
  fun_prop

lemma differentiable_conj_FF_span (R : FockRep h K) {χ : K}
    (hχ : χ ∈ Submodule.span ℂ (Set.range (kv R))) (x v : h) :
    Differentiable ℂ fun z : ℂ => (starRingEnd ℂ) (FF R χ (x + z • v)) := by
  induction hχ using Submodule.span_induction with
  | mem y hy => obtain ⟨f, rfl⟩ := hy; exact differentiable_conj_FF_kv R f x v
  | zero => simp [FF]
  | add a b _ _ ha hb =>
    have : (fun z : ℂ => (starRingEnd ℂ) (FF R (a + b) (x + z • v))) =
        fun z => (starRingEnd ℂ) (FF R a (x + z • v)) + (starRingEnd ℂ) (FF R b (x + z • v)) := by
      funext z; simp [FF, inner_add_right, add_div]
    rw [this]; exact ha.add hb
  | smul c a _ ha =>
    have : (fun z : ℂ => (starRingEnd ℂ) (FF R (c • a) (x + z • v))) =
        fun z => (starRingEnd ℂ) c * (starRingEnd ℂ) (FF R a (x + z • v)) := by
      funext z; simp [FF, inner_smul_right, mul_div_assoc]
    rw [this]; exact ha.const_mul _

lemma norm_kv (R : FockRep h K) (f : h) : ‖kv R f‖ = 1 := by
  unfold kv
  rw [(R.W f).norm_map, R.norm_Ω]

lemma norm_FF_sub_le (R : FockRep h K) (χ u : K) (y : h) :
    ‖FF R χ y - FF R u y‖ ≤ ‖χ - u‖ / gaussE y := by
  unfold FF
  rw [← sub_div, ← inner_sub_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gaussE_pos y)]
  refine div_le_div_of_nonneg_right ?_ (gaussE_pos y).le
  calc ‖⟪kv R y, χ - u⟫_ℂ‖ ≤ ‖kv R y‖ * ‖χ - u‖ := norm_inner_le_norm _ _
    _ = ‖χ - u‖ := by rw [norm_kv, one_mul]

/-- **`F_χ` is antiholomorphic along complex lines** for every vector `χ`: a locally uniform limit of the
antiholomorphic `F_u`, `u` in the span of the `k_f`, since `|F_χ(y) - F_u(y)| ≤ ‖χ - u‖ exp (‖y‖² / 4)`. -/
theorem differentiable_conj_FF (R : FockRep h K) (χ : K) (x v : h) :
    Differentiable ℂ fun z : ℂ => (starRingEnd ℂ) (FF R χ (x + z • v)) := by
  have hmem : χ ∈ closure ((Submodule.span ℂ (Set.range (kv R)) : Submodule ℂ K) : Set K) := by
    have this : (Submodule.span ℂ (Set.range (kv R))).topologicalClosure = ⊤ := R.cyclic
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  have hF : ∀ n, Differentiable ℂ fun z : ℂ => (starRingEnd ℂ) (FF R (u n) (x + z • v)) :=
    fun n => differentiable_conj_FF_span R (hu n) x v
  have hloc : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) => (starRingEnd ℂ) (FF R (u n) (x + z • v)))
      (fun z : ℂ => (starRingEnd ℂ) (FF R χ (x + z • v))) atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro Kc _ hKc
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hKc.isBounded
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set ρ : ℝ := ‖x‖ + r * ‖v‖ with hρ
    set M : ℝ := Real.exp (ρ ^ 2 / 4) + 1 with hM
    have hMpos : 0 < M := by positivity
    have h1 := (Metric.tendsto_nhds.1 hlim) (ε / M) (by positivity)
    filter_upwards [h1] with n hn z hz
    have hzr : ‖z‖ ≤ r := by simpa using hr hz
    have hy : ‖x + z • v‖ ≤ ρ := by
      calc ‖x + z • v‖ ≤ ‖x‖ + ‖z • v‖ := norm_add_le _ _
        _ = ‖x‖ + ‖z‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ ‖x‖ + r * ‖v‖ := by gcongr
    have hg : (gaussE (x + z • v))⁻¹ ≤ Real.exp (ρ ^ 2 / 4) := by
      unfold gaussE
      rw [← Real.exp_neg, neg_neg]
      refine Real.exp_le_exp.2 ?_
      have : ‖x + z • v‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      linarith
    have hdist : ‖χ - u n‖ < ε / M := by rw [← dist_eq_norm, dist_comm]; exact hn
    calc dist ((starRingEnd ℂ) (FF R χ (x + z • v))) ((starRingEnd ℂ) (FF R (u n) (x + z • v)))
        = ‖FF R χ (x + z • v) - FF R (u n) (x + z • v)‖ := by
          rw [dist_eq_norm, ← map_sub]; exact RCLike.norm_conj _
      _ ≤ ‖χ - u n‖ / gaussE (x + z • v) := norm_FF_sub_le R χ (u n) _
      _ = ‖χ - u n‖ * (gaussE (x + z • v))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖χ - u n‖ * Real.exp (ρ ^ 2 / 4) := by gcongr
      _ ≤ ‖χ - u n‖ * M := by gcongr; linarith
      _ < ε := by
        calc ‖χ - u n‖ * M < ε / M * M := by gcongr
          _ = ε := by field_simp
  have := hloc.differentiableOn (Eventually.of_forall fun n => (hF n).differentiableOn) isOpen_univ
  exact differentiableOn_univ.1 this

section Commutant

omit [InnerProductSpace ℂ h] in
lemma gaussE_neg' (x : h) : gaussE (-x) = gaussE x := by simp [gaussE]

variable [CompleteSpace K]

lemma kv_zero (R : FockRep h K) : kv R 0 = R.Ω := by
  unfold kv; rw [R.W_zero]; rfl

lemma FF_zero (R : FockRep h K) (χ : K) : FF R χ 0 = ⟪R.Ω, χ⟫_ℂ := by
  unfold FF; rw [kv_zero]; simp [gaussE]

/-- For `C` commuting with the Weyl unitaries, `F_{C Ω}(-b) = conj F_{C† Ω}(b)`. -/
lemma FF_commutant (R : FockRep h K) (C : K →L[ℂ] K) (hC : ∀ f ψ, C (R.W f ψ) = R.W f (C ψ)) (b : h) :
    FF R (C R.Ω) (-b) = (starRingEnd ℂ) (FF R ((ContinuousLinearMap.adjoint C) R.Ω) b) := by
  have h1 : ⟪R.Ω, C (kv R b)⟫_ℂ = ⟪kv R (-b), C R.Ω⟫_ℂ := by
    unfold kv
    rw [hC, ← (R.W (-b)).inner_map_map, R.toCCRRep.W_neg_W]
  have h2 : ⟪R.Ω, C (kv R b)⟫_ℂ = (starRingEnd ℂ) ⟪kv R b, (ContinuousLinearMap.adjoint C) R.Ω⟫_ℂ := by
    rw [inner_conj_symm (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left]
  unfold FF
  rw [← h1, h2, map_div₀, Complex.conj_ofReal, gaussE_neg']

/-- **`F_{C Ω}` is constant**, by holomorphy and antiholomorphy along complex lines. -/
lemma FF_const (R : FockRep h K) (C : K →L[ℂ] K) (hC : ∀ f ψ, C (R.W f ψ) = R.W f (C ψ)) (x : h) :
    FF R (C R.Ω) x = ⟪R.Ω, C R.Ω⟫_ℂ := by
  have key : ∀ x₀ v : h, FF R (C R.Ω) x₀ = FF R (C R.Ω) (x₀ + v) := by
    intro x₀ v
    have h1 := differentiable_conj_FF R (C R.Ω) x₀ v
    have h2 : Differentiable ℂ fun z : ℂ => FF R (C R.Ω) (x₀ + z • v) := by
      have e : (fun z : ℂ => FF R (C R.Ω) (x₀ + z • v)) =
          fun z : ℂ => (starRingEnd ℂ) (FF R ((ContinuousLinearMap.adjoint C) R.Ω) (-x₀ + z • (-v))) := by
        funext z
        have := FF_commutant R C hC (-x₀ + z • (-v))
        rw [show -(-x₀ + z • (-v)) = x₀ + z • v by rw [smul_neg, neg_add, neg_neg, neg_neg]] at this
        exact this
      rw [e]
      exact differentiable_conj_FF R ((ContinuousLinearMap.adjoint C) R.Ω) (-x₀) (-v)
    have := const_of_holo_antiholo h2 h1 0 1
    simpa using this
  have := key 0 x
  rw [zero_add, FF_zero] at this
  exact this.symm

/-- `C Ω` is a multiple of `Ω`. -/
lemma commutant_apply_Omega (R : FockRep h K) (C : K →L[ℂ] K)
    (hC : ∀ f ψ, C (R.W f ψ) = R.W f (C ψ)) : C R.Ω = ⟪R.Ω, C R.Ω⟫_ℂ • R.Ω := by
  set c := ⟪R.Ω, C R.Ω⟫_ℂ with hc
  have horth : ∀ x : h, ⟪kv R x, C R.Ω - c • R.Ω⟫_ℂ = 0 := by
    intro x
    have h1 : ⟪kv R x, C R.Ω⟫_ℂ = c * (gaussE x : ℂ) := by
      have := FF_const R C hC x
      unfold FF at this
      rw [div_eq_iff (gaussE_ne x)] at this
      rw [this]
    have h2 : ⟪kv R x, R.Ω⟫_ℂ = (gaussE x : ℂ) := by
      have := inner_kv R x 0
      rw [kv_zero] at this
      rw [this, fockGram_eq]
      simp [gaussE]
    rw [inner_sub_right, inner_smul_right, h1, h2]; ring
  have hspan : ∀ u ∈ Submodule.span ℂ (Set.range (kv R)), ⟪u, C R.Ω - c • R.Ω⟫_ℂ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; exact horth x
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a y _ hy => rw [inner_smul_left, hy, mul_zero]
  have hall : ∀ u : K, ⟪u, C R.Ω - c • R.Ω⟫_ℂ = 0 := by
    intro u
    have hmem : u ∈ closure ((Submodule.span ℂ (Set.range (kv R)) : Submodule ℂ K) : Set K) := by
      have this : (Submodule.span ℂ (Set.range (kv R))).topologicalClosure = ⊤ := R.cyclic
      rw [← Submodule.topologicalClosure_coe, this]; trivial
    have hc1 : Continuous fun w : K => ⟪w, C R.Ω - c • R.Ω⟫_ℂ := continuous_id.inner continuous_const
    have := Continuous.ext_on (f := fun w : K => ⟪w, C R.Ω - c • R.Ω⟫_ℂ) (g := fun _ => (0 : ℂ))
      (s := ((Submodule.span ℂ (Set.range (kv R)) : Submodule ℂ K) : Set K))
      (by
        rw [dense_iff_closure_eq]
        have this : (Submodule.span ℂ (Set.range (kv R))).topologicalClosure = ⊤ := R.cyclic
        rw [← Submodule.topologicalClosure_coe, this]; rfl)
      hc1 continuous_const hspan
    exact congrFun this u
  have := hall (C R.Ω - c • R.Ω)
  rw [inner_self_eq_zero] at this
  exact sub_eq_zero.1 this

/-- **The commutant of a Fock representation is trivial**: a bounded operator commuting with all `W f` is a
scalar. -/
theorem commutant_scalar (R : FockRep h K) (C : K →L[ℂ] K) (hC : ∀ f ψ, C (R.W f ψ) = R.W f (C ψ)) :
    ∃ c : ℂ, ∀ ψ, C ψ = c • ψ := by
  refine ⟨⟪R.Ω, C R.Ω⟫_ℂ, fun ψ => ?_⟩
  set c := ⟪R.Ω, C R.Ω⟫_ℂ with hc
  have hdense : Dense ((Submodule.span ℂ (Set.range (kv R)) : Submodule ℂ K) : Set K) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact R.cyclic
  have hcont1 : Continuous fun w : K => C w := C.continuous
  have hcont2 : Continuous fun w : K => c • w := continuous_const.smul continuous_id
  have := Continuous.ext_on hdense hcont1 hcont2 (fun u hu => by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      show C (R.W x R.Ω) = c • R.W x R.Ω
      rw [hC, commutant_apply_Omega R C hC, map_smul]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, smul_add, ha, hb]
    | smul a y _ hy => rw [map_smul, hy, smul_comm])
  exact congrFun this ψ

/-- **Every nonzero vector of a Fock representation is cyclic** (irreducibility): the projection onto the closed
span of the `W f ψ` commutes with the Weyl unitaries, so it is a scalar by `commutant_scalar`, hence `1`. -/
theorem fockRep_cyclic (R : FockRep h K) {ψ : K} (hψ : ψ ≠ 0) :
    (Submodule.span ℂ (Set.range fun f => R.W f ψ)).topologicalClosure = ⊤ := by
  set S : Submodule ℂ K := Submodule.span ℂ (Set.range fun f => R.W f ψ) with hS
  set M : Submodule ℂ K := S.topologicalClosure with hM
  -- invariance under every `W f`
  have hSinv : ∀ f, ∀ m ∈ S, R.W f m ∈ S := by
    intro f m hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [R.weyl]
      exact S.smul_mem _ (Submodule.subset_span ⟨f + g, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem c ha
  have hMinv : ∀ f, ∀ m ∈ M, R.W f m ∈ M := by
    intro f m hm
    have hm' : m ∈ closure (S : Set K) := hm
    exact map_mem_closure (R.W f).continuous hm' (fun s hs => hSinv f s hs)
  haveI : CompleteSpace M := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  have hψM : ψ ∈ M := by
    have : ψ ∈ S := by
      have := Submodule.subset_span (R := ℂ) (s := Set.range fun f => R.W f ψ) ⟨0, rfl⟩
      simpa [R.toCCRRep.W_zero_apply] using this
    exact Submodule.le_topologicalClosure _ this
  set P : K →L[ℂ] K := M.starProjection with hP
  have hcomm : ∀ f x, P (R.W f x) = R.W f (P x) := by
    intro f x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hMinv f _ (M.starProjection_apply_mem x)) ?_
    intro w hw
    have h1 : ⟪R.W f x - R.W f (M.starProjection x), w⟫_ℂ =
        ⟪x - M.starProjection x, R.W (-f) w⟫_ℂ := by
      rw [← map_sub, ← (R.W (-f)).inner_map_map, R.toCCRRep.W_neg_W]
    rw [h1]
    exact Submodule.starProjection_inner_eq_zero x _ (hMinv (-f) w hw)
  obtain ⟨c, hc⟩ := commutant_scalar R P hcomm
  have hPψ : P ψ = ψ := (Submodule.starProjection_eq_self_iff).2 hψM
  have hc1 : c = 1 := by
    have h := hc ψ
    rw [hPψ] at h
    have : (1 - c) • ψ = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    have := (smul_eq_zero.1 this).resolve_right hψ
    linear_combination -this
  rw [eq_top_iff]
  intro x _
  have : P x = x := by rw [hc x, hc1, one_smul]
  rw [← this]
  exact M.starProjection_apply_mem x

end Commutant

end Lightlike.OperatorAlgebras

namespace Lightlike.OperatorAlgebras

/-- **The Fock representation is irreducible**: a bounded operator on `FockSpace h` commuting with every Weyl
unitary `W f` of `fockRepOf h` is a scalar multiple of the identity. -/
theorem fockRepOf_irreducible (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (C : FockSpace h →L[ℂ] FockSpace h) (hC : ∀ f ψ, C ((fockRepOf h).W f ψ) = (fockRepOf h).W f (C ψ)) :
    ∃ c : ℂ, ∀ ψ, C ψ = c • ψ :=
  commutant_scalar (fockRepOf h) C hC

/-- Non-vacuity: the identity commutes with every Weyl unitary, and is the scalar `1`. -/
example (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h] :
    ∃ c : ℂ, ∀ ψ, (ContinuousLinearMap.id ℂ (FockSpace h)) ψ = c • ψ :=
  fockRepOf_irreducible h _ fun _ _ => rfl

end Lightlike.OperatorAlgebras
