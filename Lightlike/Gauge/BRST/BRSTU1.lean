import Lightlike.Gauge.BRST.BRSTSquare
import Lightlike.Gauge.BRST.KoszulResolution

/-!
# The BRST cohomology in degree 0 for `U(1)` acting on `ℝ²`

`U(1)` acts on `ℝ² = T*ℝ` (coordinates `(x, y)`, Poisson bracket `{f, g} = ∂_x f ∂_y g - ∂_y f ∂_x g`) by rotations, with
moment map `μ(x, y) = (x² + y²)/2 - c`, `c > 0`; `0` is a regular value and `μ⁻¹(0)` is the circle of radius `√(2c)`.

* `C2` is the algebra of smooth functions `ℝ × ℝ → ℝ`, `poissonR2` the Poisson bracket, `U1` the Lie algebra of `U(1)`
  (`ℝ` with the zero bracket, basis `u1Basis = {1}`), `momentU1 c` the moment map `t ↦ t μ`.
* `brstU1 c` is the BRST differential `D = (-1)^c δ_K + δ_1` of `Lightlike/Gauge/BRST/BRSTComplex.lean` for these data,
  on `K = Λ𝔤* ⊗ Λ𝔤 ⊗ C2`; a cochain has total degree `k` (`brstDegree k`) if its components `ω_{T,S}` with
  `#T - #S ≠ k` vanish.

`brst_u1_degree_zero`: the map `ω ↦ ω_{∅,∅}|_{μ⁻¹(0)}` sends the cocycles of degree `0` onto the constant functions on the
circle, and its kernel on the cocycles is the coboundaries `D η` of degree `-1`, on which it vanishes. So
`H⁰_BRST ≅ ℝ`, the constants, which are the `U(1)`-invariant functions on the circle.

Source: the milestone's trust check; a consequence of J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to
symplectic reduction* (1991), Theorem 3.18, p. 17, with the reduced space a point.
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset
open scoped Manifold

/-- The smooth functions on `ℝ²`. -/
def smoothFns : Subalgebra ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  mul_mem' {f _} hf hg := (show ContDiff ℝ (⊤ : ℕ∞) f from hf).mul hg
  add_mem' {f _} hf hg := (show ContDiff ℝ (⊤ : ℕ∞) f from hf).add hg
  algebraMap_mem' r := (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ × ℝ => r)

/-- `C^∞(ℝ²)`. -/
abbrev C2 : Type := smoothFns

theorem C2.smooth (f : C2) : ContDiff ℝ (⊤ : ℕ∞) (f : ℝ × ℝ → ℝ) := f.2

/-- `∂f/∂x`. -/
def pdX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- `∂f/∂y`. -/
def pdY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

theorem contDiff_pdX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (pdX f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem contDiff_pdY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (pdY f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The Poisson bracket of `C^∞(ℝ²)` as a function. -/
def poissonFn (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := pdX f p * pdY g p - pdY f p * pdX g p

/-- **The Poisson bracket** `{f, g} = ∂_x f ∂_y g - ∂_y f ∂_x g` on `C^∞(ℝ²)`. -/
def poissonR2 : C2 →ₗ[ℝ] C2 →ₗ[ℝ] C2 :=
  LinearMap.mk₂ ℝ (fun f g => ⟨poissonFn f g, by
      show ContDiff ℝ (⊤ : ℕ∞) _
      exact ((contDiff_pdX (C2.smooth f)).mul (contDiff_pdY (C2.smooth g))).sub ((contDiff_pdY (C2.smooth f)).mul (contDiff_pdX (C2.smooth g)))⟩)
    (fun f₁ f₂ g => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_add, Pi.add_apply]
      rw [fderiv_add ((C2.smooth f₁).differentiable (by simp)).differentiableAt
        ((C2.smooth f₂).differentiable (by simp)).differentiableAt]
      simp only [add_apply]; ring)
    (fun r f g => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [fderiv_const_smul ((C2.smooth f).differentiable (by simp)).differentiableAt]
      simp only [smul_apply, smul_eq_mul]; ring)
    (fun f g₁ g₂ => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_add, Pi.add_apply]
      rw [fderiv_add ((C2.smooth g₁).differentiable (by simp)).differentiableAt
        ((C2.smooth g₂).differentiable (by simp)).differentiableAt]
      simp only [add_apply]; ring)
    (fun r f g => by
      ext p
      simp only [poissonFn, pdX, pdY, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [fderiv_const_smul ((C2.smooth g).differentiable (by simp)).differentiableAt]
      simp only [smul_apply, smul_eq_mul]; ring)

/-- The Lie algebra of `U(1)`: `ℝ` with the zero bracket. -/
def U1 : Type := ℝ

instance : LieRing U1 where
  toAddCommGroup := inferInstanceAs (AddCommGroup ℝ)
  bracket _ _ := (0 : ℝ)
  add_lie _ _ _ := (add_zero (0 : ℝ)).symm
  lie_add _ _ _ := (add_zero (0 : ℝ)).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero (0 : ℝ)).symm

instance : LieAlgebra ℝ U1 where
  toModule := inferInstanceAs (Module ℝ ℝ)
  lie_smul t _ _ := (mul_zero t).symm

/-- The basis `{1}` of `U1`. -/
def u1Basis : Module.Basis (Fin 1) ℝ U1 := Module.Basis.singleton (Fin 1) ℝ

/-- `μ(x, y) = (x² + y²)/2 - c`. -/
def momentFn (c : ℝ) : C2 := ⟨fun p => (p.1 ^ 2 + p.2 ^ 2) / 2 - c, by show ContDiff ℝ (⊤ : ℕ∞) _; fun_prop⟩

/-- **The moment map** of the rotation action, `t ↦ t μ`. -/
def momentU1 (c : ℝ) : U1 →ₗ[ℝ] C2 := LinearMap.toSpanSingleton ℝ C2 (momentFn c)

/-- The BRST differential of `U(1)` acting on `ℝ²` with moment map `μ`. -/
def brstU1 (c : ℝ) (ω : Finset (Fin 1) → Finset (Fin 1) → C2) : Finset (Fin 1) → Finset (Fin 1) → C2 :=
  brstD u1Basis poissonR2 (momentU1 c) ω

/-- A cochain has total degree `k` (ghost number minus antighost number). -/
def brstDegree {n : ℕ} {A : Type*} [Zero A] (k : ℤ) (ω : Finset (Fin n) → Finset (Fin n) → A) : Prop :=
  ∀ T S, (T.card : ℤ) - S.card ≠ k → ω T S = 0

theorem structConst_u1 (i j k : Fin 1) : structConst u1Basis i j k = 0 := by
  simp only [structConst]
  rw [show ⁅u1Basis i, u1Basis j⁆ = (0 : U1) from rfl, map_zero]
  rfl

theorem momentU1_basis (c : ℝ) (i : Fin 1) : momentU1 c (u1Basis i) = momentFn c := by
  have h : @Eq ℝ (u1Basis i) 1 := Module.Basis.singleton_apply _ _ _
  change @HSMul.hSMul ℝ C2 C2 _ (u1Basis i) (momentFn c) = momentFn c
  rw [h, one_smul]

theorem finset_fin1 (S : Finset (Fin 1)) : S = ∅ ∨ S = {0} := by
  rcases Finset.eq_empty_or_nonempty S with h | ⟨x, hx⟩
  · exact Or.inl h
  · right; ext y; simp [Fin.fin_one_eq_zero y, Fin.fin_one_eq_zero x ▸ hx]

theorem compl_zero_fin1 : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide

theorem ghostSign_fin1 (S : Finset (Fin 1)) (i : Fin 1) : ghostSign S i = 1 := by
  simp [ghostSign, Fin.fin_one_eq_zero i]

theorem brstAction_u1 (c : ℝ) (i : Fin 1) (ν : Finset (Fin 1) → C2) (S : Finset (Fin 1)) :
    brstAction u1Basis poissonR2 (momentU1 c) i ν S = poissonR2 (momentFn c) (ν S) := by
  simp [brstAction, structConst_u1, momentU1_basis]

theorem brstU1_empty_empty (c : ℝ) (ω) : brstU1 c ω ∅ ∅ = momentFn c * ω ∅ {0} := by
  simp [brstU1, brstD, brstKoszul, ceD, ghostWedge, structConst_u1, ghostSign_fin1, momentU1_basis]

theorem brstU1_empty_one (c : ℝ) (ω) : brstU1 c ω ∅ {0} = 0 := by
  simp [brstU1, brstD, brstKoszul, ceD, ghostWedge, structConst_u1, compl_zero_fin1]

theorem brstU1_one_empty (c : ℝ) (ω) :
    brstU1 c ω {0} ∅ = poissonR2 (momentFn c) (ω ∅ ∅) - momentFn c * ω {0} {0} := by
  simp [brstU1, brstD, brstKoszul, ceD, ghostWedge, structConst_u1, ghostSign_fin1, momentU1_basis,
    brstAction_u1]
  abel

theorem brstU1_one_one (c : ℝ) (ω) : brstU1 c ω {0} {0} = poissonR2 (momentFn c) (ω ∅ {0}) := by
  simp [brstU1, brstD, brstKoszul, ceD, ghostWedge, structConst_u1, ghostSign_fin1, brstAction_u1,
    compl_zero_fin1]

theorem coe_momentFn (c : ℝ) : (momentFn c : ℝ × ℝ → ℝ) = fun q => (q.1 ^ 2 + q.2 ^ 2) / 2 - c := rfl

theorem hasFDerivAt_moment (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) / 2 - c)
      (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * q.1)
      (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (p := p)).mul (hasFDerivAt_fst (p := p))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 * q.2)
      (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (p := p)).mul (hasFDerivAt_snd (p := p))
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 * q.1 + q.2 * q.2) * (1 / 2) - c)
      ((1 / 2 : ℝ) • ((p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((h1.add h2).mul_const (1 / 2)).sub_const c
  convert h3 using 1
  · funext q; ring
  · ext <;> simp <;> ring

theorem pdX_moment (c : ℝ) (p : ℝ × ℝ) : pdX (momentFn c) p = p.1 := by
  simp [pdX, coe_momentFn, (hasFDerivAt_moment c p).fderiv]

theorem pdY_moment (c : ℝ) (p : ℝ × ℝ) : pdY (momentFn c) p = p.2 := by
  simp [pdY, coe_momentFn, (hasFDerivAt_moment c p).fderiv]

theorem coe_poissonR2 (f g : C2) : (poissonR2 f g : ℝ × ℝ → ℝ) = poissonFn f g := rfl

/-- `{μ, f} = x ∂_y f - y ∂_x f`, the derivative along the rotations. -/
theorem poisson_moment (c : ℝ) (f : C2) (p : ℝ × ℝ) :
    (poissonR2 (momentFn c) f : ℝ × ℝ → ℝ) p = p.1 * pdY f p - p.2 * pdX f p := by
  rw [coe_poissonR2, poissonFn, pdX_moment, pdY_moment]

theorem pd_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p : ℝ × ℝ) :
    pdX (f * g) p = pdX f p * g p + f p * pdX g p ∧ pdY (f * g) p = pdY f p * g p + f p * pdY g p := by
  have h := fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)
  simp only [pdX, pdY, h, add_apply, smul_apply, smul_eq_mul]
  constructor <;> ring

/-- `{μ, μ h} = μ {μ, h}`. -/
theorem poisson_moment_mul (c : ℝ) (h : C2) :
    poissonR2 (momentFn c) (momentFn c * h) = momentFn c * poissonR2 (momentFn c) h := by
  apply Subtype.ext; funext p
  rw [poisson_moment]
  change _ = (momentFn c : ℝ × ℝ → ℝ) p * (poissonR2 (momentFn c) h : ℝ × ℝ → ℝ) p
  rw [poisson_moment]
  have hm := pd_mul (C2.smooth (momentFn c)) (C2.smooth h) p
  change p.1 * pdY ((momentFn c : ℝ × ℝ → ℝ) * (h : ℝ × ℝ → ℝ)) p -
    p.2 * pdX ((momentFn c : ℝ × ℝ → ℝ) * (h : ℝ × ℝ → ℝ)) p = _
  rw [hm.1, hm.2, pdX_moment, pdY_moment, coe_momentFn]
  ring

/-- The derivative of `f(x, y)` along a circle `t ↦ (r cos t, r sin t)` is `x ∂_y f - y ∂_x f`; if this vanishes on
the circle, `f` is constant on it. -/
theorem const_on_circle {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = r ^ 2 → p.1 * pdY f p - p.2 * pdX f p = 0) :
    ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = r ^ 2 → f p = f (r, 0) := by
  set γ : ℝ → ℝ × ℝ := fun t => (r * Real.cos t, r * Real.sin t)
  have hγ : ∀ t, HasDerivAt γ (-(r * Real.sin t), r * Real.cos t) t := fun t => by
    have h1 := (Real.hasDerivAt_cos t).const_mul r
    have h2 := (Real.hasDerivAt_sin t).const_mul r
    simpa [mul_neg] using h1.prodMk h2
  have hd : ∀ t, HasDerivAt (f ∘ γ) 0 t := fun t => by
    have := ((hf.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)
    convert this using 1
    have hv : ((-(r * Real.sin t), r * Real.cos t) : ℝ × ℝ) =
        (-(r * Real.sin t)) • ((1 : ℝ), (0 : ℝ)) + (r * Real.cos t) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have := h (γ t) (by simp only [γ]; nlinarith [Real.sin_sq_add_cos_sq t])
    simp only [γ, pdX, pdY] at this
    linarith
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  intro p hp
  set z : ℂ := ⟨p.1, p.2⟩
  have hz : ‖z‖ = r := by
    have h2 : ‖z‖ ^ 2 = r ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h2
  have hp' : p = γ (Complex.arg z) := by
    simp only [γ, ← hz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]
  have := hconst (Complex.arg z) 0
  simp only [Function.comp, γ, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at this
  rw [hp']; simpa [γ] using this

/-- A continuous `k` with `μ k = 0` vanishes: `μ⁻¹(0)` has empty interior. -/
theorem eq_zero_of_moment_mul {c : ℝ} (hc : 0 < c) {k : ℝ × ℝ → ℝ} (hk : Continuous k)
    (h : ∀ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2) / 2 - c) * k p = 0) (p : ℝ × ℝ) : k p = 0 := by
  by_cases hp : (p.1 ^ 2 + p.2 ^ 2) / 2 - c = 0
  · have hcont : Filter.Tendsto (fun t : ℝ => k (t • p)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (k p)) := by
      have ht : Filter.Tendsto (fun t : ℝ => t • p) (nhds 1) (nhds ((1 : ℝ) • p)) :=
        ((continuous_id.smul continuous_const).tendsto 1)
      rw [one_smul] at ht
      exact (hk.tendsto p).comp (ht.mono_left nhdsWithin_le_nhds)
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] fun t => k (t • p) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have h1 := h (t • p)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
      have h2 : ((t * p.1) ^ 2 + (t * p.2) ^ 2) / 2 - c = c * (t ^ 2 - 1) := by nlinarith
      rw [h2] at h1
      exact ((mul_eq_zero.1 h1).resolve_left (mul_pos hc (by nlinarith)).ne').symm
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' hev)
  · exact (mul_eq_zero.1 (h p)).resolve_left hp

/-- A smooth function vanishing on the circle `μ = 0` is `μ h` with `h` smooth (`koszul_resolution`, clause 3). -/
theorem exists_div_moment {c : ℝ} (hc : 0 < c) (f : C2)
    (h0 : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (f : ℝ × ℝ → ℝ) p = 0) :
    ∃ h : C2, f = momentFn c * h := by
  set Φ : ℝ × ℝ → Fin 1 → ℝ := fun q _ => (momentFn c : ℝ × ℝ → ℝ) q
  have hμ : ContDiff ℝ (⊤ : ℕ∞) (momentFn c : ℝ × ℝ → ℝ) := C2.smooth _
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) (⊤ : ℕ∞) Φ :=
    contMDiff_iff_contDiff.2 (contDiff_pi.2 fun _ => hμ)
  have hreg : ∀ x, Φ x = 0 → Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 1 → ℝ) Φ x) := by
    intro x hx v
    have hx0 : (x.1 ^ 2 + x.2 ^ 2) / 2 - c = 0 := congrFun hx 0
    rw [mfderiv_eq_fderiv, fderiv_pi (φ := fun _ q => (momentFn c : ℝ × ℝ → ℝ) q)
      fun _ => hμ.differentiable (by simp) x]
    refine ⟨(v 0 / (2 * c)) • x, ?_⟩
    change (ContinuousLinearMap.pi fun _ => fderiv ℝ (fun q => (momentFn c : ℝ × ℝ → ℝ) q) x)
      ((v 0 / (2 * c)) • x) = v
    funext i
    rw [Fin.fin_one_eq_zero i, ContinuousLinearMap.pi_apply]
    change fderiv ℝ (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) / 2 - c) x ((v 0 / (2 * c)) • x) = v 0
    rw [(hasFDerivAt_moment c x).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    have : x.1 ^ 2 + x.2 ^ 2 = 2 * c := by linarith
    field_simp
    linear_combination v 0 * this
  have hK := (koszul_resolution hΦ hreg).2.2.1 f (contMDiff_iff_contDiff.2 (C2.smooth f))
  obtain ⟨b, hb, -, hbf⟩ := hK.1 fun x hx => h0 x (by have := congrFun hx 0; simp [Φ, coe_momentFn] at this; linarith)
  refine ⟨⟨b {0}, contMDiff_iff_contDiff.1 (hb {0})⟩, ?_⟩
  apply Subtype.ext; funext x
  have := congrFun hbf x
  simp [koszulD, koszulSign, Φ] at this
  rw [← this]; rfl

/-- **`H⁰_BRST` is the constants** for `U(1)` acting on `ℝ²` with `μ = |x|²/2 - c`, `c > 0`: on the cocycles of degree `0`,
`ω ↦ ω_{∅,∅}|_{μ⁻¹(0)}` takes exactly the constant values, its kernel is the coboundaries of degree `-1`, and it vanishes
on these. -/
theorem brst_u1_degree_zero {c : ℝ} (hc : 0 < c) :
    (∀ ω, brstDegree 0 ω → brstU1 c ω = 0 →
      ∃ a : ℝ, ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (ω ∅ ∅ : ℝ × ℝ → ℝ) p = a) ∧
    (∀ a : ℝ, ∃ ω, brstDegree 0 ω ∧ brstU1 c ω = 0 ∧ ∀ p, (ω ∅ ∅ : ℝ × ℝ → ℝ) p = a) ∧
    (∀ ω, brstDegree 0 ω → brstU1 c ω = 0 →
      (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (ω ∅ ∅ : ℝ × ℝ → ℝ) p = 0) →
      ∃ η, brstDegree (-1) η ∧ brstU1 c η = ω) ∧
    (∀ η, brstDegree (-1) η →
      ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → (brstU1 c η ∅ ∅ : ℝ × ℝ → ℝ) p = 0) := by
  have hcirc : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 2 * c → ((momentFn c) : ℝ × ℝ → ℝ) p = 0 := fun p hp => by
    rw [coe_momentFn]; simp only; linarith
  have hcoc : ∀ ω, brstDegree 0 ω → brstU1 c ω = 0 →
      poissonR2 (momentFn c) (ω ∅ ∅) = (momentFn c) * ω {0} {0} := fun ω _ h => by
    have := congrFun (congrFun h {0}) ∅
    rw [brstU1_one_empty] at this
    exact sub_eq_zero.1 this
  have hdeg0 : ∀ ω : Finset (Fin 1) → Finset (Fin 1) → C2, brstDegree 0 ω → ω ∅ {0} = 0 ∧ ω {0} ∅ = 0 :=
    fun ω h => ⟨h ∅ {0} (by simp), h {0} ∅ (by simp)⟩
  have hsqrt : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  refine ⟨fun ω hω hD => ?_, fun a => ?_, fun ω hω hD h0 => ?_, fun η _ p hp => ?_⟩
  · -- the cocycle condition makes `{μ, ω_{∅∅}}` vanish on the circle
    refine ⟨(ω ∅ ∅ : ℝ × ℝ → ℝ) (Real.sqrt (2 * c), 0), fun p hp => ?_⟩
    refine const_on_circle (C2.smooth _) (Real.sqrt_nonneg _) (fun q hq => ?_) p (by rw [hsqrt]; exact hp)
    rw [← poisson_moment, hcoc ω hω hD]
    change ((momentFn c) : ℝ × ℝ → ℝ) q * _ = 0
    rw [hcirc q (by rw [← hsqrt]; exact hq), zero_mul]
  · -- the constants
    refine ⟨fun T S => if T = ∅ ∧ S = ∅ then algebraMap ℝ C2 a else 0, fun T S hTS => ?_, ?_, fun p => ?_⟩
    · rcases finset_fin1 T with rfl | rfl <;> rcases finset_fin1 S with rfl | rfl <;> simp_all
    · have hpa : poissonR2 (momentFn c) (algebraMap ℝ C2 a) = 0 := by
        apply Subtype.ext; funext p
        rw [poisson_moment]
        have hk : ((algebraMap ℝ C2 a : C2) : ℝ × ℝ → ℝ) = fun _ => a := rfl
        rw [hk]
        simp [pdX, pdY]
      funext T S
      rcases finset_fin1 T with rfl | rfl <;> rcases finset_fin1 S with rfl | rfl
      · rw [brstU1_empty_empty]; simp
      · rw [brstU1_empty_one]; rfl
      · rw [brstU1_one_empty]; simp [hpa]
      · rw [brstU1_one_one]; simp
    · simp
  · -- a cocycle vanishing on the circle is `D η`, `η_{∅,{0}} = h` with `ω_{∅∅} = μ h`
    obtain ⟨h, hh⟩ := exists_div_moment hc (ω ∅ ∅) h0
    have hg : ω {0} {0} = poissonR2 (momentFn c) h := by
      have hc' := hcoc ω hω hD
      rw [hh, poisson_moment_mul] at hc'
      have hm : momentFn c * (ω {0} {0} - poissonR2 (momentFn c) h) = 0 := by
        rw [mul_sub, ← hc', sub_self]
      have hz := eq_zero_of_moment_mul hc
        (k := ((ω {0} {0} - poissonR2 (momentFn c) h : C2) : ℝ × ℝ → ℝ))
        (C2.smooth _).continuous (fun p => by
          have := congrFun (congrArg Subtype.val hm) p
          exact this)
      apply Subtype.ext; funext p
      have := hz p
      simp only [Subalgebra.coe_sub, Pi.sub_apply] at this
      linarith
    refine ⟨fun T S => if T = ∅ ∧ S = {0} then h else 0, fun T S hTS => ?_, ?_⟩
    · rcases finset_fin1 T with rfl | rfl <;> rcases finset_fin1 S with rfl | rfl <;> simp_all
    · funext T S
      rcases finset_fin1 T with rfl | rfl <;> rcases finset_fin1 S with rfl | rfl
      · rw [brstU1_empty_empty]; simp [hh]
      · rw [brstU1_empty_one, (hdeg0 ω hω).1]
      · rw [brstU1_one_empty, (hdeg0 ω hω).2]; simp
      · rw [brstU1_one_one, hg]; simp
  · -- `(D η)_{∅∅} = μ η_{∅,{0}}` vanishes on the circle
    rw [brstU1_empty_empty]
    change ((momentFn c) : ℝ × ℝ → ℝ) p * _ = 0
    rw [hcirc p hp, zero_mul]

end Lightlike.Gauge.BRST

end
