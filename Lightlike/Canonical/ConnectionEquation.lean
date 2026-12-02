import Lightlike.Canonical.TetradFieldEquations
import Lightlike.Spacetime.VariationInverse

/-!
# The connection equation determines the tetrad connection

For a smooth tetrad `e` with nonzero determinant of a coordinate metric `g` on an open `U ⊆ ℝ⁴` (`g = eᵀ η e`), and a
Lorentz connection `ω` (`IsLorentzConn`): at every point `x ∈ U` the connection equation
`D_α (det e · e^{α[I} e^{βJ]}) = 0` (`connEq`) holds **exactly when `ω = tetradConn e g` at `x`**
(`connEq_eq_zero_iff`): Holst, arXiv:gr-qc/9511026, p. 2: "D_α(e e^{α[I} e^{βJ]}) = 0, which gives
A_α^{IJ} = e^{βI} ∇_α e_β^J (3)". No derivative of `ω` enters `connEq`, so the statement is pointwise in `x`.

* Existence, `connEq_tetradConn`: from `∂_μ e⁻¹ = e⁻¹ ω_μ − Γ_μ e⁻¹` (the definition of `tetradConn`), Jacobi's formula
  `∂_μ det e = det e · tr Γ_μ` (`pd_det_tetrad`, through `pd_det_eq`) and `∂_μ e^{γN} = −ω_μ^N_K e^{γK} − Γ^γ_{μρ} e^{ρN}`
  (`pd_frameUp`): the `ω`-terms cancel those of `D`, the trace terms cancel by the symmetry of the Christoffel symbols,
  and the last term is a symmetric times an antisymmetric array.
* Uniqueness, `connEq_sub_eq_zero`: the difference `C = ω − ω'` of two Lorentz connections with the same `connEq` is
  `0`. In frame components `B^{ILN} = C_α^I_L e^{αN} η_{LL}` the equation reads
  `η^{JL} t^I − B^{ILJ} + B^{JLI} − η^{IL} t^J = 0` with the trace `t^I = Σ_K η_{KK} B^{IKK}`; the trace vanishes, then
  `B` is symmetric in its first and third indices and antisymmetric in its first two, hence zero
  (`frame_unique`).
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Lightlike.Canonical

/-! ## The internal metric entrywise -/

/-- `(η M)_{ab} = η_{aa} M_{ab}`. -/
lemma etaI_mul_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) : (etaI * M) a b = etaI a a * M a b := by
  simp [etaI, Lightlike.eta, Matrix.diagonal_mul]

/-- `(M η)_{ab} = M_{ab} η_{bb}`. -/
lemma mul_etaI_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) : (M * etaI) a b = M a b * etaI b b := by
  simp [etaI, Lightlike.eta, Matrix.mul_diagonal]

/-- `η_{aa}² = 1`. -/
lemma etaI_sq (a : Fin 4) : etaI a a * etaI a a = 1 := by
  simp [etaI, Lightlike.eta]

/-- `η` is diagonal: `η_{ab} = 0` for `a ≠ b`. -/
lemma etaI_off {a b : Fin 4} (h : a ≠ b) : etaI a b = 0 := by
  simp [etaI, Lightlike.eta, Matrix.diagonal_apply_ne _ h]

/-- `η_{ab} = δ_{ab} η_{aa}`. -/
lemma etaI_apply (a b : Fin 4) : etaI a b = if a = b then etaI a a else 0 := by
  split_ifs with h
  · rw [h]
  · exact etaI_off h

/-- `IsLorentzMat` entrywise: `η_{aa} M_{ab} = −η_{bb} M_{ba}`. -/
lemma isLorentzMat_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsLorentzMat M ↔ ∀ a b, etaI a a * M a b = -(etaI b b * M b a) := by
  constructor
  · intro h a b
    have := congrFun (congrFun h b) a
    rw [Matrix.transpose_apply, Matrix.neg_apply, etaI_mul_apply, etaI_mul_apply] at this
    exact this
  · intro h
    ext a b
    rw [Matrix.transpose_apply, Matrix.neg_apply, etaI_mul_apply, etaI_mul_apply]
    exact h b a

/-- For `M ∈ so(1, 3)`: `M_{ab} η_{bb} = −M_{ba} η_{aa}` (the generator with both indices raised is antisymmetric). -/
lemma IsLorentzMat.mul_eta {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMat M) (a b : Fin 4) :
    M a b * etaI b b = -(M b a * etaI a a) := by
  have h := (isLorentzMat_iff M).1 hM a b
  have ha := etaI_sq a
  have hb := etaI_sq b
  calc M a b * etaI b b = (etaI a a * etaI a a) * M a b * etaI b b := by rw [ha]; ring
    _ = etaI a a * etaI b b * (etaI a a * M a b) := by ring
    _ = etaI a a * etaI b b * (-(etaI b b * M b a)) := by rw [h]
    _ = -((etaI b b * etaI b b) * M b a * etaI a a) := by ring
    _ = -(M b a * etaI a a) := by rw [hb]; ring

/-- An element of `so(1, 3)` has zero diagonal. -/
lemma IsLorentzMat.diag {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMat M) (a : Fin 4) : M a a = 0 := by
  have h := (isLorentzMat_iff M).1 hM a a
  have ha : etaI a a ≠ 0 := fun h0 => by simpa [h0] using etaI_sq a
  have : etaI a a * M a a = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left ha

/-- An element of `so(1, 3)` is traceless. -/
lemma IsLorentzMat.trace {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzMat M) : M.trace = 0 := by
  simp [Matrix.trace, hM.diag]

/-! ## Jacobi's formula for coordinate derivatives -/

/-- **Jacobi's formula** for a coordinate derivative: `∂_ρ det A = det A · tr(A⁻¹ ∂_ρ A)` at a point where `A` is
differentiable and invertible. -/
theorem pd_det_eq {A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (h0 : (A x).det ≠ 0) (ρ : Fin 4) :
    Lightlike.pd ρ (fun y => (A y).det) x = (A x).det * ((A x)⁻¹ * pdMat ρ A x).trace := by
  set v : Fin 4 → ℝ := Pi.single ρ (1 : ℝ) with hv
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hlx : (fun s : ℝ => x + s • v) 0 = x := by simp
  have hent : ∀ a b, HasDerivAt (fun s : ℝ => A (x + s • v) a b) (pdMat ρ A x a b) 0 := by
    intro a b
    exact (hA a b).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hlx.symm
  have hdet := Lightlike.hasDerivAt_det_path (fun s => A (x + s • v)) (pdMat ρ A x) hent (by simpa using h0)
  simp only [zero_smul, add_zero] at hdet
  have hψ := (Lightlike.differentiableAt_det_of hA).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline hlx.symm
  exact hψ.unique hdet

/-! ## Derivatives of the tetrad on the tetrad connection -/

variable {e g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ}

/-- The defining relation of the tetrad connection: `e⁻¹ ω_μ = ∂_μ e⁻¹ + Γ_μ e⁻¹`. -/
lemma inv_mul_tetradConn (hx : (e x).det ≠ 0) (μ : Fin 4) :
    (e x)⁻¹ * tetradConn e g x μ = pdMat μ (fun z => (e z)⁻¹) x + chrMat g x μ * (e x)⁻¹ := by
  rw [tetradConn, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx), Matrix.one_mul]

/-- `∂_μ e⁻¹ = e⁻¹ ω_μ − Γ_μ e⁻¹` for `ω = tetradConn e g`. -/
lemma pdMat_inv_tetrad (hx : (e x).det ≠ 0) (μ : Fin 4) :
    pdMat μ (fun z => (e z)⁻¹) x = (e x)⁻¹ * tetradConn e g x μ - chrMat g x μ * (e x)⁻¹ := by
  rw [inv_mul_tetradConn hx]; abel

section Frame

variable (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
  (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U)
include he hdet hg

/-- The entries of `e⁻¹` are differentiable at points of `U`. -/
lemma differentiableAt_inv_entry (hx : x ∈ U) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y => (e y)⁻¹ i j) x :=
  Lightlike.differentiableAt_of_contDiffOn (Lightlike.contDiffOn_inv_entry he hdet i j) hg.isOpen hx

/-- `∂_μ e = −e (∂_μ e⁻¹) e`. -/
lemma pdMat_tetrad (hx : x ∈ U) (μ : Fin 4) :
    pdMat μ e x = -(e x * pdMat μ (fun z => (e z)⁻¹) x * e x) := by
  have dE : ∀ i j, DifferentiableAt ℝ (fun y => e y i j) x := fun i j =>
    Lightlike.differentiableAt_of_contDiffOn (he i j) hg.isOpen hx
  have dF := differentiableAt_inv_entry he hdet hg hx
  have hconst : ∀ᶠ y in nhds x, e y * (e y)⁻¹ = 1 := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet y hy))
  have h0 := pdMat_eventually_const hconst μ
  rw [pdMat_mul dE dF] at h0
  have hu := isUnit_iff_ne_zero.2 (hdet x hx)
  have key : pdMat μ e x = pdMat μ e x * ((e x)⁻¹ * e x) := by
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [key, ← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h0, Matrix.neg_mul]

include hT

/-- **`∂_μ det e = det e · tr Γ_μ`** on the tetrad connection (`tr ω_μ = 0`, `ω` being Lorentz). -/
lemma pd_det_tetrad (hx : x ∈ U) (μ : Fin 4) :
    Lightlike.pd μ (fun y => (e y).det) x = (e x).det * (chrMat g x μ).trace := by
  have dE : ∀ i j, DifferentiableAt ℝ (fun y => e y i j) x := fun i j =>
    Lightlike.differentiableAt_of_contDiffOn (he i j) hg.isOpen hx
  have hu := isUnit_iff_ne_zero.2 (hdet x hx)
  have hL := tetradConn_isLorentzConn he hdet hg hT x hx μ
  rw [pd_det_eq dE (hdet x hx), pdMat_tetrad he hdet hg hx, pdMat_inv_tetrad (g := g) (hdet x hx)]
  congr 1
  set E := e x
  set f := E⁻¹
  have hfE : f * E = 1 := Matrix.nonsing_inv_mul _ hu
  have hEf : E * f = 1 := Matrix.mul_nonsing_inv _ hu
  set w := tetradConn e g x μ
  set Γ := chrMat g x μ
  have h1 : f * -(E * (f * w - Γ * f) * E) = -(f * (w * E)) + Γ := by
    calc f * -(E * (f * w - Γ * f) * E) = -((f * E) * (f * w - Γ * f) * E) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((f * w - Γ * f) * E) := by rw [hfE, Matrix.one_mul]
      _ = -(f * (w * E)) + Γ * (f * E) := by
          rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
      _ = -(f * (w * E)) + Γ := by rw [hfE, Matrix.mul_one]
  rw [h1, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc, hEf, Matrix.mul_one,
    hL.trace, neg_zero, zero_add]

/-- **The derivative of the frame with an upper internal index** `e^{γN} = (e⁻¹ η)_{γN}` on the tetrad connection:
`∂_μ e^{γN} = −Σ_K ω_μ^N_K e^{γK} − Σ_ρ Γ^γ_{μρ} e^{ρN}`. -/
lemma pd_frameUp (hx : x ∈ U) (μ γ N : Fin 4) :
    Lightlike.pd μ (fun y => ((e y)⁻¹ * etaI) γ N) x =
      -∑ K, tetradConn e g x μ N K * ((e x)⁻¹ * etaI) γ K -
        ∑ ρ, Lightlike.christoffel g γ μ ρ x * ((e x)⁻¹ * etaI) ρ N := by
  have dF := differentiableAt_inv_entry he hdet hg hx
  have hL := tetradConn_isLorentzConn he hdet hg hT x hx μ
  have hfun : (fun y => ((e y)⁻¹ * etaI) γ N) = fun y => (e y)⁻¹ γ N * etaI N N := by
    funext y; exact mul_etaI_apply _ γ N
  rw [hfun, Lightlike.pd_mul (dF γ N) (differentiableAt_const _) μ, Lightlike.pd_const, mul_zero, add_zero]
  have hP := congrFun (congrFun (pdMat_inv_tetrad (g := g) (hdet x hx) μ) γ) N
  simp only [pdMat, Matrix.of_apply] at hP
  rw [hP, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sub_mul, Finset.sum_mul, Finset.sum_mul]
  simp only [mul_etaI_apply, chrMat, Matrix.of_apply]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ => ?_
    have := hL.mul_eta K N
    calc (e x)⁻¹ γ K * tetradConn e g x μ K N * etaI N N
        = (e x)⁻¹ γ K * (tetradConn e g x μ K N * etaI N N) := by ring
      _ = (e x)⁻¹ γ K * (-(tetradConn e g x μ N K * etaI K K)) := by rw [this]
      _ = -(tetradConn e g x μ N K * ((e x)⁻¹ γ K * etaI K K)) := by ring
  · refine Finset.sum_congr rfl fun ρ _ => by ring

end Frame

/-! ## Existence: the tetrad connection solves the connection equation -/

/-- A symmetric array contracted with an antisymmetric one vanishes. -/
lemma sum_symm_antisymm (S Y : Fin 4 → Fin 4 → ℝ) (hS : ∀ a b, S a b = S b a) (hY : ∀ a b, Y a b = -Y b a) :
    ∑ a, ∑ b, S a b * Y a b = 0 := by
  have h : ∑ a, ∑ b, S a b * Y a b = -∑ a, ∑ b, S a b * Y a b := by
    calc ∑ a, ∑ b, S a b * Y a b = ∑ b, ∑ a, S a b * Y a b := Finset.sum_comm
      _ = ∑ b, ∑ a, -(S b a * Y b a) := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
          rw [hS a b, hY a b]; ring
      _ = -∑ a, ∑ b, S a b * Y a b := by simp [Finset.sum_neg_distrib]
  linarith

variable (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U) (hdet : ∀ y ∈ U, (e y).det ≠ 0)
  (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U)

include he hdet hg hT in
/-- **The tetrad connection solves the connection equation** (Holst, p. 2): `D_α (det e · e^{α[I} e^{βJ]}) = 0` for
`ω = tetradConn e g`. -/
theorem connEq_tetradConn (hx : x ∈ U) (β I J : Fin 4) : connEq e (tetradConn e g) x β I J = 0 := by
  set w := tetradConn e g x with hw
  set D : (Fin 4 → ℝ) → ℝ := fun y => (e y).det with hDdef
  set G : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ := fun a b y => ((e y)⁻¹ * etaI) a b with hGdef
  set Γ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun c a b => Lightlike.christoffel g c a b x with hΓ
  set Y : Fin 4 → Fin 4 → ℝ := fun a b => G a I x * G b J x - G a J x * G b I x with hY
  have dG : ∀ i j, DifferentiableAt ℝ (G i j) x := fun i j => by
    have h := differentiableAt_inv_entry he hdet hg hx
    have hfun : G i j = fun y => (e y)⁻¹ i j * etaI j j := funext fun y => mul_etaI_apply _ i j
    rw [hfun]
    exact (h i j).mul (differentiableAt_const _)
  have dE : ∀ i j, DifferentiableAt ℝ (fun y => e y i j) x := fun i j =>
    Lightlike.differentiableAt_of_contDiffOn (he i j) hg.isOpen hx
  have dD : DifferentiableAt ℝ D x := Lightlike.differentiableAt_det_of dE
  have hsymΓ : ∀ c a b, Γ c a b = Γ c b a := fun c a b =>
    (hg.eventuallyEq_christoffel_symm hx c a b).self_of_nhds
  have hpdF : ∀ μ γ N, Lightlike.pd μ (G γ N) x =
      -∑ K, w μ N K * G γ K x - ∑ ρ, Γ γ μ ρ * G ρ N x := fun μ γ N =>
    pd_frameUp he hdet hg hT hx μ γ N
  have hpdD : ∀ μ, Lightlike.pd μ D x = D x * ∑ κ, Γ κ μ κ := fun μ => by
    rw [hDdef, pd_det_tetrad he hdet hg hT hx μ]
    simp [Matrix.trace, chrMat, hΓ]
  have hX : ∀ a b K N, tetradBivector e x a b K N = D x * (G a K x * G b N x - G a N x * G b K x) :=
    fun _ _ _ _ => rfl
  -- the integrand at each `α`
  have hα : ∀ α, Lightlike.pd α (fun y => tetradBivector e y α β I J) x +
      ∑ K, (w α I K * tetradBivector e x α β K J + w α J K * tetradBivector e x α β I K) =
      D x * ((∑ κ, Γ κ α κ) * Y α β - ∑ ρ, Γ α α ρ * Y ρ β - ∑ ρ, Γ β α ρ * Y α ρ) := by
    intro α
    have hfun : (fun y => tetradBivector e y α β I J) =
        fun y => D y * (G α I y * G β J y - G α J y * G β I y) := rfl
    rw [hfun, Lightlike.pd_mul dD (((dG α I).fun_mul (dG β J)).fun_sub ((dG α J).fun_mul (dG β I))),
      Lightlike.pd_sub ((dG α I).fun_mul (dG β J)) ((dG α J).fun_mul (dG β I)),
      Lightlike.pd_mul (dG α I) (dG β J), Lightlike.pd_mul (dG α J) (dG β I),
      hpdF α α I, hpdF α β J, hpdF α α J, hpdF α β I, hpdD α]
    simp only [hX, hY, Fin.sum_univ_four]
    ring
  simp only [connEq]
  rw [Finset.sum_congr rfl fun α _ => hα α, ← Finset.mul_sum]
  have h12 : ∑ α, (∑ κ, Γ κ α κ) * Y α β = ∑ α, ∑ ρ, Γ α α ρ * Y ρ β := by
    rw [Finset.sum_comm (f := fun α ρ => Γ α α ρ * Y ρ β)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ _ => by rw [hsymΓ κ α κ]
  have h3 : ∑ α, ∑ ρ, Γ β α ρ * Y α ρ = 0 :=
    sum_symm_antisymm (fun a b => Γ β a b) Y (fun a b => hsymΓ β a b) (fun a b => by simp only [hY]; ring)
  simp only [Finset.sum_sub_distrib, h12, h3]
  ring

/-! ## Uniqueness -/

/-- **The frame-component uniqueness**: an array `B^{ILN}` antisymmetric in its first two indices with
`η^{JL} t^I − B^{ILJ} + B^{JLI} − η^{IL} t^J = 0`, `t^I = Σ_K η_{KK} B^{IKK}`, vanishes. -/
theorem frame_unique (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (hB : ∀ a b c, B a b c = -B b a c)
    (h : ∀ I L J, etaI J L * (∑ K, etaI K K * B I K K) - B I L J + B J L I - etaI I L * (∑ K, etaI K K * B J K K) = 0) :
    ∀ a b c, B a b c = 0 := by
  set t : Fin 4 → ℝ := fun I => ∑ K, etaI K K * B I K K with ht
  have hdiag : ∀ a c, B a a c = 0 := fun a c => by have := hB a a c; linarith
  -- the trace vanishes: contract `L = J` with `η_{JJ}`
  have htr : ∀ I, t I = 0 := by
    intro I
    have hs : ∑ J, etaI J J * (etaI J J * t I - B I J J + B J J I - etaI I J * t J) = 0 :=
      Finset.sum_eq_zero fun J _ => by rw [h I J J]; ring
    have e1 : ∑ J, etaI J J * (etaI J J * t I) = 4 * t I := by
      simp only [← mul_assoc, etaI_sq, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
    have e2 : ∑ J, etaI J J * B I J J = t I := rfl
    have e3 : ∑ J, etaI J J * B J J I = 0 := Finset.sum_eq_zero fun J _ => by rw [hdiag]; ring
    have e4 : ∑ J, etaI J J * (etaI I J * t J) = t I := by
      rw [Finset.sum_eq_single I (fun J _ hJ => by rw [etaI_off (Ne.symm hJ)]; ring) (by simp)]
      rw [← mul_assoc, etaI_sq, one_mul]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
    rw [e1, e2, e3, e4] at hs
    linarith
  -- hence `B` is symmetric in its first and third indices
  have hsym : ∀ I L J, B I L J = B J L I := fun I L J => by
    have := h I L J
    have h1 := htr I; have h2 := htr J
    simp only [ht] at h1 h2
    rw [h1, h2] at this; linarith
  intro a b c
  have h1 : B a b c = -B b a c := hB a b c
  have h2 : B b a c = B c a b := hsym b a c
  have h3 : B c a b = -B a c b := hB c a b
  have h4 : B a c b = B b c a := hsym a c b
  have h5 : B b c a = -B c b a := hB b c a
  have h6 : B c b a = B a b c := hsym c b a
  linarith

/-- The upper-index frame `e^{αN} = (e⁻¹ η)_{αN}` is invertible. -/
lemma frameUp_det_ne (hx : (e x).det ≠ 0) : ((e x)⁻¹ * etaI).det ≠ 0 := by
  rw [Matrix.det_mul, det_etaI, Matrix.det_nonsing_inv]
  simp [hx]

/-- `Σ_β e^{βJ} e^L_β = η^{LJ}`. -/
lemma sum_frameUp_mul (hx : (e x).det ≠ 0) (J L : Fin 4) :
    ∑ β, ((e x)⁻¹ * etaI) β J * e x L β = etaI L J := by
  have h : (e x * ((e x)⁻¹ * etaI)) L J = etaI L J := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hx), Matrix.one_mul]
  rw [← h, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- **Uniqueness**: if the difference `C_α = ω_α − ω'_α` of two connections is Lorentz-valued at `x` and their
connection equations agree at `x`, then `C = 0` at `x`. Stated for the linear part: `C` Lorentz with
`Σ_α Σ_K (C_α^I_K X^{αβKJ} + C_α^J_K X^{αβIK}) = 0` for all `β, I, J` forces `C = 0`. -/
theorem connEq_sub_eq_zero (hx : (e x).det ≠ 0) (C : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hC : ∀ α, IsLorentzMat (C α))
    (h : ∀ β I J, ∑ α, ∑ K, (C α I K * tetradBivector e x α β K J + C α J K * tetradBivector e x α β I K) = 0) :
    C = 0 := by
  set F : Matrix (Fin 4) (Fin 4) ℝ := (e x)⁻¹ * etaI with hF
  set d := (e x).det with hd
  set A : Fin 4 → Fin 4 → Fin 4 → ℝ := fun I K N => ∑ α, C α I K * F α N with hA
  set B : Fin 4 → Fin 4 → Fin 4 → ℝ := fun I L N => A I L N * etaI L L with hBdef
  have hB : ∀ a b c, B a b c = -B b a c := by
    intro a b c
    simp only [hBdef, hA, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have := (hC α).mul_eta a b
    calc C α a b * F α c * etaI b b = (C α a b * etaI b b) * F α c := by ring
      _ = -(C α b a * etaI a a) * F α c := by rw [this]
      _ = -(C α b a * F α c * etaI a a) := by ring
  have hAB : ∀ I K, A I K K = etaI K K * B I K K := fun I K => by
    simp only [hBdef]; rw [mul_comm, mul_assoc, etaI_sq, mul_one]
  -- contract the equation with `e^L_β`
  have heq : ∀ I L J, etaI J L * (∑ K, etaI K K * B I K K) - B I L J + B J L I -
      etaI I L * (∑ K, etaI K K * B J K K) = 0 := by
    intro I L J
    have hs : ∑ β, e x L β * (∑ α, ∑ K, (C α I K * tetradBivector e x α β K J +
        C α J K * tetradBivector e x α β I K)) = 0 := Finset.sum_eq_zero fun β _ => by rw [h β I J, mul_zero]
    have hX : ∀ α β K N, tetradBivector e x α β K N = d * (F α K * F β N - F α N * F β K) := fun _ _ _ _ => rfl
    simp only [hX] at hs
    -- move the `β`-sum inside and use `Σ_β e^{βN} e^L_β = η^{LN}`
    have hfr := sum_frameUp_mul hx
    have key : ∑ β, e x L β * (∑ α, ∑ K, (C α I K * (d * (F α K * F β J - F α J * F β K)) +
        C α J K * (d * (F α I * F β K - F α K * F β I)))) =
        d * ∑ α, ∑ K, (C α I K * (F α K * etaI L J - F α J * etaI L K) +
          C α J K * (F α I * etaI L K - F α K * etaI L I)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← hfr J L, ← hfr K L, ← hfr I L]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [key] at hs
    have hd0 : d ≠ 0 := hx
    have hs' := (mul_eq_zero.1 hs).resolve_left hd0
    -- rewrite in terms of `A`, then `B`
    have hes : ∀ a b : Fin 4, etaI a b = etaI b a := fun a b => by
      have := congrFun (congrFun etaI_transpose b) a
      rwa [Matrix.transpose_apply] at this
    have hAB' : ∀ I K, etaI K K * B I K K = A I K K := fun I K => (hAB I K).symm
    have r1 : ∑ α, ∑ K, C α I K * F α K * etaI L J = etaI J L * ∑ K, etaI K K * B I K K := by
      simp only [hAB', hA, hes L J, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun α _ => by ring
    have r2 : ∑ α, ∑ K, C α I K * F α J * etaI L K = B I L J := by
      rw [Finset.sum_congr rfl fun α _ => Finset.sum_eq_single L
        (fun K _ hK => by rw [etaI_off (Ne.symm hK)]; ring) (by simp)]
      simp only [hBdef, hA, Finset.sum_mul]
    have r3 : ∑ α, ∑ K, C α J K * F α I * etaI L K = B J L I := by
      rw [Finset.sum_congr rfl fun α _ => Finset.sum_eq_single L
        (fun K _ hK => by rw [etaI_off (Ne.symm hK)]; ring) (by simp)]
      simp only [hBdef, hA, Finset.sum_mul]
    have r4 : ∑ α, ∑ K, C α J K * F α K * etaI L I = etaI I L * ∑ K, etaI K K * B J K K := by
      simp only [hAB', hA, hes L I, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun α _ => by ring
    have hsplit : ∑ α, ∑ K, (C α I K * (F α K * etaI L J - F α J * etaI L K) +
        C α J K * (F α I * etaI L K - F α K * etaI L I)) =
        ∑ α, ∑ K, C α I K * F α K * etaI L J - ∑ α, ∑ K, C α I K * F α J * etaI L K +
        ∑ α, ∑ K, C α J K * F α I * etaI L K - ∑ α, ∑ K, C α J K * F α K * etaI L I := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun K _ => by ring
    rw [hsplit, r1, r2, r3, r4] at hs'
    exact hs'
  have hB0 := frame_unique B hB heq
  -- `B = 0` gives `A = 0`, and `F` is invertible
  have hA0 : ∀ I K N, A I K N = 0 := fun I K N => by
    have := hB0 I K N
    simp only [hBdef] at this
    have hK : etaI K K ≠ 0 := fun h0 => by simpa [h0] using etaI_sq K
    exact (mul_eq_zero.1 this).resolve_right hK
  ext α I K
  have hv : Matrix.vecMul (fun a => C a I K) F = 0 := funext fun N => by
    simpa [Matrix.vecMul, dotProduct, hA] using hA0 I K N
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.2 (frameUp_det_ne hx)
  have : (fun a => C a I K) = 0 := by
    have h2 := congrArg (fun v => Matrix.vecMul v F⁻¹) hv
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hFu, Matrix.vecMul_one, Matrix.zero_vecMul] at h2
    exact h2
  simpa using congrFun this α

/-- `connEq` is affine in `ω`: the difference of two connection equations is the linear part in `ω − ω'`. -/
lemma connEq_sub (om om' : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (β I J : Fin 4) :
    connEq e om x β I J - connEq e om' x β I J =
      ∑ α, ∑ K, ((om x α - om' x α) I K * tetradBivector e x α β K J +
        (om x α - om' x α) J K * tetradBivector e x α β I K) := by
  simp only [connEq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Matrix.sub_apply]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K _ => by ring

include he hdet hg hT in
/-- **The connection equation holds exactly on the tetrad connection** (Holst, arXiv:gr-qc/9511026, p. 2, eq. (3)):
for a smooth tetrad `e` with nonzero determinant of a coordinate metric `g` on the open `U` (`g = eᵀ η e`), a point
`x ∈ U` and a connection `ω` that is Lorentz at `x`, `D_α (det e · e^{α[I} e^{βJ]}) = 0` for all `β, I, J` iff
`ω_μ(x) = tetradConn e g x μ` for all `μ`. -/
theorem connEq_eq_zero_iff (hx : x ∈ U) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hom : ∀ μ, IsLorentzMat (om x μ)) :
    (∀ β I J, connEq e om x β I J = 0) ↔ ∀ μ, om x μ = tetradConn e g x μ := by
  constructor
  · intro h
    have hL := tetradConn_isLorentzConn he hdet hg hT x hx
    have hC : ∀ α, IsLorentzMat (om x α - tetradConn e g x α) := fun α => by
      have h1 := hom α; have h2 := hL α
      unfold IsLorentzMat at h1 h2 ⊢
      rw [Matrix.mul_sub, Matrix.transpose_sub, h1, h2]; abel
    have h0 := connEq_sub_eq_zero (hdet x hx) (fun α => om x α - tetradConn e g x α) hC fun β I J => by
      rw [← connEq_sub, h β I J, connEq_tetradConn he hdet hg hT hx, sub_zero]
    intro μ
    exact sub_eq_zero.1 (congrFun h0 μ)
  · intro h β I J
    have hfun : connEq e om x β I J = connEq e (tetradConn e g) x β I J := by
      simp only [connEq]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [h α]
    rw [hfun, connEq_tetradConn he hdet hg hT hx]

include he hdet hg hT in
/-- **The connection equation on `U`** (checklist form): for a Lorentz connection `ω` on `U`, `connEq e ω = 0` on `U`
iff `ω = tetradConn e g` on `U`. -/
theorem connEq_eq_zero_iff_on (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hom : IsLorentzConn om U) :
    (∀ x ∈ U, ∀ β I J, connEq e om x β I J = 0) ↔ ∀ x ∈ U, ∀ μ, om x μ = tetradConn e g x μ :=
  ⟨fun h x hx => (connEq_eq_zero_iff he hdet hg hT hx om (hom x hx)).1 (h x hx),
    fun h x hx => (connEq_eq_zero_iff he hdet hg hT hx om (hom x hx)).2 (h x hx)⟩

/-! ## Non-vacuity: the flat tetrad -/

/-- The flat tetrad `e = 1` is a tetrad of the Minkowski metric `η` on `ℝ⁴`. -/
lemma isTetrad_flat : IsTetrad (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ => etaI) Set.univ := fun _ _ => by
  simp

/-- The constant Minkowski metric is a coordinate metric on `ℝ⁴`. -/
lemma isCoordMetric_flat : Lightlike.IsCoordMetric (fun _ => etaI) (Set.univ : Set (Fin 4 → ℝ)) := by
  have h := isCoordMetric_tetradMetric (e := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) isOpen_univ
    (fun _ _ => contDiffOn_const) (fun _ _ => by simp)
  simpa using h

/-- The tetrad connection of the flat tetrad of `η` is zero. -/
lemma tetradConn_flat (x : Fin 4 → ℝ) (μ : Fin 4) :
    tetradConn (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (fun _ => etaI) x μ = 0 := by
  ext i j
  simp [tetradConn, pdMat, chrMat, Lightlike.christoffel, Lightlike.pd_const]

/-- **Non-vacuity of `connEq_eq_zero_iff`**: for the flat tetrad, a Lorentz connection solves the connection equation
at `x` iff it vanishes at `x`; so the constant rotation connection does not (`connEq_flat_rotL12`). -/
theorem connEq_flat_iff (x : Fin 4 → ℝ) (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hom : ∀ μ, IsLorentzMat (om x μ)) :
    (∀ β I J, connEq (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) om x β I J = 0) ↔ ∀ μ, om x μ = 0 := by
  have key := connEq_eq_zero_iff (e := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) (g := fun _ => etaI)
    (U := Set.univ) (fun _ _ => contDiffOn_const) (fun _ _ => by simp) isCoordMetric_flat isTetrad_flat
    (Set.mem_univ x) om hom
  rw [key]
  simp only [tetradConn_flat]

end Lightlike.Canonical
