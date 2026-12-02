import Lightlike.Canonical.TetradFieldEquationsExplicit

/-!
# The Holst term does not change the field equations on the tetrad connection

Two facts about the dual (Holst) term `⋆P = det e · e^α_I e^β_J ε^{IJ}_{KL} F_αβ^{KL}` (`starCoeff`):

* **its tetrad Euler–Lagrange expression vanishes on the tetrad connection** (`tetradEL_star_tetradConn`): for
  `ω = tetradConn e g`, `tetradEL starCoeff e ω x K μ = 0`. On `ω(e)` the curvature is the Riemann tensor in the frame,
  and the expression reduces to contractions `Σ_{βλσ} Ω^{μβλσ} R_{αβλσ}` of the totally antisymmetric array
  `Ω^{μβλσ} = Σ ε_{IJKL} e^{μI} e^{βJ} e^{λK} e^{σL}` (`omega4`) with the Riemann tensor, which vanish by the first
  Bianchi identity `R_{α[βλσ]} = 0` (`sum3_antisymm_cyclic`); its density part vanishes by `holstStar_tetradConn`. This
  is Holst, arXiv:gr-qc/9511026, eq. (4), p. 2, for the tetrad equations: "e e^α_I e^β_J ε^{IJ}_{KL} F_αβ^{KL} = …
  = ε^{αβγδ} R_{αβγδ} … clearly equal to zero, since R_{[αβγ]δ} = 0";
* **`1 − α ⋆` is invertible on antisymmetric arrays for every real `α`** (`eq_zero_of_sub_istar`), where
  `⋆Y_{PQ} = ½ Σ ε_{PQIJ} η_II η_JJ Y_IJ` (`istar`) is the internal Hodge dual, with `⋆⋆ = −1` (`istar_istar`, Lorentzian
  signature). Holst, p. 2: "If α ≠ ±i one easily finds δA = δA(δB)", i.e. `1 − α⋆` is invertible; for real `α` always.
-/

open Matrix
open scoped ContDiff

noncomputable section

namespace Lightlike.Canonical

/-! ## The tetrad Euler–Lagrange expression in closed form -/

/-- **The tetrad Euler–Lagrange expression** in closed form:
`det e · (f^μ_K S − Σ (f^α_K f^μ_I f^β_J + f^α_I f^β_K f^μ_J) c_{IJK'L'} (F_αβ η)_{K'L'})`, `f = e⁻¹`, `S` the sum of
the density. -/
theorem tetradEL_eq (c : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (e : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (om : (Fin 4 → ℝ) → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (K μ : Fin 4) :
    tetradEL c e om x K μ = (e x).det * ((e x)⁻¹ μ K * (∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L',
      (e x)⁻¹ α I * (e x)⁻¹ β J * c I J K' L' * (gaugeCurv om x α β * etaI) K' L') -
      ∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', ((e x)⁻¹ α K * (e x)⁻¹ μ I * (e x)⁻¹ β J +
        (e x)⁻¹ α I * (e x)⁻¹ β K * (e x)⁻¹ μ J) * c I J K' L' * (gaugeCurv om x α β * etaI) K' L') := by
  have htr : ((e x)⁻¹ * Matrix.single K μ (1 : ℝ)).trace = (e x)⁻¹ μ K := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hfEf : ∀ α I, ((e x)⁻¹ * Matrix.single K μ (1 : ℝ) * (e x)⁻¹) α I = (e x)⁻¹ α K * (e x)⁻¹ μ I := by
    intro α I
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  unfold tetradEL frameVar
  simp only [covVar_zero, sub_self, Matrix.zero_mul, Matrix.zero_apply, mul_zero, add_zero, htr, hfEf]
  have key : ∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', ((-((e x)⁻¹ α K * (e x)⁻¹ μ I) * (e x)⁻¹ β J +
      (e x)⁻¹ α I * -((e x)⁻¹ β K * (e x)⁻¹ μ J)) * c I J K' L' * (gaugeCurv om x α β * etaI) K' L') =
      -∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', ((e x)⁻¹ α K * (e x)⁻¹ μ I * (e x)⁻¹ β J +
        (e x)⁻¹ α I * (e x)⁻¹ β K * (e x)⁻¹ μ J) * c I J K' L' * (gaugeCurv om x α β * etaI) K' L' := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun I _ =>
      Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K' _ => Finset.sum_congr rfl fun L' _ => by ring
  rw [key]
  ring

/-! ## A totally antisymmetric frame array and the first Bianchi identity -/

/-- `Ω^{pqrs} = Σ ε_{IJKL} A_{pI} A_{qJ} A_{rK} A_{sL}`, totally antisymmetric. -/
def omega4 (A : Matrix (Fin 4) (Fin 4) ℝ) (p q r s : Fin 4) : ℝ :=
  ∑ I, ∑ J, ∑ K, ∑ L, eps4 I J K L * A p I * A q J * A r K * A s L

lemma omega4_swap12 (A : Matrix (Fin 4) (Fin 4) ℝ) (p q r s : Fin 4) :
    omega4 A p q r s = -omega4 A q p r s := by
  unfold omega4
  rw [Finset.sum_comm (f := fun I J => ∑ K, ∑ L, eps4 I J K L * A q I * A p J * A r K * A s L),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
  rw [eps4_swap12 J I]; ring

lemma omega4_swap23 (A : Matrix (Fin 4) (Fin 4) ℝ) (p q r s : Fin 4) :
    omega4 A p q r s = -omega4 A p r q s := by
  unfold omega4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_comm (f := fun J K => ∑ L, eps4 I J K L * A p I * A r J * A q K * A s L),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [eps4_swap23 I K J]; ring

lemma omega4_swap34 (A : Matrix (Fin 4) (Fin 4) ℝ) (p q r s : Fin 4) :
    omega4 A p q r s = -omega4 A p q s r := by
  unfold omega4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_comm (f := fun K L => eps4 I J K L * A p I * A q J * A s K * A r L), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [eps4_swap34 I J L K]; ring

/-- **An array antisymmetric in three indices contracted with an array whose cyclic sum vanishes is zero.** -/
lemma sum3_antisymm_cyclic (Ω W : Fin 4 → Fin 4 → Fin 4 → ℝ) (h12 : ∀ b c d, Ω b c d = -Ω c b d)
    (h23 : ∀ b c d, Ω b c d = -Ω b d c) (hW : ∀ b c d, W b c d + W c d b + W d b c = 0) :
    ∑ b, ∑ c, ∑ d, Ω b c d * W b c d = 0 := by
  have hcyc : ∀ b c d, Ω b c d = Ω c d b := fun b c d => by rw [h12, h23, neg_neg]
  set S := ∑ b, ∑ c, ∑ d, Ω b c d * W b c d with hS
  have e1 : ∑ b, ∑ c, ∑ d, Ω b c d * W c d b = S := by
    calc ∑ b, ∑ c, ∑ d, Ω b c d * W c d b = ∑ c, ∑ b, ∑ d, Ω b c d * W c d b := Finset.sum_comm
      _ = ∑ c, ∑ d, ∑ b, Ω b c d * W c d b := Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = S := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl
          fun b _ => by rw [hcyc]
  have e2 : ∑ b, ∑ c, ∑ d, Ω b c d * W d b c = S := by
    calc ∑ b, ∑ c, ∑ d, Ω b c d * W d b c = ∑ b, ∑ d, ∑ c, Ω b c d * W d b c :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ d, ∑ b, ∑ c, Ω b c d * W d b c := Finset.sum_comm
      _ = S := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
          fun c _ => by rw [← hcyc]
  have h3 : ∑ b, ∑ c, ∑ d, Ω b c d * (W b c d + W c d b + W d b c) = 0 := by simp [hW]
  simp only [mul_add, Finset.sum_add_distrib] at h3
  rw [e1, e2, ← hS] at h3
  linarith

/-! ## The dual term on the tetrad connection -/

variable {e g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {U : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ}

/-- The frame through the metric: `e = (e⁻¹ η)ᵀ g` for a tetrad of `g`. -/
lemma tetrad_eq_frameUp_transpose_mul (hT : IsTetrad e g U) (hx : x ∈ U) (hdet : (e x).det ≠ 0) :
    e x = ((e x)⁻¹ * etaI)ᵀ * g x := by
  have hu := isUnit_iff_ne_zero.2 hdet
  rw [← hT x hx, Matrix.transpose_mul, etaI_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc etaI, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one,
    Matrix.mul_one]
  simp [etaI, Lightlike.eta_mul_eta]

/-- **The dual contraction on the tetrad connection**: for coordinate indices `p, q` and `α, β`,
`Σ ε_{IJKL} e^{pI} e^{qJ} (F_αβ η)_{KL} = Σ_{λσ} R_{λσαβ} Ω^{pqλσ}`. -/
lemma star_contr_tetradConn (hU : IsOpen U) (hx : x ∈ U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U) (p q α β : Fin 4) :
    ∑ I, ∑ J, ∑ K, ∑ L, eps4 I J K L * ((e x)⁻¹ * etaI) p I * ((e x)⁻¹ * etaI) q J *
      (gaugeCurv (tetradConn e g) x α β * etaI) K L =
    ∑ l, ∑ σ, Lightlike.riemannLower g l σ α β x * omega4 ((e x)⁻¹ * etaI) p q l σ := by
  set A := (e x)⁻¹ * etaI with hA
  set Rm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun ρ σ => Lightlike.riemann g ρ σ α β x with hRm
  have hF : gaugeCurv (tetradConn e g) x α β * etaI = Aᵀ * (g x * Rm) * A := by
    rw [gaugeCurv_tetradConn hU hx he hdet hg, ← riemMat_eq_gaugeCurv, ← hRm]
    have hE := tetrad_eq_frameUp_transpose_mul hT hx (hdet x hx)
    rw [← hA] at hE
    calc e x * Rm * (e x)⁻¹ * etaI = e x * Rm * A := by rw [hA, Matrix.mul_assoc (e x * Rm)]
      _ = Aᵀ * (g x * Rm) * A := by rw [hE]; simp only [Matrix.mul_assoc]
  have hgR : ∀ l s, (g x * Rm) l s = Lightlike.riemannLower g l s α β x := fun l s => by
    simp [hRm, Matrix.mul_apply, Lightlike.riemannLower]
  have hFe : ∀ K L, (gaugeCurv (tetradConn e g) x α β * etaI) K L =
      ∑ l, ∑ σ, A l K * Lightlike.riemannLower g l σ α β x * A σ L := fun K L => by
    rw [hF]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hgR, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [hFe, Finset.mul_sum]
  unfold omega4
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_pair_inside]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ =>
    Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => by ring

/-- **The tetrad Euler–Lagrange expression of the dual term vanishes on the tetrad connection** (Holst (4), for the
tetrad equations): for a smooth tetrad `e` with nonzero determinant of a coordinate metric `g` on the open `U`,
`tetradEL starCoeff e (tetradConn e g) x K μ = 0`. -/
theorem tetradEL_star_tetradConn (hU : IsOpen U) (hx : x ∈ U) (he : ∀ i j, ContDiffOn ℝ ∞ (fun y => e y i j) U)
    (hdet : ∀ y ∈ U, (e y).det ≠ 0) (hg : Lightlike.IsCoordMetric g U) (hT : IsTetrad e g U) (K μ : Fin 4) :
    tetradEL starCoeff e (tetradConn e g) x K μ = 0 := by
  set A := (e x)⁻¹ * etaI with hA
  have hAe : ∀ α I, (e x)⁻¹ α I * etaI I I = A α I := fun α I => (mul_etaI_apply _ α I).symm
  -- the density part
  have hS : ∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', (e x)⁻¹ α I * (e x)⁻¹ β J * starCoeff I J K' L' *
      (gaugeCurv (tetradConn e g) x α β * etaI) K' L' = 0 := by
    have h := holstStar_tetradConn hU hx he hdet hg
    rw [holstStarDensity_eq] at h
    unfold frameDensity at h
    exact (mul_eq_zero.1 h).resolve_left (hdet x hx)
  -- the two contractions
  have hY : ∀ p q α β, ∑ I, ∑ J, ∑ K', ∑ L', (e x)⁻¹ p I * (e x)⁻¹ q J * starCoeff I J K' L' *
      (gaugeCurv (tetradConn e g) x α β * etaI) K' L' =
      ∑ l, ∑ σ, Lightlike.riemannLower g l σ α β x * omega4 A p q l σ := fun p q α β => by
    rw [← star_contr_tetradConn hU hx he hdet hg hT p q α β]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K' _ =>
      Finset.sum_congr rfl fun L' _ => ?_
    simp only [mul_etaI_apply, starCoeff]; ring
  have hX : ∑ α, ∑ β, ∑ I, ∑ J, ∑ K', ∑ L', ((e x)⁻¹ α K * (e x)⁻¹ μ I * (e x)⁻¹ β J +
      (e x)⁻¹ α I * (e x)⁻¹ β K * (e x)⁻¹ μ J) * starCoeff I J K' L' *
        (gaugeCurv (tetradConn e g) x α β * etaI) K' L' =
      ∑ α, (e x)⁻¹ α K * ∑ β, ∑ l, ∑ σ, Lightlike.riemannLower g l σ α β x * omega4 A μ β l σ +
        ∑ β, (e x)⁻¹ β K * ∑ α, ∑ l, ∑ σ, Lightlike.riemannLower g l σ α β x * omega4 A α μ l σ := by
    have hsplit : ∀ α β, ∑ I, ∑ J, ∑ K', ∑ L', ((e x)⁻¹ α K * (e x)⁻¹ μ I * (e x)⁻¹ β J +
        (e x)⁻¹ α I * (e x)⁻¹ β K * (e x)⁻¹ μ J) * starCoeff I J K' L' *
          (gaugeCurv (tetradConn e g) x α β * etaI) K' L' =
        (e x)⁻¹ α K * (∑ I, ∑ J, ∑ K', ∑ L', (e x)⁻¹ μ I * (e x)⁻¹ β J * starCoeff I J K' L' *
          (gaugeCurv (tetradConn e g) x α β * etaI) K' L') +
        (e x)⁻¹ β K * (∑ I, ∑ J, ∑ K', ∑ L', (e x)⁻¹ α I * (e x)⁻¹ μ J * starCoeff I J K' L' *
          (gaugeCurv (tetradConn e g) x α β * etaI) K' L') := fun α β => by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K' _ =>
        Finset.sum_congr rfl fun L' _ => by ring
    simp only [hsplit, Finset.sum_add_distrib, hY, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm
  -- both vanish by the first Bianchi identity
  have h1 : ∀ α, ∑ β, ∑ l, ∑ σ, Lightlike.riemannLower g l σ α β x * omega4 A μ β l σ = 0 := by
    intro α
    have := sum3_antisymm_cyclic (fun b c d => omega4 A μ b c d) (fun b c d => Lightlike.riemannLower g α b c d x)
      (fun b c d => omega4_swap23 A μ b c d) (fun b c d => omega4_swap34 A μ b c d)
      (fun b c d => hg.bianchi_first_lower hx α b c d)
    rw [← this]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [hg.riemannLower_pair_symm hx]; ring
  have h2 : ∀ β, ∑ α, ∑ l, ∑ σ, Lightlike.riemannLower g l σ α β x * omega4 A α μ l σ = 0 := by
    intro β
    have := sum3_antisymm_cyclic (fun b c d => omega4 A μ b c d) (fun b c d => Lightlike.riemannLower g β b c d x)
      (fun b c d => omega4_swap23 A μ b c d) (fun b c d => omega4_swap34 A μ b c d)
      (fun b c d => hg.bianchi_first_lower hx β b c d)
    rw [← this]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [hg.riemannLower_pair_symm hx, hg.riemannLower_antisymm_first hx, omega4_swap12]; ring
  rw [tetradEL_eq, hS, hX]
  simp [h1, h2]

/-! ## The internal Hodge dual and the invertibility of `1 − α⋆` -/

/-- The internal Hodge dual of an array: `⋆Y_{PQ} = ½ Σ ε_{PQIJ} η_II η_JJ Y_IJ`. -/
def istar (Y : Fin 4 → Fin 4 → ℝ) (P Q : Fin 4) : ℝ :=
  (1 / 2) * ∑ I, ∑ J, eps4 P Q I J * (etaI I I * etaI J J) * Y I J

set_option maxHeartbeats 600000 in
/-- **`⋆⋆ = −1`** on antisymmetric arrays (Lorentzian signature). -/
theorem istar_istar (Y : Fin 4 → Fin 4 → ℝ) (hY : ∀ a b, Y a b = -Y b a) (P Q : Fin 4) :
    istar (istar Y) P Q = -Y P Q := by
  have h00 := hY 0 0; have h11 := hY 1 1; have h22 := hY 2 2; have h33 := hY 3 3
  have h01 := hY 0 1; have h02 := hY 0 2; have h03 := hY 0 3
  have h12 := hY 1 2; have h13 := hY 1 3; have h23 := hY 2 3
  fin_cases P <;> fin_cases Q <;>
    simp [istar, Fin.sum_univ_four, eps4, etaI, Lightlike.eta, Lightlike.etaDiag] <;> linarith

/-- The dual of an antisymmetric array is antisymmetric. -/
lemma istar_antisymm (Y : Fin 4 → Fin 4 → ℝ) (P Q : Fin 4) : istar Y P Q = -istar Y Q P := by
  unfold istar
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [eps4_swap12 P Q]; ring

/-- **`1 − α⋆` is invertible for every real `α`**: an antisymmetric `Y` with `Y − α ⋆Y = 0` is zero. -/
theorem eq_zero_of_sub_istar (α : ℝ) (Y : Fin 4 → Fin 4 → ℝ) (hY : ∀ a b, Y a b = -Y b a)
    (h : ∀ P Q, Y P Q - α * istar Y P Q = 0) : ∀ P Q, Y P Q = 0 := by
  have hlin : ∀ (Z : Fin 4 → Fin 4 → ℝ) (r : ℝ) (P Q : Fin 4),
      istar (fun a b => r * Z a b) P Q = r * istar Z P Q := by
    intro Z r P Q
    simp only [istar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  have hYeq : Y = fun a b => α * istar Y a b := funext fun P => funext fun Q => by
    show Y P Q = α * istar Y P Q; linarith [h P Q]
  have hs : ∀ P Q, istar Y P Q = α * istar (istar Y) P Q := by
    intro P Q
    conv_lhs => rw [hYeq]
    exact hlin _ _ P Q
  intro P Q
  have h1 := h P Q
  have h2 := hs P Q
  rw [istar_istar Y hY] at h2
  have h3 : Y P Q = α * istar Y P Q := by linarith
  rw [h2] at h3
  have : (1 + α ^ 2) * Y P Q = 0 := by linear_combination h3
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end Lightlike.Canonical
