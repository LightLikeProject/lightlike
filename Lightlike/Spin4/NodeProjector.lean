import Lightlike.Spin4.Vertex
import Lightlike.Recoupling.Loop

/-!
# The EPRL node tensor through projectors

The fusion coefficients `f(z; x, y) = ⟨ι⁺_x ⊗ ι⁻_y, (Y₁ ⊗ Y₂) ι_z (Y₃ ⊗ Y₄)ᴴ⟩` of `Lightlike/Spin4/Fusion.lean` are a
sum over the doubled projections of the four legs, all outgoing (`nodeFusion_eq_fusionZ`):
`f(z; x, y) = Σ_{μ, ν, M} ι⁺_x(μ) ι⁻_y(ν) Π_l Y(μ_l, ν_l; M_l) ι_z(M)`, where `ι = fourJT` and `Y = yLeg` is the
entry of the EPRL map of one leg. Hence the node tensor `eprlNode` is `Φ(ι_z)` (`eprlNode_eq_phiT`), where
`Φ = (P⁺ ⊗ P⁻) ∘ Y^{⊗4}` is the legwise EPRL map followed by the projectors `projN` onto the invariant tensors of the
self-dual and the anti-self-dual legs.

Both the projectors and the legwise map are independent of the order of the legs, so `Φ` commutes with every
permutation of the legs (`phiT_perm`), and the kernel `Σ_k Φ(ι_k) ⊗ Φ(ι_k)` of a tetrahedron does not depend on the
leg order in which its intertwiner basis is read (`kernel_perm`). This is the node-level step of the independence of
the EPRL state sum from the vertex order for every Immirzi parameter.
-/

open Finset Matrix Lightlike.Recoupling PhyslibAlpha.Sl2 Lightlike.Pentagon
open scoped Kronecker

namespace Lightlike.Spin4

/-- The box of the doubled projections `|μ_l| ≤ j_l` of four legs. -/
def legBox (j : Fin 4 → ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun i => Icc (-(j i : ℤ)) (j i)

/-- A sum over `μ ∈ [-j, j]` of a function vanishing at the wrong parity is a sum over `μ = j - 2α`. -/
lemma sum_Icc_parity_fin {M : Type*} [AddCommMonoid M] (j : ℕ) (F : ℤ → M)
    (hF : ∀ μ, ((j : ℤ) - μ) % 2 ≠ 0 → F μ = 0) :
    ∑ μ ∈ Icc (-(j : ℤ)) j, F μ = ∑ α : Fin (j + 1), F ((j : ℤ) - 2 * (α : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun α : ℕ => F ((j : ℤ) - 2 * (α : ℤ))) (j + 1)]
  rw [← sum_image (s := range (j + 1)) (g := fun α : ℕ => (j : ℤ) - 2 * α) (f := F)]
  · symm
    apply sum_subset
    · intro μ hμ
      simp only [mem_image, mem_range] at hμ
      obtain ⟨α, hα, rfl⟩ := hμ
      simp only [mem_Icc]
      omega
    · intro μ hμ hn
      apply hF
      intro hp
      apply hn
      simp only [mem_Icc] at hμ
      simp only [mem_image, mem_range]
      exact ⟨(((j : ℤ) - μ) / 2).toNat, by omega, by omega⟩
  · intro α _ β _ h
    simp only at h
    omega

/-- The same for an incoming leg, `μ = 2β - j`. -/
lemma sum_Icc_parity_fin' {M : Type*} [AddCommMonoid M] (j : ℕ) (F : ℤ → M)
    (hF : ∀ μ, ((j : ℤ) - μ) % 2 ≠ 0 → F μ = 0) :
    ∑ μ ∈ Icc (-(j : ℤ)) j, F μ = ∑ β : Fin (j + 1), F (2 * (β : ℕ) - (j : ℤ)) := by
  have hneg : ∑ μ ∈ Icc (-(j : ℤ)) j, F μ = ∑ μ ∈ Icc (-(j : ℤ)) j, F (-μ) := by
    refine sum_nbij' (fun μ => -μ) (fun μ => -μ) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ; rw [mem_Icc] at hμ ⊢; omega
    · intro μ hμ; rw [mem_Icc] at hμ ⊢; omega
    · intro μ _; exact neg_neg μ
    · intro μ _; exact neg_neg μ
    · intro μ _; rw [neg_neg]
  rw [hneg, sum_Icc_parity_fin j (fun μ => F (-μ)) fun μ hμ => hF _ (by omega)]
  refine sum_congr rfl fun β _ => ?_
  congr 1
  ring

/-- The projections of four legs read from matrix indices: legs `0, 1` outgoing (`μ = j - 2a`), legs `2, 3` incoming
(`μ = 2b - j`). -/
def outIn (j : Fin 4 → ℕ) (p : Idx (j 0) (j 1)) (q : Idx (j 2) (j 3)) : Fin 4 → ℤ :=
  ![(j 0 : ℤ) - 2 * (p.1 : ℕ), (j 1 : ℤ) - 2 * (p.2 : ℕ), 2 * (q.1 : ℕ) - (j 2 : ℤ), 2 * (q.2 : ℕ) - (j 3 : ℤ)]

/-- A sum over the projections of four legs, vanishing at the wrong parity, as a sum over the matrix indices:
legs `0, 1` outgoing (`μ = j - 2a`) and legs `2, 3` incoming (`μ = 2b - j`). -/
lemma sum_legBox {M : Type*} [AddCommMonoid M] (j : Fin 4 → ℕ) (F : (Fin 4 → ℤ) → M)
    (hF : ∀ μ : Fin 4 → ℤ, ∀ l, ((j l : ℤ) - μ l) % 2 ≠ 0 → F μ = 0) :
    ∑ μ ∈ legBox j, F μ = ∑ p : Idx (j 0) (j 1), ∑ q : Idx (j 2) (j 3), F (outIn j p q) := by
  have hsplit : ∑ μ ∈ legBox j, F μ = ∑ a ∈ Icc (-(j 0 : ℤ)) (j 0), ∑ b ∈ Icc (-(j 1 : ℤ)) (j 1),
      ∑ c ∈ Icc (-(j 2 : ℤ)) (j 2), ∑ d ∈ Icc (-(j 3 : ℤ)) (j 3), F ![a, b, c, d] := by
    unfold legBox
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij' (fun μ => (((μ 0, μ 1), μ 2), μ 3)) (fun p => ![p.1.1.1, p.1.1.2, p.1.2, p.2])
      ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [Fintype.mem_piFinset] at hμ
      simp only [mem_product]
      exact ⟨⟨⟨hμ 0, hμ 1⟩, hμ 2⟩, hμ 3⟩
    · intro p hp
      simp only [mem_product] at hp
      rw [Fintype.mem_piFinset]
      intro i
      fin_cases i
      · exact hp.1.1.1
      · exact hp.1.1.2
      · exact hp.1.2
      · exact hp.2
    · intro μ _
      funext i
      fin_cases i <;> rfl
    · intro p _
      rfl
    · intro μ _
      congr 1
      funext i
      fin_cases i <;> rfl
  rw [hsplit, sum_Icc_parity_fin (j 0) _ fun a ha => sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
    sum_eq_zero fun d _ => hF _ 0 ha]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_Icc_parity_fin (j 1) _ fun b hb => sum_eq_zero fun c _ => sum_eq_zero fun d _ => hF _ 1 hb]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_Icc_parity_fin' (j 2) _ fun c hc => sum_eq_zero fun d _ => hF _ 2 hc]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_Icc_parity_fin' (j 3) _ fun d hd => hF _ 3 hd]
  rfl

/-- `fourJ` vanishes when a projection has the wrong parity. -/
lemma fourJT_eq_zero_of_parity (j : Fin 4 → ℕ) (k : ℕ) (μ : Fin 4 → ℤ) (l : Fin 4)
    (hl : ((j l : ℤ) - μ l) % 2 ≠ 0) : fourJT (j 0) (j 1) (j 2) (j 3) k μ = 0 := by
  unfold fourJT fourJ
  rw [Finset.sum_eq_zero fun ν _ => ?_, mul_zero]
  fin_cases l
  · rw [threeJ_of_not fun h => hl (by obtain ⟨_, -, -, -, -, -, -, h8, -⟩ := h; simpa using h8)]; ring
  · rw [threeJ_of_not fun h => hl (by obtain ⟨_, -, -, -, -, -, -, -, h9, -⟩ := h; simpa using h9)]; ring
  · rw [threeJ_of_not (j₁ := k) fun h => hl (by obtain ⟨_, -, -, -, -, -, -, -, h9, -⟩ := h; simpa using h9)]; ring
  · rw [threeJ_of_not (j₁ := k) fun h => hl (by obtain ⟨_, -, -, -, -, -, -, -, -, h10, -⟩ := h; simpa using h10)]
    ring

/-- The intertwiner basis `ι_z` in terms of `fourJ` (the inverse of `fourJ_eq_ivec`). -/
lemma ivec_eq_fourJ {J₁ J₂ J₃ J₄ z : ℕ} (hz : z ∈ channel J₁ J₂ J₃ J₄) (p : Idx J₁ J₂) (q : Idx J₃ J₄) :
    ivec J₁ J₂ J₃ J₄ z p q = (-1 : ℂ) ^ (J₂ + J₄ + (p.1 : ℕ) + p.2) *
      ((fourJ J₁ J₂ J₃ J₄ z ((J₁ : ℤ) - 2 * (p.1 : ℕ)) ((J₂ : ℤ) - 2 * (p.2 : ℕ)) (2 * (q.1 : ℕ) - J₃)
        (2 * (q.2 : ℕ) - J₄) : ℝ) : ℂ) := by
  rw [fourJ_eq_ivec hz p q, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- The entries of the EPRL map are symmetric under `a ↦ n - a`. -/
lemma eprlEntry_rev {n m a b c : ℕ} (ha : a ≤ n) (hb : b ≤ m) (hc : c ≤ n + m) :
    eprlEntry n m (n - a) (m - b) (n + m - c) = eprlEntry n m a b c := by
  unfold eprlEntry
  by_cases h : a + b = c
  · have h' : n - a + (m - b) = n + m - c := by omega
    simp only [h, h', ↓reduceIte, Nat.choose_symm ha, Nat.choose_symm hb, Nat.choose_symm hc]
  · have h' : ¬ n - a + (m - b) = n + m - c := by omega
    simp only [h, h', ↓reduceIte]

/-- **The EPRL map of one leg** with all projections outgoing: `Y(μ, ν; M)` is the entry of `eprlMap n m` at the
self-dual projection `μ`, the anti-self-dual projection `ν` and the SU(2) projection `M`. -/
noncomputable def yLeg (n m : ℕ) (μ ν M : ℤ) : ℝ :=
  eprlEntry n m (((n : ℤ) - μ) / 2).toNat (((m : ℤ) - ν) / 2).toNat ((((n + m : ℕ) : ℤ) - M) / 2).toNat

lemma yLeg_out (n m a b c : ℕ) :
    yLeg n m ((n : ℤ) - 2 * (a : ℕ)) ((m : ℤ) - 2 * (b : ℕ)) (((n + m : ℕ) : ℤ) - 2 * (c : ℕ)) =
      eprlEntry n m a b c := by
  unfold yLeg
  congr 1 <;> omega

lemma yLeg_in {n m a b c : ℕ} (ha : a ≤ n) (hb : b ≤ m) (hc : c ≤ n + m) :
    yLeg n m (2 * (a : ℕ) - (n : ℤ)) (2 * (b : ℕ) - (m : ℤ)) (2 * (c : ℕ) - ((n + m : ℕ) : ℤ)) =
      eprlEntry n m a b c := by
  rw [← eprlEntry_rev ha hb hc]
  unfold yLeg
  congr 1 <;> omega

/-- **The fusion coefficient as a sum over projections**:
`f(z; x, y) = Σ_{μ, ν, M} ι⁺_x(μ) ι⁻_y(ν) Π_l Y(μ_l, ν_l; M_l) ι_z(M)`, all legs outgoing. -/
noncomputable def fusionZ (n m : Fin 4 → ℕ) (z x y : ℕ) : ℝ :=
  ∑ μ ∈ legBox n, ∑ ν ∈ legBox m, ∑ M ∈ legBox (n + m),
    fourJT (n 0) (n 1) (n 2) (n 3) x μ * fourJT (m 0) (m 1) (m 2) (m 3) y ν *
      (∏ l, yLeg (n l) (m l) (μ l) (ν l) (M l)) *
        fourJT ((n + m) 0) ((n + m) 1) ((n + m) 2) ((n + m) 3) z M

lemma sign_cancel (n₁ n₃ m₁ m₃ a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂) :
    (-1 : ℂ) ^ (n₁ + n₃ + a₁ + a₂) * (-1 : ℂ) ^ (m₁ + m₃ + b₁ + b₂) *
      (-1 : ℂ) ^ (n₁ + m₁ + (n₃ + m₃) + c₁ + c₂) = 1 := by
  rw [← pow_add, ← pow_add]
  exact Even.neg_one_pow ⟨n₁ + m₁ + n₃ + m₃ + c₁ + c₂, by omega⟩

lemma sign_regroup (s₁ s₂ s₃ A B C E₁ E₂ E₃ E₄ : ℂ) (h : s₁ * s₂ * s₃ = 1) :
    s₁ * A * (s₂ * B) * (E₁ * E₂ * (s₃ * C) * (E₃ * E₄)) = A * B * (E₁ * E₂ * E₃ * E₄) * C := by
  linear_combination (A * B * (E₁ * E₂ * E₃ * E₄) * C) * h

/-- **The fusion coefficients of a node are the projection sum `fusionZ`** (admissible labels). -/
theorem nodeFusion_eq_fusionZ (n m : Fin 4 → ℕ) {z x y : ℕ} (hx : x ∈ channel (n 0) (n 1) (n 2) (n 3))
    (hy : y ∈ channel (m 0) (m 1) (m 2) (m 3))
    (hz : z ∈ channel (n 0 + m 0) (n 1 + m 1) (n 2 + m 2) (n 3 + m 3)) :
    nodeFusion n m z x y = (fusionZ n m z x y : ℂ) := by
  unfold fusionZ
  push_cast
  unfold nodeFusion fusion hsInner eprlLift
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun p _ => sum_congr rfl fun p' _ => by rw [Fintype.sum_prod_type]).trans ?_
  refine (sum_congr rfl fun p _ => sum_comm).trans ?_
  simp only [mul_apply, conjTranspose_apply, ivec4, kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  refine (sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun p' _ =>
    sum_congr rfl fun q' _ => sum_comm).trans ?_
  rw [sum_legBox n _ fun μ l hl => sum_eq_zero fun ν _ => sum_eq_zero fun M _ => by
    rw [fourJT_eq_zero_of_parity n x μ l hl]; push_cast; ring]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sum_legBox m _ fun ν l hl => sum_eq_zero fun M _ => by
    rw [fourJT_eq_zero_of_parity m y ν l hl]; push_cast; ring]
  refine sum_congr rfl fun p' _ => sum_congr rfl fun q' _ => ?_
  rw [sum_legBox (n + m) _ fun M l hl => by
    rw [fourJT_eq_zero_of_parity (n + m) z M l hl]; push_cast; ring]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  have e0 : yLeg (n 0) (m 0) (outIn n p q 0) (outIn m p' q' 0) (outIn (n + m) c d 0) =
      eprlEntry (n 0) (m 0) p.1 p'.1 c.1 := by
    unfold yLeg outIn
    simp only [Matrix.cons_val_zero, Pi.add_apply]
    congr 1 <;> omega
  have e1 : yLeg (n 1) (m 1) (outIn n p q 1) (outIn m p' q' 1) (outIn (n + m) c d 1) =
      eprlEntry (n 1) (m 1) p.2 p'.2 c.2 := by
    unfold yLeg outIn
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply]
    congr 1 <;> omega
  have e2 : yLeg (n 2) (m 2) (outIn n p q 2) (outIn m p' q' 2) (outIn (n + m) c d 2) =
      eprlEntry (n 2) (m 2) q.1 q'.1 d.1 := by
    rw [← eprlEntry_rev (Nat.lt_succ_iff.1 q.1.isLt) (Nat.lt_succ_iff.1 q'.1.isLt) (Nat.lt_succ_iff.1 d.1.isLt)]
    unfold yLeg outIn
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply]
    have := q.1.isLt; have := q'.1.isLt; have := d.1.isLt
    congr 1 <;> omega
  have e3 : yLeg (n 3) (m 3) (outIn n p q 3) (outIn m p' q' 3) (outIn (n + m) c d 3) =
      eprlEntry (n 3) (m 3) q.2 q'.2 d.2 := by
    rw [← eprlEntry_rev (Nat.lt_succ_iff.1 q.2.isLt) (Nat.lt_succ_iff.1 q'.2.isLt) (Nat.lt_succ_iff.1 d.2.isLt)]
    unfold yLeg outIn
    simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply]
    have := q.2.isLt; have := q'.2.isLt; have := d.2.isLt
    congr 1 <;> omega
  rw [Fin.prod_univ_four, e0, e1, e2, e3, ivec_eq_fourJ hx p q, ivec_eq_fourJ hy p' q', ivec_eq_fourJ hz c d,
    eprlPair_apply, eprlPair_apply, eprlMap_eq_eprlEntry, eprlMap_eq_eprlEntry, eprlMap_eq_eprlEntry,
    eprlMap_eq_eprlEntry]
  simp only [fourJT, outIn, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, star_mul', star_pow, star_neg, star_one, Complex.star_def,
    Complex.conj_ofReal]
  by_cases h1 : (p.1 : ℕ) + p'.1 = c.1
  · by_cases h2 : (p.2 : ℕ) + p'.2 = c.2
    · exact sign_regroup _ _ _ _ _ _ _ _ _ _
        (sign_cancel (n 1) (n 3) (m 1) (m 3) p.1 p.2 p'.1 p'.2 c.1 c.2 h1 h2)
    · have : eprlEntry (n 1) (m 1) p.2 p'.2 c.2 = 0 := by unfold eprlEntry; simp [h2]
      simp [this]
  · have : eprlEntry (n 0) (m 0) p.1 p'.1 c.1 = 0 := by unfold eprlEntry; simp [h1]
    simp [this]

/-! ## The node tensor through projectors -/

lemma fourJT_eq_zero_of_not_channel (j : Fin 4 → ℕ) {x : ℕ} (h : x ∉ channel (j 0) (j 1) (j 2) (j 3))
    (μ : Fin 4 → ℤ) : fourJT (j 0) (j 1) (j 2) (j 3) x μ = 0 := by
  unfold fourJT
  refine fourJ_eq_zero_of_not_adm (fun h' => h ?_) _ _ _ _
  rw [mem_channel]
  obtain ⟨h1, h2⟩ := h'
  refine ⟨h1, ?_⟩
  unfold Tri at *
  omega

/-- A sum over the channel of the intertwiners is a sum over `range (j₀ + j₁ + 1)`. -/
lemma sum_channel_fourJT (j : Fin 4 → ℕ) (μ : Fin 4 → ℤ) (G : ℕ → ℝ) :
    ∑ x ∈ channel (j 0) (j 1) (j 2) (j 3), fourJT (j 0) (j 1) (j 2) (j 3) x μ * G x =
      ∑ x ∈ range (j 0 + j 1 + 1), fourJT (j 0) (j 1) (j 2) (j 3) x μ * G x := by
  refine sum_subset (filter_subset _ _) fun x _ hx => ?_
  rw [fourJT_eq_zero_of_not_channel j hx, zero_mul]

/-- **The projector onto the invariant tensors** of four legs, `Σ_x ι_x(μ) ι_x(μ')`. -/
noncomputable def projN (j : Fin 4 → ℕ) (μ μ' : Fin 4 → ℤ) : ℝ :=
  ∑ x ∈ range (j 0 + j 1 + 1), fourJT (j 0) (j 1) (j 2) (j 3) x μ * fourJT (j 0) (j 1) (j 2) (j 3) x μ'

/-- **The EPRL map on a tensor of four legs**:
`Φ(T)(μ, ν) = Σ_{μ', ν', M} P⁺(μ, μ') P⁻(ν, ν') Π_l Y(μ'_l, ν'_l; M_l) T(M)`,
the legwise EPRL map followed by the projector onto the Spin(4) invariants. -/
noncomputable def phiT (n m : Fin 4 → ℕ) (T : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4 → ℤ) : ℝ :=
  ∑ μ' ∈ legBox n, ∑ ν' ∈ legBox m, ∑ M ∈ legBox (n + m),
    projN n μ μ' * projN m ν ν' * (∏ l, yLeg (n l) (m l) (μ' l) (ν' l) (M l)) * T M

/-- Five nested sums with the last three moved outside. -/
lemma sum_rotate5 {α β γ' δ ε : Type*} (A : Finset α) (B : Finset β) (C : Finset γ') (D : Finset δ) (E : Finset ε)
    (f : α → β → γ' → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, f a b c d e =
      ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ a ∈ A, ∑ b ∈ B, f a b c d e := by
  refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun c _ => ?_)
  refine ((sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun d _ => ?_)
  exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm

/-- **The EPRL node tensor is `Φ(ι_z)`** for an admissible label `z`. -/
theorem eprlNode_eq_phiT (n m : Fin 4 → ℕ) {z : ℕ}
    (hz : z ∈ channel (n 0 + m 0) (n 1 + m 1) (n 2 + m 2) (n 3 + m 3)) (μ ν : Fin 4 → ℤ) :
    eprlNode n m z μ ν = (phiT n m (fourJT ((n + m) 0) ((n + m) 1) ((n + m) 2) ((n + m) 3) z) μ ν : ℂ) := by
  unfold eprlNode nodeChannel4 channel4
  rw [sum_product]
  have h1 : ∀ x ∈ channel (n 0) (n 1) (n 2) (n 3), ∀ y ∈ channel (m 0) (m 1) (m 2) (m 3),
      nodeFusion n m z (x, y).1 (x, y).2 * (fourJNode n (x, y).1 μ * fourJNode m (x, y).2 ν) =
        ((fourJT (n 0) (n 1) (n 2) (n 3) x μ * (fourJT (m 0) (m 1) (m 2) (m 3) y ν * fusionZ n m z x y) : ℝ) : ℂ) := by
    intro x hx y hy
    rw [nodeFusion_eq_fusionZ n m hx hy hz]
    simp only [fourJNode, fourJT]
    push_cast
    ring
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h1 x hx y hy]
  simp only [← Complex.ofReal_sum]
  congr 1
  simp only [← Finset.mul_sum]
  rw [sum_channel_fourJT n μ]
  simp only [sum_channel_fourJT m ν]
  unfold fusionZ phiT projN
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine (sum_rotate5 _ _ _ _ _ _).trans (sum_congr rfl fun μ' _ => sum_congr rfl fun ν' _ =>
    sum_congr rfl fun M _ => sum_comm.trans (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_))
  ring

/-! ## Independence of the leg order -/

/-- A sum over the box of the permuted legs is a sum over the box of the legs. -/
lemma sum_legBox_perm (j : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (F : (Fin 4 → ℤ) → ℝ) :
    ∑ μ ∈ legBox (j ∘ π), F μ = ∑ μ ∈ legBox j, F (μ ∘ π) := by
  symm
  refine sum_nbij' (fun μ => μ ∘ π) (fun μ => μ ∘ π.symm) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    simp only [legBox, Fintype.mem_piFinset] at hμ ⊢
    intro i
    exact hμ (π i)
  · intro μ hμ
    simp only [legBox, Fintype.mem_piFinset] at hμ ⊢
    intro i
    simpa using hμ (π.symm i)
  · intro μ _
    funext i
    simp
  · intro μ _
    funext i
    simp
  · intro μ _
    rfl

/-- The projector does not depend on the leg order. -/
lemma projN_perm (j : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (μ μ' : Fin 4 → ℤ) :
    projN (j ∘ π) (μ ∘ π) (μ' ∘ π) = projN j μ μ' :=
  (sum_fourJT_mul_perm j π μ μ').symm

/-- **The EPRL map commutes with a permutation of the legs.** -/
theorem phiT_perm (n m : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (T : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4 → ℤ) :
    phiT (n ∘ π) (m ∘ π) T (μ ∘ π) (ν ∘ π) = phiT n m (fun M => T (M ∘ π)) μ ν := by
  unfold phiT
  have hnm : n ∘ π + m ∘ π = (n + m) ∘ π := rfl
  rw [hnm, sum_legBox_perm n π]
  refine sum_congr rfl fun μ' _ => ?_
  rw [sum_legBox_perm m π]
  refine sum_congr rfl fun ν' _ => ?_
  rw [sum_legBox_perm (n + m) π]
  refine sum_congr rfl fun M _ => ?_
  rw [projN_perm, projN_perm]
  congr 2
  exact Equiv.prod_comp π (fun l => yLeg (n l) (m l) (μ' l) (ν' l) (M l))

/-- The coefficients of `Φ`: `Φ(T)(μ, ν) = Σ_M phiC μ ν M · T(M)`. -/
noncomputable def phiC (n m : Fin 4 → ℕ) (μ ν M : Fin 4 → ℤ) : ℝ :=
  ∑ μ' ∈ legBox n, ∑ ν' ∈ legBox m, projN n μ μ' * projN m ν ν' * ∏ l, yLeg (n l) (m l) (μ' l) (ν' l) (M l)

lemma phiT_eq_sum (n m : Fin 4 → ℕ) (T : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4 → ℤ) :
    phiT n m T μ ν = ∑ M ∈ legBox (n + m), phiC n m μ ν M * T M := by
  unfold phiT phiC
  simp only [Finset.sum_mul]
  exact ((sum_congr rfl fun μ' _ => sum_comm).trans sum_comm)

/-- A sum over a label of a product of two images under `Φ`. -/
lemma sum_phiT_mul {ι : Type*} (n m : Fin 4 → ℕ) (R : Finset ι) (A : ι → (Fin 4 → ℤ) → ℝ)
    (μ₁ ν₁ μ₂ ν₂ : Fin 4 → ℤ) :
    ∑ k ∈ R, phiT n m (A k) μ₁ ν₁ * phiT n m (A k) μ₂ ν₂ =
      ∑ M₁ ∈ legBox (n + m), ∑ M₂ ∈ legBox (n + m),
        phiC n m μ₁ ν₁ M₁ * phiC n m μ₂ ν₂ M₂ * ∑ k ∈ R, A k M₁ * A k M₂ := by
  simp only [phiT_eq_sum]
  simp only [Finset.sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun M₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun M₂ _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- **The kernel of a tetrahedron does not depend on the leg order**: for the two images under `Φ` of the
intertwiners of a node, the sum over the label `k` of their product is the same whether the intertwiner basis reads
the legs in the order `π` or in the order `0, 1, 2, 3`. -/
theorem kernel_perm (n m : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (μ₁ ν₁ μ₂ ν₂ : Fin 4 → ℤ) :
    ∑ k ∈ range ((n + m) (π 0) + (n + m) (π 1) + 1),
        phiT (n ∘ π) (m ∘ π) (fourJT ((n + m) (π 0)) ((n + m) (π 1)) ((n + m) (π 2)) ((n + m) (π 3)) k)
          (μ₁ ∘ π) (ν₁ ∘ π) *
        phiT (n ∘ π) (m ∘ π) (fourJT ((n + m) (π 0)) ((n + m) (π 1)) ((n + m) (π 2)) ((n + m) (π 3)) k)
          (μ₂ ∘ π) (ν₂ ∘ π) =
      ∑ k ∈ range ((n + m) 0 + (n + m) 1 + 1),
        phiT n m (fourJT ((n + m) 0) ((n + m) 1) ((n + m) 2) ((n + m) 3) k) μ₁ ν₁ *
        phiT n m (fourJT ((n + m) 0) ((n + m) 1) ((n + m) 2) ((n + m) 3) k) μ₂ ν₂ := by
  simp only [phiT_perm]
  rw [sum_phiT_mul, sum_phiT_mul]
  refine sum_congr rfl fun M₁ _ => sum_congr rfl fun M₂ _ => ?_
  congr 1
  exact (sum_fourJT_mul_perm (n + m) π M₁ M₂).symm

end Lightlike.Spin4
