import Lightlike.Gauge.BRST.ChevalleyEilenberg

/-!
# Ghost operators

`c^i ∧ (·)` (`wedgeL`) and `ι_i` (`iotaL`) as `R`-linear endomorphisms of `Λ𝔤* ⊗ N`, written as functions
`Finset (Fin n) → N`, satisfy the Clifford relations
`c^i c^j = -c^j c^i`, `ι_i ι_j = -ι_j ι_i`, `c^i ι_j + ι_j c^i = δ_{ij}`; a map `ρ : N → N` acts on the coefficients
(`pointL`) and commutes with both. An endomorphism that raises the degree (it vanishes in degree `0`) and commutes or
anticommutes up to a scalar with every `ι_l` is zero (`eq_zero_of_iotaL_mul`): the coefficient of `c^T` is a
contraction of a lower one.
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset

variable {n : ℕ}

theorem ghostSign_mul_self (S : Finset (Fin n)) (i : Fin n) : ghostSign S i * ghostSign S i = 1 := by
  unfold ghostSign; rw [← mul_pow]; norm_num

theorem ghostSign_erase_self (T : Finset (Fin n)) (i : Fin n) : ghostSign (T.erase i) i = ghostSign T i := by
  unfold ghostSign; congr 2; ext j
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨h'.ne, h⟩, h'⟩

theorem ghostSign_insert_self (T : Finset (Fin n)) (i : Fin n) : ghostSign (insert i T) i = ghostSign T i := by
  unfold ghostSign; rw [filter_insert]; simp

theorem ghostSign_insert_of_lt {S : Finset (Fin n)} {i j : Fin n} (hi : i ∉ S) (h : i < j) :
    ghostSign (insert i S) j = -ghostSign S j := by
  unfold ghostSign
  rw [filter_insert]
  simp only [h, ↓reduceIte]
  rw [card_insert_of_notMem (fun hm => hi (mem_filter.1 hm).1), pow_succ]
  ring

theorem ghostSign_insert_of_gt {S : Finset (Fin n)} {i j : Fin n} (h : j < i) :
    ghostSign (insert i S) j = ghostSign S j := by
  unfold ghostSign
  rw [filter_insert]
  simp only [not_lt.2 h.le, ↓reduceIte]

theorem ghostSign_swap {S : Finset (Fin n)} {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    ghostSign S i * ghostSign (insert i S) j = -(ghostSign S j * ghostSign (insert j S) i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ghostSign_insert_of_lt hi h, ghostSign_insert_of_gt h]; ring
  · rw [ghostSign_insert_of_gt h, ghostSign_insert_of_lt hj h]; ring

theorem ghostSign_cross {S : Finset (Fin n)} {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    ghostSign S i * ghostSign S j = -(ghostSign (insert i S) j * ghostSign (insert j S) i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ghostSign_insert_of_lt hi h, ghostSign_insert_of_gt h]; ring
  · rw [ghostSign_insert_of_gt h, ghostSign_insert_of_lt hj h]; ring

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]

theorem ghostSign_smul_smul (S : Finset (Fin n)) (i : Fin n) (x : N) :
    ghostSign S i • ghostSign S i • x = x := by
  rw [smul_smul, ghostSign_mul_self, one_smul]

/-- `c^i ∧ (·)`. -/
def wedgeL (i : Fin n) : Module.End R (Finset (Fin n) → N) where
  toFun := ghostWedge i
  map_add' ω ω' := by funext T; unfold ghostWedge; by_cases h : i ∈ T <;> simp [h, smul_add]
  map_smul' r ω := by
    funext T; unfold ghostWedge; by_cases h : i ∈ T
    · simp only [h, ↓reduceIte, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]
    · simp [h]

/-- `ι_i`. -/
def iotaL (i : Fin n) : Module.End R (Finset (Fin n) → N) where
  toFun := ghostIota i
  map_add' ω ω' := by funext T; unfold ghostIota; by_cases h : i ∈ T <;> simp [h, smul_add]
  map_smul' r ω := by
    funext T; unfold ghostIota; by_cases h : i ∈ T
    · simp [h]
    · simp only [h, ↓reduceIte, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]

/-- A linear map `ρ : N → N` acting on the coefficients. -/
def pointL (ρ : N →ₗ[R] N) : Module.End R (Finset (Fin n) → N) where
  toFun ω S := ρ (ω S)
  map_add' ω ω' := by funext S; simp
  map_smul' r ω := by funext S; simp

@[simp] theorem wedgeL_apply (i : Fin n) (ω : Finset (Fin n) → N) :
    (wedgeL i : Module.End R _) ω = ghostWedge i ω := rfl

@[simp] theorem iotaL_apply (i : Fin n) (ω : Finset (Fin n) → N) :
    (iotaL i : Module.End R _) ω = ghostIota i ω := rfl

@[simp] theorem pointL_apply (ρ : N →ₗ[R] N) (ω : Finset (Fin n) → N) (S : Finset (Fin n)) :
    pointL ρ ω S = ρ (ω S) := rfl

/-- `c^i c^j = -c^j c^i`. -/
theorem wedgeL_mul_wedgeL (i j : Fin n) :
    (wedgeL i : Module.End R (Finset (Fin n) → N)) * wedgeL j = -(wedgeL j * wedgeL i) := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, wedgeL_apply]
  unfold ghostWedge
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · have hj' : j ∈ T.erase i := mem_erase.2 ⟨Ne.symm hij, hj⟩
      have hi' : i ∈ T.erase j := mem_erase.2 ⟨hij, hi⟩
      simp only [hi, hj, hi', hj', ↓reduceIte]
      set U := (T.erase i).erase j with hU
      have e2 : (T.erase j).erase i = U := erase_right_comm
      have e1 : T.erase i = insert j U := (insert_erase hj').symm
      have e3 : T.erase j = insert i U := by rw [← e2]; exact (insert_erase hi').symm
      have hiU : i ∉ U := by rw [← e2]; exact notMem_erase _ _
      have hjU : j ∉ U := notMem_erase _ _
      rw [e2, e1, e3, smul_smul, smul_smul, ← neg_smul]
      congr 1
      have := ghostSign_swap hjU hiU (Ne.symm hij)
      linear_combination this
    · simp [hi, hj, mem_erase]
  · simp [hi, mem_erase]

/-- `ι_i ι_j = -ι_j ι_i`. -/
theorem iotaL_mul_iotaL (i j : Fin n) :
    (iotaL i : Module.End R (Finset (Fin n) → N)) * iotaL j = -(iotaL j * iotaL i) := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, iotaL_apply]
  unfold ghostIota
  by_cases hij : i = j
  · subst hij; simp
  by_cases hi : i ∈ T
  · simp [hi]
  by_cases hj : j ∈ T
  · simp [hi, hj]
  have hj' : j ∉ insert i T := by simp [Ne.symm hij, hj]
  have hi' : i ∉ insert j T := by simp [hij, hi]
  simp only [hi, hj, hi', hj', ↓reduceIte, smul_smul]
  rw [insert_comm, ← neg_smul]
  congr 1
  exact ghostSign_swap hi hj hij

/-- `c^i ι_j + ι_j c^i = δ_{ij}`. -/
theorem wedgeL_mul_iotaL_add (i j : Fin n) :
    (wedgeL i : Module.End R (Finset (Fin n) → N)) * iotaL j + iotaL j * wedgeL i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, wedgeL_apply, iotaL_apply]
  unfold ghostWedge ghostIota
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Module.End.one_apply]
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte, notMem_erase, insert_erase hi, add_zero, ghostSign_smul_smul]
    · simp only [hi, ↓reduceIte, mem_insert_self, erase_insert hi, zero_add,
        ghostSign_smul_smul]
  simp only [hij, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply]
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · simp [hi, hj, mem_erase, Ne.symm hij]
    · have hj' : j ∉ T.erase i := fun h => hj (mem_of_mem_erase h)
      have hi' : i ∈ insert j T := mem_insert_of_mem hi
      simp only [hi, hj, hj', hi', ↓reduceIte, smul_smul]
      rw [erase_insert_of_ne (Ne.symm hij), ← add_smul]
      convert zero_smul ℤ (ω (insert j (T.erase i)))
      have hiU : i ∉ T.erase i := notMem_erase _ _
      have h1 := ghostSign_cross hiU hj' hij
      rw [insert_erase hi] at h1
      rw [ghostSign_erase_self] at h1 ⊢
      linear_combination h1
  · have hi' : i ∉ insert j T := by simp [hij, hi]
    simp [hi, hi']

theorem pointL_mul_wedgeL (ρ : N →ₗ[R] N) (i : Fin n) :
    (pointL ρ : Module.End R (Finset (Fin n) → N)) * wedgeL i = wedgeL i * pointL ρ := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, pointL_apply, wedgeL_apply]
  unfold ghostWedge; split_ifs <;> simp

theorem pointL_mul_iotaL (ρ : N →ₗ[R] N) (i : Fin n) :
    (pointL ρ : Module.End R (Finset (Fin n) → N)) * iotaL i = iotaL i * pointL ρ := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp only [Module.End.mul_apply, pointL_apply, iotaL_apply]
  unfold ghostIota; split_ifs <;> simp

theorem pointL_mul (ρ ρ' : N →ₗ[R] N) :
    (pointL (ρ * ρ') : Module.End R (Finset (Fin n) → N)) = pointL ρ * pointL ρ' := rfl

theorem pointL_sub (ρ ρ' : N →ₗ[R] N) :
    (pointL (ρ - ρ') : Module.End R (Finset (Fin n) → N)) = pointL ρ - pointL ρ' := rfl

theorem pointL_add (ρ ρ' : N →ₗ[R] N) :
    (pointL (ρ + ρ') : Module.End R (Finset (Fin n) → N)) = pointL ρ + pointL ρ' := rfl

theorem pointL_smul (r : R) (ρ : N →ₗ[R] N) :
    (pointL (r • ρ) : Module.End R (Finset (Fin n) → N)) = r • pointL ρ := rfl

theorem pointL_sum {ι : Type*} (s : Finset ι) (ρ : ι → N →ₗ[R] N) :
    (pointL (∑ i ∈ s, ρ i) : Module.End R (Finset (Fin n) → N)) = ∑ i ∈ s, pointL (ρ i) := by
  refine LinearMap.ext fun ω => funext fun T => ?_
  simp [LinearMap.sum_apply, Finset.sum_apply]

theorem wedgeL_apply_empty (i : Fin n) (ω : Finset (Fin n) → N) :
    (wedgeL i : Module.End R _) ω ∅ = 0 := by
  simp [ghostWedge]

/-- **Vanishing by contraction**: an endomorphism that vanishes on the coefficient of `c^∅` and satisfies
`ι_l X = s X ι_l` for every `l` is zero. -/
theorem eq_zero_of_iotaL_mul (X : Module.End R (Finset (Fin n) → N)) (s : R) (h0 : ∀ ω, X ω ∅ = 0)
    (h : ∀ l, iotaL l * X = s • (X * iotaL l)) : X = 0 := by
  have key : ∀ k, ∀ T : Finset (Fin n), T.card = k → ∀ ω, X ω T = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro T hT ω
      rcases T.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
      · exact h0 ω
      · have h1 := congrFun (LinearMap.congr_fun (h m) ω) (T.erase m)
        simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, iotaL_apply] at h1
        have h2 : ghostIota m (X ω) (T.erase m) = ghostSign (T.erase m) m • X ω T := by
          simp [ghostIota, insert_erase hm]
        rw [h2, ih _ (by rw [← hT]; exact card_erase_lt_of_mem hm) (T.erase m) rfl, smul_zero] at h1
        have := congrArg (ghostSign (T.erase m) m • ·) h1
        simpa [ghostSign_smul_smul] using this
  exact LinearMap.ext fun ω => funext fun T => key _ T rfl ω

end Lightlike.Gauge.BRST

end
