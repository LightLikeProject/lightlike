import Lightlike.TemperleyLieb.MarkovTrace

/-!
# The quantum group action on the window of the model

`siteOp t M` acts on the bit at position `t` by the matrix `M : Bool → Bool → k` (`M b c`: from `c` to `b`). On the
first `n` positions the generators of `U_q(sl₂)` act through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`,
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, `Δ K = K ⊗ K`, with `E : 0 ↦ 1`, `F : 1 ↦ 0`, `K = diag(q⁻¹, q)` on the bits `0, 1`:
`qE`, `qF`, `qK`, `qKi`, defined by recursion on `n` (the new position is the last one). They satisfy
`(q - q⁻¹) (E F - F E) = K - K⁻¹` (`qE_qF_comm`).
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The operator `M` on the bit at position `t`.** -/
noncomputable def siteOp (t : ℕ) (M : Bool → Bool → k) : Module.End k (ModelSpace k) :=
  Finsupp.lsum k fun σ => LinearMap.toSpanSingleton k _
    (M false (σ t) • single (Function.update σ t false) 1 + M true (σ t) • single (Function.update σ t true) 1)

@[simp] lemma siteOp_single (t : ℕ) (M : Bool → Bool → k) (σ : ℕ → Bool) (c : k) :
    siteOp t M (single σ c) =
      c • (M false (σ t) • single (Function.update σ t false) 1 + M true (σ t) • single (Function.update σ t true) 1) := by
  simp [siteOp]

/-- The product of two matrices on one bit. -/
def bmul (M N : Bool → Bool → k) : Bool → Bool → k := fun b c => M b false * N false c + M b true * N true c

lemma siteOp_mul_same (t : ℕ) (M N : Bool → Bool → k) : siteOp t M * siteOp t N = siteOp t (bmul M N) := by
  refine model_ext fun σ => ?_
  simp only [Module.End.mul_apply, siteOp_single, one_smul, map_add, map_smul, Function.update_self,
    Function.update_idem, bmul]
  module

lemma siteOp_comm {s t : ℕ} (hst : s ≠ t) (M N : Bool → Bool → k) : siteOp s M * siteOp t N = siteOp t N * siteOp s M := by
  refine model_ext fun σ => ?_
  have e1 : ∀ x y : Bool, Function.update (Function.update σ t y) s x = Function.update (Function.update σ s x) t y :=
    fun x y => (Function.update_comm hst x y σ).symm
  simp only [Module.End.mul_apply, siteOp_single, one_smul, map_add, map_smul, Function.update_of_ne hst,
    Function.update_of_ne hst.symm, e1]
  module

/-- The matrix of `E` on one bit: it sends the bit `0` to `1` and kills `1`. -/
def matE : Bool → Bool → k := fun b c => if b = true ∧ c = false then 1 else 0
/-- The matrix of `F` on one bit: it sends the bit `1` to `0` and kills `0`. -/
def matF : Bool → Bool → k := fun b c => if b = false ∧ c = true then 1 else 0
/-- The matrix of `K` on one bit: `q` on `1`, `q⁻¹` on `0`. -/
def matK (q : kˣ) : Bool → Bool → k := fun b c => if b = c then (if b then (q : k) else ((q⁻¹ : kˣ) : k)) else 0
/-- The matrix of `K⁻¹` on one bit: `q⁻¹` on `1`, `q` on `0`. -/
def matKi (q : kˣ) : Bool → Bool → k := fun b c => if b = c then (if b then ((q⁻¹ : kˣ) : k) else (q : k)) else 0

variable (q : kˣ)

/-- `K` on the first `n` positions. -/
noncomputable def qK : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | n + 1 => qK n * siteOp n (matK q)

/-- `K⁻¹` on the first `n` positions. -/
noncomputable def qKi : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | n + 1 => qKi n * siteOp n (matKi q)

/-- `E` on the first `n` positions, `Δ E = E ⊗ K + 1 ⊗ E`. -/
noncomputable def qE : ℕ → Module.End k (ModelSpace k)
  | 0 => 0
  | n + 1 => qE n * siteOp n (matK q) + siteOp n matE

/-- `F` on the first `n` positions, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
noncomputable def qF : ℕ → Module.End k (ModelSpace k)
  | 0 => 0
  | n + 1 => qF n + qKi q n * siteOp n matF

/-- Operators built from the positions below `n` commute with every operator on the position `n` or above. -/
def Below (n : ℕ) (X : Module.End k (ModelSpace k)) : Prop := ∀ t, n ≤ t → ∀ M, X * siteOp t M = siteOp t M * X

lemma Below.mul {n : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : Below n X) (hY : Below n Y) : Below n (X * Y) :=
  fun t ht M => by rw [mul_assoc, hY t ht M, ← mul_assoc, hX t ht M, mul_assoc]

lemma Below.add {n : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : Below n X) (hY : Below n Y) : Below n (X + Y) :=
  fun t ht M => by rw [add_mul, mul_add, hX t ht M, hY t ht M]

lemma Below.mono {n m : ℕ} (h : n ≤ m) {X : Module.End k (ModelSpace k)} (hX : Below n X) : Below m X :=
  fun t ht M => hX t (h.trans ht) M

lemma below_one (n : ℕ) : Below n (1 : Module.End k (ModelSpace k)) := fun t _ M => by simp
lemma below_zero (n : ℕ) : Below n (0 : Module.End k (ModelSpace k)) := fun t _ M => by simp

lemma below_siteOp {s n : ℕ} (hs : s < n) (M : Bool → Bool → k) : Below n (siteOp s M) :=
  fun t ht N => siteOp_comm (by omega) M N

lemma below_qK : ∀ n, Below n (qK q n : Module.End k (ModelSpace k))
  | 0 => below_one 0
  | n + 1 => ((below_qK n).mono (by omega)).mul (below_siteOp (by omega) _)

lemma below_qKi : ∀ n, Below n (qKi q n : Module.End k (ModelSpace k))
  | 0 => below_one 0
  | n + 1 => ((below_qKi n).mono (by omega)).mul (below_siteOp (by omega) _)

lemma below_qE : ∀ n, Below n (qE q n : Module.End k (ModelSpace k))
  | 0 => below_zero 0
  | n + 1 => (((below_qE n).mono (by omega)).mul (below_siteOp (by omega) _)).add (below_siteOp (by omega) _)

lemma below_qF : ∀ n, Below n (qF q n : Module.End k (ModelSpace k))
  | 0 => below_zero 0
  | n + 1 => ((below_qF n).mono (by omega)).add (((below_qKi q n).mono (by omega)).mul (below_siteOp (by omega) _))

lemma bmul_K_Ki : bmul (matK q) (matKi q) = (fun b c => if b = c then (1 : k) else 0) := by
  funext b c; cases b <;> cases c <;> simp [bmul, matK, matKi]

lemma siteOp_id (t : ℕ) : siteOp t (fun b c => if b = c then (1 : k) else 0) = 1 := by
  refine model_ext fun σ => ?_
  have e : Function.update σ t (σ t) = σ := Function.update_eq_self t σ
  cases h : σ t <;> rw [h] at e <;> simp [h, e]

lemma siteOp_smul (t : ℕ) (c : k) (M : Bool → Bool → k) : siteOp t (fun b d => c * M b d) = c • siteOp t M := by
  refine model_ext fun σ => ?_
  simp only [siteOp_single, LinearMap.smul_apply, smul_add, smul_smul, one_mul]

lemma siteOp_add (t : ℕ) (M N : Bool → Bool → k) : siteOp t (fun b d => M b d + N b d) = siteOp t M + siteOp t N := by
  refine model_ext fun σ => ?_
  simp only [siteOp_single, one_smul, LinearMap.add_apply, add_smul]
  abel

lemma siteOp_congr (t : ℕ) {M N : Bool → Bool → k} (h : ∀ b d, M b d = N b d) : siteOp t M = siteOp t N := by
  congr 1; funext b d; exact h b d

lemma qinv_mul : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := by simp

/-- `K⁻¹ E = q⁻² E K⁻¹` on one position. -/
lemma siteKi_mul_siteE (t : ℕ) :
    siteOp t (matKi q) * siteOp t matE = (((q⁻¹ : kˣ) : k) ^ 2) • (siteOp t matE * siteOp t (matKi q)) := by
  rw [siteOp_mul_same, siteOp_mul_same, ← siteOp_smul]
  refine siteOp_congr t fun b d => ?_
  have hq : (q : k) ≠ 0 := q.ne_zero
  cases b <;> cases d <;> simp [bmul, matKi, matE, Units.val_inv_eq_inv_val]
  field_simp

/-- `K⁻¹ E = q⁻² E K⁻¹` on the first `n` positions. -/
lemma qKi_mul_qE : ∀ n, qKi q n * qE q n = (((q⁻¹ : kˣ) : k) ^ 2) • (qE q n * qKi q n)
  | 0 => by simp [qKi, qE]
  | n + 1 => by
    have ih := qKi_mul_qE n
    have c1 := below_qKi q n n le_rfl (matK q)
    have c2 := below_qE q n n le_rfl (matKi q)
    have c3 := below_qKi q n n le_rfl matE
    have hKiK : siteOp n (matKi q) * siteOp n (matK q) = siteOp n (matK q) * siteOp n (matKi q) := by
      rw [siteOp_mul_same, siteOp_mul_same]
      refine siteOp_congr n fun b d => ?_
      cases b <;> cases d <;> simp [bmul, matK, matKi, mul_comm]
    have hKiE := siteKi_mul_siteE q n
    set Ki : Module.End k (ModelSpace k) := qKi q n
    set E : Module.End k (ModelSpace k) := qE q n
    set k' : Module.End k (ModelSpace k) := siteOp n (matKi q)
    set K' : Module.End k (ModelSpace k) := siteOp n (matK q)
    set e : Module.End k (ModelSpace k) := siteOp n matE
    set c : k := ((q⁻¹ : kˣ) : k) ^ 2
    show Ki * k' * (E * K' + e) = c • ((E * K' + e) * (Ki * k'))
    have t1 : Ki * k' * (E * K') = c • (E * K' * (Ki * k')) := by
      calc Ki * k' * (E * K') = (Ki * E) * (k' * K') := by
              rw [mul_assoc Ki, ← mul_assoc k', ← c2, mul_assoc, mul_assoc]
        _ = c • (E * Ki * (k' * K')) := by rw [ih, smul_mul_assoc]
        _ = c • (E * K' * (Ki * k')) := by
              congr 1
              rw [hKiK, mul_assoc E, ← mul_assoc Ki, c1, mul_assoc, mul_assoc]
    have t2 : Ki * k' * e = c • (e * (Ki * k')) := by
      rw [mul_assoc, hKiE, mul_smul_comm, ← mul_assoc, c3, mul_assoc]
    rw [mul_add, t1, t2, add_mul, smul_add]

lemma siteOp_sub (t : ℕ) (M N : Bool → Bool → k) : siteOp t (fun b d => M b d - N b d) = siteOp t M - siteOp t N := by
  refine model_ext fun σ => ?_
  simp only [siteOp_single, one_smul, LinearMap.sub_apply, sub_smul]
  abel

/-- `F K = q² K F` on one position. -/
lemma siteF_mul_siteK (t : ℕ) : siteOp t matF * siteOp t (matK q) = ((q : k) ^ 2) • (siteOp t (matK q) * siteOp t matF) := by
  rw [siteOp_mul_same, siteOp_mul_same, ← siteOp_smul]
  refine siteOp_congr t fun b d => ?_
  have hq : (q : k) ≠ 0 := q.ne_zero
  cases b <;> cases d <;> simp [bmul, matK, matF, Units.val_inv_eq_inv_val]
  field_simp

/-- `(q - q⁻¹) (E F - F E) = K - K⁻¹` on one position. -/
lemma site_comm (t : ℕ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (siteOp t matE * siteOp t matF - siteOp t matF * siteOp t matE) =
      siteOp t (matK q) - siteOp t (matKi q) := by
  rw [siteOp_mul_same, siteOp_mul_same, ← siteOp_sub, ← siteOp_smul, ← siteOp_sub]
  refine siteOp_congr t fun b d => ?_
  cases b <;> cases d <;> simp [bmul, matK, matKi, matE, matF]

/-- **The commutator of `E` and `F`**: `(q - q⁻¹) (E F - F E) = K - K⁻¹` on the first `n` positions. -/
theorem qE_qF_comm : ∀ n, ((q : k) - ((q⁻¹ : kˣ) : k)) • (qE q n * qF q n - qF q n * qE q n) = qK q n - qKi q n
  | 0 => by simp only [qE, qF, qK, qKi, mul_zero]; abel_nf; exact smul_zero _
  | n + 1 => by
    have ih := qE_qF_comm n
    have cF := below_qF q n n le_rfl (matK q)
    have cFe := below_qF q n n le_rfl matE
    have cKie := below_qKi q n n le_rfl matE
    have cEf := below_qE q n n le_rfl matF
    have cKiK := below_qKi q n n le_rfl (matK q)
    have hKiE := qKi_mul_qE q n
    have hfK := siteF_mul_siteK q n
    have hef := site_comm q n
    have hc : ((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 2 = 1 := by
      rw [← mul_pow, qinv_mul, one_pow]
    simp only [qE, qF, qK, qKi]
    set Ki : Module.End k (ModelSpace k) := qKi q n
    set Kn : Module.End k (ModelSpace k) := qK q n
    set E : Module.End k (ModelSpace k) := qE q n
    set F : Module.End k (ModelSpace k) := qF q n
    set K' : Module.End k (ModelSpace k) := siteOp n (matK q)
    set k' : Module.End k (ModelSpace k) := siteOp n (matKi q)
    set e : Module.End k (ModelSpace k) := siteOp n matE
    set f : Module.End k (ModelSpace k) := siteOp n matF
    have p1 : E * K' * F = E * F * K' := by rw [mul_assoc, ← cF, mul_assoc]
    have p2 : E * K' * (Ki * f) = E * Ki * K' * f := by rw [mul_assoc, ← mul_assoc K', ← cKiK]; simp only [mul_assoc]
    have p3 : Ki * f * (E * K') = E * Ki * K' * f := by
      calc Ki * f * (E * K') = (Ki * E) * (f * K') := by
              rw [mul_assoc Ki, ← mul_assoc f, ← cEf]; simp only [mul_assoc]
        _ = (((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 2) • (E * Ki * (K' * f)) := by
              rw [hKiE, hfK, smul_mul_smul_comm]
        _ = E * Ki * K' * f := by rw [hc, one_smul]; simp only [mul_assoc]
    have p4 : e * F = F * e := cFe.symm
    have p5 : e * (Ki * f) = Ki * e * f := by rw [← mul_assoc, ← cKie]
    have key : (E * K' + e) * (F + Ki * f) - (F + Ki * f) * (E * K' + e) =
        E * F * K' - F * E * K' + (Ki * e * f - Ki * f * e) := by
      simp only [mul_add, add_mul]
      rw [p1, p2, p3, p4, p5]
      simp only [mul_assoc]
      abel
    have h1 : E * F * K' - F * E * K' = (E * F - F * E) * K' := (sub_mul (E * F) (F * E) K').symm
    have h2 : Ki * e * f - Ki * f * e = Ki * (e * f - f * e) := by
      rw [mul_assoc, mul_assoc]; exact (mul_sub Ki (e * f) (f * e)).symm
    rw [key, h1, h2, smul_add, ← smul_mul_assoc, ih, ← mul_smul_comm, hef]
    have h3 : (Kn - Ki) * K' = Kn * K' - Ki * K' := sub_mul Kn Ki K'
    have h4 : Ki * (K' - k') = Ki * K' - Ki * k' := mul_sub Ki K' k'
    rw [h3, h4]
    abel

/-! ### The Temperley–Lieb generators commute with `E`, `F`, `K` -/

lemma update_set2 {σ : ℕ → Bool} {i t : ℕ} (h1 : t ≠ i) (h2 : t ≠ i + 1) (x y b : Bool) :
    Function.update (set2 σ i x y) t b = set2 (Function.update σ t b) i x y := by
  funext j
  simp only [set2, Function.update_apply]
  split_ifs <;> simp_all

/-- **Locality**: `e_i` commutes with an operator on a position other than `i, i + 1`. -/
lemma modelE_comm_siteOp {i t : ℕ} (h1 : t ≠ i) (h2 : t ≠ i + 1) (M : Bool → Bool → k) :
    modelE q i * siteOp t M = siteOp t M * modelE q i := by
  refine model_ext fun σ => ?_
  have a1 : ∀ b, Function.update σ t b i = σ i := fun b => Function.update_of_ne (Ne.symm h1) _ _
  have a2 : ∀ b, Function.update σ t b (i + 1) = σ (i + 1) := fun b => Function.update_of_ne (Ne.symm h2) _ _
  have s1 : ∀ x y, set2 σ i x y t = σ t := fun x y => by simp [set2, h1, h2]
  rcases e0 : σ i with _ | _ <;> rcases e1 : σ (i + 1) with _ | _ <;>
    simp [Module.End.mul_apply, eBasis, a1, a2, e0, e1, s1, update_set2 h1 h2, smul_sub, mul_comm] <;> abel

lemma update_i_eq_set2 (σ : ℕ → Bool) (i : ℕ) (b : Bool) : Function.update σ i b = set2 σ i b (σ (i + 1)) := by
  funext j; simp only [set2, Function.update_apply]; split_ifs <;> simp_all

lemma update_succ_eq_set2 (σ : ℕ → Bool) (i : ℕ) (b : Bool) : Function.update σ (i + 1) b = set2 σ i (σ i) b := by
  funext j; simp only [set2, Function.update_apply]; split_ifs <;> simp_all

@[simp] lemma set2_apply_i (σ : ℕ → Bool) (i : ℕ) (x y : Bool) : set2 σ i x y i = x := by simp [set2]
@[simp] lemma set2_apply_succ (σ : ℕ → Bool) (i : ℕ) (x y : Bool) : set2 σ i x y (i + 1) = y := by simp [set2]

lemma update_set2_i (σ : ℕ → Bool) (i : ℕ) (x y b : Bool) : Function.update (set2 σ i x y) i b = set2 σ i b y := by
  funext j; simp only [set2, Function.update_apply]; split_ifs <;> simp_all
lemma update_set2_succ (σ : ℕ → Bool) (i : ℕ) (x y b : Bool) :
    Function.update (set2 σ i x y) (i + 1) b = set2 σ i x b := by
  funext j; simp only [set2, Function.update_apply]; split_ifs <;> simp_all

/-- The basic two-position computation behind the three commutations below. -/
lemma two_site_comm {X : Module.End k (ModelSpace k)} {i : ℕ}
    (h : ∀ σ : ℕ → Bool, modelE q i (X (single σ 1)) = X (modelE q i (single σ 1))) :
    modelE q i * X = X * modelE q i :=
  model_ext fun σ => by simpa only [Module.End.mul_apply] using h σ

/-- `e_i` commutes with `K ⊗ K` on the positions `i, i + 1`. -/
lemma modelE_comm_KK (i : ℕ) :
    modelE q i * (siteOp i (matK q) * siteOp (i + 1) (matK q)) =
      (siteOp i (matK q) * siteOp (i + 1) (matK q)) * modelE q i := by
  refine two_site_comm q fun σ => ?_
  have hσ := set2_self σ i
  rcases e0 : σ i with _ | _ <;> rcases e1 : σ (i + 1) with _ | _ <;> rw [e0, e1] at hσ <;> rw [← hσ] <;>
    simp only [Module.End.mul_apply, siteOp_single, modelE_single, eBasis, set2_apply_i, set2_apply_succ,
      update_set2_i, update_set2_succ, set2_set2, map_smul, map_sub, map_zero, smul_add, smul_sub, smul_zero,
      one_smul, matK, smul_smul, Bool.false_eq_true, ite_true, ite_false, zero_smul, add_zero,
      zero_add, reduceCtorEq] <;> module

/-- `e_i` commutes with `E ⊗ K + 1 ⊗ E` on the positions `i, i + 1`. -/
lemma modelE_comm_E2 (i : ℕ) :
    modelE q i * (siteOp i matE * siteOp (i + 1) (matK q) + siteOp (i + 1) matE) =
      (siteOp i matE * siteOp (i + 1) (matK q) + siteOp (i + 1) matE) * modelE q i := by
  refine two_site_comm q fun σ => ?_
  have hσ := set2_self σ i
  rcases e0 : σ i with _ | _ <;> rcases e1 : σ (i + 1) with _ | _ <;> rw [e0, e1] at hσ <;> rw [← hσ] <;>
    simp only [Module.End.mul_apply, LinearMap.add_apply, siteOp_single, modelE_single, eBasis, set2_apply_i,
      set2_apply_succ, update_set2_i, update_set2_succ, set2_set2, map_add, map_smul, map_sub, map_zero, smul_add,
      smul_sub, smul_zero, one_smul, matK, matKi, matE, matF, smul_smul, Bool.false_eq_true, ite_true, ite_false,
      zero_smul, add_zero, zero_add, reduceCtorEq, and_true, and_false, true_and, false_and, mul_one, mul_zero,
      one_mul, zero_mul] <;> (match_scalars <;> simp [Units.val_inv_eq_inv_val, q.ne_zero])

/-- `e_i` commutes with `F ⊗ 1 + K⁻¹ ⊗ F` on the positions `i, i + 1`. -/
lemma modelE_comm_F2 (i : ℕ) :
    modelE q i * (siteOp i matF + siteOp i (matKi q) * siteOp (i + 1) matF) =
      (siteOp i matF + siteOp i (matKi q) * siteOp (i + 1) matF) * modelE q i := by
  refine two_site_comm q fun σ => ?_
  have hσ := set2_self σ i
  rcases e0 : σ i with _ | _ <;> rcases e1 : σ (i + 1) with _ | _ <;> rw [e0, e1] at hσ <;> rw [← hσ] <;>
    simp only [Module.End.mul_apply, LinearMap.add_apply, siteOp_single, modelE_single, eBasis, set2_apply_i,
      set2_apply_succ, update_set2_i, update_set2_succ, set2_set2, map_add, map_smul, map_sub, map_zero, smul_add,
      smul_sub, smul_zero, one_smul, matK, matKi, matE, matF, smul_smul, Bool.false_eq_true, ite_true, ite_false,
      zero_smul, add_zero, zero_add, reduceCtorEq, and_true, and_false, true_and, false_and, mul_one, mul_zero,
      one_mul, zero_mul] <;> (match_scalars <;> simp [Units.val_inv_eq_inv_val, q.ne_zero])

/-- `e_i` commutes with `K⁻¹ ⊗ K⁻¹` on the positions `i, i + 1`. -/
lemma modelE_comm_KiKi (i : ℕ) :
    modelE q i * (siteOp i (matKi q) * siteOp (i + 1) (matKi q)) =
      (siteOp i (matKi q) * siteOp (i + 1) (matKi q)) * modelE q i := by
  refine two_site_comm q fun σ => ?_
  have hσ := set2_self σ i
  rcases e0 : σ i with _ | _ <;> rcases e1 : σ (i + 1) with _ | _ <;> rw [e0, e1] at hσ <;> rw [← hσ] <;>
    simp only [Module.End.mul_apply, LinearMap.add_apply, siteOp_single, modelE_single, eBasis, set2_apply_i,
      set2_apply_succ, update_set2_i, update_set2_succ, set2_set2, map_add, map_smul, map_sub, map_zero, smul_add,
      smul_sub, smul_zero, one_smul, matK, matKi, matE, matF, smul_smul, Bool.false_eq_true, ite_true, ite_false,
      zero_smul, add_zero, zero_add, reduceCtorEq, and_true, and_false, true_and, false_and, mul_one, mul_zero,
      one_mul, zero_mul] <;> (match_scalars <;> simp [Units.val_inv_eq_inv_val, q.ne_zero])

/-- `X` commutes with `e_i`. -/
def CommE (i : ℕ) (X : Module.End k (ModelSpace k)) : Prop := modelE q i * X = X * modelE q i

variable {q} in
lemma CommE.mul {i : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : CommE q i X) (hY : CommE q i Y) :
    CommE q i (X * Y) := by
  unfold CommE at *; rw [← mul_assoc, hX, mul_assoc, hY, mul_assoc]

variable {q} in
lemma CommE.add {i : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : CommE q i X) (hY : CommE q i Y) :
    CommE q i (X + Y) := by
  unfold CommE at *; rw [mul_add, add_mul, hX, hY]

lemma commE_one (i : ℕ) : CommE q i (1 : Module.End k (ModelSpace k)) := by simp [CommE]
lemma commE_zero (i : ℕ) : CommE q i (0 : Module.End k (ModelSpace k)) := by simp [CommE]

lemma commE_siteOp {i t : ℕ} (h1 : t ≠ i) (h2 : t ≠ i + 1) (M : Bool → Bool → k) : CommE q i (siteOp t M) :=
  modelE_comm_siteOp q h1 h2 M

/-- Below the position `i`, the operators `E, F, K, K⁻¹` commute with `e_i`. -/
lemma commE_low (i : ℕ) : ∀ m, m ≤ i →
    CommE q i (qE q m) ∧ CommE q i (qF q m) ∧ CommE q i (qK q m) ∧ CommE q i (qKi q m)
  | 0, _ => ⟨commE_zero q i, commE_zero q i, commE_one q i, commE_one q i⟩
  | m + 1, hm => by
    obtain ⟨hE, hF, hK, hKi⟩ := commE_low i m (by omega)
    have s : ∀ M, CommE q i (siteOp m M) := fun M => commE_siteOp q (by omega) (by omega) M
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qE]; exact (hE.mul (s (matK q))).add (s matE)
    · rw [qF]; exact hF.add (hKi.mul (s matF))
    · rw [qK]; exact hK.mul (s (matK q))
    · rw [qKi]; exact hKi.mul (s (matKi q))

/-- **`e_i` commutes with `E, F, K, K⁻¹` on the first `n ≥ i + 2` positions.** -/
lemma commE_high (i : ℕ) : ∀ n, i + 2 ≤ n →
    CommE q i (qE q n) ∧ CommE q i (qF q n) ∧ CommE q i (qK q n) ∧ CommE q i (qKi q n)
  | 0, h => by omega
  | n + 1, h => by
    rcases Nat.lt_or_ge (i + 2) (n + 1) with hlt | hge
    · obtain ⟨hE, hF, hK, hKi⟩ := commE_high i n (by omega)
      have s : ∀ M, CommE q i (siteOp n M) := fun M => commE_siteOp q (by omega) (by omega) M
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [qE]; exact (hE.mul (s (matK q))).add (s matE)
      · rw [qF]; exact hF.add (hKi.mul (s matF))
      · rw [qK]; exact hK.mul (s (matK q))
      · rw [qKi]; exact hKi.mul (s (matKi q))
    · obtain rfl : n = i + 1 := by omega
      obtain ⟨hE, hF, hK, hKi⟩ := commE_low q i i le_rfl
      have eE : qE q (i + 1 + 1) = qE q i * (siteOp i (matK q) * siteOp (i + 1) (matK q)) +
          (siteOp i matE * siteOp (i + 1) (matK q) + siteOp (i + 1) matE) := by
        simp only [qE, add_mul, mul_assoc, add_assoc]
      have eF : qF q (i + 1 + 1) = qF q i + qKi q i * (siteOp i matF + siteOp i (matKi q) * siteOp (i + 1) matF) := by
        simp only [qF, qKi, mul_add, mul_assoc, add_assoc]
      have eK : qK q (i + 1 + 1) = qK q i * (siteOp i (matK q) * siteOp (i + 1) (matK q)) := by
        simp only [qK, mul_assoc]
      have eKi : qKi q (i + 1 + 1) = qKi q i * (siteOp i (matKi q) * siteOp (i + 1) (matKi q)) := by
        simp only [qKi, mul_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eE]; exact (hE.mul (modelE_comm_KK q i)).add (modelE_comm_E2 q i)
      · rw [eF]; exact hF.add (hKi.mul (modelE_comm_F2 q i))
      · rw [eK]; exact hK.mul (modelE_comm_KK q i)
      · rw [eKi]; exact hKi.mul (modelE_comm_KiKi q i)

/-- **The Temperley–Lieb elements on `n` strands commute with `E` and `F` on the first `n` positions.** -/
theorem mem_CSub_comm_qE_qF {n : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (n - 1)) :
    Z * qE q n = qE q n * Z ∧ Z * qF q n = qF q n * Z := by
  have hle : CSub q (n - 1) ≤ Subalgebra.centralizer k {qE q n, qF q n} := by
    unfold CSub tlSub
    refine Algebra.adjoin_le ?_
    rintro x ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro g (rfl | rfl)
    · exact ((commE_high q j n (by omega)).1).symm
    · exact ((commE_high q j n (by omega)).2.1).symm
  have h := (Subalgebra.mem_centralizer_iff k).mp (hle hZ)
  exact ⟨(h _ (by simp)).symm, (h _ (by simp)).symm⟩

/-! ### The trace on the window -/

/-- `X` maps the window `N` to itself. -/
def Pres (N : ℕ) (X : Module.End k (ModelSpace k)) : Prop := ∀ v ∈ Win k N, X v ∈ Win k N

variable {q} in
lemma Pres.mul {N : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : Pres N X) (hY : Pres N Y) : Pres N (X * Y) :=
  fun v hv => hX _ (hY v hv)

variable {q} in
lemma Pres.add {N : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : Pres N X) (hY : Pres N Y) : Pres N (X + Y) :=
  fun v hv => Submodule.add_mem _ (hX v hv) (hY v hv)

lemma pres_one (N : ℕ) : Pres N (1 : Module.End k (ModelSpace k)) := fun v hv => hv
lemma pres_zero (N : ℕ) : Pres N (0 : Module.End k (ModelSpace k)) := fun v _ => Submodule.zero_mem _

lemma update_mem_tailZero {N t : ℕ} (ht : t < N) {σ : ℕ → Bool} (h : σ ∈ tailZero N) (b : Bool) :
    Function.update σ t b ∈ tailZero N := fun j hj => by
  rw [Function.update_of_ne (by omega)]; exact h j hj

lemma pres_siteOp {N t : ℕ} (ht : t < N) (M : Bool → Bool → k) : Pres N (siteOp t M) := by
  intro v hv
  have hv' : v ∈ Submodule.span k ((fun σ => single σ (1 : k)) '' tailZero N) := by
    rw [Win, Finsupp.supported_eq_span_single] at hv; exact hv
  clear hv
  induction hv' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, hσ, rfl⟩ := hx
    rw [siteOp_single, one_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (single_mem_Win (update_mem_tailZero ht hσ _) _))
      (Submodule.smul_mem _ _ (single_mem_Win (update_mem_tailZero ht hσ _) _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma pres_q {N : ℕ} (n : ℕ) (hn : n ≤ N) :
    Pres N (qE q n) ∧ Pres N (qF q n) ∧ Pres N (qK q n) ∧ Pres N (qKi q n) := by
  induction n with
  | zero => exact ⟨pres_zero N, pres_zero N, pres_one N, pres_one N⟩
  | succ n ih =>
    obtain ⟨hE, hF, hK, hKi⟩ := ih (by omega)
    have s : ∀ M : Bool → Bool → k, Pres N (siteOp n M) := fun M => pres_siteOp (by omega) M
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qE]; exact (hE.mul (s (matK q))).add (s matE)
    · rw [qF]; exact hF.add (hKi.mul (s matF))
    · rw [qK]; exact hK.mul (s (matK q))
    · rw [qKi]; exact hKi.mul (s (matKi q))

/-- **The trace on the window `n`.** -/
noncomputable def wTrace (n : ℕ) (X : Module.End k (ModelSpace k)) : k := ∑ σ ∈ winSet n, X (single σ 1) σ

lemma wTrace_mul_comm {n : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : Pres n X) (hY : Pres n Y) :
    wTrace n (X * Y) = wTrace n (Y * X) := by
  classical
  have e : ∀ {A B : Module.End k (ModelSpace k)}, Pres n B → wTrace n (A * B) =
      ∑ σ ∈ winSet n, ∑ ρ ∈ winSet n, B (single σ 1) ρ * A (single ρ 1) σ := fun {A B} hB => by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Module.End.mul_apply, apply_eq_sum_winSet (hB _ (single_mem_Win (mem_winSet.mp hσ) 1))]
  rw [e hY, e hX, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => mul_comm _ _

lemma wTrace_sub (n : ℕ) (X Y : Module.End k (ModelSpace k)) : wTrace n (X - Y) = wTrace n X - wTrace n Y := by
  simp only [wTrace, LinearMap.sub_apply, Finsupp.sub_apply, Finset.sum_sub_distrib]

lemma wTrace_smul (n : ℕ) (c : k) (X : Module.End k (ModelSpace k)) : wTrace n (c • X) = c * wTrace n X := by
  simp only [wTrace, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **`K - K⁻¹` has trace zero against every Temperley–Lieb element** on the window. -/
theorem wTrace_qK_sub_qKi {n : ℕ} (hn : 1 ≤ n) {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (n - 1)) :
    wTrace n ((qK q n - qKi q n) * Z) = 0 := by
  obtain ⟨hE, hF, -, -⟩ := pres_q q n le_rfl
  have hZp : Pres n Z := preserves_of_mem q (by omega) hZ
  obtain ⟨cE, cF⟩ := mem_CSub_comm_qE_qF q hZ
  have key : wTrace n (qF q n * qE q n * Z) = wTrace n (qE q n * qF q n * Z) := by
    calc wTrace n (qF q n * qE q n * Z) = wTrace n (qF q n * (qE q n * Z)) := by rw [mul_assoc]
      _ = wTrace n (qE q n * Z * qF q n) := wTrace_mul_comm hF (hE.mul hZp)
      _ = wTrace n (qE q n * qF q n * Z) := by rw [mul_assoc, cF, ← mul_assoc]
  rw [← qE_qF_comm, smul_mul_assoc, wTrace_smul, sub_mul (qE q n * qF q n) (qF q n * qE q n) Z, wTrace_sub, key,
    sub_self, mul_zero]

/-! ### The two weighted traces agree on Temperley–Lieb elements -/

/-- The eigenvalue of `K` on the first `n` positions of a sequence. -/
noncomputable def kWt (n : ℕ) (σ : ℕ → Bool) : k := ∏ t ∈ Finset.range n, (if σ t then (q : k) else ((q⁻¹ : kˣ) : k))

/-- The eigenvalue of `K⁻¹`. -/
noncomputable def kiWt (n : ℕ) (σ : ℕ → Bool) : k := ∏ t ∈ Finset.range n, (if σ t then ((q⁻¹ : kˣ) : k) else (q : k))

lemma siteOp_diag_single (t : ℕ) (a b : k) (σ : ℕ → Bool) :
    siteOp t (fun x y => if x = y then (if x then a else b) else 0) (single σ 1) =
      (if σ t then a else b) • single σ 1 := by
  have e : Function.update σ t (σ t) = σ := Function.update_eq_self t σ
  rw [siteOp_single, one_smul]
  cases h : σ t <;> rw [h] at e <;> simp [e]

lemma qK_single (n : ℕ) (σ : ℕ → Bool) : qK q n (single σ 1) = kWt q n σ • single σ 1 := by
  induction n with
  | zero => simp [qK, kWt]
  | succ n ih =>
    rw [qK, Module.End.mul_apply, show siteOp n (matK q) = siteOp n (fun x y => if x = y then
      (if x then (q : k) else ((q⁻¹ : kˣ) : k)) else 0) from rfl, siteOp_diag_single, map_smul, ih, smul_smul, kWt,
      kWt, Finset.prod_range_succ, mul_comm]

lemma qKi_single (n : ℕ) (σ : ℕ → Bool) : qKi q n (single σ 1) = kiWt q n σ • single σ 1 := by
  induction n with
  | zero => simp [qKi, kiWt]
  | succ n ih =>
    rw [qKi, Module.End.mul_apply, show siteOp n (matKi q) = siteOp n (fun x y => if x = y then
      (if x then ((q⁻¹ : kˣ) : k) else (q : k)) else 0) from rfl, siteOp_diag_single, map_smul, ih, smul_smul, kiWt,
      kiWt, Finset.prod_range_succ, mul_comm]

lemma qK_apply (n : ℕ) (v : ModelSpace k) (σ : ℕ → Bool) : qK q n v σ = kWt q n σ * v σ := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, mul_add]
  | single τ c =>
    rw [show single τ c = c • single τ (1 : k) by simp, map_smul, qK_single, smul_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases h : τ = σ
    · subst h; simp; ring
    · simp [Finsupp.single_apply, h]

lemma qKi_apply (n : ℕ) (v : ModelSpace k) (σ : ℕ → Bool) : qKi q n v σ = kiWt q n σ * v σ := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, mul_add]
  | single τ c =>
    rw [show single τ c = c • single τ (1 : k) by simp, map_smul, qKi_single, smul_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases h : τ = σ
    · subst h; simp; ring
    · simp [Finsupp.single_apply, h]

/-- The weight of a sequence for the closure on the left: `-q⁻¹` for a bit `1`, `-q` for a bit `0`. -/
noncomputable def seqWtL (n : ℕ) (σ : ℕ → Bool) : k :=
  ∏ t ∈ Finset.range n, (if σ t then -((q⁻¹ : kˣ) : k) else -(q : k))

lemma seqWt_eq_kWt (n : ℕ) (σ : ℕ → Bool) : seqWt q n σ = (-1) ^ n * kWt q n σ := by
  rw [seqWt, kWt, show ((-1 : k) ^ n) = ∏ _t ∈ Finset.range n, (-1 : k) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> ring

lemma seqWtL_eq_kiWt (n : ℕ) (σ : ℕ → Bool) : seqWtL q n σ = (-1) ^ n * kiWt q n σ := by
  rw [seqWtL, kiWt, show ((-1 : k) ^ n) = ∏ _t ∈ Finset.range n, (-1 : k) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- **The weighted trace with the weights of the left closure** agrees with `wtr` on the Temperley–Lieb elements. -/
theorem wtr_eq_sum_seqWtL {n : ℕ} (hn : 1 ≤ n) {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (n - 1)) :
    wtr q n Z = ∑ σ ∈ winSet n, seqWtL q n σ * Z (single σ 1) σ := by
  have h0 := wTrace_qK_sub_qKi q hn hZ
  rw [sub_mul (qK q n) (qKi q n) Z, wTrace_sub, sub_eq_zero] at h0
  simp only [wTrace, Module.End.mul_apply, qK_apply, qKi_apply] at h0
  rw [wtr]
  simp only [seqWt_eq_kWt, seqWtL_eq_kiWt, mul_assoc, ← Finset.mul_sum, h0]

end Lightlike.TemperleyLieb
