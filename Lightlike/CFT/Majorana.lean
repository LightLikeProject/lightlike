import Lightlike.CFT.BcSystem

/-!
# The free Majorana fermion: the Virasoro relations with `c = 1/2`

The Neveu–Schwarz Majorana fermion has the modes `ψ_r`, `r ∈ ℤ + ½`, with `{ψ_r, ψ_s} = δ_{r+s,0}`; here `majPsi j` is
`ψ_{j+½}`, `j ∈ ℤ`. Its Fock module is the fermionic Fock module on the finite sets of natural numbers (`carCre`,
`carAnn`), `k ↦ ψ_{-(k+½)}|0⟩`, with `ψ_r|0⟩ = 0` for `r > 0`. Over a field of characteristic zero:

* `{ψ_{i+½}, ψ_{j+½}} = δ_{i+j+1,0}` (`majPsi_anticomm`);
* the generators `L_m = ½ Σ_r (r + m/2) :ψ_{m-r} ψ_r:` (`majL`) satisfy `[L_m, ψ_r] = -(r + m/2) ψ_{m+r}`
  (`majL_comm_majPsi`) and **the Virasoro relations with central charge `c = 1/2`** on the whole Fock module, for all
  `m, n ∈ ℤ` (`majL_isVirasoroRel`), so the Fock module is a Virasoro module with `C ↦ 1/2` (`majRep`).

The proof is the one of the free boson and the bc system: the defect `[L_m, L_n] - (m - n) L_{m+n}` commutes with every
mode, hence is a scalar; the grading by twice the level kills it off the diagonal, and on the vacuum it is
`½ Σ_{-m ≤ j ≤ -1} ((j + ½)² - m²/4) = (m³ - m)/24`. The comparison of the conventions with the cited sources
(Ginsparg, arXiv:hep-th/9108028; Di Francesco–Mathieu–Sénéchal, chapter "The Operator Formalism") at their locations
is pending.
-/

open Finsupp

namespace Lightlike.CFT

section maj

variable {K : Type*} [Field K]

variable (K) in
/-- **The modes `ψ_{j+½}` of the Neveu–Schwarz Majorana fermion**: for `j ≤ -1` the creation operator of the mode
`ψ_{j+½}` (label `-1 - j`), for `j ≥ 0` the annihilation operator of the label `j`. -/
noncomputable def majPsi (j : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  if j ≤ -1 then carCre K (-1 - j).toNat else carAnn K j.toNat

/-- **`{ψ_{i+½}, ψ_{j+½}} = δ_{i+j+1,0}`.** -/
theorem majPsi_anticomm (i j : ℤ) :
    majPsi K i ∘ₗ majPsi K j + majPsi K j ∘ₗ majPsi K i = (if i + j + 1 = 0 then (1 : K) else 0) • LinearMap.id := by
  unfold majPsi
  by_cases hi : i ≤ -1 <;> by_cases hj : j ≤ -1
  · rw [ite_eq_left hi, ite_eq_left hj, carCre_cre, ite_eq_right (by omega), zero_smul]
  · rw [ite_eq_left hi, ite_eq_right hj, carCre_ann]
    by_cases h : i + j + 1 = 0
    · rw [ite_eq_left (by omega), ite_eq_left h, one_smul]
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  · rw [ite_eq_right hi, ite_eq_left hj, add_comm, carCre_ann]
    by_cases h : i + j + 1 = 0
    · rw [ite_eq_left (by omega), ite_eq_left h, one_smul]
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  · rw [ite_eq_right hi, ite_eq_right hj, carAnn_ann, ite_eq_right (by omega), zero_smul]

variable (K) in
/-- **The normal-ordered product** `:ψ_{a+½} ψ_{b+½}:`: `-ψ_{b+½} ψ_{a+½}` when the first annihilates and the second
creates, else the product. -/
noncomputable def majNord (a b : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  if 0 ≤ a ∧ b ≤ -1 then -(majPsi K b ∘ₗ majPsi K a) else majPsi K a ∘ₗ majPsi K b

lemma majNord_eq (a b : ℤ) :
    majNord K a b = majPsi K a ∘ₗ majPsi K b - (if 0 ≤ a ∧ b ≤ -1 ∧ a + b + 1 = 0 then (1 : K) else 0) • LinearMap.id := by
  unfold majNord
  by_cases h : 0 ≤ a ∧ b ≤ -1
  · rw [ite_eq_left h]
    have e : (if 0 ≤ a ∧ b ≤ -1 ∧ a + b + 1 = 0 then (1 : K) else 0) = if a + b + 1 = 0 then 1 else 0 := by
      by_cases hz : a + b + 1 = 0 <;> simp [hz, h.1, h.2]
    rw [e, ← majPsi_anticomm]; abel
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), zero_smul]
    exact (sub_zero (majPsi K a ∘ₗ majPsi K b)).symm

/-- `[:ψ_{a+½} ψ_{b+½}:, ψ_{k+½}] = δ_{b+k+1,0} ψ_{a+½} - δ_{a+k+1,0} ψ_{b+½}`. -/
lemma majNord_comm (a b k : ℤ) (x : Finset ℕ →₀ K) :
    majNord K a b (majPsi K k x) - majPsi K k (majNord K a b x) =
      (if b + k + 1 = 0 then (1 : K) else 0) • majPsi K a x - (if a + k + 1 = 0 then (1 : K) else 0) • majPsi K b x := by
  have h1 := congrArg (fun f => majPsi K a (f x)) (majPsi_anticomm (K := K) b k)
  have h2 := congrArg (fun f => f (majPsi K b x)) (majPsi_anticomm (K := K) a k)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    map_smul] at h1 h2
  simp only [majNord_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul]
  linear_combination (norm := module) h1 - h2

/-! ### The grading by twice the level -/

/-- Twice the level of a state: the mode `ψ_{-(k+½)}` has level `k + ½`. -/
def majDeg (S : Finset ℕ) : ℕ := ∑ x ∈ S, (2 * x + 1)

variable (K) in
/-- The vectors of doubled level `d ∈ ℤ`. -/
noncomputable def majDegSub (d : ℤ) : Submodule K (Finset ℕ →₀ K) :=
  Finsupp.supported K K {S : Finset ℕ | (majDeg S : ℤ) = d}

lemma single_mem_majDegSub {S : Finset ℕ} {d : ℤ} (h : (majDeg S : ℤ) = d) : single S (1 : K) ∈ majDegSub K d :=
  Finsupp.single_mem_supported K _ h

lemma map_mem_majDegSub {f : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K)} {d e : ℤ}
    (hf : ∀ S : Finset ℕ, (majDeg S : ℤ) = d → f (single S 1) ∈ majDegSub K e) {X : Finset ℕ →₀ K}
    (hX : X ∈ majDegSub K d) : f X ∈ majDegSub K e := by
  rw [majDegSub, Finsupp.supported_eq_span_single] at hX
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact hf s hs
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

lemma majPsi_mem_majDegSub (j : ℤ) {d e : ℤ} (he : e = d - (2 * j + 1)) {X : Finset ℕ →₀ K}
    (hX : X ∈ majDegSub K d) : majPsi K j X ∈ majDegSub K e := by
  refine map_mem_majDegSub (fun S hS => ?_) hX
  unfold majPsi
  split_ifs with hj
  · rw [carCre_single]
    split_ifs with h
    · exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (single_mem_majDegSub ?_)
      rw [majDeg, Finset.sum_insert h, ← majDeg]; push_cast; omega
  · rw [carAnn_single]
    split_ifs with h
    · refine Submodule.smul_mem _ _ (single_mem_majDegSub ?_)
      have := Finset.sum_erase_add S (fun x => 2 * x + 1) h
      rw [majDeg] at hS; unfold majDeg; omega
    · exact Submodule.zero_mem _

lemma majNord_mem_majDegSub (a b : ℤ) {d e : ℤ} (he : e = d - 2 * (a + b + 1)) {X : Finset ℕ →₀ K}
    (hX : X ∈ majDegSub K d) : majNord K a b X ∈ majDegSub K e := by
  unfold majNord
  split_ifs
  · rw [LinearMap.neg_apply, LinearMap.comp_apply]
    exact Submodule.neg_mem _ (majPsi_mem_majDegSub b (by omega) (majPsi_mem_majDegSub a rfl hX))
  · rw [LinearMap.comp_apply]; exact majPsi_mem_majDegSub a (by omega) (majPsi_mem_majDegSub b rfl hX)

lemma deg_of_mem_majDegSub {X : Finset ℕ →₀ K} {d : ℤ} (hX : X ∈ majDegSub K d) {t : Finset ℕ}
    (ht : t ∈ X.support) : (majDeg t : ℤ) = d :=
  (Finsupp.mem_supported K _).mp hX ht

lemma le_majDeg_of_mem {x : ℕ} {S : Finset ℕ} (h : x ∈ S) : 2 * x + 1 ≤ majDeg S :=
  Finset.single_le_sum (f := fun x => 2 * x + 1) (fun _ _ => Nat.zero_le _) h

lemma majPsi_single_eq_zero {j : ℤ} {S : Finset ℕ} (h : (majDeg S : ℤ) < 2 * j + 1) :
    majPsi K j (single S 1) = 0 := by
  unfold majPsi
  rw [ite_eq_right (by omega)]
  exact carAnn_single_notMem fun hx => by have := le_majDeg_of_mem hx; omega

/-- The terms of the normal-ordered sum outside the window vanish on the state `S`. -/
lemma majNord_single_eq_zero {m j : ℤ} {S : Finset ℕ} (hj : (majDeg S : ℤ) + m.natAbs + 1 < |j|) :
    majNord K (m - 1 - j) j (single S 1) = 0 := by
  unfold majNord
  split_ifs with h
  · rw [LinearMap.neg_apply, LinearMap.comp_apply,
      majPsi_single_eq_zero (by rcases abs_cases j with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), map_zero, neg_zero]
  · rw [LinearMap.comp_apply, majPsi_single_eq_zero (by rcases abs_cases j with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
      map_zero]

/-! ### The Virasoro generators -/

variable (K) in
/-- The normal-ordered sum `½ Σ_{|j| ≤ B} (j + ½ + m/2) :ψ_{m-1-j+½} ψ_{j+½}:` over a window. -/
noncomputable def majLs (m : ℤ) (B : ℕ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  ∑ j ∈ Finset.Icc (-(B : ℤ)) B, ((1 / 2 : K) * ((j : K) + 1 / 2 + (m : K) / 2)) • majNord K (m - 1 - j) j

variable (K) in
/-- **The Virasoro generators of the Majorana fermion** `L_m = ½ Σ_r (r + m/2) :ψ_{m-r} ψ_r:` (`r = j + ½`); on a state
of doubled level `d` only the terms with `|j| ≤ d + |m| + 1` contribute. -/
noncomputable def majL (m : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  Finsupp.linearCombination K fun S => majLs K m (majDeg S + m.natAbs + 1) (single S 1)

lemma majLs_single_eq {m : ℤ} {S : Finset ℕ} {B B' : ℕ} (hB : majDeg S + m.natAbs + 1 ≤ B) (hB' : B ≤ B') :
    majLs K m B' (single S 1) = majLs K m B (single S 1) := by
  unfold majLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  symm
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rw [majNord_single_eq_zero (by rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), smul_zero]

lemma majL_single (m : ℤ) (S : Finset ℕ) :
    majL K m (single S 1) = majLs K m (majDeg S + m.natAbs + 1) (single S 1) := by
  simp [majL]

lemma majL_eq_majLs {m : ℤ} {B : ℕ} {X : Finset ℕ →₀ K} (hX : ∀ t ∈ X.support, majDeg t + m.natAbs + 1 ≤ B) :
    majL K m X = majLs K m B X := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  conv_rhs => rw [← Finsupp.sum_single X]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← smul_single_one t (X t), map_smul, map_smul, majL_single]
  rcases le_total (majDeg t + m.natAbs + 1) B with h | h
  · rw [majLs_single_eq (B := majDeg t + m.natAbs + 1) (B' := B) le_rfl h]
  · rw [majLs_single_eq (B := B) (B' := majDeg t + m.natAbs + 1) (hX t ht) h]

lemma support_majPsi (k : ℤ) (S : Finset ℕ) :
    ∀ t ∈ (majPsi K k (single S 1)).support, majDeg t ≤ majDeg S + 2 * k.natAbs + 1 := fun t ht => by
  have := deg_of_mem_majDegSub (majPsi_mem_majDegSub k rfl (single_mem_majDegSub (K := K) rfl)) ht; omega

variable [CharZero K]

lemma majLs_comm (m k : ℤ) {B : ℕ} (h1 : (-1 - k).natAbs ≤ B) (h2 : (m + k).natAbs ≤ B) (x : Finset ℕ →₀ K) :
    majLs K m B (majPsi K k x) - majPsi K k (majLs K m B x) =
      (-((k : K) + 1 / 2 + (m : K) / 2)) • majPsi K (m + k) x := by
  unfold majLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun j _ => by rw [← smul_sub, majNord_comm, smul_sub, smul_smul, smul_smul],
    Finset.sum_sub_distrib, Finset.sum_eq_single (-1 - k), Finset.sum_eq_single (m + k)]
  · rw [ite_eq_left (by ring), ite_eq_left (by ring), mul_one, mul_one, show m - 1 - (-1 - k) = m + k by ring,
      ← sub_smul]
    congr 1; push_cast; ring
  · intro j _ hj; rw [ite_eq_right (by intro e; apply hj; omega), mul_zero, zero_smul]
  · intro hn; exfalso; apply hn; simp only [Finset.mem_Icc]; omega
  · intro j _ hj; rw [ite_eq_right (by intro e; apply hj; omega), mul_zero, zero_smul]
  · intro hn; exfalso; apply hn; simp only [Finset.mem_Icc]; omega

/-- **`[L_m, ψ_r] = -(r + m/2) ψ_{m+r}`** (`r = k + ½`). -/
theorem majL_comm_majPsi (m k : ℤ) :
    majL K m ∘ₗ majPsi K k - majPsi K k ∘ₗ majL K m = (-((k : K) + 1 / 2 + (m : K) / 2)) • majPsi K (m + k) := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  congr 1
  set B := majDeg S + 2 * k.natAbs + 1 + m.natAbs + 1 + (-1 - k).natAbs + (m + k).natAbs
  rw [majL_eq_majLs (B := B) (fun t ht => by have := support_majPsi (K := K) k S t ht; omega),
    majL_eq_majLs (B := B) (X := single S 1) (fun t ht => by
      have := Finsupp.support_single_subset ht; rw [Finset.mem_singleton] at this; subst this; omega)]
  exact majLs_comm m k (by omega) (by omega) _

lemma majL_majPsi_apply (m k : ℤ) (x : Finset ℕ →₀ K) :
    majL K m (majPsi K k x) = majPsi K k (majL K m x) + (-((k : K) + 1 / 2 + (m : K) / 2)) • majPsi K (m + k) x := by
  have := congrArg (fun f => f x) (majL_comm_majPsi (K := K) m k)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [← this]; abel

/-! ### The defect is a scalar -/

variable (K) in
/-- The defect `[L_m, L_n] - (m - n) L_{m+n}` of the Majorana generators. -/
noncomputable def majVirDefect (m n : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  majL K m ∘ₗ majL K n - majL K n ∘ₗ majL K m - ((m - n : ℤ) : K) • majL K (m + n)

lemma majVirDefect_majPsi (m n k : ℤ) (x : Finset ℕ →₀ K) :
    majVirDefect K m n (majPsi K k x) = majPsi K k (majVirDefect K m n x) := by
  simp only [majVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, majL_majPsi_apply,
    map_add, map_smul, map_sub]
  rw [show n + (m + k) = m + n + k by ring, show m + (n + k) = m + n + k by ring]
  push_cast
  module

omit [CharZero K] in
lemma carCre_eq_majPsi (x : ℕ) : carCre K x = majPsi K (-1 - x) := by
  unfold majPsi; rw [ite_eq_left (by omega)]; congr 1; omega

omit [CharZero K] in
lemma carAnn_eq_majPsi (x : ℕ) : carAnn K x = majPsi K x := by
  unfold majPsi; rw [ite_eq_right (by omega)]; congr 1

/-- **The defect is a scalar.** -/
lemma majVirDefect_eq (m n : ℤ) :
    majVirDefect K m n = (majVirDefect K m n (carVac (K := K)) ∅) • LinearMap.id := by
  refine car_eq_smul_of_comm (fun x X => by rw [carCre_eq_majPsi, majVirDefect_majPsi]) ?_
  refine car_eq_smul_vac_of_ann fun x => ?_
  rw [carAnn_eq_majPsi, ← majVirDefect_majPsi, ← carAnn_eq_majPsi, carAnn_vac, map_zero]

omit [CharZero K] in
lemma majL_mem_majDegSub (m : ℤ) {d e : ℤ} (he : e = d - 2 * m) {X : Finset ℕ →₀ K}
    (hX : X ∈ majDegSub K d) : majL K m X ∈ majDegSub K e := by
  refine map_mem_majDegSub (fun S hS => ?_) hX
  rw [majL_single, majLs, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (majNord_mem_majDegSub _ j (by omega) (single_mem_majDegSub hS))

omit [CharZero K] in
lemma majDeg_empty : majDeg ∅ = 0 := by simp [majDeg]

omit [CharZero K] in
/-- **Off the diagonal the scalar vanishes.** -/
lemma majVirDefect_vac_of_ne {m n : ℤ} (hmn : m + n ≠ 0) : majVirDefect K m n (carVac (K := K)) ∅ = 0 := by
  have hv : carVac (K := K) ∈ majDegSub K 0 := single_mem_majDegSub (by rw [majDeg_empty]; rfl)
  have hD : majVirDefect K m n (carVac (K := K)) ∈ majDegSub K (-2 * (m + n)) := by
    simp only [majVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
    · exact majL_mem_majDegSub m (by ring) (majL_mem_majDegSub n rfl hv)
    · exact majL_mem_majDegSub n (by ring) (majL_mem_majDegSub m rfl hv)
    · exact majL_mem_majDegSub (m + n) (by ring) hv
  by_contra h
  have := deg_of_mem_majDegSub hD (Finsupp.mem_support_iff.mpr h)
  rw [majDeg_empty] at this
  omega

/-! ### The vacuum -/

omit [CharZero K] in
lemma majPsi_vac {j : ℤ} (hj : 0 ≤ j) : majPsi K j (carVac (K := K)) = 0 := by
  unfold majPsi; rw [ite_eq_right (by omega)]; exact carAnn_vac _

omit [CharZero K] in
/-- `L_m |0⟩ = 0` for `m ≥ 0`. -/
lemma majL_vac {m : ℤ} (hm : 0 ≤ m) : majL K m (carVac (K := K)) = 0 := by
  rw [carVac, majL_single, majLs, LinearMap.sum_apply, Finset.sum_eq_zero]
  intro j _
  rw [LinearMap.smul_apply, ← carVac]
  unfold majNord
  split_ifs with h
  · rw [LinearMap.neg_apply, LinearMap.comp_apply, majPsi_vac h.1, map_zero, neg_zero, smul_zero]
  · rw [LinearMap.comp_apply, majPsi_vac (by omega), map_zero, smul_zero]

omit [CharZero K] in
lemma majPsi_majPsi_vac_coeff (k : ℤ) :
    majPsi K k (majPsi K (-1 - k) (carVac (K := K))) ∅ = if 0 ≤ k then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk]
    unfold majPsi
    rw [ite_eq_right (show ¬k ≤ -1 by omega), ite_eq_left (show -1 - k ≤ -1 by omega), carVac, carCre_single, ite_eq_right (Finset.notMem_empty _),
      map_smul, carAnn_single, show (-1 - (-1 - k)).toNat = k.toNat by omega, insert_empty_eq,
      ite_eq_left (Finset.mem_singleton_self _), Finset.erase_singleton]
    simp [carSign, Finset.filter_singleton]
  · rw [ite_eq_right hk, majPsi_vac (by omega), map_zero, Finsupp.coe_zero, Pi.zero_apply]

omit [CharZero K] in
lemma majPsi_majPsi_vac_coeff' (k : ℤ) :
    majPsi K (-1 - k) (majPsi K k (carVac (K := K))) ∅ = if k ≤ -1 then 1 else 0 := by
  have h := majPsi_majPsi_vac_coeff (K := K) (-1 - k)
  rw [show -1 - (-1 - k) = k by ring] at h
  rw [h]
  by_cases hk : k ≤ -1
  · rw [ite_eq_left (by omega), ite_eq_left hk]
  · rw [ite_eq_right (by omega), ite_eq_right hk]

/-- The vacuum coefficient of `L_m :ψ_{-m-1-j+½} ψ_{j+½}: |0⟩`, `m ≥ 1`, term by term. -/
lemma majL_nord_vac_coeff {m : ℤ} (hm : 1 ≤ m) (j : ℤ) :
    majL K m (majNord K (-m - 1 - j) j (carVac (K := K))) ∅ =
      ((j : K) + 1 / 2 + (m : K) / 2) * (if -m ≤ j ∧ j ≤ -1 then 1 else 0) := by
  unfold majNord
  by_cases h : 0 ≤ -m - 1 - j ∧ j ≤ -1
  · rw [ite_eq_left h, LinearMap.neg_apply, LinearMap.comp_apply, majPsi_vac h.1, map_zero, neg_zero, map_zero,
      ite_eq_right (by omega), mul_zero]
    rfl
  · rw [ite_eq_right h, LinearMap.comp_apply, majL_majPsi_apply, majL_majPsi_apply, majL_vac (by omega), map_zero,
      zero_add, map_smul, show m + j = -1 - (-m - 1 - j) by ring, show m + (-m - 1 - j) = -1 - j by ring]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, majPsi_majPsi_vac_coeff,
      majPsi_majPsi_vac_coeff']
    rw [ite_eq_right (show ¬0 ≤ -m - 1 - j by omega)]
    by_cases h2 : j ≤ -1
    · rw [ite_eq_left h2, ite_eq_left (show -m ≤ j ∧ j ≤ -1 from ⟨by omega, h2⟩)]; push_cast; ring
    · rw [ite_eq_right h2, ite_eq_right (show ¬(-m ≤ j ∧ j ≤ -1) from fun h' => h2 h'.2)]; ring

/-- `Σ_{-m ≤ j ≤ -1} 1 = m`, `Σ j = -m(m + 1)/2`, `Σ j² = m(m + 1)(2m + 1)/6`. -/
lemma sum_Icc_neg_powers (m : ℕ) :
    ∑ _j ∈ Finset.Icc (-(m : ℤ)) (-1), (1 : K) = m ∧
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (-1), (j : K) = -(m : K) * (m + 1) / 2 ∧
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (-1), (j : K) ^ 2 = (m : K) * (m + 1) * (2 * m + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1) = insert (-((m : ℤ) + 1)) (Finset.Icc (-(m : ℤ)) (-1)) := by
      ext; simp; omega
    have hn : -((m : ℤ) + 1) ∉ Finset.Icc (-(m : ℤ)) (-1) := by simp
    rw [hs, Finset.sum_insert hn, Finset.sum_insert hn, Finset.sum_insert hn, ih.1, ih.2.1, ih.2.2]
    push_cast
    refine ⟨by ring, by field_simp; ring, by field_simp; ring⟩

/-- **The diagonal scalar**: `[L_m, L₋ₘ] - 2m L₀ = (m³ - m)/24` on the vacuum, `m > 0`. -/
lemma majVirDefect_vac_diag (m : ℕ+) :
    majVirDefect K m (-(m : ℤ)) (carVac (K := K)) ∅ = (1 / 2) * (((m : K) ^ 3 - m) / 12) := by
  have hm : (1 : ℤ) ≤ m := by have := m.pos; omega
  simp only [majVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, majL_vac (by omega : (0 : ℤ) ≤ m),
    map_zero, show (m : ℤ) + -(m : ℤ) = 0 by ring, majL_vac (le_refl (0 : ℤ)), smul_zero]
  rw [carVac, majL_single, majLs, LinearMap.sum_apply, map_sum, ← carVac]
  simp only [Finsupp.finsetSum_apply, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, majL_nord_vac_coeff hm, sub_zero]
  have e : ∀ j ∈ Finset.Icc (-((majDeg ∅ + (-(m : ℤ)).natAbs + 1 : ℕ) : ℤ)) ((majDeg ∅ + (-(m : ℤ)).natAbs + 1 : ℕ) : ℤ),
      (1 / 2 : K) * ((j : K) + 1 / 2 + ((-(m : ℤ) : ℤ) : K) / 2) *
          (((j : K) + 1 / 2 + ((m : ℤ) : K) / 2) * (if -(m : ℤ) ≤ j ∧ j ≤ -1 then 1 else 0)) =
        if j ∈ Finset.Icc (-(m : ℤ)) (-1) then
          (1 / 2 : K) * ((j : K) ^ 2 + j + 1 / 4 - (m : K) ^ 2 / 4) else 0 := by
    intro j _
    by_cases h : -(m : ℤ) ≤ j ∧ j ≤ -1
    · rw [ite_eq_left h, ite_eq_left (by simp; omega)]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (by simp; omega), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (fun j hj => by simp [majDeg_empty] at hj ⊢; omega), ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  obtain ⟨s0, s1, s2⟩ := sum_Icc_neg_powers (K := K) m
  rw [show ∑ j ∈ Finset.Icc (-(m : ℤ)) (-1), (1 / 4 : K) = (∑ _j ∈ Finset.Icc (-(m : ℤ)) (-1), (1 : K)) * (1 / 4) by
      rw [Finset.sum_mul]; simp only [one_mul],
    show ∑ j ∈ Finset.Icc (-(m : ℤ)) (-1), (m : K) ^ 2 / 4 =
      (∑ _j ∈ Finset.Icc (-(m : ℤ)) (-1), (1 : K)) * ((m : K) ^ 2 / 4) by rw [Finset.sum_mul]; simp only [one_mul],
    s0, s1, s2]
  ring

/-- **The Majorana fermion has central charge `c = 1/2`**: on its whole Fock module, for all `m, n ∈ ℤ`,
`[L_m, L_n] = (m - n) L_{m+n} + (m³ - m)/24 · δ_{m+n,0}`. -/
theorem majL_isVirasoroRel : IsVirasoroRel (majL K) (1 / 2) := by
  intro m n
  have h := majVirDefect_eq (K := K) m n
  have hc : majVirDefect K m n (carVac (K := K)) ∅ =
      if m + n = 0 then (1 / 2) * (((m : K) ^ 3 - m) / 12) else 0 := by
    split_ifs with hmn
    · obtain rfl : n = -m := by omega
      rcases int_trichotomy_pnat m with ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩
      · have e := majVirDefect_vac_diag (K := K) a
        simp only [majVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, neg_neg, show -(a : ℤ) + a = 0 by ring,
          show (a : ℤ) + -(a : ℤ) = 0 by ring] at e ⊢
        push_cast at e ⊢
        linear_combination -e
      · simp [majVirDefect]
      · rw [majVirDefect_vac_diag]; push_cast; ring
    · exact majVirDefect_vac_of_ne hmn
  rw [hc, majVirDefect] at h
  rw [← h]; abel

end maj

section majRep

variable {K : Type*} [Field K] [CharZero K]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **The Fock module of the Majorana fermion is a Virasoro module of central charge `1/2`**: `L_m ↦ majL m`,
`C ↦ 1/2`. -/
noncomputable def majRep : virasoro K →ₗ⁅K⁆ Module.End K (Finset ℕ →₀ K) :=
  virasoroRep (majL_isVirasoroRel (K := K))

/-- In the Majorana module the central element acts as `1/2`. -/
theorem majRep_virC : majRep (K := K) (virC K) = (1 / 2 : K) • LinearMap.id := virasoroRep_virC _

end majRep

/-! ### The generators in Gaberdiel's printed form -/

section printed

variable {K : Type*} [Field K]

/-- The fermionic normal ordering is antisymmetric: `:ψ_a ψ_b: = -:ψ_b ψ_a:`. -/
lemma majNord_antisymm (a b : ℤ) : majNord K a b + majNord K b a = 0 := by
  have hab := majPsi_anticomm (K := K) a b
  rw [majNord_eq, majNord_eq]
  by_cases h : a + b + 1 = 0
  · rw [ite_eq_left h] at hab
    by_cases ha : 0 ≤ a
    · rw [ite_eq_left ⟨ha, by omega, h⟩, ite_eq_right (by omega)]; simp only [zero_smul]; rw [← hab]; abel
    · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩]; simp only [zero_smul]; rw [← hab]; abel
  · rw [ite_eq_right h, zero_smul] at hab
    rw [ite_eq_right (fun h' => h h'.2.2), ite_eq_right (fun h' => h (by omega))]; simp only [zero_smul]; convert hab using 1; abel

variable [CharZero K]

/-- On a state `S`, the normal-ordered terms `:ψ_{m-1-j+½} ψ_{j+½}:` sum to zero over any window that contains the
nonzero ones: the reflection `j ↦ m - 1 - j` changes the sign of each term. -/
lemma sum_majNord_single_eq_zero (m : ℤ) (S : Finset ℕ) {C : ℕ} (hC : majDeg S + m.natAbs + 1 ≤ C) :
    ∑ j ∈ Finset.Icc (-(C : ℤ)) C, majNord K (m - 1 - j) j (single S 1) = 0 := by
  set D : ℤ := C + m.natAbs + 1
  rw [Finset.sum_subset (s₂ := Finset.Icc (-D) (m - 1 + D))
    (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun j _ hj => majNord_single_eq_zero (by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj; rcases abs_cases j with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))]
  have hpair : ∀ j : ℤ, majNord K (m - 1 - j) j (single S 1) + majNord K (m - 1 - (m - 1 - j)) (m - 1 - j)
      (single S 1) = 0 := fun j => by
    rw [show m - 1 - (m - 1 - j) = j by ring, ← LinearMap.add_apply, majNord_antisymm, LinearMap.zero_apply]
  refine Finset.sum_involution (fun j _ => m - 1 - j) (fun j _ => hpair j) (fun j _ hj hfix => hj ?_)
    (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun j _ => by ring)
  have h2 : majNord K j j (single S 1) + majNord K j j (single S 1) = 0 := by
    rw [← LinearMap.add_apply, majNord_antisymm, LinearMap.zero_apply]
  rw [← two_smul K] at h2
  rw [hfix]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable (K) in
/-- The window sum with Gaberdiel's printed coefficient, `½ Σ_{|j| ≤ B} (r - ½) :ψ_{m-r} ψ_r:` with `r = j + ½`. -/
noncomputable def majLsSrc (m : ℤ) (B : ℕ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  ∑ j ∈ Finset.Icc (-(B : ℤ)) B, ((1 / 2 : K) * (((j : K) + 1 / 2) - 1 / 2)) • majNord K (m - 1 - j) j

variable (K) in
/-- The Majorana Virasoro generators as printed by Gaberdiel (2000), eq. (162): `L_m = ½ Σ_r (r - ½) :ψ_{m-r} ψ_r:`,
taken over the window of `majL`. -/
noncomputable def majLSrc (m : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  Finsupp.linearCombination K fun S => majLsSrc K m (majDeg S + m.natAbs + 1) (single S 1)

/-- **The two coefficient conventions give the same generators**: `½ Σ_r (r + m/2) :ψ_{m-r} ψ_r:` (`majL`) equals
Gaberdiel's `½ Σ_r (r - ½) :ψ_{m-r} ψ_r:`, since the coefficients differ by a constant and the normal-ordered terms
sum to zero. -/
theorem majL_eq_src (m : ℤ) : majL K m = majLSrc K m := by
  unfold majL majLSrc
  congr 1
  funext S
  unfold majLs majLsSrc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hc : ∀ j : ℤ, ((1 / 2 : K) * ((j : K) + 1 / 2 + (m : K) / 2)) • majNord K (m - 1 - j) j (single S 1) -
      ((1 / 2 : K) * (((j : K) + 1 / 2) - 1 / 2)) • majNord K (m - 1 - j) j (single S 1) =
      ((1 / 2 : K) * (1 / 2 + (m : K) / 2)) • majNord K (m - 1 - j) j (single S 1) := fun j => by
    rw [← sub_smul]; congr 1; ring
  simp only [hc]
  rw [← Finset.smul_sum, sum_majNord_single_eq_zero m S le_rfl, smul_zero]

end printed

end Lightlike.CFT
