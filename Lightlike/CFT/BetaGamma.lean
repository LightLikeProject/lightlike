import Lightlike.CFT.BcSystem

/-!
# Bosonic Fock modules and the βγ system

The bosonic Fock module on the finite multisets of mode labels (`ccrCre`, `ccrAnn`, with `[a_x, a_y^†] = δ_{xy}`)
carries the βγ system of weight `λ`: commuting modes `βₙ`, `γₙ`, `n ∈ ℤ`, with `[γ_m, βₙ] = δ_{m+n,0}`, on the vacuum
`βₙ|0⟩ = 0` for `n ≥ 1`, `γₙ|0⟩ = 0` for `n ≥ 0` (`bgB`, `bgG`). Over a field of characteristic zero the generators
`L_m = Σ_n (mλ - n) :βₙ γ_{m-n}: - λ(1 - λ)/2 · δ_{m,0}` (`bgL`) satisfy **the Virasoro relations with central charge
`c = 2(6λ² - 6λ + 1)`** on the whole Fock module, for all `m, n ∈ ℤ` (`bgL_isVirasoroRel`), the opposite sign of the
bc system. The sign is fixed by the bracket: with `[β_m, γₙ] = δ_{m+n,0}` instead, the same formula for `L_m` does not
satisfy the Virasoro relations for any central charge (in a numerical check on the states with at most two
excitations, about 60% of the relations with `|m|, |n| ≤ 3` fail).

**Sectors.** In the sector shifted by `s` (`bgLSh`) the integer-labelled modes `βₙ`, `γₙ` stand for `β_{n+s}`, `γ_{n-s}`
and `L_m = Σ_n (mλ - n - s) :βₙ γ_{m-n}: - (λ(1 - λ) + s(1 + s))/2 · δ_{m,0}`; the central charge is the same in every
sector (`bgLSh_isVirasoroRel`), only the constant of `L₀` changes. At `s = 0` the modes are integer (`bgL`; for the
superconformal ghosts at `λ = 3/2` the Ramond-sector moding); at `s = -λ` they are `β_r`, `r ∈ ℤ - λ`, `γ_r`,
`r ∈ ℤ + λ` (at `λ = 3/2` the Neveu–Schwarz moding), on the `SL(2)`-invariant vacuum (`bgLSh_neg_lam_neg_one_vac`,
`bgLSh_neg_lam_zero_vac`).

The proof is the one of the bc system (`Lightlike.CFT.BcSystem`): the defect `[L_m, L_n] - (m - n) L_{m+n}` commutes
with every mode, hence is a scalar, which the grading kills off the diagonal and which is computed on the vacuum.
-/

open Finsupp

namespace Lightlike.CFT

section ccr

variable (K : Type*) [Field K] {ι : Type*} [DecidableEq ι]

/-- **The bosonic creation operator** of the mode `x` on the states `Multiset ι`. -/
noncomputable def ccrCre (x : ι) : (Multiset ι →₀ K) →ₗ[K] (Multiset ι →₀ K) :=
  Finsupp.linearCombination K fun s => single (x ::ₘ s) 1

/-- **The bosonic annihilation operator** of the mode `x`: the multiplicity of `x`, one `x` removed. -/
noncomputable def ccrAnn (x : ι) : (Multiset ι →₀ K) →ₗ[K] (Multiset ι →₀ K) :=
  Finsupp.linearCombination K fun s => (s.count x : K) • single (s.erase x) 1

variable {K}

omit [DecidableEq ι] in
lemma ccrCre_single (x : ι) (s : Multiset ι) : ccrCre K x (single s 1) = single (x ::ₘ s) 1 := by
  simp [ccrCre]

lemma ccrAnn_single (x : ι) (s : Multiset ι) :
    ccrAnn K x (single s 1) = (s.count x : K) • single (s.erase x) 1 := by
  simp [ccrAnn]

/-- **`[a_x, a_y^†] = δ_{xy}`.** -/
theorem ccrAnn_cre (x y : ι) :
    ccrAnn K x ∘ₗ ccrCre K y - ccrCre K y ∘ₗ ccrAnn K x = (if x = y then (1 : K) else 0) • LinearMap.id := by
  apply Finsupp.lhom_ext; intro s b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  congr 1
  rw [ccrCre_single, ccrAnn_single, ccrAnn_single, map_smul, ccrCre_single]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Multiset.count_cons_self, Multiset.erase_cons_head, one_smul]
    rcases Nat.eq_zero_or_pos (s.count x) with h0 | h0
    · rw [h0]; simp
    · rw [Multiset.cons_erase (Multiset.count_pos.mp h0)]; push_cast; module
  · rw [ite_eq_right hxy, zero_smul, Multiset.count_cons_of_ne hxy, Multiset.erase_cons_tail s (Ne.symm hxy), sub_self]

omit [DecidableEq ι] in
/-- **`[a_x^†, a_y^†] = 0`.** -/
theorem ccrCre_cre (x y : ι) : ccrCre K x ∘ₗ ccrCre K y - ccrCre K y ∘ₗ ccrCre K x = 0 := by
  apply Finsupp.lhom_ext; intro s b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_smul, ccrCre_single,
    Multiset.cons_swap, sub_self, smul_zero]

/-- **`[a_x, a_y] = 0`.** -/
theorem ccrAnn_ann (x y : ι) : ccrAnn K x ∘ₗ ccrAnn K y - ccrAnn K y ∘ₗ ccrAnn K x = 0 := by
  apply Finsupp.lhom_ext; intro s b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_smul, ccrAnn_single]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [Multiset.count_erase_of_ne hxy, Multiset.count_erase_of_ne (Ne.symm hxy), Multiset.erase_comm, smul_smul,
      smul_smul, mul_comm, sub_self, smul_zero]

lemma ccrCre_negAnn (x y : ι) :
    ccrCre K x ∘ₗ (-ccrAnn K y) - (-ccrAnn K y) ∘ₗ ccrCre K x = (if y = x then (1 : K) else 0) • LinearMap.id := by
  apply LinearMap.ext; intro z
  have h := congrArg (fun f => f z) (ccrAnn_cre (K := K) y x)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.neg_apply, map_neg] at h ⊢
  linear_combination (norm := module) h

lemma negAnn_ccrCre (x y : ι) :
    (-ccrAnn K y) ∘ₗ ccrCre K x - ccrCre K x ∘ₗ (-ccrAnn K y) = -((if y = x then (1 : K) else 0) • LinearMap.id) := by
  rw [← ccrCre_negAnn]; exact (neg_sub (ccrCre K x ∘ₗ (-ccrAnn K y)) ((-ccrAnn K y) ∘ₗ ccrCre K x)).symm

lemma ccrCre_ann_sub (x y : ι) :
    ccrCre K x ∘ₗ ccrAnn K y - ccrAnn K y ∘ₗ ccrCre K x = -((if y = x then (1 : K) else 0) • LinearMap.id) := by
  rw [← ccrAnn_cre]; exact (neg_sub (ccrAnn K y ∘ₗ ccrCre K x) (ccrCre K x ∘ₗ ccrAnn K y)).symm

lemma ccrAnn_negAnn (x y : ι) : ccrAnn K x ∘ₗ (-ccrAnn K y) - (-ccrAnn K y) ∘ₗ ccrAnn K x = 0 := by
  apply LinearMap.ext; intro z
  have h := congrArg (fun f => f z) (ccrAnn_ann (K := K) x y)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.neg_apply, map_neg] at h ⊢
  linear_combination (norm := module) -h

lemma negAnn_negAnn (x y : ι) : (-ccrAnn K x) ∘ₗ (-ccrAnn K y) - (-ccrAnn K y) ∘ₗ (-ccrAnn K x) = 0 := by
  apply LinearMap.ext; intro z
  have h := congrArg (fun f => f z) (ccrAnn_ann (K := K) x y)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.neg_apply, map_neg,
    neg_neg] at h ⊢
  linear_combination (norm := module) h

/-- The bosonic vacuum `0`. -/
noncomputable def ccrVac : Multiset ι →₀ K := single 0 1

lemma ccrAnn_vac (x : ι) : ccrAnn K x (ccrVac (K := K)) = 0 := by
  rw [ccrVac, ccrAnn_single, Multiset.count_zero, Nat.cast_zero, zero_smul]

/-- A vector killed by every annihilation operator is a multiple of the vacuum (characteristic zero). -/
lemma ccr_eq_smul_vac_of_ann [CharZero K] {X : Multiset ι →₀ K} (hX : ∀ x, ccrAnn K x X = 0) :
    X = X 0 • ccrVac (K := K) := by
  classical
  ext t
  by_cases ht : t = 0
  · subst ht; simp [ccrVac]
  · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero ht
    have hc : 0 < t.count x := Multiset.count_pos.mpr hx
    have h1 : (ccrAnn K x X) (t.erase x) = X t * (t.count x : K) := by
      rw [ccrAnn, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single t]
      · simp
      · intro u _ hu
        simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs with h
        · rcases Nat.eq_zero_or_pos (u.count x) with h0 | h0
          · simp [h0]
          · exfalso; apply hu
            rw [← Multiset.cons_erase (Multiset.count_pos.mp h0), h, Multiset.cons_erase hx]
        · simp
      · intro h; rw [Finsupp.notMem_support_iff.mp h]; simp
    rw [hX x, Finsupp.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
    rw [h1.resolve_right (by exact_mod_cast hc.ne')]
    simp [ccrVac, Ne.symm ht]

omit [DecidableEq ι] in
/-- An operator that commutes with every creation operator and takes the vacuum to `c` times itself is `c`. -/
lemma ccr_eq_smul_of_comm {D : (Multiset ι →₀ K) →ₗ[K] (Multiset ι →₀ K)} {c : K}
    (hD : ∀ x X, D (ccrCre K x X) = ccrCre K x (D X)) (hv : D (ccrVac (K := K)) = c • ccrVac (K := K)) :
    D = c • LinearMap.id := by
  have hs : ∀ s : Multiset ι, D (single s 1) = c • single s 1 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact hv
    | cons x t ih => rw [← ccrCre_single, hD, ih, map_smul]
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one, map_smul, hs, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]

end ccr

section bg

variable (K : Type*) [Field K]

/-- **The modes `βₙ` of the βγ system** on its Fock module `Multiset ℕ →₀ K` (labels as for the bc system, `bLab`,
`cLab`): `βₙ`, `n ≤ 0`, creates the mode `β_n`; `βₙ`, `n ≥ 1`, is minus the annihilator of `γ_{-n}`. -/
noncomputable def bgB (n : ℤ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) :=
  if n ≤ 0 then ccrCre K (bLab (-n).toNat) else -ccrAnn K (cLab (n.toNat - 1))

/-- **The modes `γₙ` of the βγ system**: `γₙ`, `n ≤ -1`, creates the mode `γ_n`; `γₙ`, `n ≥ 0`, annihilates `β_{-n}`. -/
noncomputable def bgG (n : ℤ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) :=
  if n ≤ -1 then ccrCre K (cLab (-1 - n).toNat) else ccrAnn K (bLab n.toNat)

variable {K}

/-- **`[γ_m, βₙ] = δ_{m+n,0}`.** -/
theorem bgG_bgB (m n : ℤ) :
    bgG K m ∘ₗ bgB K n - bgB K n ∘ₗ bgG K m = (if m + n = 0 then (1 : K) else 0) • LinearMap.id := by
  unfold bgB bgG bLab cLab
  by_cases hm : m ≤ -1 <;> by_cases hn : n ≤ 0
  · rw [ite_eq_left hm, ite_eq_left hn, ccrCre_cre, ite_eq_right (by omega), zero_smul]
  · rw [ite_eq_left hm, ite_eq_right hn, ccrCre_negAnn]
    by_cases h : m + n = 0
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · rw [ite_eq_right hm, ite_eq_left hn, ccrAnn_cre]
    by_cases h : m + n = 0
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  · rw [ite_eq_right hm, ite_eq_right hn, ccrAnn_negAnn, ite_eq_right (by omega), zero_smul]

/-- **`[β_m, βₙ] = 0`.** -/
theorem bgB_bgB (m n : ℤ) : bgB K m ∘ₗ bgB K n - bgB K n ∘ₗ bgB K m = 0 := by
  unfold bgB bLab cLab
  by_cases hm : m ≤ 0 <;> by_cases hn : n ≤ 0
  · rw [ite_eq_left hm, ite_eq_left hn, ccrCre_cre]
  · rw [ite_eq_left hm, ite_eq_right hn, ccrCre_negAnn, ite_eq_right (by omega), zero_smul]
  · rw [ite_eq_right hm, ite_eq_left hn, negAnn_ccrCre, ite_eq_right (by omega), zero_smul]; exact neg_zero (G := (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K))
  · rw [ite_eq_right hm, ite_eq_right hn, negAnn_negAnn]

/-- **`[γ_m, γₙ] = 0`.** -/
theorem bgG_bgG (m n : ℤ) : bgG K m ∘ₗ bgG K n - bgG K n ∘ₗ bgG K m = 0 := by
  unfold bgG bLab cLab
  by_cases hm : m ≤ -1 <;> by_cases hn : n ≤ -1
  · rw [ite_eq_left hm, ite_eq_left hn, ccrCre_cre]
  · rw [ite_eq_left hm, ite_eq_right hn, ccrCre_ann_sub, ite_eq_right (by omega), zero_smul]; exact neg_zero (G := (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K))
  · rw [ite_eq_right hm, ite_eq_left hn, ccrAnn_cre, ite_eq_right (by omega), zero_smul]
  · rw [ite_eq_right hm, ite_eq_right hn, ccrAnn_ann]

/-! ### Normal ordering -/

variable (K) in
/-- **The normal-ordered product** `:βₙ γ_l:`: `γ_l βₙ` when `βₙ` annihilates and `γ_l` creates, else `βₙ γ_l`. -/
noncomputable def bgNord (n l : ℤ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) :=
  if 1 ≤ n ∧ l ≤ -1 then bgG K l ∘ₗ bgB K n else bgB K n ∘ₗ bgG K l

lemma bgNord_eq (n l : ℤ) :
    bgNord K n l = bgB K n ∘ₗ bgG K l + (if 1 ≤ n ∧ l ≤ -1 ∧ n + l = 0 then (1 : K) else 0) • LinearMap.id := by
  unfold bgNord
  by_cases h : 1 ≤ n ∧ l ≤ -1
  · rw [ite_eq_left h]
    have e : (if 1 ≤ n ∧ l ≤ -1 ∧ n + l = 0 then (1 : K) else 0) = if l + n = 0 then 1 else 0 := by
      by_cases hz : n + l = 0
      · rw [ite_eq_left ⟨h.1, h.2, hz⟩, ite_eq_left (by omega)]
      · rw [ite_eq_right (fun h' => hz h'.2.2), ite_eq_right (by omega)]
    rw [e, ← bgG_bgB]; abel
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), zero_smul]
    exact (add_zero (bgB K n ∘ₗ bgG K l)).symm

/-- `[:βₙ γ_l:, βₖ] = δ_{l+k,0} βₙ`. -/
lemma bgNord_comm_bgB (n l k : ℤ) (x : Multiset ℕ →₀ K) :
    bgNord K n l (bgB K k x) - bgB K k (bgNord K n l x) = (if l + k = 0 then (1 : K) else 0) • bgB K n x := by
  have h1 := congrArg (fun f => bgB K n (f x)) (bgG_bgB (K := K) l k)
  have h2 := congrArg (fun f => f (bgG K l x)) (bgB_bgB (K := K) n k)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
    map_smul, LinearMap.zero_apply] at h1 h2
  simp only [bgNord_eq, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul]
  linear_combination (norm := module) h1 + h2

/-- `[:βₙ γ_l:, γₖ] = -δ_{k+n,0} γ_l`. -/
lemma bgNord_comm_bgG (n l k : ℤ) (x : Multiset ℕ →₀ K) :
    bgNord K n l (bgG K k x) - bgG K k (bgNord K n l x) = -((if k + n = 0 then (1 : K) else 0) • bgG K l x) := by
  have h3 := congrArg (fun f => bgB K n (f x)) (bgG_bgG (K := K) l k)
  have h4 := congrArg (fun f => f (bgG K l x)) (bgG_bgB (K := K) k n)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
    LinearMap.zero_apply, map_zero] at h3 h4
  simp only [bgNord_eq, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul]
  linear_combination (norm := module) h3 - h4

/-! ### The grading by level -/

/-- The level of a state: the sum of the levels `bcLev` of its modes. -/
def bgDeg (s : Multiset ℕ) : ℕ := (s.map bcLev).sum

lemma bgDeg_cons (x : ℕ) (s : Multiset ℕ) : bgDeg (x ::ₘ s) = bcLev x + bgDeg s := by simp [bgDeg]

lemma bcLev_le_bgDeg {x : ℕ} {s : Multiset ℕ} (h : x ∈ s) : bcLev x ≤ bgDeg s :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ h)

variable (K) in
/-- The vectors of level `d ∈ ℤ`. -/
noncomputable def bgDegSub (d : ℤ) : Submodule K (Multiset ℕ →₀ K) :=
  Finsupp.supported K K {s : Multiset ℕ | (bgDeg s : ℤ) = d}

lemma single_mem_bgDegSub {s : Multiset ℕ} {d : ℤ} (h : (bgDeg s : ℤ) = d) : single s (1 : K) ∈ bgDegSub K d :=
  Finsupp.single_mem_supported K _ h

lemma map_mem_bgDegSub {f : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K)} {d e : ℤ}
    (hf : ∀ s : Multiset ℕ, (bgDeg s : ℤ) = d → f (single s 1) ∈ bgDegSub K e) {X : Multiset ℕ →₀ K}
    (hX : X ∈ bgDegSub K d) : f X ∈ bgDegSub K e := by
  rw [bgDegSub, Finsupp.supported_eq_span_single] at hX
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact hf s hs
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

lemma ccrCre_mem_bgDegSub (x : ℕ) {d e : ℤ} (he : e = d + bcLev x) {X : Multiset ℕ →₀ K}
    (hX : X ∈ bgDegSub K d) : ccrCre K x X ∈ bgDegSub K e := by
  refine map_mem_bgDegSub (fun s hs => ?_) hX
  rw [ccrCre_single]
  exact single_mem_bgDegSub (by rw [bgDeg_cons]; push_cast; omega)

lemma ccrAnn_mem_bgDegSub (x : ℕ) {d e : ℤ} (he : e = d - bcLev x) {X : Multiset ℕ →₀ K}
    (hX : X ∈ bgDegSub K d) : ccrAnn K x X ∈ bgDegSub K e := by
  refine map_mem_bgDegSub (fun s hs => ?_) hX
  rw [ccrAnn_single]
  by_cases h : x ∈ s
  · refine Submodule.smul_mem _ _ (single_mem_bgDegSub ?_)
    have := congrArg bgDeg (Multiset.cons_erase h); rw [bgDeg_cons] at this; omega
  · rw [Multiset.count_eq_zero.mpr h, Nat.cast_zero, zero_smul]; exact Submodule.zero_mem _

/-- `βₖ` lowers the level by `k`. -/
lemma bgB_mem_bgDegSub (k : ℤ) {d e : ℤ} (he : e = d - k) {X : Multiset ℕ →₀ K} (hX : X ∈ bgDegSub K d) :
    bgB K k X ∈ bgDegSub K e := by
  unfold bgB
  split_ifs with h
  · exact ccrCre_mem_bgDegSub _ (by rw [bcLev_bLab]; omega) hX
  · rw [LinearMap.neg_apply]; exact Submodule.neg_mem _ (ccrAnn_mem_bgDegSub _ (by rw [bcLev_cLab]; omega) hX)

/-- `γₖ` lowers the level by `k`. -/
lemma bgG_mem_bgDegSub (k : ℤ) {d e : ℤ} (he : e = d - k) {X : Multiset ℕ →₀ K} (hX : X ∈ bgDegSub K d) :
    bgG K k X ∈ bgDegSub K e := by
  unfold bgG
  split_ifs with h
  · exact ccrCre_mem_bgDegSub _ (by rw [bcLev_cLab]; omega) hX
  · exact ccrAnn_mem_bgDegSub _ (by rw [bcLev_bLab]; omega) hX

lemma bgNord_mem_bgDegSub (n l : ℤ) {d e : ℤ} (he : e = d - (n + l)) {X : Multiset ℕ →₀ K}
    (hX : X ∈ bgDegSub K d) : bgNord K n l X ∈ bgDegSub K e := by
  unfold bgNord
  split_ifs
  · rw [LinearMap.comp_apply]; exact bgG_mem_bgDegSub l (by omega) (bgB_mem_bgDegSub n rfl hX)
  · rw [LinearMap.comp_apply]; exact bgB_mem_bgDegSub n (by omega) (bgG_mem_bgDegSub l rfl hX)

lemma deg_of_mem_bgDegSub {X : Multiset ℕ →₀ K} {d : ℤ} (hX : X ∈ bgDegSub K d) {t : Multiset ℕ}
    (ht : t ∈ X.support) : (bgDeg t : ℤ) = d :=
  (Finsupp.mem_supported K _).mp hX ht

lemma ccrAnn_single_notMem {x : ℕ} {s : Multiset ℕ} (h : x ∉ s) : ccrAnn K x (single s 1) = 0 := by
  rw [ccrAnn_single, Multiset.count_eq_zero.mpr h, Nat.cast_zero, zero_smul]

lemma bgB_single_eq_zero {n : ℤ} {s : Multiset ℕ} (h : (bgDeg s : ℤ) < n) : bgB K n (single s 1) = 0 := by
  unfold bgB
  rw [ite_eq_right (by omega), LinearMap.neg_apply, neg_eq_zero]
  exact ccrAnn_single_notMem fun hx => by have := bcLev_le_bgDeg hx; rw [bcLev_cLab] at this; omega

lemma bgG_single_eq_zero {n : ℤ} {s : Multiset ℕ} (h : (bgDeg s : ℤ) < n) : bgG K n (single s 1) = 0 := by
  unfold bgG
  rw [ite_eq_right (by omega)]
  exact ccrAnn_single_notMem fun hx => by have := bcLev_le_bgDeg hx; rw [bcLev_bLab] at this; omega

lemma bgNord_single_eq_zero {m n : ℤ} {s : Multiset ℕ} (hn : (bgDeg s : ℤ) + m.natAbs < |n|) :
    bgNord K n (m - n) (single s 1) = 0 := by
  unfold bgNord
  split_ifs with h
  · rw [LinearMap.comp_apply, bgB_single_eq_zero (by rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), map_zero]
  · rw [LinearMap.comp_apply, bgG_single_eq_zero (by rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), map_zero]

end bg

/-! ### The Virasoro generators -/

section bgVir

variable {K : Type*} [Field K]

variable (K) in
/-- The normal-ordered sum `Σ_{|n| ≤ B} (mλ - n) :βₙ γ_{m-n}:` over a window. -/
noncomputable def bgLs (lam s : K) (m : ℤ) (B : ℕ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) :=
  ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ((m : K) * lam - n - s) • bgNord K n (m - n)

variable (K) in
/-- **The Virasoro generators of the βγ system of weight `λ` in the sector shifted by `s`**:
`L_m = Σ_n (mλ - n - s) :βₙ γ_{m-n}: - (λ(1 - λ) + s(1 + s))/2 · δ_{m,0}`, with `[γ_m, βₙ] = δ_{m+n,0}`. Here `βₙ` is the
mode `β_{n+s}` and `γₙ` the mode `γ_{n-s}` of `β(z) = Σ_r β_r z^{-r-λ}`, `γ(z) = Σ_r γ_r z^{-r-(1-λ)}`, so that
`L_m = Σ_r (mλ - r) :β_r γ_{m-r}:` (`bc_stress_mode_coeff`). At `s = 0` the modes are integer (`bgL`); at `s = -λ`
they are `β_r`, `r ∈ ℤ - λ`, `γ_r`, `r ∈ ℤ + λ`, on the `SL(2)`-invariant vacuum (`bgLSh_neg_lam_zero_vac`,
`bgLSh_neg_lam_neg_one_vac`). On a state of level `d` only the terms with `|n| ≤ d + |m|` contribute. -/
noncomputable def bgLSh (lam s : K) (m : ℤ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) :=
  Finsupp.linearCombination K (fun S => bgLs K lam s m (bgDeg S + m.natAbs + 1) (single S 1)) +
    (if m = 0 then -((lam * (1 - lam) + s * (1 + s)) / 2) else 0) • LinearMap.id

variable (K) in
/-- **The Virasoro generators of the βγ system of weight `λ`** with integer modes: `L_m = Σ_n (mλ - n) :βₙ γ_{m-n}: -
λ(1 - λ)/2 · δ_{m,0}`, the sector `s = 0` of `bgLSh` (for half-integer `λ` the Ramond-sector moding). The central charge
does not depend on the sector (`bgLSh_isVirasoroRel`); only the constant of `L₀` does. -/
noncomputable def bgL (lam : K) (m : ℤ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) := bgLSh K lam 0 m

lemma bgLs_single_eq {lam s : K} {m : ℤ} {S : Multiset ℕ} {B B' : ℕ} (hB : bgDeg S + m.natAbs ≤ B) (hB' : B ≤ B') :
    bgLs K lam s m B' (single S 1) = bgLs K lam s m B (single S 1) := by
  unfold bgLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  symm
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rw [bgNord_single_eq_zero (by rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), smul_zero]

lemma bgLSh_single (lam s : K) (m : ℤ) (S : Multiset ℕ) :
    bgLSh K lam s m (single S 1) = bgLs K lam s m (bgDeg S + m.natAbs + 1) (single S 1) +
      (if m = 0 then -((lam * (1 - lam) + s * (1 + s)) / 2) else 0) • single S 1 := by
  rw [bgLSh, LinearMap.add_apply, Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply, LinearMap.id_apply]

lemma bgLSh_eq_bgLs {lam s : K} {m : ℤ} {B : ℕ} {X : Multiset ℕ →₀ K} (hX : ∀ t ∈ X.support, bgDeg t + m.natAbs ≤ B) :
    bgLSh K lam s m X = bgLs K lam s m B X + (if m = 0 then -((lam * (1 - lam) + s * (1 + s)) / 2) else 0) • X := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  conv_rhs => rw [← Finsupp.sum_single X]
  simp only [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← smul_single_one t (X t), map_smul, map_smul, bgLSh_single, smul_add, smul_comm]
  congr 1
  rcases le_total (bgDeg t + m.natAbs + 1) B with h | h
  · rw [bgLs_single_eq (B := bgDeg t + m.natAbs + 1) (B' := B) (by omega) h]
  · rw [bgLs_single_eq (B := B) (B' := bgDeg t + m.natAbs + 1) (hX t ht) h]

lemma support_bgB (k : ℤ) (S : Multiset ℕ) : ∀ t ∈ (bgB K k (single S 1)).support, bgDeg t ≤ bgDeg S + k.natAbs :=
  fun t ht => by
    have := deg_of_mem_bgDegSub (bgB_mem_bgDegSub k rfl (single_mem_bgDegSub (K := K) rfl)) ht; omega

lemma support_bgG (k : ℤ) (S : Multiset ℕ) : ∀ t ∈ (bgG K k (single S 1)).support, bgDeg t ≤ bgDeg S + k.natAbs :=
  fun t ht => by
    have := deg_of_mem_bgDegSub (bgG_mem_bgDegSub k rfl (single_mem_bgDegSub (K := K) rfl)) ht; omega

lemma bgLs_comm_bgB (lam s : K) (m k : ℤ) {B : ℕ} (h : (m + k).natAbs ≤ B) (x : Multiset ℕ →₀ K) :
    bgLs K lam s m B (bgB K k x) - bgB K k (bgLs K lam s m B x) = ((m : K) * (lam - 1) - k - s) • bgB K (m + k) x := by
  unfold bgLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun n _ => by rw [← smul_sub, bgNord_comm_bgB, smul_smul], Finset.sum_eq_single (m + k)]
  · rw [ite_eq_left (by ring), mul_one]; push_cast; congr 1; ring
  · intro n _ hn; rw [ite_eq_right (by intro e; apply hn; omega), mul_zero, zero_smul]
  · intro hn; exfalso; apply hn; simp only [Finset.mem_Icc]; omega

lemma bgLs_comm_bgG (lam s : K) (m k : ℤ) {B : ℕ} (h : k.natAbs ≤ B) (x : Multiset ℕ →₀ K) :
    bgLs K lam s m B (bgG K k x) - bgG K k (bgLs K lam s m B x) = (-((m : K) * lam + k - s)) • bgG K (m + k) x := by
  unfold bgLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun n _ => by rw [← smul_sub, bgNord_comm_bgG, smul_neg, smul_smul],
    Finset.sum_eq_single (-k)]
  · rw [ite_eq_left (by ring), mul_one, show m - -k = m + k by ring, ← neg_smul]; push_cast; congr 1; ring
  · intro n _ hn; rw [ite_eq_right (by intro e; apply hn; omega), mul_zero, zero_smul, neg_zero]
  · intro hn; exfalso; apply hn; simp only [Finset.mem_Icc]; omega

/-- **`[L_m, βₖ] = (m(λ - 1) - k - s) β_{m+k}`** in the sector shifted by `s`. -/
theorem bgLSh_comm_bgB (lam s : K) (m k : ℤ) :
    bgLSh K lam s m ∘ₗ bgB K k - bgB K k ∘ₗ bgLSh K lam s m = ((m : K) * (lam - 1) - k - s) • bgB K (m + k) := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  congr 1
  set B := bgDeg S + k.natAbs + m.natAbs + (m + k).natAbs + 1
  rw [bgLSh_eq_bgLs (B := B) (fun t ht => by have := support_bgB (K := K) k S t ht; omega),
    bgLSh_eq_bgLs (B := B) (X := single S 1) (fun t ht => by
      have := Finsupp.support_single_subset ht; rw [Finset.mem_singleton] at this; subst this; omega),
    map_add, map_smul, ← bgLs_comm_bgB lam s m k (B := B) (by omega)]
  abel

/-- **`[L_m, γₖ] = -(mλ + k - s) γ_{m+k}`** in the sector shifted by `s`. -/
theorem bgLSh_comm_bgG (lam s : K) (m k : ℤ) :
    bgLSh K lam s m ∘ₗ bgG K k - bgG K k ∘ₗ bgLSh K lam s m = (-((m : K) * lam + k - s)) • bgG K (m + k) := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  congr 1
  set B := bgDeg S + k.natAbs + m.natAbs + (m + k).natAbs + 1
  rw [bgLSh_eq_bgLs (B := B) (fun t ht => by have := support_bgG (K := K) k S t ht; omega),
    bgLSh_eq_bgLs (B := B) (X := single S 1) (fun t ht => by
      have := Finsupp.support_single_subset ht; rw [Finset.mem_singleton] at this; subst this; omega),
    map_add, map_smul, ← bgLs_comm_bgG lam s m k (B := B) (by omega)]
  abel

/-- **`[L_m, βₖ] = (m(λ - 1) - k) β_{m+k}`.** -/
theorem bgL_comm_bgB (lam : K) (m k : ℤ) :
    bgL K lam m ∘ₗ bgB K k - bgB K k ∘ₗ bgL K lam m = ((m : K) * (lam - 1) - k) • bgB K (m + k) := by
  simpa only [bgL, sub_zero] using bgLSh_comm_bgB (K := K) lam 0 m k

/-- **`[L_m, γₖ] = -(mλ + k) γ_{m+k}`.** -/
theorem bgL_comm_bgG (lam : K) (m k : ℤ) :
    bgL K lam m ∘ₗ bgG K k - bgG K k ∘ₗ bgL K lam m = (-((m : K) * lam + k)) • bgG K (m + k) := by
  simpa only [bgL, sub_zero] using bgLSh_comm_bgG (K := K) lam 0 m k

lemma bgLSh_bgB_apply (lam s : K) (m k : ℤ) (x : Multiset ℕ →₀ K) :
    bgLSh K lam s m (bgB K k x) = bgB K k (bgLSh K lam s m x) + ((m : K) * (lam - 1) - k - s) • bgB K (m + k) x := by
  have := congrArg (fun f => f x) (bgLSh_comm_bgB lam s m k)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [← this]; abel

lemma bgLSh_bgG_apply (lam s : K) (m k : ℤ) (x : Multiset ℕ →₀ K) :
    bgLSh K lam s m (bgG K k x) = bgG K k (bgLSh K lam s m x) + (-((m : K) * lam + k - s)) • bgG K (m + k) x := by
  have := congrArg (fun f => f x) (bgLSh_comm_bgG lam s m k)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [← this]; abel

/-! ### The defect is a scalar -/

variable (K) in
/-- The defect `[L_m, L_n] - (m - n) L_{m+n}` of the βγ generators. -/
noncomputable def bgVirDefect (lam s : K) (m n : ℤ) : (Multiset ℕ →₀ K) →ₗ[K] (Multiset ℕ →₀ K) :=
  bgLSh K lam s m ∘ₗ bgLSh K lam s n - bgLSh K lam s n ∘ₗ bgLSh K lam s m - ((m - n : ℤ) : K) • bgLSh K lam s (m + n)

lemma bgVirDefect_bgB (lam s : K) (m n k : ℤ) (x : Multiset ℕ →₀ K) :
    bgVirDefect K lam s m n (bgB K k x) = bgB K k (bgVirDefect K lam s m n x) := by
  simp only [bgVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bgLSh_bgB_apply,
    map_add, map_smul, map_sub]
  rw [show n + (m + k) = m + n + k by ring, show m + (n + k) = m + n + k by ring]
  push_cast
  module

lemma bgVirDefect_bgG (lam s : K) (m n k : ℤ) (x : Multiset ℕ →₀ K) :
    bgVirDefect K lam s m n (bgG K k x) = bgG K k (bgVirDefect K lam s m n x) := by
  simp only [bgVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bgLSh_bgG_apply,
    map_add, map_smul, map_sub]
  rw [show n + (m + k) = m + n + k by ring, show m + (n + k) = m + n + k by ring]
  push_cast
  module

lemma ccrCre_eq_mode (x : ℕ) : (∃ k, ccrCre K x = bgB K k) ∨ ∃ k, ccrCre K x = bgG K k := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact Or.inl ⟨-(i : ℤ), by unfold bgB bLab; rw [ite_eq_left (by omega)]; congr 1; omega⟩
  · exact Or.inr ⟨-1 - (i : ℤ), by unfold bgG cLab; rw [ite_eq_left (by omega)]; congr 1; omega⟩

lemma ccrAnn_eq_mode (x : ℕ) : (∃ k, ccrAnn K x = -bgB K k) ∨ ∃ k, ccrAnn K x = bgG K k := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact Or.inr ⟨(i : ℤ), by unfold bgG bLab; rw [ite_eq_right (by omega)]; congr 1⟩
  · refine Or.inl ⟨(i : ℤ) + 1, ?_⟩
    unfold bgB cLab
    rw [ite_eq_right (by omega), show 2 * ((i + 1 : ℤ).toNat - 1) + 1 = 2 * i + 1 by omega]
    exact (neg_neg (ccrAnn K (2 * i + 1))).symm

variable [CharZero K]

/-- **The defect is a scalar**, its vacuum coefficient on the vacuum. -/
lemma bgVirDefect_eq (lam s : K) (m n : ℤ) :
    bgVirDefect K lam s m n = (bgVirDefect K lam s m n (ccrVac (K := K)) 0) • LinearMap.id := by
  refine ccr_eq_smul_of_comm (fun x X => ?_) ?_
  · rcases ccrCre_eq_mode (K := K) x with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk]
    · exact bgVirDefect_bgB lam s m n k X
    · exact bgVirDefect_bgG lam s m n k X
  · refine ccr_eq_smul_vac_of_ann fun x => ?_
    rcases ccrAnn_eq_mode (K := K) x with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : bgB K k = -ccrAnn K x := by rw [hk]; exact (neg_neg (bgB K k)).symm
      rw [hk, LinearMap.neg_apply, ← bgVirDefect_bgB, hk', LinearMap.neg_apply, ccrAnn_vac]
      simp
    · rw [hk, ← bgVirDefect_bgG, ← hk, ccrAnn_vac, map_zero]

/-! ### Grading and the vacuum -/

omit [CharZero K] in
lemma bgLSh_mem_bgDegSub (lam s : K) (m : ℤ) {d e : ℤ} (he : e = d - m) {X : Multiset ℕ →₀ K}
    (hX : X ∈ bgDegSub K d) : bgLSh K lam s m X ∈ bgDegSub K e := by
  refine map_mem_bgDegSub (fun S hS => ?_) hX
  rw [bgLSh_single, bgLs, LinearMap.sum_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun n _ => ?_) ?_
  · rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (bgNord_mem_bgDegSub n (m - n) (by omega) (single_mem_bgDegSub hS))
  · split_ifs with h
    · exact Submodule.smul_mem _ _ (single_mem_bgDegSub (by omega))
    · rw [zero_smul]; exact Submodule.zero_mem _

omit [CharZero K] in
lemma bgDeg_zero : bgDeg 0 = 0 := by simp [bgDeg]

omit [CharZero K] in
/-- **Off the diagonal the scalar vanishes.** -/
lemma bgVirDefect_vac_of_ne (lam s : K) {m n : ℤ} (hmn : m + n ≠ 0) :
    bgVirDefect K lam s m n (ccrVac (K := K)) 0 = 0 := by
  have hv : ccrVac (K := K) ∈ bgDegSub K 0 := single_mem_bgDegSub (by rw [bgDeg_zero]; rfl)
  have hD : bgVirDefect K lam s m n (ccrVac (K := K)) ∈ bgDegSub K (-(m + n)) := by
    simp only [bgVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
    · exact bgLSh_mem_bgDegSub lam s m (by ring) (bgLSh_mem_bgDegSub lam s n rfl hv)
    · exact bgLSh_mem_bgDegSub lam s n (by ring) (bgLSh_mem_bgDegSub lam s m rfl hv)
    · exact bgLSh_mem_bgDegSub lam s (m + n) (by ring) hv
  by_contra h
  have := deg_of_mem_bgDegSub hD (Finsupp.mem_support_iff.mpr h)
  rw [bgDeg_zero] at this
  omega

omit [CharZero K] in
lemma bgB_vac {n : ℤ} (hn : 1 ≤ n) : bgB K n (ccrVac (K := K)) = 0 := by
  unfold bgB; rw [ite_eq_right (by omega), LinearMap.neg_apply, ccrAnn_vac]; simp

omit [CharZero K] in
lemma bgG_vac {n : ℤ} (hn : 0 ≤ n) : bgG K n (ccrVac (K := K)) = 0 := by
  unfold bgG; rw [ite_eq_right (by omega)]; exact ccrAnn_vac _

omit [CharZero K] in
/-- `L_m |0⟩ = 0` for `m ≥ 1`. -/
lemma bgLSh_vac_pos (lam s : K) {m : ℤ} (hm : 1 ≤ m) : bgLSh K lam s m (ccrVac (K := K)) = 0 := by
  rw [ccrVac, bgLSh_single, ite_eq_right (by omega), zero_smul, add_zero, bgLs, LinearMap.sum_apply,
    Finset.sum_eq_zero]
  intro n _
  rw [LinearMap.smul_apply, ← ccrVac]
  unfold bgNord
  split_ifs with h
  · rw [LinearMap.comp_apply, bgB_vac h.1, map_zero, smul_zero]
  · rw [LinearMap.comp_apply, bgG_vac (by omega), map_zero, smul_zero]

omit [CharZero K] in
/-- `L₀ |0⟩ = -λ(1 - λ)/2 |0⟩`. -/
lemma bgLSh_zero_vac (lam s : K) : bgLSh K lam s 0 (ccrVac (K := K)) = (-((lam * (1 - lam) + s * (1 + s)) / 2)) • ccrVac (K := K) := by
  rw [ccrVac, bgLSh_single, ite_eq_left rfl, bgLs, LinearMap.sum_apply, Finset.sum_eq_zero, zero_add]
  intro n _
  rw [LinearMap.smul_apply, ← ccrVac]
  unfold bgNord
  split_ifs with h
  · rw [LinearMap.comp_apply, bgB_vac h.1, map_zero, smul_zero]
  · rw [LinearMap.comp_apply, bgG_vac (by omega), map_zero, smul_zero]

omit [CharZero K] in
/-- The vacuum coefficient of `βₖ γ₋ₖ |0⟩`: `-1` for `k ≥ 1`, else `0`. -/
lemma bgB_bgG_vac_coeff (k : ℤ) :
    bgB K k (bgG K (-k) (ccrVac (K := K))) 0 = if 1 ≤ k then -1 else 0 := by
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk]
    unfold bgB bgG
    rw [ite_eq_right (show ¬k ≤ 0 by omega), ite_eq_left (show -k ≤ -1 by omega), ccrVac, ccrCre_single,
      LinearMap.neg_apply, ccrAnn_single, show (-1 - -k).toNat = k.toNat - 1 by omega]
    simp
  · rw [ite_eq_right hk, bgG_vac (by omega)]; simp

omit [CharZero K] in
/-- The vacuum coefficient of `L_m :βₙ γ_{-m-n}: |0⟩`, `m ≥ 1`, term by term. -/
lemma bgLSh_nord_vac_coeff (lam s : K) {m : ℤ} (hm : 1 ≤ m) (n : ℤ) :
    bgLSh K lam s m (bgNord K n (-m - n) (ccrVac (K := K))) 0 =
      -(((m : K) * (lam - 1) - n - s) * (if n ≤ 0 ∧ 1 ≤ m + n then 1 else 0)) := by
  unfold bgNord
  by_cases h : 1 ≤ n ∧ -m - n ≤ -1
  · rw [ite_eq_left h, LinearMap.comp_apply, bgB_vac h.1, map_zero (bgG K (-m - n)), map_zero (bgLSh K lam s m),
      ite_eq_right (by omega)]
    simp
  · rw [ite_eq_right h, LinearMap.comp_apply, bgLSh_bgB_apply, bgLSh_bgG_apply, bgLSh_vac_pos lam s hm,
      map_zero (bgG K (-m - n)), zero_add,
      map_smul, show m + (-m - n) = -n by ring, show -m - n = -(m + n) by ring]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, bgB_bgG_vac_coeff]
    rw [ite_eq_right (by omega)]
    by_cases h2 : 1 ≤ m + n
    · rw [ite_eq_left h2, ite_eq_left ⟨by omega, h2⟩]; push_cast; ring
    · rw [ite_eq_right h2, ite_eq_right (fun h' => h2 h'.2)]; ring

/-- **The diagonal scalar**: `[L_m, L₋ₘ] - 2m L₀ = 2(6λ² - 6λ + 1)(m³ - m)/12` on the vacuum, `m > 0`, in every
sector. -/
lemma bgVirDefect_vac_diag (lam s : K) (m : ℕ+) :
    bgVirDefect K lam s m (-(m : ℤ)) (ccrVac (K := K)) 0 =
      2 * (6 * lam ^ 2 - 6 * lam + 1) * (((m : K) ^ 3 - m) / 12) := by
  have hm : (1 : ℤ) ≤ m := by have := m.pos; omega
  simp only [bgVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bgLSh_vac_pos lam s hm,
    map_zero, show (m : ℤ) + -(m : ℤ) = 0 by ring, bgLSh_zero_vac]
  rw [ccrVac, bgLSh_single, ite_eq_right (by omega), zero_smul, add_zero, bgLs, LinearMap.sum_apply, map_sum, ← ccrVac]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul, bgLSh_nord_vac_coeff lam s hm, sub_zero]
  set A : K := -((m : K) ^ 2 * (lam * (lam - 1))) + (m : K) * s + s ^ 2 with hA
  have e : ∀ n ∈ Finset.Icc (-((bgDeg 0 + (-(m : ℤ)).natAbs + 1 : ℕ) : ℤ)) ((bgDeg 0 + (-(m : ℤ)).natAbs + 1 : ℕ) : ℤ),
      (((-(m : ℤ) : ℤ) : K) * lam - n - s) *
          -((((m : ℤ) : K) * (lam - 1) - n - s) * (if n ≤ 0 ∧ 1 ≤ (m : ℤ) + n then 1 else 0)) =
        if n ∈ Finset.Ioc (-(m : ℤ)) 0 then -A - ((m : K) + 2 * s) * n - (n : K) ^ 2 else 0 := by
    intro n _
    by_cases h : n ≤ 0 ∧ 1 ≤ (m : ℤ) + n
    · rw [ite_eq_left h, ite_eq_left (by simp; omega), hA]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (by simp; omega)]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (fun n hn => by simp [bgDeg_zero] at hn ⊢; omega), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  obtain ⟨s0, s1, s2⟩ := sum_Ioc_neg (K := K) m
  rw [show ∑ _n ∈ Finset.Ioc (-(m : ℤ)) 0, -A = (∑ _n ∈ Finset.Ioc (-(m : ℤ)) 0, (1 : K)) * -A by
      rw [Finset.sum_mul]; simp only [one_mul],
    ← Finset.mul_sum, s0, s1, s2, hA]
  simp only [ccrVac, Finsupp.single_eq_same]
  push_cast
  ring

/-- **The βγ system of weight `λ` has central charge `c = 2(6λ² - 6λ + 1)` in every sector**: on its whole Fock
module, for every shift `s` and all `m, n ∈ ℤ`, `[L_m, L_n] = (m - n) L_{m+n} + c (m³ - m)/12 · δ_{m+n,0}`. -/
theorem bgLSh_isVirasoroRel (lam s : K) : IsVirasoroRel (bgLSh K lam s) (2 * (6 * lam ^ 2 - 6 * lam + 1)) := by
  intro m n
  have h := bgVirDefect_eq (K := K) lam s m n
  have hc : bgVirDefect K lam s m n (ccrVac (K := K)) 0 =
      if m + n = 0 then 2 * (6 * lam ^ 2 - 6 * lam + 1) * (((m : K) ^ 3 - m) / 12) else 0 := by
    split_ifs with hmn
    · obtain rfl : n = -m := by omega
      rcases int_trichotomy_pnat m with ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩
      · have e := bgVirDefect_vac_diag (K := K) lam s a
        simp only [bgVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, neg_neg, show -(a : ℤ) + a = 0 by ring,
          show (a : ℤ) + -(a : ℤ) = 0 by ring] at e ⊢
        push_cast at e ⊢
        linear_combination -e
      · simp [bgVirDefect]
      · rw [bgVirDefect_vac_diag]; push_cast; ring
    · exact bgVirDefect_vac_of_ne lam s hmn
  rw [hc, bgVirDefect] at h
  rw [← h]; abel

/-- **The βγ system of weight `λ` has central charge `c = 2(6λ² - 6λ + 1)`** with integer modes: on its whole Fock
module, for all `m, n ∈ ℤ`, `[L_m, L_n] = (m - n) L_{m+n} + c (m³ - m)/12 · δ_{m+n,0}`. -/
theorem bgL_isVirasoroRel (lam : K) : IsVirasoroRel (bgL K lam) (2 * (6 * lam ^ 2 - 6 * lam + 1)) :=
  bgLSh_isVirasoroRel lam 0

/-- `L₀ |0⟩ = -λ(1 - λ)/2 |0⟩` with integer modes. -/
lemma bgL_zero_vac (lam : K) : bgL K lam 0 (ccrVac (K := K)) = (-(lam * (1 - lam) / 2)) • ccrVac (K := K) := by
  rw [bgL, bgLSh_zero_vac]; congr 1; ring

/-- **The sector of the sources, `s = -λ`** (modes `β_r`, `r ∈ ℤ - λ`, and `γ_r`, `r ∈ ℤ + λ`): `L₀ |0⟩ = 0`. -/
lemma bgLSh_neg_lam_zero_vac (lam : K) : bgLSh K lam (-lam) 0 (ccrVac (K := K)) = 0 := by
  rw [bgLSh_zero_vac, show -((lam * (1 - lam) + -lam * (1 + -lam)) / 2) = 0 by ring, zero_smul]

omit [CharZero K] in
/-- **The sector of the sources, `s = -λ`**: `L₋₁ |0⟩ = 0`, so with `L₀ |0⟩ = L₁ |0⟩ = 0` the vacuum is
`SL(2)`-invariant. -/
lemma bgLSh_neg_lam_neg_one_vac (lam : K) : bgLSh K lam (-lam) (-1) (ccrVac (K := K)) = 0 := by
  rw [ccrVac, bgLSh_single, ite_eq_right (by omega), zero_smul, add_zero, bgLs, LinearMap.sum_apply,
    Finset.sum_eq_zero]
  intro n _
  rw [LinearMap.smul_apply, ← ccrVac]
  by_cases hn : n = 0
  · subst hn
    rw [show ((((-1 : ℤ) : ℤ) : K) * lam - ((0 : ℤ) : K) - -lam) = 0 by push_cast; ring, zero_smul]
  · unfold bgNord
    split_ifs with h
    · rw [LinearMap.comp_apply, bgB_vac h.1, map_zero, smul_zero]
    · rw [LinearMap.comp_apply, bgG_vac (by omega), map_zero, smul_zero]

/-- **The βγ system at `λ = 3/2` has `c = 11`.** -/
theorem bgL_three_halves_isVirasoroRel : IsVirasoroRel (bgL K (3 / 2)) 11 := by
  have h := bgL_isVirasoroRel (K := K) (3 / 2)
  norm_num at h
  exact h

end bgVir

end Lightlike.CFT
