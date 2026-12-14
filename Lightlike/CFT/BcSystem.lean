import Lightlike.CFT.FreeBoson

/-!
# Fermionic Fock modules and the bc system: the Virasoro relations with `c = -2(6λ² - 6λ + 1)`

The fermionic Fock module on the finite sets of mode labels (a linear order `ι`) has the creation and annihilation
operators `carCre`, `carAnn` (a state is the ordered product of the creation operators of its modes on the vacuum `∅`,
with the sign of moving a mode past the lower ones), with the canonical anticommutation relations
`{a_x, a_y^†} = δ_{xy}`, `{a_x, a_y} = {a_x^†, a_y^†} = 0` (`carAnn_cre_self`, `carAnn_cre_ne`, `carAnn_ann`,
`carCre_cre`). A vector killed by all annihilators is a multiple of the vacuum, and an operator commuting with all creators
is fixed by its value on the vacuum (`car_eq_smul_vac_of_ann`, `car_eq_smul_of_comm`).

**The bc system of weight `λ`.** On the labels `ℕ` (even labels for the `b`, odd for the `c` creators) the modes `bₙ`,
`cₙ`, `n ∈ ℤ` (`bcB`, `bcC`), with the vacuum `bₙ|0⟩ = 0` for `n ≥ 1` and `cₙ|0⟩ = 0` for `n ≥ 0`, satisfy
`{b_m, cₙ} = δ_{m+n,0}`, `{b_m, bₙ} = {c_m, cₙ} = 0` (`bcB_bcC`, `bcB_bcB`, `bcC_bcC`). Over a field of
characteristic zero the generators `L_m = Σ_n (mλ - n) :bₙ c_{m-n}: + λ(1 - λ)/2 · δ_{m,0}` (`bcL`, the annihilator
to the right) satisfy `[L_m, bₖ] = (m(λ - 1) - k) b_{m+k}`, `[L_m, cₖ] = -(mλ + k) c_{m+k}` (`bcL_comm_bcB`,
`bcL_comm_bcC`) and **the Virasoro relations with central charge `c = -2(6λ² - 6λ + 1)`** on the whole Fock module, for
all `m, n ∈ ℤ` (`bcL_isVirasoroRel`). At `λ = 2` (the reparametrisation ghosts of the bosonic string) `c = -26`.

**Sectors.** In the sector shifted by `s` (`bcLSh`) the integer-labelled modes `bₙ`, `cₙ` stand for `b_{n+s}`, `c_{n-s}`
and `L_m = Σ_n (mλ - n - s) :bₙ c_{m-n}: + (λ(1 - λ) + s(1 + s))/2 · δ_{m,0}`, the modes of the stress tensor
`T = -λ b ∂c + (1 - λ)(∂b) c` (`bc_stress_mode_coeff`). The central charge is the same in every sector
(`bcLSh_isVirasoroRel`); only the constant of `L₀` changes. At `s = 0` the modes are integer for every `λ` (`bcL`; for
half-integer `λ` the Ramond-sector moding); at `s = -λ` they are `b_r`, `r ∈ ℤ - λ`, `c_r`, `r ∈ ℤ + λ`, and the vacuum is
`SL(2)`-invariant, `L₋₁|0⟩ = L₀|0⟩ = L₁|0⟩ = 0` (`bcLSh_neg_lam_neg_one_vac`, `bcLSh_neg_lam_zero_vac`).

The proof is the one of the free boson (`Lightlike.CFT.FreeBoson`): the defect `[L_m, L_n] - (m - n) L_{m+n}` commutes
with every mode, hence is a scalar (`bcVirDefect_eq`); the grading by level kills it off the diagonal, and on the vacuum
it is `Σ_{-m<n≤0} (-mλ - n)(m(λ - 1) - n) - mλ(1 - λ) = -(6λ² - 6λ + 1)(m³ - m)/6`. The convention is
`{b_m, cₙ} = δ_{m+n,0}` with `L_m` as above; its comparison with the cited sources (Di Francesco–Mathieu–Sénéchal,
*Conformal Field Theory*, chapter "The Operator Formalism"; Polchinski, *String Theory* I, §2.7) at their locations is
pending.
-/

open Finsupp

namespace Lightlike.CFT

section car

variable (K : Type*) [Field K] {ι : Type*} [LinearOrder ι]

/-- The sign `(-1)^{#{y ∈ S | y < x}}` of moving the mode `x` past the modes of `S` below it. -/
def carSign (S : Finset ι) (x : ι) : K := (-1) ^ (S.filter (· < x)).card

/-- **The fermionic creation operator** of the mode `x` on the states `Finset ι` (a state is the product of the
creation operators of its modes, in increasing order, on the vacuum `∅`). -/
noncomputable def carCre (x : ι) : (Finset ι →₀ K) →ₗ[K] (Finset ι →₀ K) :=
  Finsupp.linearCombination K fun S => if x ∈ S then 0 else carSign K S x • single (insert x S) 1

/-- **The fermionic annihilation operator** of the mode `x`. -/
noncomputable def carAnn (x : ι) : (Finset ι →₀ K) →ₗ[K] (Finset ι →₀ K) :=
  Finsupp.linearCombination K fun S => if x ∈ S then carSign K S x • single (S.erase x) 1 else 0

variable {K}

lemma carCre_single (x : ι) (S : Finset ι) :
    carCre K x (single S 1) = if x ∈ S then 0 else carSign K S x • single (insert x S) 1 := by
  simp [carCre]

lemma carAnn_single (x : ι) (S : Finset ι) :
    carAnn K x (single S 1) = if x ∈ S then carSign K S x • single (S.erase x) 1 else 0 := by
  simp [carAnn]

lemma carSign_mul_self (S : Finset ι) (x : ι) : carSign K S x * carSign K S x = 1 := by
  rw [carSign, ← pow_add, ← two_mul, pow_mul]; simp

lemma carSign_insert_self (S : Finset ι) (x : ι) : carSign K (insert x S) x = carSign K S x := by
  unfold carSign; congr 2; ext y; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, h'⟩; · exact absurd h' (lt_irrefl _)
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩

lemma carSign_erase_self (S : Finset ι) (x : ι) : carSign K (S.erase x) x = carSign K S x := by
  unfold carSign; congr 2; ext y; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨ne_of_lt h', h⟩, h'⟩

/-- The sign factor of one mode `y` relative to `x`: `-1` if `y < x`, else `1`. -/
def carEps (y x : ι) : K := if y < x then -1 else 1

lemma carSign_insert {S : Finset ι} {y : ι} (hy : y ∉ S) (x : ι) :
    carSign K (insert y S) x = carEps y x * carSign K S x := by
  unfold carSign carEps
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hy]), pow_succ]; ring
  · rw [one_mul]

lemma carSign_erase {S : Finset ι} {y : ι} (hy : y ∈ S) (x : ι) :
    carSign K (S.erase y) x = carEps y x * carSign K S x := by
  have h := carSign_insert (K := K) (Finset.notMem_erase y S) x
  rw [Finset.insert_erase hy] at h
  rw [h, ← mul_assoc, show carEps (K := K) y x * carEps y x = 1 by unfold carEps; split_ifs <;> norm_num, one_mul]

lemma carEps_add {x y : ι} (h : x ≠ y) : carEps (K := K) x y + carEps y x = 0 := by
  unfold carEps
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le)]; ring
  · rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_left h1]; ring

lemma carSign_cancel (S : Finset ι) {x y : ι} (h : x ≠ y) :
    carSign K S y * (carEps y x * carSign K S x) + carSign K S x * (carEps x y * carSign K S y) = 0 := by
  linear_combination carSign K S y * carSign K S x * carEps_add (K := K) h

/-- **`{a_x, a_x^†} = 1`.** -/
theorem carAnn_cre_self (x : ι) : carAnn K x ∘ₗ carCre K x + carCre K x ∘ₗ carAnn K x = LinearMap.id := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_smul]
  congr 1
  rw [carCre_single, carAnn_single]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx, ite_eq_left hx, map_zero, zero_add, map_smul, carCre_single,
      ite_eq_right (Finset.notMem_erase x S), Finset.insert_erase hx, carSign_erase_self, smul_smul,
      carSign_mul_self, one_smul]
  · rw [ite_eq_right hx, ite_eq_right hx, map_zero, add_zero, map_smul, carAnn_single,
      ite_eq_left (Finset.mem_insert_self x S), Finset.erase_insert hx, carSign_insert_self, smul_smul,
      carSign_mul_self, one_smul]

/-- **`{a_x, a_y^†} = 0`** for `x ≠ y`. -/
theorem carAnn_cre_ne {x y : ι} (hxy : x ≠ y) : carAnn K x ∘ₗ carCre K y + carCre K y ∘ₗ carAnn K x = 0 := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_smul]
  rw [carCre_single, carAnn_single]
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy, map_zero, zero_add]
    split_ifs with hx
    · rw [map_smul, carCre_single, ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩), smul_zero, smul_zero]
    · rw [map_zero, smul_zero]
  · rw [ite_eq_right hy, map_smul, carAnn_single]
    by_cases hx : x ∈ S
    · rw [ite_eq_left (Finset.mem_insert_of_mem hx), ite_eq_left hx, map_smul, carCre_single,
        ite_eq_right (fun h => hy (Finset.mem_of_mem_erase h)), carSign_insert hy, carSign_erase hx,
        Finset.erase_insert_of_ne (Ne.symm hxy), smul_smul, smul_smul, ← add_smul, carSign_cancel S hxy]
      simp
    · rw [ite_eq_right (by simp [hxy, hx]), ite_eq_right hx, map_zero, smul_zero, add_zero, smul_zero]

/-- **`{a_x^†, a_y^†} = 0`.** -/
theorem carCre_cre (x y : ι) : carCre K x ∘ₗ carCre K y + carCre K y ∘ₗ carCre K x = 0 := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_smul]
  rw [carCre_single, carCre_single]
  by_cases hxy : x = y
  · subst hxy
    split_ifs with hx
    · simp
    · rw [map_smul, carCre_single, ite_eq_left (Finset.mem_insert_self x S)]; simp
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp [hx, hy]
    · rw [ite_eq_left hx, ite_eq_right hy, map_zero, map_smul, carCre_single,
        ite_eq_left (Finset.mem_insert_of_mem hx)]; simp
  · by_cases hy : y ∈ S
    · rw [ite_eq_right hx, ite_eq_left hy, map_zero, map_smul, carCre_single,
        ite_eq_left (Finset.mem_insert_of_mem hy)]; simp
    · rw [ite_eq_right hx, ite_eq_right hy, map_smul, map_smul, carCre_single, carCre_single,
        ite_eq_right (by simp [hxy, hx]), ite_eq_right (by simp [Ne.symm hxy, hy]), carSign_insert hy,
        carSign_insert hx, Finset.insert_comm, smul_smul, smul_smul, ← add_smul, carSign_cancel S hxy]
      simp

/-- **`{a_x, a_y} = 0`.** -/
theorem carAnn_ann (x y : ι) : carAnn K x ∘ₗ carAnn K y + carAnn K y ∘ₗ carAnn K x = 0 := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_smul]
  rw [carAnn_single, carAnn_single]
  by_cases hxy : x = y
  · subst hxy
    split_ifs with hx
    · rw [map_smul, carAnn_single, ite_eq_right (Finset.notMem_erase x S)]; simp
    · simp
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [ite_eq_left hx, ite_eq_left hy, map_smul, map_smul, carAnn_single, carAnn_single,
        ite_eq_left (Finset.mem_erase.mpr ⟨hxy, hx⟩), ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩),
        carSign_erase hy, carSign_erase hx, Finset.erase_right_comm, smul_smul, smul_smul, ← add_smul,
        carSign_cancel S hxy]
      simp
    · rw [ite_eq_left hx, ite_eq_right hy, map_zero, map_smul, carAnn_single,
        ite_eq_right (fun h => hy (Finset.mem_of_mem_erase h))]; simp
  · by_cases hy : y ∈ S
    · rw [ite_eq_right hx, ite_eq_left hy, map_zero, map_smul, carAnn_single,
        ite_eq_right (fun h => hx (Finset.mem_of_mem_erase h))]; simp
    · simp [hx, hy]

/-- The anticommutator of a creation and an annihilation operator. -/
lemma carCre_ann (x y : ι) :
    carCre K x ∘ₗ carAnn K y + carAnn K y ∘ₗ carCre K x = if y = x then LinearMap.id else 0 := by
  rw [add_comm]
  split_ifs with h
  · subst h; exact carAnn_cre_self y
  · exact carAnn_cre_ne h

/-- The fermionic vacuum `∅`. -/
noncomputable def carVac : Finset ι →₀ K := single ∅ 1

lemma carAnn_vac (x : ι) : carAnn K x (carVac (K := K)) = 0 := by
  rw [carVac, carAnn_single, ite_eq_right (Finset.notMem_empty x)]

/-- A vector killed by every annihilation operator is a multiple of the vacuum. -/
lemma car_eq_smul_vac_of_ann {X : Finset ι →₀ K} (hX : ∀ x, carAnn K x X = 0) : X = X ∅ • carVac (K := K) := by
  classical
  ext S
  by_cases hS : S = ∅
  · subst hS; simp [carVac]
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have h1 : (carAnn K x X) (S.erase x) = X S * carSign K S x := by
      rw [carAnn, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single S]
      · rw [ite_eq_left hx]; simp
      · intro T _ hT
        split_ifs with h
        · simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          rw [ite_eq_right (fun e => hT (by rw [← Finset.insert_erase h, e, Finset.insert_erase hx])), mul_zero,
            mul_zero]
        · simp
      · intro h; rw [Finsupp.notMem_support_iff.mp h]; simp
    rw [hX x, Finsupp.coe_zero, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
    have h2 : carSign K S x ≠ 0 := fun h => by simpa [h] using carSign_mul_self (K := K) S x
    rw [h1.resolve_right h2]
    simp [carVac, Ne.symm hS]

/-- An operator that commutes with every creation operator and takes the vacuum to `c` times itself is `c`. -/
lemma car_eq_smul_of_comm {D : (Finset ι →₀ K) →ₗ[K] (Finset ι →₀ K)} {c : K}
    (hD : ∀ x X, D (carCre K x X) = carCre K x (D X)) (hv : D (carVac (K := K)) = c • carVac (K := K)) :
    D = c • LinearMap.id := by
  have hs : ∀ S : Finset ι, D (single S 1) = c • single S 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact hv
    | insert x T hx ih =>
      have e : single (insert x T) (1 : K) = carSign K T x • carCre K x (single T 1) := by
        rw [carCre_single, ite_eq_right hx, smul_smul, carSign_mul_self, one_smul]
      rw [e, map_smul, hD, ih, map_smul, smul_comm]
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one, map_smul, hs, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]

end car

section bc

variable (K : Type*) [Field K]

/-- The label of the creation operator `b_{-i}`, `i ≥ 0`: the even number `2i`. -/
def bLab (i : ℕ) : ℕ := 2 * i

/-- The label of the creation operator `c_{-1-j}`, `j ≥ 0`: the odd number `2j + 1`. -/
def cLab (j : ℕ) : ℕ := 2 * j + 1

/-- **The modes `bₙ` of the bc system** on its Fock module `Finset ℕ →₀ K`, with the vacuum `bₙ|0⟩ = 0` for `n ≥ 1`,
`cₙ|0⟩ = 0` for `n ≥ 0`: `bₙ`, `n ≤ 0`, creates the mode `b_n`; `bₙ`, `n ≥ 1`, annihilates the mode `c_{-n}`. -/
noncomputable def bcB (n : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  if n ≤ 0 then carCre K (bLab (-n).toNat) else carAnn K (cLab (n.toNat - 1))

/-- **The modes `cₙ` of the bc system**: `cₙ`, `n ≤ -1`, creates the mode `c_n`; `cₙ`, `n ≥ 0`, annihilates `b_{-n}`. -/
noncomputable def bcC (n : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  if n ≤ -1 then carCre K (cLab (-1 - n).toNat) else carAnn K (bLab n.toNat)

variable {K}

/-- **`{b_m, c_n} = δ_{m+n,0}`.** -/
theorem bcB_bcC (m n : ℤ) :
    bcB K m ∘ₗ bcC K n + bcC K n ∘ₗ bcB K m = (if m + n = 0 then (1 : K) else 0) • LinearMap.id := by
  unfold bcB bcC bLab cLab
  by_cases hm : m ≤ 0 <;> by_cases hn : n ≤ -1
  · rw [ite_eq_left hm, ite_eq_left hn, carCre_cre, ite_eq_right (by omega), zero_smul]
  · rw [ite_eq_left hm, ite_eq_right hn, carCre_ann]
    by_cases h : m + n = 0
    · rw [ite_eq_left (by omega), ite_eq_left h, one_smul]
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  · rw [ite_eq_right hm, ite_eq_left hn, add_comm, carCre_ann]
    by_cases h : m + n = 0
    · rw [ite_eq_left (by omega), ite_eq_left h, one_smul]
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul]
  · rw [ite_eq_right hm, ite_eq_right hn, carAnn_ann, ite_eq_right (by omega), zero_smul]

/-- **`{b_m, b_n} = 0`.** -/
theorem bcB_bcB (m n : ℤ) : bcB K m ∘ₗ bcB K n + bcB K n ∘ₗ bcB K m = 0 := by
  unfold bcB bLab cLab
  by_cases hm : m ≤ 0 <;> by_cases hn : n ≤ 0
  · rw [ite_eq_left hm, ite_eq_left hn, carCre_cre]
  · rw [ite_eq_left hm, ite_eq_right hn, carCre_ann, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_left hn, add_comm, carCre_ann, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_right hn, carAnn_ann]

/-- **`{c_m, c_n} = 0`.** -/
theorem bcC_bcC (m n : ℤ) : bcC K m ∘ₗ bcC K n + bcC K n ∘ₗ bcC K m = 0 := by
  unfold bcC bLab cLab
  by_cases hm : m ≤ -1 <;> by_cases hn : n ≤ -1
  · rw [ite_eq_left hm, ite_eq_left hn, carCre_cre]
  · rw [ite_eq_left hm, ite_eq_right hn, carCre_ann, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_left hn, add_comm, carCre_ann, ite_eq_right (by omega)]
  · rw [ite_eq_right hm, ite_eq_right hn, carAnn_ann]

/-! ### Normal ordering -/

variable (K) in
/-- **The normal-ordered product** `:bₙ c_l:`: `-c_l bₙ` when `bₙ` annihilates and `c_l` creates, else `bₙ c_l`. -/
noncomputable def bcNord (n l : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  if 1 ≤ n ∧ l ≤ -1 then -(bcC K l ∘ₗ bcB K n) else bcB K n ∘ₗ bcC K l

lemma bcNord_eq (n l : ℤ) :
    bcNord K n l = bcB K n ∘ₗ bcC K l - (if 1 ≤ n ∧ l ≤ -1 ∧ n + l = 0 then (1 : K) else 0) • LinearMap.id := by
  unfold bcNord
  by_cases h : 1 ≤ n ∧ l ≤ -1
  · rw [ite_eq_left h]
    have e : (if 1 ≤ n ∧ l ≤ -1 ∧ n + l = 0 then (1 : K) else 0) = if n + l = 0 then 1 else 0 := by
      by_cases hz : n + l = 0 <;> simp [hz, h.1, h.2]
    rw [e, ← bcB_bcC]; abel
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), zero_smul]; exact (sub_zero (bcB K n ∘ₗ bcC K l)).symm

/-- `[:bₙ c_l:, b_k] = δ_{k+l,0} bₙ`. -/
lemma bcNord_comm_bcB (n l k : ℤ) (x : Finset ℕ →₀ K) :
    bcNord K n l (bcB K k x) - bcB K k (bcNord K n l x) = (if k + l = 0 then (1 : K) else 0) • bcB K n x := by
  have h1 := congrArg (fun f => bcB K n (f x)) (bcB_bcC (K := K) k l)
  have h2 := congrArg (fun f => f (bcC K l x)) (bcB_bcB (K := K) n k)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    map_smul, LinearMap.zero_apply] at h1 h2
  simp only [bcNord_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul]
  linear_combination (norm := module) h1 - h2

/-- `[:bₙ c_l:, c_k] = -δ_{n+k,0} c_l`. -/
lemma bcNord_comm_bcC (n l k : ℤ) (x : Finset ℕ →₀ K) :
    bcNord K n l (bcC K k x) - bcC K k (bcNord K n l x) = -((if n + k = 0 then (1 : K) else 0) • bcC K l x) := by
  have h3 := congrArg (fun f => bcB K n (f x)) (bcC_bcC (K := K) l k)
  have h4 := congrArg (fun f => f (bcC K l x)) (bcB_bcC (K := K) n k)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
    LinearMap.zero_apply, map_zero] at h3 h4
  simp only [bcNord_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul]
  linear_combination (norm := module) h3 - h4

/-! ### The grading by level -/

/-- The level of a mode label: `b_{-i}` has level `i`, `c_{-1-j}` level `j + 1`. -/
def bcLev (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x / 2 + 1

/-- The level of a state: the sum of the levels of its modes. -/
def bcDeg (S : Finset ℕ) : ℕ := ∑ x ∈ S, bcLev x

lemma bcLev_bLab (i : ℕ) : bcLev (bLab i) = i := by unfold bcLev bLab; split_ifs <;> omega

lemma bcLev_cLab (j : ℕ) : bcLev (cLab j) = j + 1 := by unfold bcLev cLab; split_ifs <;> omega

lemma bcLev_le_bcDeg {x : ℕ} {S : Finset ℕ} (h : x ∈ S) : bcLev x ≤ bcDeg S :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) h

variable (K) in
/-- The vectors of level `d ∈ ℤ`. -/
noncomputable def bcDegSub (d : ℤ) : Submodule K (Finset ℕ →₀ K) :=
  Finsupp.supported K K {S : Finset ℕ | (bcDeg S : ℤ) = d}

lemma single_mem_bcDegSub {S : Finset ℕ} {d : ℤ} (h : (bcDeg S : ℤ) = d) : single S (1 : K) ∈ bcDegSub K d :=
  Finsupp.single_mem_supported K _ h

lemma map_mem_bcDegSub {f : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K)} {d e : ℤ}
    (hf : ∀ S : Finset ℕ, (bcDeg S : ℤ) = d → f (single S 1) ∈ bcDegSub K e) {X : Finset ℕ →₀ K}
    (hX : X ∈ bcDegSub K d) : f X ∈ bcDegSub K e := by
  rw [bcDegSub, Finsupp.supported_eq_span_single] at hX
  induction hX using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact hf s hs
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

lemma carCre_mem_bcDegSub (x : ℕ) {d e : ℤ} (he : e = d + bcLev x) {X : Finset ℕ →₀ K}
    (hX : X ∈ bcDegSub K d) : carCre K x X ∈ bcDegSub K e := by
  refine map_mem_bcDegSub (fun S hS => ?_) hX
  rw [carCre_single]
  split_ifs with h
  · exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (single_mem_bcDegSub ?_)
    rw [bcDeg, Finset.sum_insert h, ← bcDeg]; push_cast; omega

lemma carAnn_mem_bcDegSub (x : ℕ) {d e : ℤ} (he : e = d - bcLev x) {X : Finset ℕ →₀ K}
    (hX : X ∈ bcDegSub K d) : carAnn K x X ∈ bcDegSub K e := by
  refine map_mem_bcDegSub (fun S hS => ?_) hX
  rw [carAnn_single]
  split_ifs with h
  · refine Submodule.smul_mem _ _ (single_mem_bcDegSub ?_)
    have := Finset.sum_erase_add S bcLev h
    rw [bcDeg] at hS; unfold bcDeg; omega
  · exact Submodule.zero_mem _

/-- `bₖ` lowers the level by `k`. -/
lemma bcB_mem_bcDegSub (k : ℤ) {d e : ℤ} (he : e = d - k) {X : Finset ℕ →₀ K} (hX : X ∈ bcDegSub K d) :
    bcB K k X ∈ bcDegSub K e := by
  unfold bcB
  split_ifs with h
  · exact carCre_mem_bcDegSub _ (by rw [bcLev_bLab]; omega) hX
  · exact carAnn_mem_bcDegSub _ (by rw [bcLev_cLab]; omega) hX

/-- `cₖ` lowers the level by `k`. -/
lemma bcC_mem_bcDegSub (k : ℤ) {d e : ℤ} (he : e = d - k) {X : Finset ℕ →₀ K} (hX : X ∈ bcDegSub K d) :
    bcC K k X ∈ bcDegSub K e := by
  unfold bcC
  split_ifs with h
  · exact carCre_mem_bcDegSub _ (by rw [bcLev_cLab]; omega) hX
  · exact carAnn_mem_bcDegSub _ (by rw [bcLev_bLab]; omega) hX

lemma bcNord_mem_bcDegSub (n l : ℤ) {d e : ℤ} (he : e = d - (n + l)) {X : Finset ℕ →₀ K}
    (hX : X ∈ bcDegSub K d) : bcNord K n l X ∈ bcDegSub K e := by
  unfold bcNord
  split_ifs
  · rw [LinearMap.neg_apply, LinearMap.comp_apply]
    exact Submodule.neg_mem _ (bcC_mem_bcDegSub l (by omega) (bcB_mem_bcDegSub n rfl hX))
  · rw [LinearMap.comp_apply]; exact bcB_mem_bcDegSub n (by omega) (bcC_mem_bcDegSub l rfl hX)

lemma deg_le_of_mem_bcDegSub {X : Finset ℕ →₀ K} {d : ℤ} (hX : X ∈ bcDegSub K d) {t : Finset ℕ}
    (ht : t ∈ X.support) : (bcDeg t : ℤ) = d :=
  (Finsupp.mem_supported K _).mp hX ht

lemma carAnn_single_notMem {x : ℕ} {S : Finset ℕ} (h : x ∉ S) : carAnn K x (single S 1) = 0 := by
  rw [carAnn_single, ite_eq_right h]

lemma bcB_single_eq_zero {n : ℤ} {S : Finset ℕ} (h : (bcDeg S : ℤ) < n) : bcB K n (single S 1) = 0 := by
  unfold bcB
  rw [ite_eq_right (by omega)]
  exact carAnn_single_notMem fun hx => by have := bcLev_le_bcDeg hx; rw [bcLev_cLab] at this; omega

lemma bcC_single_eq_zero {n : ℤ} {S : Finset ℕ} (h : (bcDeg S : ℤ) < n) : bcC K n (single S 1) = 0 := by
  unfold bcC
  rw [ite_eq_right (by omega)]
  exact carAnn_single_notMem fun hx => by have := bcLev_le_bcDeg hx; rw [bcLev_bLab] at this; omega

/-- The terms of the normal-ordered sum outside the window vanish on the state `S`. -/
lemma bcNord_single_eq_zero {m n : ℤ} {S : Finset ℕ} (hn : (bcDeg S : ℤ) + m.natAbs < |n|) :
    bcNord K n (m - n) (single S 1) = 0 := by
  unfold bcNord
  split_ifs with h
  · rw [LinearMap.neg_apply, LinearMap.comp_apply, bcB_single_eq_zero (by rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
      map_zero, neg_zero]
  · rw [LinearMap.comp_apply, bcC_single_eq_zero (by rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), map_zero]

end bc

/-! ### The Virasoro generators -/

section bcVir

variable {K : Type*} [Field K]

variable (K) in
/-- The normal-ordered sum `Σ_{|n| ≤ B} (mλ - n - s) :bₙ c_{m-n}:` over a window. -/
noncomputable def bcLs (lam s : K) (m : ℤ) (B : ℕ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  ∑ n ∈ Finset.Icc (-(B : ℤ)) B, ((m : K) * lam - n - s) • bcNord K n (m - n)

variable (K) in
/-- **The Virasoro generators of the bc system of weight `λ` in the sector shifted by `s`**:
`L_m = Σ_n (mλ - n - s) :bₙ c_{m-n}: + (λ(1 - λ) + s(1 + s))/2 · δ_{m,0}`. Here `bₙ` is the mode `b_{n+s}` and `cₙ` the
mode `c_{n-s}` of the fields `b(z) = Σ_r b_r z^{-r-λ}`, `c(z) = Σ_r c_r z^{-r-(1-λ)}`, so that `{b_r, c_{r'}} = δ_{r+r',0}`
and `L_m = Σ_r (mλ - r) :b_r c_{m-r}:` (`bc_stress_mode_coeff`); the vacuum is killed by `b_r`, `r ≥ 1 + s`, and by
`c_r`, `r ≥ -s`. At `s = 0` the modes are integer (`bcL`); at `s = -λ` they are `b_r`, `r ∈ ℤ - λ`, `c_r`, `r ∈ ℤ + λ`,
on the `SL(2)`-invariant vacuum (`bcLSh_neg_lam_zero_vac`, `bcLSh_neg_lam_neg_one_vac`). On a state of level `d` only
the terms with `|n| ≤ d + |m|` contribute. -/
noncomputable def bcLSh (lam s : K) (m : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  Finsupp.linearCombination K (fun S => bcLs K lam s m (bcDeg S + m.natAbs + 1) (single S 1)) +
    (if m = 0 then (lam * (1 - lam) + s * (1 + s)) / 2 else 0) • LinearMap.id

variable (K) in
/-- **The Virasoro generators of the bc system of weight `λ`** with integer modes: `L_m = Σ_n (mλ - n) :bₙ c_{m-n}: +
λ(1 - λ)/2 · δ_{m,0}`, the sector `s = 0` of `bcLSh` (for half-integer `λ` the Ramond-sector moding). The central charge
does not depend on the sector (`bcLSh_isVirasoroRel`); only the constant of `L₀` does. -/
noncomputable def bcL (lam : K) (m : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) := bcLSh K lam 0 m

/-- **The modes of the stress tensor** `T = -λ b ∂c + (1 - λ)(∂b) c` with `b(z) = Σ_r b_r z^{-r-λ}`,
`c(z) = Σ_r c_r z^{-r-(1-λ)}`: the coefficient of `b_r c_{m-r}` in `L_m = ∮ z^{m+1} T` is
`-λ (-(m - r) - (1 - λ)) + (1 - λ)(-r - λ) = mλ - r`. -/
lemma bc_stress_mode_coeff (lam m r : K) :
    -lam * (-(m - r) - (1 - lam)) + (1 - lam) * (-r - lam) = m * lam - r := by ring

lemma bcLs_single_eq {lam s : K} {m : ℤ} {S : Finset ℕ} {B B' : ℕ} (hB : bcDeg S + m.natAbs ≤ B) (hB' : B ≤ B') :
    bcLs K lam s m B' (single S 1) = bcLs K lam s m B (single S 1) := by
  unfold bcLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  symm
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rw [bcNord_single_eq_zero (by rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), smul_zero]

lemma bcLSh_single (lam s : K) (m : ℤ) (S : Finset ℕ) :
    bcLSh K lam s m (single S 1) = bcLs K lam s m (bcDeg S + m.natAbs + 1) (single S 1) +
      (if m = 0 then (lam * (1 - lam) + s * (1 + s)) / 2 else 0) • single S 1 := by
  rw [bcLSh, LinearMap.add_apply, Finsupp.linearCombination_single, one_smul, LinearMap.smul_apply, LinearMap.id_apply]

lemma bcLSh_eq_bcLs {lam s : K} {m : ℤ} {B : ℕ} {X : Finset ℕ →₀ K}
    (hX : ∀ t ∈ X.support, bcDeg t + m.natAbs ≤ B) :
    bcLSh K lam s m X = bcLs K lam s m B X + (if m = 0 then (lam * (1 - lam) + s * (1 + s)) / 2 else 0) • X := by
  classical
  conv_lhs => rw [← Finsupp.sum_single X]
  conv_rhs => rw [← Finsupp.sum_single X]
  simp only [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← smul_single_one t (X t), map_smul, map_smul, bcLSh_single, smul_add, smul_comm]
  congr 1
  rcases le_total (bcDeg t + m.natAbs + 1) B with h | h
  · rw [bcLs_single_eq (B := bcDeg t + m.natAbs + 1) (B' := B) (by omega) h]
  · rw [bcLs_single_eq (B := B) (B' := bcDeg t + m.natAbs + 1) (hX t ht) h]

lemma support_bcB (k : ℤ) (S : Finset ℕ) : ∀ t ∈ (bcB K k (single S 1)).support, bcDeg t ≤ bcDeg S + k.natAbs :=
  fun t ht => by
    have := deg_le_of_mem_bcDegSub (bcB_mem_bcDegSub k rfl (single_mem_bcDegSub (K := K) rfl)) ht; omega

lemma support_bcC (k : ℤ) (S : Finset ℕ) : ∀ t ∈ (bcC K k (single S 1)).support, bcDeg t ≤ bcDeg S + k.natAbs :=
  fun t ht => by
    have := deg_le_of_mem_bcDegSub (bcC_mem_bcDegSub k rfl (single_mem_bcDegSub (K := K) rfl)) ht; omega

lemma bcLs_comm_bcB (lam s : K) (m k : ℤ) {B : ℕ} (h : (m + k).natAbs ≤ B) (x : Finset ℕ →₀ K) :
    bcLs K lam s m B (bcB K k x) - bcB K k (bcLs K lam s m B x) = ((m : K) * (lam - 1) - k - s) • bcB K (m + k) x := by
  unfold bcLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun n _ => by rw [← smul_sub, bcNord_comm_bcB, smul_smul], Finset.sum_eq_single (m + k)]
  · rw [ite_eq_left (by ring), mul_one]; push_cast; congr 1; ring
  · intro n _ hn; rw [ite_eq_right (by intro e; apply hn; omega), mul_zero, zero_smul]
  · intro hn; exfalso; apply hn; simp only [Finset.mem_Icc]; omega

lemma bcLs_comm_bcC (lam s : K) (m k : ℤ) {B : ℕ} (h : k.natAbs ≤ B) (x : Finset ℕ →₀ K) :
    bcLs K lam s m B (bcC K k x) - bcC K k (bcLs K lam s m B x) = (-((m : K) * lam + k - s)) • bcC K (m + k) x := by
  unfold bcLs
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun n _ => by rw [← smul_sub, bcNord_comm_bcC, smul_neg, smul_smul],
    Finset.sum_eq_single (-k)]
  · rw [ite_eq_left (by ring), mul_one, show m - -k = m + k by ring, ← neg_smul]; push_cast; congr 1; ring
  · intro n _ hn; rw [ite_eq_right (by intro e; apply hn; omega), mul_zero, zero_smul, neg_zero]
  · intro hn; exfalso; apply hn; simp only [Finset.mem_Icc]; omega

/-- **`[L_m, bₖ] = (m(λ - 1) - k - s) b_{m+k}`** in the sector shifted by `s`. -/
theorem bcLSh_comm_bcB (lam s : K) (m k : ℤ) :
    bcLSh K lam s m ∘ₗ bcB K k - bcB K k ∘ₗ bcLSh K lam s m = ((m : K) * (lam - 1) - k - s) • bcB K (m + k) := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  congr 1
  set B := bcDeg S + k.natAbs + m.natAbs + (m + k).natAbs + 1
  rw [bcLSh_eq_bcLs (B := B) (fun t ht => by have := support_bcB (K := K) k S t ht; omega),
    bcLSh_eq_bcLs (B := B) (X := single S 1) (fun t ht => by
      have := Finsupp.support_single_subset ht; rw [Finset.mem_singleton] at this; subst this; omega),
    map_add, map_smul, ← bcLs_comm_bcB lam s m k (B := B) (by omega)]
  abel

/-- **`[L_m, cₖ] = -(mλ + k - s) c_{m+k}`** in the sector shifted by `s`. -/
theorem bcLSh_comm_bcC (lam s : K) (m k : ℤ) :
    bcLSh K lam s m ∘ₗ bcC K k - bcC K k ∘ₗ bcLSh K lam s m = (-((m : K) * lam + k - s)) • bcC K (m + k) := by
  apply Finsupp.lhom_ext; intro S b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
  congr 1
  set B := bcDeg S + k.natAbs + m.natAbs + (m + k).natAbs + 1
  rw [bcLSh_eq_bcLs (B := B) (fun t ht => by have := support_bcC (K := K) k S t ht; omega),
    bcLSh_eq_bcLs (B := B) (X := single S 1) (fun t ht => by
      have := Finsupp.support_single_subset ht; rw [Finset.mem_singleton] at this; subst this; omega),
    map_add, map_smul, ← bcLs_comm_bcC lam s m k (B := B) (by omega)]
  abel

/-- **`[L_m, bₖ] = (m(λ - 1) - k) b_{m+k}`.** -/
theorem bcL_comm_bcB (lam : K) (m k : ℤ) :
    bcL K lam m ∘ₗ bcB K k - bcB K k ∘ₗ bcL K lam m = ((m : K) * (lam - 1) - k) • bcB K (m + k) := by
  simpa only [bcL, sub_zero] using bcLSh_comm_bcB (K := K) lam 0 m k

/-- **`[L_m, cₖ] = -(mλ + k) c_{m+k}`.** -/
theorem bcL_comm_bcC (lam : K) (m k : ℤ) :
    bcL K lam m ∘ₗ bcC K k - bcC K k ∘ₗ bcL K lam m = (-((m : K) * lam + k)) • bcC K (m + k) := by
  simpa only [bcL, sub_zero] using bcLSh_comm_bcC (K := K) lam 0 m k

lemma bcLSh_bcB_apply (lam s : K) (m k : ℤ) (x : Finset ℕ →₀ K) :
    bcLSh K lam s m (bcB K k x) = bcB K k (bcLSh K lam s m x) + ((m : K) * (lam - 1) - k - s) • bcB K (m + k) x := by
  have := congrArg (fun f => f x) (bcLSh_comm_bcB lam s m k)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [← this]; abel

lemma bcLSh_bcC_apply (lam s : K) (m k : ℤ) (x : Finset ℕ →₀ K) :
    bcLSh K lam s m (bcC K k x) = bcC K k (bcLSh K lam s m x) + (-((m : K) * lam + k - s)) • bcC K (m + k) x := by
  have := congrArg (fun f => f x) (bcLSh_comm_bcC lam s m k)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [← this]; abel

/-! ### The defect is a scalar -/

variable (K) in
/-- The defect `[L_m, L_n] - (m - n) L_{m+n}` of the bc generators in the sector shifted by `s`. -/
noncomputable def bcVirDefect (lam s : K) (m n : ℤ) : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K) :=
  bcLSh K lam s m ∘ₗ bcLSh K lam s n - bcLSh K lam s n ∘ₗ bcLSh K lam s m - ((m - n : ℤ) : K) • bcLSh K lam s (m + n)

lemma bcVirDefect_bcB (lam s : K) (m n k : ℤ) (x : Finset ℕ →₀ K) :
    bcVirDefect K lam s m n (bcB K k x) = bcB K k (bcVirDefect K lam s m n x) := by
  simp only [bcVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bcLSh_bcB_apply,
    map_add, map_smul, map_sub]
  rw [show n + (m + k) = m + n + k by ring, show m + (n + k) = m + n + k by ring]
  push_cast
  module

lemma bcVirDefect_bcC (lam s : K) (m n k : ℤ) (x : Finset ℕ →₀ K) :
    bcVirDefect K lam s m n (bcC K k x) = bcC K k (bcVirDefect K lam s m n x) := by
  simp only [bcVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bcLSh_bcC_apply,
    map_add, map_smul, map_sub]
  rw [show n + (m + k) = m + n + k by ring, show m + (n + k) = m + n + k by ring]
  push_cast
  module

lemma carCre_eq_mode (x : ℕ) : (∃ k, carCre K x = bcB K k) ∨ ∃ k, carCre K x = bcC K k := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact Or.inl ⟨-(i : ℤ), by unfold bcB bLab; rw [ite_eq_left (by omega)]; congr 1; omega⟩
  · exact Or.inr ⟨-1 - (i : ℤ), by unfold bcC cLab; rw [ite_eq_left (by omega)]; congr 1; omega⟩

lemma carAnn_eq_mode (x : ℕ) : (∃ k, carAnn K x = bcB K k) ∨ ∃ k, carAnn K x = bcC K k := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact Or.inr ⟨(i : ℤ), by unfold bcC bLab; rw [ite_eq_right (by omega)]; congr 1⟩
  · exact Or.inl ⟨(i : ℤ) + 1, by unfold bcB cLab; rw [ite_eq_right (by omega)]; congr 1⟩

/-- **The defect is a scalar**, its vacuum coefficient on the vacuum. -/
lemma bcVirDefect_eq (lam s : K) (m n : ℤ) :
    bcVirDefect K lam s m n = (bcVirDefect K lam s m n (carVac (K := K)) ∅) • LinearMap.id := by
  have hcomm : ∀ (A : (Finset ℕ →₀ K) →ₗ[K] (Finset ℕ →₀ K)),
      ((∃ k, A = bcB K k) ∨ ∃ k, A = bcC K k) → ∀ X, bcVirDefect K lam s m n (A X) = A (bcVirDefect K lam s m n X) := by
    rintro A (⟨k, rfl⟩ | ⟨k, rfl⟩) X
    · exact bcVirDefect_bcB lam s m n k X
    · exact bcVirDefect_bcC lam s m n k X
  refine car_eq_smul_of_comm (fun x X => hcomm _ (carCre_eq_mode x) X) ?_
  refine car_eq_smul_vac_of_ann fun x => ?_
  rw [← hcomm _ (carAnn_eq_mode x), carAnn_vac, map_zero]

/-! ### Grading and the vacuum -/

lemma bcLSh_mem_bcDegSub (lam s : K) (m : ℤ) {d e : ℤ} (he : e = d - m) {X : Finset ℕ →₀ K}
    (hX : X ∈ bcDegSub K d) : bcLSh K lam s m X ∈ bcDegSub K e := by
  refine map_mem_bcDegSub (fun S hS => ?_) hX
  rw [bcLSh_single, bcLs, LinearMap.sum_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun n _ => ?_) ?_
  · rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (bcNord_mem_bcDegSub n (m - n) (by omega) (single_mem_bcDegSub hS))
  · split_ifs with h
    · exact Submodule.smul_mem _ _ (single_mem_bcDegSub (by omega))
    · rw [zero_smul]; exact Submodule.zero_mem _

lemma bcDeg_empty : bcDeg ∅ = 0 := by simp [bcDeg]

lemma carVac_mem_bcDegSub : carVac (K := K) ∈ bcDegSub K 0 := single_mem_bcDegSub (by rw [bcDeg_empty]; rfl)

/-- **Off the diagonal the scalar vanishes.** -/
lemma bcVirDefect_vac_of_ne (lam s : K) {m n : ℤ} (hmn : m + n ≠ 0) :
    bcVirDefect K lam s m n (carVac (K := K)) ∅ = 0 := by
  have hv := carVac_mem_bcDegSub (K := K)
  have hD : bcVirDefect K lam s m n (carVac (K := K)) ∈ bcDegSub K (-(m + n)) := by
    simp only [bcVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.smul_mem _ _ ?_)
    · exact bcLSh_mem_bcDegSub lam s m (by ring) (bcLSh_mem_bcDegSub lam s n rfl hv)
    · exact bcLSh_mem_bcDegSub lam s n (by ring) (bcLSh_mem_bcDegSub lam s m rfl hv)
    · exact bcLSh_mem_bcDegSub lam s (m + n) (by ring) hv
  by_contra h
  have := deg_le_of_mem_bcDegSub hD (Finsupp.mem_support_iff.mpr h)
  rw [bcDeg_empty] at this
  omega

lemma bcB_vac {n : ℤ} (hn : 1 ≤ n) : bcB K n (carVac (K := K)) = 0 := by
  unfold bcB; rw [ite_eq_right (by omega)]; exact carAnn_vac _

lemma bcC_vac {n : ℤ} (hn : 0 ≤ n) : bcC K n (carVac (K := K)) = 0 := by
  unfold bcC; rw [ite_eq_right (by omega)]; exact carAnn_vac _

/-- `L_m |0⟩ = 0` for `m ≥ 1`. -/
lemma bcLSh_vac_pos (lam s : K) {m : ℤ} (hm : 1 ≤ m) : bcLSh K lam s m (carVac (K := K)) = 0 := by
  rw [carVac, bcLSh_single, ite_eq_right (by omega), zero_smul, add_zero, bcLs, LinearMap.sum_apply,
    Finset.sum_eq_zero]
  intro n _
  rw [LinearMap.smul_apply, ← carVac]
  unfold bcNord
  split_ifs with h
  · rw [LinearMap.neg_apply, LinearMap.comp_apply, bcB_vac h.1, map_zero, neg_zero, smul_zero]
  · rw [LinearMap.comp_apply, bcC_vac (by omega), map_zero, smul_zero]

/-- `L₀ |0⟩ = (λ(1 - λ) + s(1 + s))/2 |0⟩`. -/
lemma bcLSh_zero_vac (lam s : K) :
    bcLSh K lam s 0 (carVac (K := K)) = ((lam * (1 - lam) + s * (1 + s)) / 2) • carVac (K := K) := by
  rw [carVac, bcLSh_single, ite_eq_left rfl, bcLs, LinearMap.sum_apply, Finset.sum_eq_zero, zero_add]
  intro n _
  rw [LinearMap.smul_apply, ← carVac]
  unfold bcNord
  split_ifs with h
  · rw [LinearMap.neg_apply, LinearMap.comp_apply, bcB_vac h.1, map_zero, neg_zero, smul_zero]
  · rw [LinearMap.comp_apply, bcC_vac (by omega), map_zero, smul_zero]

/-- The vacuum coefficient of `bₖ c₋ₖ |0⟩`: `1` for `k ≥ 1`, else `0`. -/
lemma bcB_bcC_vac_coeff (k : ℤ) :
    bcB K k (bcC K (-k) (carVac (K := K))) ∅ = if 1 ≤ k then 1 else 0 := by
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk]
    unfold bcB bcC
    rw [ite_eq_right (show ¬k ≤ 0 by omega), ite_eq_left (show -k ≤ -1 by omega), carVac, carCre_single, ite_eq_right (Finset.notMem_empty _),
      map_smul, carAnn_single, show (-1 - -k).toNat = k.toNat - 1 by omega, insert_empty_eq,
      ite_eq_left (Finset.mem_singleton_self _), Finset.erase_singleton]
    simp [carSign, Finset.filter_singleton]
  · rw [ite_eq_right hk, bcC_vac (by omega), map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- The vacuum coefficient of `L_m :bₙ c_{-m-n}: |0⟩`, `m ≥ 1`, term by term. -/
lemma bcLSh_nord_vac_coeff (lam s : K) {m : ℤ} (hm : 1 ≤ m) (n : ℤ) :
    bcLSh K lam s m (bcNord K n (-m - n) (carVac (K := K))) ∅ =
      ((m : K) * (lam - 1) - n - s) * (if n ≤ 0 ∧ 1 ≤ m + n then 1 else 0) := by
  unfold bcNord
  by_cases h : 1 ≤ n ∧ -m - n ≤ -1
  · rw [ite_eq_left h, LinearMap.neg_apply, LinearMap.comp_apply, bcB_vac h.1, map_zero, neg_zero, map_zero,
      ite_eq_right (by omega), mul_zero]
    rfl
  · rw [ite_eq_right h, LinearMap.comp_apply, bcLSh_bcB_apply, bcLSh_bcC_apply, bcLSh_vac_pos lam s hm, map_zero, zero_add,
      map_smul, show m + (-m - n) = -n by ring, show -m - n = -(m + n) by ring]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, bcB_bcC_vac_coeff]
    rw [ite_eq_right (by omega)]
    by_cases h2 : 1 ≤ m + n
    · rw [ite_eq_left h2, ite_eq_left ⟨by omega, h2⟩]; push_cast; ring
    · rw [ite_eq_right h2, ite_eq_right (fun h' => h2 h'.2)]; ring

variable [CharZero K]

/-- `Σ_{-m<n≤0} 1 = m`, `Σ n = -m(m - 1)/2`, `Σ n² = m(m - 1)(2m - 1)/6`. -/
lemma sum_Ioc_neg (m : ℕ) :
    ∑ _n ∈ Finset.Ioc (-(m : ℤ)) 0, (1 : K) = m ∧ ∑ n ∈ Finset.Ioc (-(m : ℤ)) 0, (n : K) = -(m : K) * (m - 1) / 2 ∧
      ∑ n ∈ Finset.Ioc (-(m : ℤ)) 0, (n : K) ^ 2 = (m : K) * (m - 1) * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : Finset.Ioc (-((m + 1 : ℕ) : ℤ)) 0 = insert (-(m : ℤ)) (Finset.Ioc (-(m : ℤ)) 0) := by
      ext; simp; omega
    have hn : -(m : ℤ) ∉ Finset.Ioc (-(m : ℤ)) 0 := by simp
    rw [hs, Finset.sum_insert hn, Finset.sum_insert hn, Finset.sum_insert hn, ih.1, ih.2.1, ih.2.2]
    push_cast
    refine ⟨by ring, by field_simp; ring, by field_simp; ring⟩

/-- **The diagonal scalar**: `[L_m, L₋ₘ] - 2m L₀ = -2(6λ² - 6λ + 1)(m³ - m)/12` on the vacuum, `m > 0`, in every
sector. -/
lemma bcVirDefect_vac_diag (lam s : K) (m : ℕ+) :
    bcVirDefect K lam s m (-(m : ℤ)) (carVac (K := K)) ∅ =
      -2 * (6 * lam ^ 2 - 6 * lam + 1) * (((m : K) ^ 3 - m) / 12) := by
  have hm : (1 : ℤ) ≤ m := by have := m.pos; omega
  simp only [bcVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bcLSh_vac_pos lam s hm,
    map_zero, show (m : ℤ) + -(m : ℤ) = 0 by ring, bcLSh_zero_vac]
  rw [carVac, bcLSh_single, ite_eq_right (by omega), zero_smul, add_zero, bcLs, LinearMap.sum_apply, map_sum,
    ← carVac]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul, bcLSh_nord_vac_coeff lam s hm, sub_zero]
  set A : K := -((m : K) ^ 2 * (lam * (lam - 1))) + (m : K) * s + s ^ 2 with hA
  have e : ∀ n ∈ Finset.Icc (-((bcDeg ∅ + (-(m : ℤ)).natAbs + 1 : ℕ) : ℤ)) ((bcDeg ∅ + (-(m : ℤ)).natAbs + 1 : ℕ) : ℤ),
      (((-(m : ℤ) : ℤ) : K) * lam - n - s) *
          ((((m : ℤ) : K) * (lam - 1) - n - s) * (if n ≤ 0 ∧ 1 ≤ (m : ℤ) + n then 1 else 0)) =
        if n ∈ Finset.Ioc (-(m : ℤ)) 0 then A + ((m : K) + 2 * s) * n + (n : K) ^ 2 else 0 := by
    intro n _
    by_cases h : n ≤ 0 ∧ 1 ≤ (m : ℤ) + n
    · rw [ite_eq_left h, ite_eq_left (by simp; omega), hA]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (by simp; omega), mul_zero, mul_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (fun n hn => by simp [bcDeg_empty] at hn ⊢; omega), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨s0, s1, s2⟩ := sum_Ioc_neg (K := K) m
  rw [show ∑ _n ∈ Finset.Ioc (-(m : ℤ)) 0, A = (∑ _n ∈ Finset.Ioc (-(m : ℤ)) 0, (1 : K)) * A by
      rw [Finset.sum_mul]; simp only [one_mul],
    s0, s1, s2, hA]
  simp only [carVac, Finsupp.single_eq_same]
  push_cast
  ring

/-- **The bc system of weight `λ` has central charge `c = -2(6λ² - 6λ + 1)` in every sector**: on its whole Fock
module, for every shift `s` and all `m, n ∈ ℤ`, `[L_m, L_n] = (m - n) L_{m+n} + c (m³ - m)/12 · δ_{m+n,0}`. -/
theorem bcLSh_isVirasoroRel (lam s : K) : IsVirasoroRel (bcLSh K lam s) (-2 * (6 * lam ^ 2 - 6 * lam + 1)) := by
  intro m n
  have h := bcVirDefect_eq (K := K) lam s m n
  have hc : bcVirDefect K lam s m n (carVac (K := K)) ∅ =
      if m + n = 0 then -2 * (6 * lam ^ 2 - 6 * lam + 1) * (((m : K) ^ 3 - m) / 12) else 0 := by
    split_ifs with hmn
    · obtain rfl : n = -m := by omega
      rcases int_trichotomy_pnat m with ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩
      · have e := bcVirDefect_vac_diag (K := K) lam s a
        simp only [bcVirDefect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, neg_neg, show -(a : ℤ) + a = 0 by ring,
          show (a : ℤ) + -(a : ℤ) = 0 by ring] at e ⊢
        push_cast at e ⊢
        linear_combination -e
      · simp [bcVirDefect]
      · rw [bcVirDefect_vac_diag]; push_cast; ring
    · exact bcVirDefect_vac_of_ne lam s hmn
  rw [hc, bcVirDefect] at h
  rw [← h]; abel

/-- **The bc system of weight `λ` has central charge `c = -2(6λ² - 6λ + 1)`** with integer modes: on its whole Fock
module, for all `m, n ∈ ℤ`, `[L_m, L_n] = (m - n) L_{m+n} + c (m³ - m)/12 · δ_{m+n,0}`. -/
theorem bcL_isVirasoroRel (lam : K) : IsVirasoroRel (bcL K lam) (-2 * (6 * lam ^ 2 - 6 * lam + 1)) :=
  bcLSh_isVirasoroRel lam 0

/-- `L₀ |0⟩ = λ(1 - λ)/2 |0⟩` with integer modes. -/
lemma bcL_zero_vac (lam : K) : bcL K lam 0 (carVac (K := K)) = (lam * (1 - lam) / 2) • carVac (K := K) := by
  rw [bcL, bcLSh_zero_vac]; congr 1; ring

/-- **The sector of the sources, `s = -λ`** (modes `b_r`, `r ∈ ℤ - λ`, and `c_r`, `r ∈ ℤ + λ`): `L₀ |0⟩ = 0`. -/
lemma bcLSh_neg_lam_zero_vac (lam : K) : bcLSh K lam (-lam) 0 (carVac (K := K)) = 0 := by
  rw [bcLSh_zero_vac, show (lam * (1 - lam) + -lam * (1 + -lam)) / 2 = 0 by ring, zero_smul]

omit [CharZero K] in
/-- **The sector of the sources, `s = -λ`**: `L₋₁ |0⟩ = 0`, so with `L₀ |0⟩ = L₁ |0⟩ = 0` the vacuum is
`SL(2)`-invariant. -/
lemma bcLSh_neg_lam_neg_one_vac (lam : K) : bcLSh K lam (-lam) (-1) (carVac (K := K)) = 0 := by
  rw [carVac, bcLSh_single, ite_eq_right (by omega), zero_smul, add_zero, bcLs, LinearMap.sum_apply,
    Finset.sum_eq_zero]
  intro n _
  rw [LinearMap.smul_apply, ← carVac]
  by_cases hn : n = 0
  · subst hn
    rw [show ((((-1 : ℤ) : ℤ) : K) * lam - ((0 : ℤ) : K) - -lam) = 0 by push_cast; ring, zero_smul]
  · unfold bcNord
    split_ifs with h
    · rw [LinearMap.neg_apply, LinearMap.comp_apply, bcB_vac h.1, map_zero, neg_zero, smul_zero]
    · rw [LinearMap.comp_apply, bcC_vac (by omega), map_zero, smul_zero]

end bcVir


/-- **The bc system at `λ = 2` has `c = -26`.** -/
theorem bcL_two_isVirasoroRel {K : Type*} [Field K] [CharZero K] : IsVirasoroRel (bcL K 2) (-26) := by
  have h := bcL_isVirasoroRel (K := K) 2
  norm_num at h
  exact h

end Lightlike.CFT
