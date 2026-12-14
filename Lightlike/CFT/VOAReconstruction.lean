import Lightlike.CFT.VOAFields

/-!
# The reconstruction theorem for vertex algebras

Fields `a^s` (`s ∈ S`) on `V`, in modes (`IsVField`), that are pairwise local (`VLocal`), translation covariant for an
operator `T` (`VCov`), with `a^s(z)|0⟩` regular and `T|0⟩ = 0`, and such that the monomials
`a^{s₁}_(k₁) ⋯ a^{s_r}_(k_r) |0⟩` (`vMono`) span `V`, extend to a state-field correspondence (`vRecY`): the state
`a^{s₁}_(k₁) ⋯ a^{s_r}_(k_r) |0⟩` goes to the iterated `n`-th product `a^{s₁}_(k₁) (⋯ (a^{s_r}_(k_r) id))` of fields
(`vNth`, Dong's lemma `vlocal_vNth` for locality). It is well defined because a translation-covariant field that is
local with every generator and kills `|0⟩` in all modes `n ≥ -1` is zero (`vfield_eq_zero`). `vReconstruction` lists
the axioms it satisfies; `vRecY_mode_mem` carries a grading of the generators to all fields. `vToVO` repackages a
family of fields as a linear map into Mathlib's `VertexOperator`.

This is the reconstruction theorem of vertex algebra theory, stated with locality in place of the Borcherds identity;
no source location has been compared with it yet.
-/

open Finsupp

namespace Lightlike.CFT

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

section locality

/-- Locality as the vanishing of `(w - u)^N` on the commutator array. -/
lemma vlocal_iff {A B : ℤ → Module.End K V} {N : ℕ} :
    VLocal A B N ↔ ∀ x : V, ((vdwu K V) ^ N) (fun _ b c => A b (B c x) - B c (A b x)) = 0 := by
  constructor
  · intro h x; ext a b c; rw [vdwu_pow_apply]; exact vlocal_apply h b c x
  · intro h p q; ext x
    have := congrArg (fun F => F 0 p q) (h x)
    simp only [vdwu_pow_apply, Pi.zero_apply] at this
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.zero_apply] using this

lemma VLocal.mono {A B : ℤ → Module.End K V} {N N' : ℕ} (h : VLocal A B N) (hN : N ≤ N') : VLocal A B N' := by
  rw [vlocal_iff] at h ⊢
  intro x
  rw [show N' = (N' - N) + N by omega, pow_add, Module.End.mul_apply, h x, map_zero]

lemma VLocal.add_right {A B B' : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N) (h' : VLocal A B' N) :
    VLocal A (B + B') N := fun p q => by
  have e : ∀ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) •
      (A (p + N - i) ∘ₗ (B + B') (q + i) - (B + B') (q + i) ∘ₗ A (p + N - i)) =
    ((-1 : K) ^ i * (N.choose i : K)) • (A (p + N - i) ∘ₗ B (q + i) - B (q + i) ∘ₗ A (p + N - i)) +
    ((-1 : K) ^ i * (N.choose i : K)) • (A (p + N - i) ∘ₗ B' (q + i) - B' (q + i) ∘ₗ A (p + N - i)) := by
    intro i _; simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp]; module
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, h p q, h' p q, add_zero]

lemma VLocal.smul_right {A B : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N) (r : K) : VLocal A (r • B) N :=
  fun p q => by
  have e : ∀ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) •
      (A (p + N - i) ∘ₗ (r • B) (q + i) - (r • B) (q + i) ∘ₗ A (p + N - i)) =
    r • (((-1 : K) ^ i * (N.choose i : K)) • (A (p + N - i) ∘ₗ B (q + i) - B (q + i) ∘ₗ A (p + N - i))) := by
    intro i _; simp only [Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp]; module
  rw [Finset.sum_congr rfl e, ← Finset.smul_sum, h p q, smul_zero]

lemma vlocal_zero_right (A : ℤ → Module.End K V) (N : ℕ) : VLocal A 0 N := fun p q => by simp

/-- Locality is symmetric. -/
lemma VLocal.symm {A B : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N) : VLocal B A N := fun p q => by
  have h1 := h q p
  rw [← Finset.sum_range_reflect] at h1
  have e : ∀ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) •
      (B (p + N - i) ∘ₗ A (q + i) - A (q + i) ∘ₗ B (p + N - i)) =
      ((-1 : K) ^ (N + 1)) • (((-1 : K) ^ (N + 1 - 1 - i) * (N.choose (N + 1 - 1 - i) : K)) •
        (A (q + N - (N + 1 - 1 - i : ℕ)) ∘ₗ B (p + (N + 1 - 1 - i : ℕ)) -
          B (p + (N + 1 - 1 - i : ℕ)) ∘ₗ A (q + N - (N + 1 - 1 - i : ℕ)))) := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show N + 1 - 1 - i = N - i by omega, Nat.choose_symm hiN, Nat.cast_sub hiN,
      show q + (N : ℤ) - ((N : ℤ) - i) = q + i by ring, show p + ((N : ℤ) - i) = p + N - i by ring, smul_smul]
    have hs : (-1 : K) ^ (N + 1) * ((-1 : K) ^ (N - i) * (N.choose i : K)) = -((-1 : K) ^ i * (N.choose i : K)) := by
      rw [← mul_assoc, ← pow_add, show N + 1 + (N - i) = i + 1 + 2 * (N - i) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one, pow_succ]
      ring
    rw [hs, neg_smul, ← smul_neg, neg_sub]
  rw [Finset.sum_congr rfl e, ← Finset.smul_sum, h1, smul_zero]

end locality

/-! ### Translation covariance -/

section covariance

/-- `(j + 1) C(n, j + 1) = (n - j) C(n, j)`. -/
lemma ring_choose_succ_mul (r : ℤ) (j : ℕ) : ((j + 1 : ℕ) : ℤ) * Ring.choose r (j + 1) = Ring.choose r j * (r - j) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ j)
  rw [Nat.choose_succ_self_right, show j + 1 - j = 1 by omega, Ring.choose_one_right, nsmul_eq_mul] at h
  exact h

/-- `(j + 1) α^n_{j+1} = -(n - j) α^n_j`. -/
lemma vAlpha_succ_mul (n : ℤ) (j : ℕ) :
    ((j + 1 : ℕ) : K) * vAlpha (K := K) n (j + 1) = -(((n - j : ℤ) : K) * vAlpha (K := K) n j) := by
  have h := congrArg (fun z : ℤ => (z : K)) (ring_choose_succ_mul n j)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub] at h
  simp only [vAlpha, pow_succ, Int.cast_sub, Int.cast_natCast]
  linear_combination (-(-1 : K) ^ j) * h

variable (K) in
/-- **Translation covariance** of a field: `[T, A_(n)] = -n A_(n-1)`, i.e. `[T, A(z)] = ∂_z A(z)`. -/
def VCov (T : Module.End K V) (A : ℤ → Module.End K V) : Prop :=
  ∀ n : ℤ, T ∘ₗ A n - A n ∘ₗ T = (-(n : K)) • A (n - 1)

lemma VCov.apply {T : Module.End K V} {A : ℤ → Module.End K V} (h : VCov K T A) (n : ℤ) (x : V) :
    T (A n x) = A n (T x) - (n : K) • A (n - 1) x := by
  have := congrArg (fun f => f x) (h n)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
  rw [neg_smul, sub_eq_iff_eq_add] at this; rw [this]; abel

/-- The `|w| < |z|` part of the covariance computation. -/
lemma cov_sum_P (n m : ℤ) (f : ℕ → V) (L : ℕ) (hL : f (L + 1) = 0) :
    ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • (((m + j : ℤ) : K) • f j + ((n - j : ℤ) : K) • f (j + 1)) =
      (m : K) • ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • f j := by
  have h1 : ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • (((n - j : ℤ) : K) • f (j + 1)) =
      -∑ j ∈ Finset.range (L + 2), ((j : ℕ) : K) • vAlpha (K := K) n j • f j := by
    rw [Finset.sum_range_succ' (fun j => ((j : ℕ) : K) • vAlpha (K := K) n j • f j) (L + 1)]
    simp only [Nat.cast_zero, zero_smul, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, ← neg_smul, vAlpha_succ_mul, neg_neg, mul_comm]
  have h2 : ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • (((m + j : ℤ) : K) • f j) =
      ∑ j ∈ Finset.range (L + 2), vAlpha (K := K) n j • (((m + j : ℤ) : K) • f j) := by
    rw [Finset.sum_range_succ _ (L + 1), hL]; simp
  have h3 : ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • f j =
      ∑ j ∈ Finset.range (L + 2), vAlpha (K := K) n j • f j := by
    rw [Finset.sum_range_succ _ (L + 1), hL]; simp
  simp only [smul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; module

/-- The `|z| < |w|` part of the covariance computation. -/
lemma cov_sum_M (n m : ℤ) (g : ℕ → V) (L : ℕ) (hL : g L = 0) :
    ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • (((n + m - j : ℤ) : K) • g j) +
      ∑ j ∈ Finset.range L, vAlpha (K := K) n (j + 1) • (((j + 1 : ℕ) : K) • g j) =
      (m : K) • ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • g j := by
  have h1 : ∑ j ∈ Finset.range L, vAlpha (K := K) n (j + 1) • (((j + 1 : ℕ) : K) • g j) =
      -∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • (((n - j : ℤ) : K) • g j) := by
    rw [Finset.sum_range_succ _ L, hL, smul_zero, smul_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul, mul_comm, vAlpha_succ_mul, ← neg_smul, mul_comm]
  rw [h1, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; module

/-- **The `n`-th product of translation-covariant fields is translation covariant.** -/
theorem vcov_vNth (n : ℤ) {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) {T : Module.End K V}
    (hTA : VCov K T A) (hTB : VCov K T B) : VCov K T (vNth K n A B hA hB) := by
  intro m
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, vNth_apply, vResP, vResM, arrAB,
    arrBA]
  obtain ⟨NB, hNB⟩ := hB x
  obtain ⟨NB', hNB'⟩ := hB (T x)
  obtain ⟨NA, hNA⟩ := hA x
  obtain ⟨NA', hNA'⟩ := hA (T x)
  set L : ℕ := (max (max (NB - m + 1) (NB' - m)) (max NA NA')).toNat
  have hL1 : NB ≤ m - 1 + L := by have := le_max_left (max (NB - m + 1) (NB' - m)) (max NA NA'); omega
  have hL2 : NB' ≤ m + L := by have := le_max_left (max (NB - m + 1) (NB' - m)) (max NA NA'); omega
  have hL3 : NA ≤ (L : ℤ) := by have := le_max_right (max (NB - m + 1) (NB' - m)) (max NA NA'); omega
  have hL4 : NA' ≤ (L : ℤ) := by have := le_max_right (max (NB - m + 1) (NB' - m)) (max NA NA'); omega
  -- all the residue sums are finite sums over `j ≤ L`
  rw [finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hNB (m + j) (by omega), map_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hNA j (by omega), map_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hNB' (m + j) (by omega), map_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hNA' j (by omega), map_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hNB (m - 1 + j) (by omega), map_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hNA j (by omega), map_zero, smul_zero])]
  set f : ℕ → V := fun j => A (n - j) (B (m - 1 + j) x)
  set g : ℕ → V := fun j => B (n + (m - 1) - j) (A j x)
  have hfL : f (L + 1) = 0 := by simp only [f]; rw [hNB _ (by push_cast; omega), map_zero]
  have hgL : g L = 0 := by simp only [g]; rw [hNA _ hL3, map_zero]
  have eP : T (∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • A (n - j) (B (m + j) x)) -
      ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • A (n - j) (B (m + j) (T x)) =
      -((m : K) • ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • f j) := by
    rw [map_sum, ← Finset.sum_sub_distrib, ← cov_sum_P n m f L hfL, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hTA.apply, hTB.apply, map_sub, map_smul]
    simp only [f]
    rw [show m + (j : ℤ) - 1 = m - 1 + j by ring, show n - (j : ℤ) - 1 = n - ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show m + (j : ℤ) = m - 1 + ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    push_cast
    module
  have eM : T (∑ j ∈ Finset.range (L + 1), ((-1 : K) ^ n * vAlpha (K := K) n j) • B (n + m - j) (A j x)) -
      ∑ j ∈ Finset.range (L + 1), ((-1 : K) ^ n * vAlpha (K := K) n j) • B (n + m - j) (A j (T x)) =
      -((-1 : K) ^ n • ((m : K) • ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • g j)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    have term : ∀ j ∈ Finset.range (L + 1),
        T (((-1 : K) ^ n * vAlpha (K := K) n j) • B (n + m - j) (A j x)) -
          ((-1 : K) ^ n * vAlpha (K := K) n j) • B (n + m - j) (A j (T x)) =
        -((-1 : K) ^ n • (vAlpha (K := K) n j • (((n + m - j : ℤ) : K) • g j) +
          vAlpha (K := K) n j • (((j : ℕ) : K) • B (n + m - j) (A (j - 1) x)))) := by
      intro j _
      rw [map_smul, hTB.apply, hTA.apply, map_sub, map_smul]
      simp only [g]
      rw [show n + m - (j : ℤ) - 1 = n + (m - 1) - j by ring]
      push_cast
      module
    rw [Finset.sum_congr rfl term, Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
    congr 2
    rw [← cov_sum_M n m g L hgL]
    congr 1
    rw [Finset.sum_range_succ' (fun j => vAlpha (K := K) n j • (((j : ℕ) : K) • B (n + m - j) (A (j - 1) x)))]
    simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g]
    rw [show n + m - ((j + 1 : ℕ) : ℤ) = n + (m - 1) - j by push_cast; ring,
      show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring]
  rw [map_sub]
  have hR : ∑ j ∈ Finset.range (L + 1), ((-1 : K) ^ n * vAlpha (K := K) n j) • B (n + (m - 1) - j) (A j x) =
      (-1 : K) ^ n • ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • g j := by
    rw [Finset.smul_sum]; simp only [g, smul_smul]
  have hR2 : ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • A (n - j) (B (m - 1 + j) x) =
      ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • f j := rfl
  rw [hR, hR2]
  linear_combination (norm := module) eP - eM

end covariance

/-! ### Creation and Goddard's uniqueness theorem -/

section uniqueness

/-- The `n`-th product of creative fields is creative: `(A_(n) B)_(m) |0⟩ = 0` for `m ≥ 0`, and
`(A_(n) B)_(-1) |0⟩ = A_(n) B_(-1) |0⟩`. -/
lemma vNth_vac (n : ℤ) {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) {vac : V}
    (hAv : ∀ k : ℤ, 0 ≤ k → A k vac = 0) (hBv : ∀ k : ℤ, 0 ≤ k → B k vac = 0) (m : ℤ) (hm : -1 ≤ m) :
    vNth K n A B hA hB m vac = if m = -1 then A n (B (-1) vac) else 0 := by
  rw [vNth_apply, vResP, vResM]
  have h2 : (∑ᶠ j : ℕ, ((-1 : K) ^ n * vAlpha (K := K) n j) • arrBA A B vac j (n + m - j) 0) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun j => by simp [arrBA, hAv j (by omega)]
  rw [h2, sub_zero]
  split_ifs with h
  · subst h
    rw [finsum_eq_single _ 0 fun j hj => by
      simp [arrAB, hBv (-1 + j) (by have := Nat.pos_of_ne_zero hj; omega)]]
    simp [arrAB, vAlpha_zero]
  · exact finsum_eq_zero_of_forall_eq_zero fun j => by simp [arrAB, hBv (m + j) (by omega)]

variable {S : Type*}

/-- The monomial `a^{s₁}_(k₁) ⋯ a^{s_r}_(k_r) |0⟩` of a word in generating fields. -/
def vMono (a : S → ℤ → Module.End K V) (vac : V) : List (S × ℤ) → V
  | [] => vac
  | (s, k) :: w => a s k (vMono a vac w)

/-- **Goddard's uniqueness theorem**: a field `G` local with every generating field `a^s`, with `G(z)|0⟩ = 0`,
vanishes on every monomial `a^{s₁}_(k₁) ⋯ |0⟩`. -/
theorem vfield_mono_eq_zero {a : S → ℤ → Module.End K V} (ha : ∀ s, IsVField (a s)) {vac : V}
    {G : ℤ → Module.End K V} (hloc : ∀ s, ∃ N, VLocal G (a s) N) (hvac : ∀ n, G n vac = 0) :
    ∀ (w : List (S × ℤ)) (n : ℤ), G n (vMono a vac w) = 0 := by
  intro w
  induction w with
  | nil => exact hvac
  | cons sk w ih =>
    obtain ⟨s, k⟩ := sk
    obtain ⟨N, hN⟩ := hloc s
    obtain ⟨Q, hQ⟩ := ha s (vMono a vac w)
    -- `d(p, q) = G_(p) a^s_(q) y` vanishes for `q ≥ Q`, and the locality relation fills in the rest downward
    have key : ∀ t : ℕ, ∀ q : ℤ, Q - t ≤ q → ∀ p, G p (a s q (vMono a vac w)) = 0 := by
      intro t
      induction t with
      | zero => intro q hq p; rw [hQ q (by omega), map_zero]
      | succ t iht =>
        intro q hq p
        by_cases hq' : Q - t ≤ q
        · exact iht q hq' p
        have h := vlocal_apply hN (p - N) q (vMono a vac w)
        simp only [ih, map_zero, sub_zero] at h
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
          rw [iht (q + (i + 1 : ℕ)) (by push_cast; omega), smul_zero], zero_add] at h
        simpa [show p - N + N - 0 = p by ring] using h
    intro n
    exact key (Q - k).toNat k (by omega) n

end uniqueness

/-! ### The fields of the words in the generators -/

section words

variable (K V) in
/-- The identity field `Y(|0⟩, z) = id`. -/
def idModes : ℤ → Module.End K V := fun n => if n = -1 then LinearMap.id else 0

lemma isVField_idModes : IsVField (idModes K V) := fun _ => ⟨0, fun n hn => by simp [idModes, show n ≠ -1 by omega]⟩

lemma vlocal_idModes (A : ℤ → Module.End K V) (N : ℕ) : VLocal A (idModes K V) N := fun p q => by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : q + i = -1 <;> simp [idModes, h]

lemma vcov_idModes (T : Module.End K V) : VCov K T (idModes K V) := fun n => by
  by_cases h : n = -1
  · subst h; simp [idModes]
  · by_cases h0 : n = 0
    · subst h0; simp [idModes]
    · simp [idModes, h, show n - 1 ≠ -1 by omega]

/-- Dong's lemma with the orders left implicit. -/
lemma vlocal_vNth_exists (k : ℤ) {A B C : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B)
    (hAB : ∃ N, VLocal A B N) (hAC : ∃ N, VLocal A C N) (hBC : ∃ N, VLocal B C N) :
    ∃ N, VLocal (vNth K k A B hA hB) C N := by
  obtain ⟨N₀, h₀⟩ := hAB; obtain ⟨N₁, h₁⟩ := hAC; obtain ⟨N₂, h₂⟩ := hBC
  exact ⟨N₂ + (N₀ + k.toNat + N₁ - k).toNat, vlocal_vNth k hA hB (h₀.mono (Nat.le_add_right N₀ k.toNat)) h₁ h₂
    (by push_cast; omega)⟩

variable {S : Type*} (a : S → ℤ → Module.End K V) (ha : ∀ s, IsVField (a s))

/-- The field of a word: `F([]) = id`, `F((s, k) :: w) = a^s_(k) F(w)`, the `k`-th product. -/
noncomputable def vWordF : List (S × ℤ) → {f : ℤ → Module.End K V // IsVField f}
  | [] => ⟨idModes K V, isVField_idModes⟩
  | (s, k) :: w => ⟨vNth K k (a s) (vWordF w).1 (ha s) (vWordF w).2, isVField_vNth k (ha s) (vWordF w).2⟩

variable {a ha}

lemma vWordF_local_gen (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) :
    ∀ (w : List (S × ℤ)) (s : S), ∃ N, VLocal (a s) (vWordF a ha w).1 N := by
  intro w
  induction w with
  | nil => intro s; exact ⟨0, vlocal_idModes _ 0⟩
  | cons sk w ih =>
    obtain ⟨t, k⟩ := sk
    intro s
    obtain ⟨N, hN⟩ := vlocal_vNth_exists k (ha t) (vWordF a ha w).2 (ih t) (hloc t s)
      (by obtain ⟨N, h⟩ := ih s; exact ⟨N, h.symm⟩)
    exact ⟨N, hN.symm⟩

lemma vWordF_local (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) :
    ∀ w w' : List (S × ℤ), ∃ N, VLocal (vWordF a ha w).1 (vWordF a ha w').1 N := by
  intro w
  induction w with
  | nil => intro w'; exact ⟨0, (vlocal_idModes _ 0).symm⟩
  | cons sk w ih =>
    obtain ⟨s, k⟩ := sk
    intro w'
    exact vlocal_vNth_exists k (ha s) (vWordF a ha w).2 (vWordF_local_gen hloc w s)
      (vWordF_local_gen hloc w' s) (ih w')

lemma vWordF_cov {T : Module.End K V} (hcov : ∀ s, VCov K T (a s)) :
    ∀ w : List (S × ℤ), VCov K T (vWordF a ha w).1 := by
  intro w
  induction w with
  | nil => exact vcov_idModes T
  | cons sk w ih => obtain ⟨s, k⟩ := sk; exact vcov_vNth k (ha s) (vWordF a ha w).2 (hcov s) ih

lemma vWordF_vac {vac : V} (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) :
    ∀ (w : List (S × ℤ)) (m : ℤ), -1 ≤ m →
      (vWordF a ha w).1 m vac = if m = -1 then vMono a vac w else 0 := by
  intro w
  induction w with
  | nil => intro m hm; by_cases h : m = -1 <;> simp [vWordF, idModes, vMono, h]
  | cons sk w ih =>
    obtain ⟨s, k⟩ := sk
    intro m hm
    have hB : ∀ k : ℤ, 0 ≤ k → (vWordF a ha w).1 k vac = 0 := fun k hk => by
      rw [ih k (by omega), ite_eq_right (by omega)]
    simp only [vWordF]
    rw [vNth_vac k (ha s) _ (hcr s) hB m hm, ih (-1) le_rfl, ite_eq_left rfl]
    rfl

/-! ### Linear combinations of fields -/

lemma IsVField.add {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) : IsVField (A + B) := fun v => by
  obtain ⟨N₁, h₁⟩ := hA v; obtain ⟨N₂, h₂⟩ := hB v
  exact ⟨max N₁ N₂, fun n hn => by simp [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)]⟩

lemma IsVField.smul {A : ℤ → Module.End K V} (hA : IsVField A) (r : K) : IsVField (r • A) := fun v => by
  obtain ⟨N, h⟩ := hA v; exact ⟨N, fun n hn => by simp [h n hn]⟩

lemma isVField_zero : IsVField (0 : ℤ → Module.End K V) := fun _ => ⟨0, fun _ _ => rfl⟩

lemma VCov.add {T : Module.End K V} {A B : ℤ → Module.End K V} (hA : VCov K T A) (hB : VCov K T B) :
    VCov K T (A + B) := fun n => by
  simp only [Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp, smul_add, ← hA n, ← hB n]; abel

lemma VCov.smul {T : Module.End K V} {A : ℤ → Module.End K V} (hA : VCov K T A) (r : K) : VCov K T (r • A) :=
  fun n => by simp only [Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub, hA n, smul_comm r]

lemma vcov_zero (T : Module.End K V) : VCov K T (0 : ℤ → Module.End K V) := fun n => by simp

lemma VLocal.add_left {A A' B : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N) (h' : VLocal A' B N) :
    VLocal (A + A') B N := (h.symm.add_right h'.symm).symm

lemma VLocal.smul_left {A B : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N) (r : K) : VLocal (r • A) B N :=
  (h.symm.smul_right r).symm

lemma vlocal_exists_add_left {A A' B : ℤ → Module.End K V} (h : ∃ N, VLocal A B N) (h' : ∃ N, VLocal A' B N) :
    ∃ N, VLocal (A + A') B N := by
  obtain ⟨N, hN⟩ := h; obtain ⟨N', hN'⟩ := h'
  exact ⟨max N N', (hN.mono (le_max_left _ _)).add_left (hN'.mono (le_max_right _ _))⟩

lemma vlocal_exists_add_right {A B B' : ℤ → Module.End K V} (h : ∃ N, VLocal A B N) (h' : ∃ N, VLocal A B' N) :
    ∃ N, VLocal A (B + B') N := by
  obtain ⟨N, hN⟩ := h; obtain ⟨N', hN'⟩ := h'
  exact ⟨max N N', (hN.mono (le_max_left _ _)).add_right (hN'.mono (le_max_right _ _))⟩

/-- `Ring.choose (-1) j = (-1)^j`. -/
lemma ring_choose_neg_one (j : ℕ) : Ring.choose (-1 : ℤ) j = (-1) ^ j := by
  induction j with
  | zero => simp [Ring.choose_zero_right]
  | succ j ih =>
    have h := Ring.choose_succ_succ (-1 : ℤ) j
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, Ring.choose_zero_succ, ih] at h
    rw [pow_succ]; linarith

lemma vAlpha_neg_one (j : ℕ) : vAlpha (K := K) (-1) j = 1 := by
  rw [vAlpha, ring_choose_neg_one]; push_cast; rw [← pow_add, ← two_mul, pow_mul]; simp

/-- `A_(-1) id = A`: the normally ordered product with the identity field. -/
lemma vNth_neg_one_idModes {A : ℤ → Module.End K V} (hA : IsVField A) :
    vNth K (-1) A (idModes K V) hA isVField_idModes = A := by
  funext m; ext x
  rw [vNth_apply, vResP, vResM]
  by_cases hm : m ≤ -1
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, (j₀ : ℤ) = -1 - m := ⟨(-1 - m).toNat, by omega⟩
    rw [finsum_eq_single _ j₀ fun j hj => by
        simp [arrAB, idModes, show m + (j : ℤ) ≠ -1 by omega],
      finsum_eq_zero_of_forall_eq_zero fun j => by simp [arrBA, idModes, show -1 + m - (j : ℤ) ≠ -1 by omega]]
    simp only [arrAB, idModes, vAlpha_neg_one, one_smul, sub_zero, ite_eq_left (show m + (j₀ : ℤ) = -1 by omega),
      LinearMap.id_apply, show (-1 : ℤ) - j₀ = m by omega]
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, (j₀ : ℤ) = m := ⟨m.toNat, by omega⟩
    rw [finsum_eq_zero_of_forall_eq_zero fun j => by simp [arrAB, idModes, show m + (j : ℤ) ≠ -1 by omega],
      finsum_eq_single _ j₀ fun j hj => by simp [arrBA, idModes, show -1 + m - (j : ℤ) ≠ -1 by omega]]
    simp only [arrBA, idModes, vAlpha_neg_one, mul_one, ite_eq_left (show -1 + m - (j₀ : ℤ) = -1 by omega),
      LinearMap.id_apply, hj₀, zero_sub]
    simp

end words

/-! ### The reconstruction theorem -/

section reconstruction

variable {S : Type*} {a : S → ℤ → Module.End K V} {ha : ∀ s, IsVField (a s)} {vac : V} {T : Module.End K V}

variable (a ha) in
/-- The fields of formal combinations of words: `Σ c_w F(w)`. -/
noncomputable def vPsi : (List (S × ℤ) →₀ K) →ₗ[K] (ℤ → Module.End K V) :=
  Finsupp.linearCombination K fun w => (vWordF a ha w).1

variable (a vac) in
/-- The vectors of formal combinations of words: `Σ c_w a^{s₁}_(k₁) ⋯ |0⟩`. -/
noncomputable def vPhi : (List (S × ℤ) →₀ K) →ₗ[K] V := Finsupp.linearCombination K (vMono a vac)

lemma vPsi_induction {P : (ℤ → Module.End K V) → Prop} (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsingle : ∀ w (r : K), P (r • (vWordF a ha w).1)) (c : List (S × ℤ) →₀ K) : P (vPsi a ha c) := by
  induction c using Finsupp.induction_linear with
  | zero => simpa using h0
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single w r => simpa [vPsi] using hsingle w r

lemma isVField_vPsi (c : List (S × ℤ) →₀ K) : IsVField (vPsi a ha c) :=
  vPsi_induction isVField_zero (fun _ _ => IsVField.add) (fun w r => (vWordF a ha w).2.smul r) c

lemma vcov_vPsi (hcov : ∀ s, VCov K T (a s)) (c : List (S × ℤ) →₀ K) : VCov K T (vPsi a ha c) :=
  vPsi_induction (vcov_zero T) (fun _ _ => VCov.add) (fun w r => (vWordF_cov hcov w).smul r) c

lemma vlocal_vPsi_gen (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (s : S) (c : List (S × ℤ) →₀ K) :
    ∃ N, VLocal (vPsi a ha c) (a s) N :=
  vPsi_induction (P := fun f => ∃ N, VLocal f (a s) N) ⟨0, (vlocal_zero_right _ 0).symm⟩
    (fun _ _ => vlocal_exists_add_left) (fun w r => by obtain ⟨N, h⟩ := vWordF_local_gen (ha := ha) hloc w s; exact ⟨N, h.symm.smul_left r⟩) c

lemma vlocal_vPsi (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (c c' : List (S × ℤ) →₀ K) :
    ∃ N, VLocal (vPsi a ha c) (vPsi a ha c') N := by
  refine vPsi_induction (P := fun f => ∃ N, VLocal f (vPsi a ha c') N) ⟨0, (vlocal_zero_right _ 0).symm⟩
    (fun _ _ => vlocal_exists_add_left) (fun w r => ?_) c
  refine vPsi_induction (P := fun f => ∃ N, VLocal (r • (vWordF a ha w).1) f N) ⟨0, vlocal_zero_right _ 0⟩
    (fun _ _ => vlocal_exists_add_right) (fun w' r' => ?_) c'
  obtain ⟨N, h⟩ := vWordF_local (ha := ha) hloc w w'
  exact ⟨N, (h.smul_left r).smul_right r'⟩

lemma vPsi_vac (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (c : List (S × ℤ) →₀ K) (m : ℤ) (hm : -1 ≤ m) :
    vPsi a ha c m vac = if m = -1 then vPhi a vac c else 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Pi.add_apply, LinearMap.add_apply, hf, hg, map_add]; split_ifs <;> simp
  | single w r =>
    simp only [vPsi, vPhi, Finsupp.linearCombination_single, Pi.smul_apply, LinearMap.smul_apply,
      vWordF_vac hcr w m hm]
    split_ifs <;> simp

/-! ### Weights -/

/-- An `n`-th product of fields of weights `α` and `β` has weight `α + β - n - 1`. -/
lemma vNth_wt (wt : ℤ → Submodule K V) {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) {α β : ℤ}
    (hAw : ∀ n d v, v ∈ wt d → A n v ∈ wt (d + α - n - 1)) (hBw : ∀ n d v, v ∈ wt d → B n v ∈ wt (d + β - n - 1))
    (k m d : ℤ) {v : V} (hv : v ∈ wt d) : vNth K k A B hA hB m v ∈ wt (d + (α + β - k - 1) - m - 1) := by
  rw [vNth_apply, vResP, vResM]
  refine Submodule.sub_mem _ (finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    fun j => Submodule.smul_mem _ _ ?_) (finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    fun j => Submodule.smul_mem _ _ ?_)
  · simp only [arrAB]
    convert hAw (k - j) _ _ (hBw (m + j) d v hv) using 2; ring
  · simp only [arrBA]
    convert hBw (k + m - j) _ _ (hAw j d v hv) using 2; ring

/-- The weight of a word: `wt [] = 0`, `wt ((s, k) :: w) = α_s + wt w - k - 1`. -/
def vWordWt (α : S → ℤ) : List (S × ℤ) → ℤ
  | [] => 0
  | (s, k) :: w => α s + vWordWt α w - k - 1

lemma vWordF_wt (wt : ℤ → Submodule K V) (α : S → ℤ)
    (hα : ∀ s n d v, v ∈ wt d → a s n v ∈ wt (d + α s - n - 1)) :
    ∀ (w : List (S × ℤ)) (n d : ℤ) (v : V), v ∈ wt d → (vWordF a ha w).1 n v ∈ wt (d + vWordWt α w - n - 1) := by
  intro w
  induction w with
  | nil =>
    intro n d v hv
    simp only [vWordF, idModes, vWordWt]
    split_ifs with h
    · subst h; convert hv using 2; ring
    · exact Submodule.zero_mem _
  | cons sk w ih =>
    obtain ⟨s, k⟩ := sk
    intro n d v hv
    exact vNth_wt wt (ha s) (vWordF a ha w).2 (hα s) ih k n d hv

lemma vMono_wt (wt : ℤ → Submodule K V) (α : S → ℤ)
    (hα : ∀ s n d v, v ∈ wt d → a s n v ∈ wt (d + α s - n - 1)) (hvac : vac ∈ wt 0) :
    ∀ w : List (S × ℤ), vMono a vac w ∈ wt (vWordWt α w) := by
  intro w
  induction w with
  | nil => exact hvac
  | cons sk w ih =>
    obtain ⟨s, k⟩ := sk
    show a s k (vMono a vac w) ∈ wt (vWordWt α ((s, k) :: w))
    convert hα s k _ _ ih using 2
    simp only [vWordWt]; ring


variable [CharZero K]

include ha in
/-- **Goddard's uniqueness theorem, translation form**: a translation-covariant field `G`, local with every generator,
with `G(z)|0⟩ = O(z)` (`G_(n)|0⟩ = 0` for `n ≥ -1`), vanishes when `T|0⟩ = 0` and the monomials span `V`. -/
theorem vfield_eq_zero (hT : T vac = 0)
    (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤) {G : ℤ → Module.End K V} (hGc : VCov K T G)
    (hGl : ∀ s, ∃ N, VLocal G (a s) N) (hGv : ∀ n : ℤ, -1 ≤ n → G n vac = 0) : G = 0 := by
  have hG_neg : ∀ t : ℕ, G (-1 - t) vac = 0 := by
    intro t
    induction t with
    | zero => rw [Nat.cast_zero, sub_zero]; exact hGv _ le_rfl
    | succ t ih =>
      have := congrArg (fun f => f vac) (hGc (-1 - t))
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, ih, hT, map_zero, sub_zero]
        at this
      rw [show (-1 - ((t + 1 : ℕ) : ℤ)) = -1 - t - 1 by push_cast; ring]
      have hne : (-((-1 - t : ℤ) : K)) ≠ 0 := by
        rw [show (-((-1 - t : ℤ) : K)) = (t : K) + 1 by push_cast; ring]; exact Nat.cast_add_one_ne_zero (R := K) t
      exact (smul_eq_zero.mp this.symm).resolve_left hne
  have hvac : ∀ n, G n vac = 0 := fun n => by
    by_cases hn : -1 ≤ n
    · exact hGv n hn
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = -1 - t := ⟨(-1 - n).toNat, by omega⟩
      exact hG_neg t
  have hmono := vfield_mono_eq_zero ha hGl hvac
  funext n
  exact LinearMap.ext_on_range hspan fun w => by rw [hmono w n]; rfl

/-- **The kernel**: if a combination of words gives the zero vector, its field vanishes (Goddard's uniqueness). -/
lemma vPsi_eq_zero (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (hcov : ∀ s, VCov K T (a s))
    (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (hT : T vac = 0) (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤)
    {c : List (S × ℤ) →₀ K} (hc : vPhi a vac c = 0) : vPsi a ha c = 0 :=
  vfield_eq_zero (ha := ha) hT hspan (vcov_vPsi hcov c) (vlocal_vPsi_gen hloc · c) fun n hn => by
    rw [vPsi_vac hcr c n hn]; split_ifs <;> simp [hc]

variable (a ha vac T) in
/-- **The state-field correspondence of the reconstruction**: the unique linear `Y` with `Y(Σ c_w a^{s₁}_(k₁) ⋯ |0⟩) =
Σ c_w F(w)`, well defined by `vPsi_eq_zero`. -/
noncomputable def vRecY (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (hcov : ∀ s, VCov K T (a s))
    (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (hT : T vac = 0) (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤) :
    V →ₗ[K] (ℤ → Module.End K V) :=
  (LinearMap.ker (vPhi a vac)).liftQ (vPsi a ha) (fun c hc =>
    LinearMap.mem_ker.mpr (vPsi_eq_zero hloc hcov hcr hT hspan (LinearMap.mem_ker.mp hc))) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective (vPhi a vac) (by
      rw [← LinearMap.range_eq_top, vPhi, Finsupp.range_linearCombination, hspan])).symm.toLinearMap

lemma vRecY_vPhi (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (hcov : ∀ s, VCov K T (a s))
    (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (hT : T vac = 0) (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤)
    (c : List (S × ℤ) →₀ K) : vRecY a ha vac T hloc hcov hcr hT hspan (vPhi a vac c) = vPsi a ha c := by
  rw [vRecY, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hs : Function.Surjective (vPhi a vac) := by
    rw [← LinearMap.range_eq_top, vPhi, Finsupp.range_linearCombination, hspan]
  rw [show ((vPhi a vac).quotKerEquivOfSurjective _).symm ((vPhi a vac) c) = Submodule.Quotient.mk c from
    (LinearEquiv.symm_apply_eq _).mpr (LinearMap.quotKerEquivOfSurjective_apply_mk _ hs c).symm,
    Submodule.liftQ_apply]

/-- **The reconstruction theorem** (no source location compared yet): fields `a^s` on
`V` that are pairwise local and translation covariant, with `a^s(z)|0⟩` regular, `T|0⟩ = 0`, and `V` spanned by the
monomials `a^{s₁}_(k₁) ⋯ a^{s_r}_(k_r) |0⟩`, extend to a state-field correspondence `Y`: every `Y(u, z)` is a field,
`Y(|0⟩, z) = id`, `Y(u, z)|0⟩ = u + O(z)`, `[T, Y(u, z)] = ∂_z Y(u, z)`, all the `Y(u, z)` are mutually local, and
`Y(a^s_(-1) |0⟩, z) = a^s(z)`. -/
theorem vReconstruction (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (hcov : ∀ s, VCov K T (a s))
    (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (hT : T vac = 0) (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤) :
    let Y := vRecY a ha vac T hloc hcov hcr hT hspan
    (∀ u, IsVField (Y u)) ∧ Y vac = idModes K V ∧
      (∀ u, (∀ n : ℤ, 0 ≤ n → Y u n vac = 0) ∧ Y u (-1) vac = u) ∧ (∀ u, VCov K T (Y u)) ∧
      (∀ u v, ∃ N, VLocal (Y u) (Y v) N) ∧ (∀ s, Y (a s (-1) vac) = a s) := by
  intro Y
  have hsurj : ∀ u, ∃ c, vPhi a vac c = u := fun u => by
    have : u ∈ LinearMap.range (vPhi a vac) := by rw [vPhi, Finsupp.range_linearCombination, hspan]; trivial
    exact this
  have hY : ∀ c, Y (vPhi a vac c) = vPsi a ha c := vRecY_vPhi hloc hcov hcr hT hspan
  refine ⟨fun u => ?_, ?_, fun u => ?_, fun u => ?_, fun u v => ?_, fun s => ?_⟩
  · obtain ⟨c, rfl⟩ := hsurj u; rw [hY]; exact isVField_vPsi c
  · have h := hY (Finsupp.single [] 1)
    simpa [vPhi, vPsi, vMono, vWordF] using h
  · obtain ⟨c, rfl⟩ := hsurj u
    rw [hY]
    exact ⟨fun n hn => by rw [vPsi_vac hcr c n (by omega), ite_eq_right (by omega)],
      by rw [vPsi_vac hcr c (-1) le_rfl, ite_eq_left rfl]⟩
  · obtain ⟨c, rfl⟩ := hsurj u; rw [hY]; exact vcov_vPsi hcov c
  · obtain ⟨c, rfl⟩ := hsurj u; obtain ⟨c', rfl⟩ := hsurj v; rw [hY, hY]; exact vlocal_vPsi hloc c c'
  · have h := hY (Finsupp.single [(s, -1)] 1)
    simp only [vPhi, vPsi, Finsupp.linearCombination_single, one_smul, vMono, vWordF] at h
    rw [h, vNth_neg_one_idModes]

/-- **The basis-state formula**: `Y(a^{s₁}_(k₁) ⋯ a^{s_r}_(k_r) |0⟩, z) = a^{s₁}(z)_(k₁) (⋯ (a^{s_r}(z)_(k_r) id))`, the
iterated `k`-th products of `vWordF`. For `k = -j - 1` the product `A_(k) B` is the normally ordered product
`:∂^{(j)}A(z) B(z):` with `∂^{(j)} = ∂^j / j!`, in the convention that puts the creation part
`∂^{(j)}A(z)₋ = Σ_{n<0} …` of `∂^{(j)}A` on the left and its annihilation part on the right. -/
lemma vRecY_vMono (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (hcov : ∀ s, VCov K T (a s))
    (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (hT : T vac = 0) (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤)
    (w : List (S × ℤ)) : vRecY a ha vac T hloc hcov hcr hT hspan (vMono a vac w) = (vWordF a ha w).1 := by
  have h1 : vMono a vac w = vPhi a vac (Finsupp.single w 1) := by simp [vPhi]
  rw [h1, vRecY_vPhi]
  simp only [vPsi, Finsupp.linearCombination_single, one_smul]

/-- **Gradings carry over.** If each generator `a^s` has weight `α s` (`a^s_(n)` maps `V_d` to
`V_{d + α s - n - 1}`) and every `V_m` is spanned by monomials of weight `m`, then every field of the
reconstruction does the same: `u_(n) v ∈ V_{m + d - n - 1}` for `u ∈ V_m`, `v ∈ V_d`. -/
lemma vRecY_mode_mem (hloc : ∀ s t, ∃ N, VLocal (a s) (a t) N) (hcov : ∀ s, VCov K T (a s))
    (hcr : ∀ s k, 0 ≤ k → a s k vac = 0) (hT : T vac = 0) (hspan : Submodule.span K (Set.range (vMono a vac)) = ⊤)
    (wt : ℤ → Submodule K V) (α : S → ℤ) (hα : ∀ s n d v, v ∈ wt d → a s n v ∈ wt (d + α s - n - 1))
    (hwt : ∀ m, wt m ≤ Submodule.span K (vMono a vac '' {w | vWordWt α w = m})) {m d : ℤ} {u v : V}
    (hu : u ∈ wt m) (hv : v ∈ wt d) (n : ℤ) :
    vRecY a ha vac T hloc hcov hcr hT hspan u n v ∈ wt (m + d - n - 1) := by
  have hu' := hwt m hu
  clear hu
  induction hu' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have h1 : vMono a vac w = vPhi a vac (Finsupp.single w 1) := by simp [vPhi]
    rw [h1, vRecY_vPhi]
    simp only [vPsi, Finsupp.linearCombination_single, one_smul]
    convert vWordF_wt wt α hα w n d v hv using 2
    rw [show vWordWt α w = m from hw]; ring
  | zero => simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [map_add, Pi.add_apply, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

end reconstruction

/-! ### Vertex operators from mode families -/

section vertexOperator

lemma ncoeff_injective : Function.Injective (VertexOperator.ncoeff : VertexOperator K V →ₗ[K] ℤ → Module.End K V) :=
  fun A B h => HVertexOperator.coeff_inj (funext fun k => by
    have := congrFun h (-k - 1)
    rwa [VertexOperator.ncoeff_apply, VertexOperator.ncoeff_apply, show -(-k - 1) - 1 = k by ring] at this)

/-- A linear family of fields as a linear map to vertex operators: `u ↦ Σ Y(u)_(n) z^{-n-1}`. -/
noncomputable def vToVO (Y : V →ₗ[K] (ℤ → Module.End K V)) (hY : ∀ u, IsVField (Y u)) :
    V →ₗ[K] VertexOperator K V where
  toFun u := ofModes (Y u) (hY u)
  map_add' u v := ncoeff_injective (funext fun n => by
    rw [LinearMap.map_add VertexOperator.ncoeff, Pi.add_apply, ncoeff_ofModes (Y (u + v)) (hY (u + v)) n,
      ncoeff_ofModes (Y u) (hY u) n, ncoeff_ofModes (Y v) (hY v) n, map_add, Pi.add_apply])
  map_smul' r u := ncoeff_injective (funext fun n => by
    rw [RingHom.id_apply, LinearMap.map_smul VertexOperator.ncoeff, Pi.smul_apply,
      ncoeff_ofModes (Y (r • u)) (hY (r • u)) n, ncoeff_ofModes (Y u) (hY u) n, map_smul, Pi.smul_apply])

@[simp]
lemma ncoeff_vToVO (Y : V →ₗ[K] (ℤ → Module.End K V)) (hY : ∀ u, IsVField (Y u)) (u : V) (n : ℤ) :
    (vToVO Y hY u).ncoeff n = Y u n :=
  ncoeff_ofModes (Y u) (hY u) n

end vertexOperator

end Lightlike.CFT
