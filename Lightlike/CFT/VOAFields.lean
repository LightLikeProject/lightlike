import Lightlike.CFT.VOA
import Mathlib.RingTheory.Binomial

/-!
# Fields, locality and Dong's lemma, in modes

A field on `V` is a family of modes `A : ℤ → End V` with `A_(n) v = 0` for `n ≫ 0` (`IsVField`), the coefficients of
`A(z) = Σ A_(n) z^{-n-1}`. Locality of order `N`, `(z - w)^N [A(z), B(w)] = 0`, is stated coefficient by coefficient
(`VLocal`), as in `VertexOperatorAlgebra`.

Products of fields are handled through arrays of coefficients: a 3-index array `F(a, b, c)` stands for a series in
`z, w, u`, multiplication by `z - w`, `z - u`, `w - u` is a difference operator (`vdzw`, `vdzu`, `vdwu`, commuting, with
`vdwu = vdzu - vdzw`), and the two expansions of `Res_z (z - w)^n F` (in `|w| < |z|` and `|z| < |w|`) are the residues
`vResP`, `vResM`, finite sums when `F` vanishes for large `w`-, respectively `z`-, index (`TruncB`, `TruncA`). They
satisfy `Res (z - w)^n (z - w) F = Res (z - w)^{n+1} F` (`vResP_vdzw`, `vResM_vdzw`), commute with `w - u`, and for
`n ≥ 0` the two agree and equal `((z - w)^n F)` at `z`-index `0` (`vResM_natCast`, `vResP_natCast`).

The `n`-th product `(A_(n) B)(w) = Res_z [(z - w)^n A(z) B(w) - (z - w)^n B(w) A(z)]` (`vNth`) is a field
(`isVField_vNth`); for `n = -1` it is the normally ordered product `:A(w) B(w):`, with the modes `A_(k)`, `k < 0`,
on the left. **Dong's lemma** (`vlocal_vNth`): if `A, B, C` are pairwise local, then `A_(n) B` and `C` are local.
This is Dong's lemma of Kac, *Vertex Algebras for Beginners*, and of Frenkel–Ben-Zvi, chapter 2, in modes;
the comparison with the cited statements at their locations is pending.
-/

open Finsupp

namespace Lightlike.CFT

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A **field** on `V`, given by its modes `f n = u_(n)`: for every `v`, `f n v = 0` for `n ≫ 0`. -/
def IsVField (f : ℤ → Module.End K V) : Prop := ∀ v : V, ∃ N : ℤ, ∀ n, N ≤ n → f n v = 0

/-- **Locality of order `N`**: `(z - w)^N [A(z), B(w)] = 0`, coefficient by coefficient. -/
def VLocal (A B : ℤ → Module.End K V) (N : ℕ) : Prop :=
  ∀ p q : ℤ, ∑ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) •
    (A (p + N - i) ∘ₗ B (q + i) - B (q + i) ∘ₗ A (p + N - i)) = 0

/-! ### Shift operators on index arrays -/

section shifts

variable (K V)

/-- Shift of a 3-index array in the first index. -/
def vSa : Module.End K (ℤ → ℤ → ℤ → V) where
  toFun F a b c := F (a + 1) b c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shift in the second index. -/
def vSb : Module.End K (ℤ → ℤ → ℤ → V) where
  toFun F a b c := F a (b + 1) c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shift in the third index. -/
def vSc : Module.End K (ℤ → ℤ → ℤ → V) where
  toFun F a b c := F a b (c + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K V}

lemma vSa_pow_apply (k : ℕ) (F : ℤ → ℤ → ℤ → V) (a b c : ℤ) : ((vSa K V) ^ k) F a b c = F (a + k) b c := by
  induction k generalizing F with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih]; simp [vSa, add_assoc]

lemma vSb_pow_apply (k : ℕ) (F : ℤ → ℤ → ℤ → V) (a b c : ℤ) : ((vSb K V) ^ k) F a b c = F a (b + k) c := by
  induction k generalizing F with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih]; simp [vSb, add_assoc]

lemma vSc_pow_apply (k : ℕ) (F : ℤ → ℤ → ℤ → V) (a b c : ℤ) : ((vSc K V) ^ k) F a b c = F a b (c + k) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih]; simp [vSc, add_assoc]

lemma commute_vSa_vSb : Commute (vSa K V) (vSb K V) := LinearMap.ext fun _ => rfl
lemma commute_vSa_vSc : Commute (vSa K V) (vSc K V) := LinearMap.ext fun _ => rfl
lemma commute_vSb_vSc : Commute (vSb K V) (vSc K V) := LinearMap.ext fun _ => rfl

lemma neg_one_pow_end_apply {W : Type*} [AddCommGroup W] [Module K W] (m : ℕ) (G : W) :
    ((-1 : Module.End K W) ^ m) G = ((-1 : K) ^ m) • G := by
  induction m generalizing G with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul]; simp [pow_succ']

/-- The binomial expansion of `(X - Y)^N` for commuting operators, applied. -/
lemma sub_pow_apply_of_commute {X Y : Module.End K (ℤ → ℤ → ℤ → V)} (h : Commute X Y) (N : ℕ)
    (F : ℤ → ℤ → ℤ → V) : ((X - Y) ^ N) F =
      ∑ m ∈ Finset.range (N + 1), ((-1 : K) ^ m * (N.choose m : K)) • (Y ^ m) ((X ^ (N - m)) F) := by
  rw [sub_eq_neg_add, (h.symm.neg_left).add_pow N, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [neg_pow, Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply, Module.End.mul_apply,
    map_nsmul, map_nsmul]
  rw [neg_one_pow_end_apply, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]

variable (K V) in
/-- Multiplication by `z - w` on 3-index arrays: `F(a + 1, b, c) - F(a, b + 1, c)`. -/
def vdzw : Module.End K (ℤ → ℤ → ℤ → V) := vSa K V - vSb K V

variable (K V) in
/-- Multiplication by `z - u`. -/
def vdzu : Module.End K (ℤ → ℤ → ℤ → V) := vSa K V - vSc K V

variable (K V) in
/-- Multiplication by `w - u`. -/
def vdwu : Module.End K (ℤ → ℤ → ℤ → V) := vSb K V - vSc K V

lemma vdwu_eq : vdwu K V = vdzu K V - vdzw K V := by unfold vdwu vdzu vdzw; abel

lemma commute_vdzw_vdzu : Commute (vdzw K V) (vdzu K V) :=
  ((Commute.refl _).sub_right commute_vSa_vSc).sub_left (commute_vSa_vSb.symm.sub_right commute_vSb_vSc)

lemma commute_vdwu_vdzu : Commute (vdwu K V) (vdzu K V) :=
  ((commute_vSa_vSb.symm).sub_right commute_vSb_vSc).sub_left
    ((commute_vSa_vSc.symm).sub_right (Commute.refl _))

lemma commute_vdwu_vdzw : Commute (vdwu K V) (vdzw K V) :=
  ((commute_vSa_vSb.symm).sub_right (Commute.refl _)).sub_left
    ((commute_vSa_vSc.symm).sub_right commute_vSb_vSc.symm)

lemma int_add_natSub {a : ℤ} {N i : ℕ} (h : i ≤ N) : a + ((N - i : ℕ) : ℤ) = a + N - i := by
  rw [Nat.cast_sub h]; ring

lemma vdzw_pow_apply (N : ℕ) (F : ℤ → ℤ → ℤ → V) (a b c : ℤ) :
    ((vdzw K V) ^ N) F a b c =
      ∑ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) • F (a + N - i) (b + i) c := by
  rw [vdzw, sub_pow_apply_of_commute commute_vSa_vSb]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, vSb_pow_apply, vSa_pow_apply,
    int_add_natSub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

lemma vdzu_pow_apply (N : ℕ) (F : ℤ → ℤ → ℤ → V) (a b c : ℤ) :
    ((vdzu K V) ^ N) F a b c =
      ∑ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) • F (a + N - i) b (c + i) := by
  rw [vdzu, sub_pow_apply_of_commute commute_vSa_vSc]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, vSc_pow_apply, vSa_pow_apply,
    int_add_natSub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

lemma vdwu_pow_apply (N : ℕ) (F : ℤ → ℤ → ℤ → V) (a b c : ℤ) :
    ((vdwu K V) ^ N) F a b c =
      ∑ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) • F a (b + N - i) (c + i) := by
  rw [vdwu, sub_pow_apply_of_commute commute_vSb_vSc]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, vSc_pow_apply, vSb_pow_apply,
    int_add_natSub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-! ### Locality kills the commutator arrays -/

lemma vlocal_apply {A B : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N) (p q : ℤ) (x : V) :
    ∑ i ∈ Finset.range (N + 1), ((-1 : K) ^ i * (N.choose i : K)) •
      (A (p + N - i) (B (q + i) x) - B (q + i) (A (p + N - i) x)) = 0 := by
  have := congrArg (fun f => f x) (h p q)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] using this

lemma vdzw_pow_comm_eq_zero {A B : ℤ → Module.End K V} {N : ℕ} (h : VLocal A B N)
    (Φ : ℤ → Module.End K V) (ψ : ℤ → V) :
    ((vdzw K V) ^ N) (fun a b c => Φ c (A a (B b (ψ c)) - B b (A a (ψ c)))) = 0 := by
  ext a b c
  rw [vdzw_pow_apply]
  simp only [← map_smul, ← map_sum, vlocal_apply h, map_zero, Pi.zero_apply]

lemma vdzu_pow_comm_eq_zero {A C : ℤ → Module.End K V} {N : ℕ} (h : VLocal A C N)
    (Φ : ℤ → Module.End K V) (ψ : ℤ → V) :
    ((vdzu K V) ^ N) (fun a b c => Φ b (A a (C c (ψ b)) - C c (A a (ψ b)))) = 0 := by
  ext a b c
  rw [vdzu_pow_apply]
  simp only [← map_smul, ← map_sum, vlocal_apply h, map_zero, Pi.zero_apply]

lemma vdwu_pow_comm_eq_zero {B C : ℤ → Module.End K V} {N : ℕ} (h : VLocal B C N)
    (Φ : ℤ → Module.End K V) (ψ : ℤ → V) :
    ((vdwu K V) ^ N) (fun a b c => Φ a (B b (C c (ψ a)) - C c (B b (ψ a)))) = 0 := by
  ext a b c
  rw [vdwu_pow_apply]
  simp only [← map_smul, ← map_sum, vlocal_apply h, map_zero, Pi.zero_apply]

end shifts

/-! ### Residues of products of fields -/

section residues

/-- The coefficient `(-1)^j C(n, j)` of `z^{n-j} w^j` in `(z - w)^n` expanded in `|w| < |z|`. -/
noncomputable def vAlpha (n : ℤ) (j : ℕ) : K := (-1 : K) ^ j * ((Ring.choose n j : ℤ) : K)

lemma vAlpha_zero (n : ℤ) : vAlpha (K := K) n 0 = 1 := by simp [vAlpha, Ring.choose_zero_right]

lemma vAlpha_succ (n : ℤ) (j : ℕ) :
    vAlpha (K := K) (n + 1) (j + 1) = vAlpha n (j + 1) - vAlpha n j := by
  simp only [vAlpha, Ring.choose_succ_succ, Int.cast_add, pow_succ]; ring

lemma vAlpha_natCast (k j : ℕ) : vAlpha (K := K) k j = (-1 : K) ^ j * (k.choose j : K) := by
  simp [vAlpha, Ring.choose_natCast]

/-- A 3-index array vanishing for large second index, uniformly in the first. -/
def TruncB (F : ℤ → ℤ → ℤ → V) : Prop := ∀ c, ∃ B : ℤ, ∀ a b, B ≤ b → F a b c = 0

/-- A 3-index array vanishing for large first index, uniformly in the second. -/
def TruncA (F : ℤ → ℤ → ℤ → V) : Prop := ∀ c, ∃ A : ℤ, ∀ a b, A ≤ a → F a b c = 0

variable (K) in
/-- `Res_z (z - w)^n F(z, w, u)`, the expansion in `|w| < |z|`: `Σ_{j ≥ 0} (-1)^j C(n, j) F(n - j, m + j, c)`, as an
array constant in its first index. -/
noncomputable def vResP (n : ℤ) (F : ℤ → ℤ → ℤ → V) : ℤ → ℤ → ℤ → V :=
  fun _ m c => ∑ᶠ j : ℕ, vAlpha (K := K) n j • F (n - j) (m + j) c

variable (K) in
/-- `Res_z (z - w)^n F(z, w, u)`, the expansion in `|z| < |w|`: `Σ_{j ≥ 0} (-1)^n (-1)^j C(n, j) F(j, n + m - j, c)`. -/
noncomputable def vResM (n : ℤ) (F : ℤ → ℤ → ℤ → V) : ℤ → ℤ → ℤ → V :=
  fun _ m c => ∑ᶠ j : ℕ, ((-1 : K) ^ n * vAlpha (K := K) n j) • F j (n + m - j) c

lemma support_vResP_finite {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) (n m c : ℤ) :
    (Function.support fun j : ℕ => vAlpha (K := K) n j • F (n - j) (m + j) c).Finite := by
  obtain ⟨B, hB⟩ := hF c
  refine (Finset.range (B - m).toNat).finite_toSet.subset fun j hj => ?_
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hj ⊢
  by_contra h
  exact hj (by rw [hB _ _ (by omega), smul_zero])

lemma support_vResM_finite {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) (n m c : ℤ) :
    (Function.support fun j : ℕ => ((-1 : K) ^ n * vAlpha (K := K) n j) • F j (n + m - j) c).Finite := by
  obtain ⟨A, hA⟩ := hF c
  refine (Finset.range A.toNat).finite_toSet.subset fun j hj => ?_
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hj ⊢
  by_contra h
  exact hj (by rw [hA _ _ (by omega), smul_zero])

lemma TruncB.add {F G : ℤ → ℤ → ℤ → V} (hF : TruncB F) (hG : TruncB G) : TruncB (F + G) := fun c => by
  obtain ⟨B₁, h₁⟩ := hF c; obtain ⟨B₂, h₂⟩ := hG c
  exact ⟨max B₁ B₂, fun a b hb => by simp [h₁ a b (le_of_max_le_left hb), h₂ a b (le_of_max_le_right hb)]⟩

lemma TruncB.smul {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) (r : K) : TruncB (r • F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => by simp [h a b hb]⟩

lemma TruncB.neg {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (-F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => by simp [h a b hb]⟩

lemma TruncB.sub {F G : ℤ → ℤ → ℤ → V} (hF : TruncB F) (hG : TruncB G) : TruncB (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma TruncB.sa {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (vSa K V F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => h _ _ hb⟩

lemma TruncB.sb {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (vSb K V F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => h _ _ (by omega)⟩

lemma TruncB.sc {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (vSc K V F) := fun c => by
  obtain ⟨B, h⟩ := hF (c + 1); exact ⟨B, fun a b hb => h _ _ hb⟩

lemma TruncA.add {F G : ℤ → ℤ → ℤ → V} (hF : TruncA F) (hG : TruncA G) : TruncA (F + G) := fun c => by
  obtain ⟨B₁, h₁⟩ := hF c; obtain ⟨B₂, h₂⟩ := hG c
  exact ⟨max B₁ B₂, fun a b hb => by simp [h₁ a b (le_of_max_le_left hb), h₂ a b (le_of_max_le_right hb)]⟩

lemma TruncA.smul {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) (r : K) : TruncA (r • F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => by simp [h a b hb]⟩

lemma TruncA.neg {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (-F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => by simp [h a b hb]⟩

lemma TruncA.sub {F G : ℤ → ℤ → ℤ → V} (hF : TruncA F) (hG : TruncA G) : TruncA (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma TruncA.sa {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (vSa K V F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => h _ _ (by omega)⟩

lemma TruncA.sb {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (vSb K V F) := fun c => by
  obtain ⟨B, h⟩ := hF c; exact ⟨B, fun a b hb => h _ _ hb⟩

lemma TruncA.sc {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (vSc K V F) := fun c => by
  obtain ⟨B, h⟩ := hF (c + 1); exact ⟨B, fun a b hb => h _ _ hb⟩

lemma TruncB.dzw {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (vdzw K V F) := hF.sa.sub hF.sb
lemma TruncB.dzu {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (vdzu K V F) := hF.sa.sub hF.sc
lemma TruncB.dwu {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB (vdwu K V F) := hF.sb.sub hF.sc
lemma TruncA.dzw {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (vdzw K V F) := hF.sa.sub hF.sb
lemma TruncA.dzu {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (vdzu K V F) := hF.sa.sub hF.sc
lemma TruncA.dwu {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA (vdwu K V F) := hF.sb.sub hF.sc

lemma TruncB.pow {X : Module.End K (ℤ → ℤ → ℤ → V)} (hX : ∀ F, TruncB F → TruncB (X F)) (k : ℕ)
    {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) : TruncB ((X ^ k) F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hX _ ih

lemma TruncA.pow {X : Module.End K (ℤ → ℤ → ℤ → V)} (hX : ∀ F, TruncA F → TruncA (X F)) (k : ℕ)
    {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) : TruncA ((X ^ k) F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hX _ ih

/-- Summation by parts for the binomial weights: `Σ_{j ≤ L} α^n_j (f_j - f_{j+1}) = Σ_{j ≤ L} α^{n+1}_j f_j - α^n_L f_{L+1}`. -/
lemma vAlpha_sum_parts (n : ℤ) (f : ℕ → V) (L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) n j • (f j - f (j + 1)) =
      ∑ j ∈ Finset.range (L + 1), vAlpha (K := K) (n + 1) j • f j - vAlpha (K := K) n L • f (L + 1) := by
  induction L with
  | zero => simp [vAlpha_zero]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => vAlpha (K := K) (n + 1) j • f j) (L + 1),
      vAlpha_succ]
    module

lemma finsum_eq_range_of_vanish {f : ℕ → V} {L : ℕ} (hf : ∀ j, L ≤ j → f j = 0) :
    ∑ᶠ j, f j = ∑ j ∈ Finset.range (L + 1), f j :=
  finsum_eq_sum_of_support_subset f fun j hj => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h; exact hj (hf j (by omega))

/-- `Res_z (z - w)^n (z - w) F = Res_z (z - w)^{n+1} F`, expansion in `|w| < |z|`. -/
lemma vResP_vdzw {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) (n : ℤ) :
    vResP K n (vdzw K V F) = vResP K (n + 1) F := by
  ext a m c
  obtain ⟨B, hB⟩ := hF c
  set L := (B - m).toNat
  have hv : ∀ j : ℕ, L ≤ j → F (n + 1 - j) (m + j) c = 0 := fun j hj => hB _ _ (by omega)
  simp only [vResP, vdzw, LinearMap.sub_apply, vSa, vSb, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  rw [finsum_eq_range_of_vanish (L := L) (fun j hj => by
      rw [show n - j + 1 = n + 1 - j by ring, hv j hj, show m + j + 1 = m + (j + 1 : ℕ) by push_cast; ring,
        show n - j = n + 1 - (j + 1 : ℕ) by push_cast; ring, hv (j + 1) (by omega), sub_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hv j hj, smul_zero])]
  have := vAlpha_sum_parts (K := K) n (fun j : ℕ => F (n + 1 - j) (m + j) c) L
  rw [hv (L + 1) (by omega), smul_zero, sub_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  · ring_nf
  · rw [show n - j = n + 1 - (j + 1 : ℕ) by push_cast; ring, show m + j + 1 = m + (j + 1 : ℕ) by push_cast; ring]

/-- `Res_z (z - w)^n (z - w) F = Res_z (z - w)^{n+1} F`, expansion in `|z| < |w|`. -/
lemma vResM_vdzw {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) (n : ℤ) :
    vResM K n (vdzw K V F) = vResM K (n + 1) F := by
  ext a m c
  obtain ⟨A, hA⟩ := hF c
  set L := A.toNat
  have hv : ∀ j : ℕ, L ≤ j → F j (n + 1 + m - j) c = 0 := fun j hj => hA _ _ (by omega)
  simp only [vResM, vdzw, LinearMap.sub_apply, vSa, vSb, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  rw [finsum_eq_range_of_vanish (L := L) (fun j hj => by
      rw [show n + m - j = n + 1 + m - (j + 1 : ℕ) by push_cast; ring, show (j : ℤ) + 1 = (j + 1 : ℕ) by push_cast; ring,
        hv (j + 1) (by omega), show n + 1 + m - (j + 1 : ℕ) + 1 = n + 1 + m - j by push_cast; ring, hv j hj,
        sub_zero, smul_zero]),
    finsum_eq_range_of_vanish (L := L) (fun j hj => by rw [hv j hj, smul_zero])]
  have := vAlpha_sum_parts (K := K) n (fun j : ℕ => F j (n + 1 + m - j) c) L
  rw [hv (L + 1) (by omega), smul_zero, sub_zero] at this
  rw [zpow_add_one₀ (by norm_num : (-1 : K) ≠ 0)]
  simp only [mul_comm _ (-1 : K), mul_assoc, ← smul_smul, ← Finset.smul_sum, ← this]
  rw [neg_one_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : F ((j : ℤ) + 1) (n + m - j) c = F ((j + 1 : ℕ) : ℤ) (n + 1 + m - ((j + 1 : ℕ) : ℤ)) c := by
    congr 1 <;> push_cast <;> ring
  have e2 : F (j : ℤ) (n + m - j + 1) c = F (j : ℤ) (n + 1 + m - j) c := by congr 1; ring
  rw [e1, e2, ← smul_neg, neg_sub]

lemma vResP_add {F G : ℤ → ℤ → ℤ → V} (hF : TruncB F) (hG : TruncB G) (n : ℤ) :
    vResP K n (F + G) = vResP K n F + vResP K n G := by
  ext a m c
  simp only [vResP, Pi.add_apply, smul_add]
  exact finsum_add_distrib (support_vResP_finite hF n m c) (support_vResP_finite hG n m c)

lemma vResP_smul (F : ℤ → ℤ → ℤ → V) (r : K) (n : ℤ) : vResP K n (r • F) = r • vResP K n F := by
  ext a m c
  simp only [vResP, Pi.smul_apply, smul_comm _ r]
  exact (smul_finsum r _).symm

lemma vResP_neg {F : ℤ → ℤ → ℤ → V} (n : ℤ) : vResP K n (-F) = -vResP K n F := by
  have := vResP_smul (K := K) F (-1) n; simpa using this

lemma vResP_sub {F G : ℤ → ℤ → ℤ → V} (hF : TruncB F) (hG : TruncB G) (n : ℤ) :
    vResP K n (F - G) = vResP K n F - vResP K n G := by
  rw [sub_eq_add_neg, vResP_add hF hG.neg, vResP_neg, ← sub_eq_add_neg]

lemma vResM_add {F G : ℤ → ℤ → ℤ → V} (hF : TruncA F) (hG : TruncA G) (n : ℤ) :
    vResM K n (F + G) = vResM K n F + vResM K n G := by
  ext a m c
  simp only [vResM, Pi.add_apply, smul_add]
  exact finsum_add_distrib (support_vResM_finite hF n m c) (support_vResM_finite hG n m c)

lemma vResM_smul (F : ℤ → ℤ → ℤ → V) (r : K) (n : ℤ) : vResM K n (r • F) = r • vResM K n F := by
  ext a m c
  simp only [vResM, Pi.smul_apply, smul_comm _ r]
  exact (smul_finsum r _).symm

lemma vResM_neg {F : ℤ → ℤ → ℤ → V} (n : ℤ) : vResM K n (-F) = -vResM K n F := by
  have := vResM_smul (K := K) F (-1) n; simpa using this

lemma vResM_sub {F G : ℤ → ℤ → ℤ → V} (hF : TruncA F) (hG : TruncA G) (n : ℤ) :
    vResM K n (F - G) = vResM K n F - vResM K n G := by
  rw [sub_eq_add_neg, vResM_add hF hG.neg, vResM_neg, ← sub_eq_add_neg]

/-- The residue commutes with multiplication by `w - u`. -/
lemma vResP_vdwu {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) (n : ℤ) :
    vResP K n (vdwu K V F) = vdwu K V (vResP K n F) := by
  ext a m c
  simp only [vResP, vdwu, LinearMap.sub_apply, vSb, vSc, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, smul_sub]
  have h1 := support_vResP_finite (K := K) hF n (m + 1) c
  simp only [add_right_comm] at h1
  rw [finsum_sub_distrib h1 (support_vResP_finite hF n m (c + 1))]
  simp only [add_right_comm]

lemma vResM_vdwu {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) (n : ℤ) :
    vResM K n (vdwu K V F) = vdwu K V (vResM K n F) := by
  ext a m c
  simp only [vResM, vdwu, LinearMap.sub_apply, vSb, vSc, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, smul_sub]
  have h1 := support_vResM_finite (K := K) hF n (m + 1) c
  simp only [show ∀ j : ℤ, n + (m + 1) - j = n + m - j + 1 from fun j => by ring] at h1
  rw [finsum_sub_distrib h1 (support_vResM_finite hF n m (c + 1))]
  congr 1
  refine finsum_congr fun j => ?_
  congr 2; ring

lemma vResP_vdwu_pow {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) (n : ℤ) (k : ℕ) :
    vResP K n (((vdwu K V) ^ k) F) = ((vdwu K V) ^ k) (vResP K n F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, vResP_vdwu (TruncB.pow (fun _ h => h.dwu) k hF), ih,
      Module.End.mul_apply]

lemma vResM_vdwu_pow {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) (n : ℤ) (k : ℕ) :
    vResM K n (((vdwu K V) ^ k) F) = ((vdwu K V) ^ k) (vResM K n F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, vResM_vdwu (TruncA.pow (fun _ h => h.dwu) k hF), ih,
      Module.End.mul_apply]

lemma vResP_vdzw_pow {F : ℤ → ℤ → ℤ → V} (hF : TruncB F) (n : ℤ) (k : ℕ) :
    vResP K n (((vdzw K V) ^ k) F) = vResP K (n + k) F := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, vResP_vdzw (TruncB.pow (fun _ h => h.dzw) k hF), ih]
    congr 1; push_cast; ring

lemma vResM_vdzw_pow {F : ℤ → ℤ → ℤ → V} (hF : TruncA F) (n : ℤ) (k : ℕ) :
    vResM K n (((vdzw K V) ^ k) F) = vResM K (n + k) F := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, vResM_vdzw (TruncA.pow (fun _ h => h.dzw) k hF), ih]
    congr 1; push_cast; ring

/-- For `n = k ≥ 0` the residue is a finite sum: `(z - w)^k F` at `z`-index `0`. -/
lemma vResP_natCast (k : ℕ) (F : ℤ → ℤ → ℤ → V) (a m c : ℤ) :
    vResP K k F a m c = ((vdzw K V) ^ k) F 0 m c := by
  rw [vdzw_pow_apply, vResP]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) fun j hj => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hj (by dsimp only; rw [vAlpha_natCast, Nat.choose_eq_zero_of_lt (by omega)]; simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vAlpha_natCast, zero_add]

/-- For `n = k ≥ 0` the two expansions agree. -/
lemma vResM_natCast (k : ℕ) (F : ℤ → ℤ → ℤ → V) : vResM K k F = vResP K k F := by
  ext a m c
  rw [vResP_natCast, vdzw_pow_apply, vResM]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1)) fun j hj => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hj (by dsimp only; rw [vAlpha_natCast, Nat.choose_eq_zero_of_lt (by omega)]; simp)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - 1 - j = k - j by omega, vAlpha_natCast, Nat.choose_symm hj', Nat.cast_sub hj', zero_add,
    show (k : ℤ) + m - (k - j : ℤ) = m + j by ring, zpow_natCast]
  congr 1
  rw [← mul_assoc, ← pow_add, show k + (k - j) = j + 2 * (k - j) by omega, pow_add, pow_mul]
  simp

lemma vResP_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℤ → ℤ → ℤ → V} (hF : ∀ i, TruncB (F i)) (n : ℤ) :
    vResP K n (∑ i ∈ s, F i) = ∑ i ∈ s, vResP K n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a m c; simp [vResP]
  | insert i s hi ih =>
    have hs : TruncB (∑ j ∈ s, F j) := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => intro c; exact ⟨0, fun a b _ => by simp⟩
      | insert j t hj ih' => rw [Finset.sum_insert hj]; exact (hF j).add ih'
    rw [Finset.sum_insert hi, Finset.sum_insert hi, vResP_add (hF i) hs, ih]

lemma vResM_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℤ → ℤ → ℤ → V} (hF : ∀ i, TruncA (F i)) (n : ℤ) :
    vResM K n (∑ i ∈ s, F i) = ∑ i ∈ s, vResM K n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a m c; simp [vResM]
  | insert i s hi ih =>
    have hs : TruncA (∑ j ∈ s, F j) := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => intro c; exact ⟨0, fun a b _ => by simp⟩
      | insert j t hj ih' => rw [Finset.sum_insert hj]; exact (hF j).add ih'
    rw [Finset.sum_insert hi, Finset.sum_insert hi, vResM_add (hF i) hs, ih]

end residues

/-! ### The `n`-th product of two fields -/

section nth

/-- The array `A_(a) B_(b) x`. -/
def arrAB (A B : ℤ → Module.End K V) (x : V) : ℤ → ℤ → ℤ → V := fun a b _ => A a (B b x)

/-- The array `B_(b) A_(a) x`. -/
def arrBA (A B : ℤ → Module.End K V) (x : V) : ℤ → ℤ → ℤ → V := fun a b _ => B b (A a x)

lemma truncB_arrAB {A B : ℤ → Module.End K V} (hB : IsVField B) (x : V) : TruncB (arrAB A B x) := fun _ => by
  obtain ⟨N, hN⟩ := hB x; exact ⟨N, fun a b hb => by simp [arrAB, hN b hb]⟩

lemma truncA_arrBA {A B : ℤ → Module.End K V} (hA : IsVField A) (x : V) : TruncA (arrBA A B x) := fun _ => by
  obtain ⟨N, hN⟩ := hA x; exact ⟨N, fun a b ha => by simp [arrBA, hN a ha]⟩

variable (K) in
/-- **The `n`-th product of fields** `(A_(n) B)(w) = Res_z [(z - w)^n A(z) B(w) - (z - w)^n B(w) A(z)]`, the first
expanded in `|w| < |z|`, the second in `|z| < |w|`: its mode `m` is
`Σ_{j ≥ 0} (-1)^j C(n, j) [A_(n-j) B_(m+j) - (-1)^n B_(n+m-j) A_(j)]`. For `n = -1` it is the normally ordered product
`:A(w) B(w):`, with the modes `A_(k)`, `k < 0` (the creation part) on the left. -/
noncomputable def vNth (n : ℤ) (A B : ℤ → Module.End K V) (hA : IsVField A) (hB : IsVField B) (m : ℤ) :
    Module.End K V where
  toFun x := vResP K n (arrAB A B x) 0 m 0 - vResM K n (arrBA A B x) 0 m 0
  map_add' x y := by
    have h1 : arrAB A B (x + y) = arrAB A B x + arrAB A B y := by ext; simp [arrAB]
    have h2 : arrBA A B (x + y) = arrBA A B x + arrBA A B y := by ext; simp [arrBA]
    rw [h1, h2, vResP_add (truncB_arrAB hB x) (truncB_arrAB hB y), vResM_add (truncA_arrBA hA x) (truncA_arrBA hA y)]
    simp only [Pi.add_apply]; abel
  map_smul' r x := by
    have h1 : arrAB A B (r • x) = r • arrAB A B x := by ext; simp [arrAB]
    have h2 : arrBA A B (r • x) = r • arrBA A B x := by ext; simp [arrBA]
    rw [h1, h2, vResP_smul, vResM_smul]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

lemma vNth_apply (n : ℤ) {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) (m : ℤ) (x : V) :
    vNth K n A B hA hB m x = vResP K n (arrAB A B x) 0 m 0 - vResM K n (arrBA A B x) 0 m 0 := rfl

/-- The `n`-th product is a field. -/
lemma isVField_vNth (n : ℤ) {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) :
    IsVField (vNth K n A B hA hB) := by
  intro x
  obtain ⟨NB, hNB⟩ := hB x
  obtain ⟨NA, hNA⟩ := hA x
  have hfin : ∀ j : ℕ, ∃ N : ℤ, ∀ b, N ≤ b → B b (A j x) = 0 := fun j => hB (A j x)
  choose Nj hNj using hfin
  have hne : (Finset.range (NA.toNat + 1)).Nonempty := ⟨0, by simp⟩
  set S := Finset.sup' (Finset.range (NA.toNat + 1)) hne fun j => Nj j - n + j
  refine ⟨max NB S, fun m hm => ?_⟩
  have hmB : NB ≤ m := le_trans (le_max_left _ _) hm
  have hmS : S ≤ m := le_trans (le_max_right _ _) hm
  rw [vNth_apply, vResP, vResM]
  have h1 : (∑ᶠ j : ℕ, vAlpha (K := K) n j • arrAB A B x (n - j) (m + j) 0) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    simp only [arrAB, hNB (m + j) (by omega), map_zero, smul_zero]
  have h2 : (∑ᶠ j : ℕ, ((-1 : K) ^ n * vAlpha (K := K) n j) • arrBA A B x j (n + m - j) 0) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    simp only [arrBA]
    by_cases hj : (NA : ℤ) ≤ j
    · rw [hNA j hj, map_zero, smul_zero]
    · have hjr : j ∈ Finset.range (NA.toNat + 1) := Finset.mem_range.mpr (by omega)
      have := Finset.le_sup' (fun j => Nj j - n + j) hjr
      rw [hNj j (n + m - j) (by omega), smul_zero]
  simp only [h1, h2, sub_zero]

/-- The commutator of an `n`-th product with a third field, through the residues. -/
lemma vNth_comm_apply (n : ℤ) {A B : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B)
    (C : ℤ → Module.End K V) (m c : ℤ) (x : V) :
    vNth K n A B hA hB m (C c x) - C c (vNth K n A B hA hB m x) =
      (vResP K n (fun a b c => A a (B b (C c x)) - C c (A a (B b x))) -
        vResM K n (fun a b c => B b (A a (C c x)) - C c (B b (A a x)))) 0 m c := by
  have hT1 : TruncB (fun a b c => A a (B b (C c x))) := fun c => by
    obtain ⟨N, hN⟩ := hB (C c x); exact ⟨N, fun a b hb => by simp [hN b hb]⟩
  have hT3 : TruncB (fun a b c => C c (A a (B b x))) := fun c => by
    obtain ⟨N, hN⟩ := hB x; exact ⟨N, fun a b hb => by simp [hN b hb]⟩
  have hT2 : TruncA (fun a b c => B b (A a (C c x))) := fun c => by
    obtain ⟨N, hN⟩ := hA (C c x); exact ⟨N, fun a b ha => by simp [hN a ha]⟩
  have hT4 : TruncA (fun a b c => C c (B b (A a x))) := fun c => by
    obtain ⟨N, hN⟩ := hA x; exact ⟨N, fun a b ha => by simp [hN a ha]⟩
  rw [show (fun a b c => A a (B b (C c x)) - C c (A a (B b x))) =
      (fun a b c => A a (B b (C c x))) - (fun a b c => C c (A a (B b x))) from rfl,
    show (fun a b c => B b (A a (C c x)) - C c (B b (A a x))) =
      (fun a b c => B b (A a (C c x))) - (fun a b c => C c (B b (A a x))) from rfl,
    vResP_sub hT1 hT3, vResM_sub hT2 hT4]
  simp only [vNth_apply, map_sub, Pi.sub_apply]
  have e1 : C c (vResP K n (arrAB A B x) 0 m 0) = vResP K n (fun a b c => C c (A a (B b x))) 0 m c := by
    have h := (C c).toAddMonoidHom.map_finsum (f := fun j : ℕ => vAlpha (K := K) n j • A (n - j) (B (m + j) x))
      (support_vResP_finite (K := K) (truncB_arrAB (A := A) hB x) n m 0)
    simpa [vResP, arrAB, map_smul] using h
  have e2 : C c (vResM K n (arrBA A B x) 0 m 0) = vResM K n (fun a b c => C c (B b (A a x))) 0 m c := by
    have h := (C c).toAddMonoidHom.map_finsum
      (f := fun j : ℕ => ((-1 : K) ^ n * vAlpha (K := K) n j) • B (n + m - j) (A j x))
      (support_vResM_finite (K := K) (truncA_arrBA (B := B) hA x) n m 0)
    simpa [vResM, arrBA, map_smul] using h
  rw [e1, e2]
  simp only [vResP, vResM, arrAB, arrBA]
  abel

end nth

/-! ### Dong's lemma -/

section dong

lemma commute_pow_apply {X Y : Module.End K (ℤ → ℤ → ℤ → V)} (h : Commute X Y) (a b : ℕ) (F : ℤ → ℤ → ℤ → V) :
    (X ^ a) ((Y ^ b) F) = (Y ^ b) ((X ^ a) F) :=
  LinearMap.congr_fun (h.pow_pow a b).eq F

lemma vResP_zero (n : ℤ) : vResP K n (0 : ℤ → ℤ → ℤ → V) = 0 := by ext; simp [vResP]
lemma vResM_zero (n : ℤ) : vResM K n (0 : ℤ → ℤ → ℤ → V) = 0 := by ext; simp [vResM]

/-- **Dong's lemma.** If the fields `A, B, C` are pairwise local, of orders `N₀` (`A, B`), `N₁` (`A, C`), `N₂` (`B, C`),
then the `n`-th product `A_(n) B` is local with `C`, of order `N₂ + N₀ + N₁ - n`. The proof: expand
`(w - u)^{N₀ + N₁ - n} = ((z - u) - (z - w))^{N₀ + N₁ - n}` under the residue; the terms with a high power of `z - w`
vanish by the locality of `A, B`, the others by that of `A, C` and of `B, C`. -/
theorem vlocal_vNth (n : ℤ) {A B C : ℤ → Module.End K V} (hA : IsVField A) (hB : IsVField B) {N₀ N₁ N₂ : ℕ}
    (hAB : VLocal A B N₀) (hAC : VLocal A C N₁) (hBC : VLocal B C N₂) {M' : ℕ} (hM' : (M' : ℤ) = N₀ + N₁ - n) :
    VLocal (vNth K n A B hA hB) C (N₂ + M') := by
  intro p q
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, vNth_comm_apply]
  set T1 : ℤ → ℤ → ℤ → V := fun a b c => A a (B b (C c x))
  set T2 : ℤ → ℤ → ℤ → V := fun a b c => B b (A a (C c x))
  set T3 : ℤ → ℤ → ℤ → V := fun a b c => C c (A a (B b x))
  set T4 : ℤ → ℤ → ℤ → V := fun a b c => C c (B b (A a x))
  set T5 : ℤ → ℤ → ℤ → V := fun a b c => A a (C c (B b x))
  set T6 : ℤ → ℤ → ℤ → V := fun a b c => B b (C c (A a x))
  have e13 : (fun a b c => A a (B b (C c x)) - C c (A a (B b x))) = T1 - T3 := rfl
  have e24 : (fun a b c => B b (A a (C c x)) - C c (B b (A a x))) = T2 - T4 := rfl
  have hT1 : TruncB T1 := fun c => by obtain ⟨N, hN⟩ := hB (C c x); exact ⟨N, fun a b hb => by simp [T1, hN b hb]⟩
  have hT3 : TruncB T3 := fun c => by obtain ⟨N, hN⟩ := hB x; exact ⟨N, fun a b hb => by simp [T3, hN b hb]⟩
  have hT2 : TruncA T2 := fun c => by obtain ⟨N, hN⟩ := hA (C c x); exact ⟨N, fun a b ha => by simp [T2, hN a ha]⟩
  have hT4 : TruncA T4 := fun c => by obtain ⟨N, hN⟩ := hA x; exact ⟨N, fun a b ha => by simp [T4, hN a ha]⟩
  -- the locality relations as vanishing arrays
  have z12 : ((vdzw K V) ^ N₀) (T1 - T2) = 0 := vdzw_pow_comm_eq_zero hAB (fun _ => LinearMap.id) (fun c => C c x)
  have z34 : ((vdzw K V) ^ N₀) (T3 - T4) = 0 := by
    convert vdzw_pow_comm_eq_zero hAB C (fun _ => x) using 2; ext a b c; simp [T3, T4, map_sub]
  have z15 : ((vdwu K V) ^ N₂) (T1 - T5) = 0 := by
    convert vdwu_pow_comm_eq_zero hBC A (fun _ => x) using 2; ext a b c; simp [T1, T5, map_sub]
  have z53 : ((vdzu K V) ^ N₁) (T5 - T3) = 0 := vdzu_pow_comm_eq_zero hAC (fun _ => LinearMap.id) (fun b => B b x)
  have z26 : ((vdzu K V) ^ N₁) (T2 - T6) = 0 := by
    convert vdzu_pow_comm_eq_zero hAC B (fun _ => x) using 2; ext a b c; simp [T2, T6, map_sub]
  have z64 : ((vdwu K V) ^ N₂) (T6 - T4) = 0 := vdwu_pow_comm_eq_zero hBC (fun _ => LinearMap.id) (fun a => A a x)
  -- the expansion of `(w - u)^{N₂ + M'}`
  have hexp : ∀ F : ℤ → ℤ → ℤ → V, ((vdwu K V) ^ (N₂ + M')) F = ∑ s ∈ Finset.range (M' + 1),
      ((-1 : K) ^ s * (M'.choose s : K)) • ((vdzw K V) ^ s) (((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) F)) := by
    intro F
    rw [pow_add, Module.End.mul_apply, show (vdwu K V) ^ M' = (vdzu K V - vdzw K V) ^ M' by rw [vdwu_eq],
      sub_pow_apply_of_commute commute_vdzw_vdzu.symm, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, commute_pow_apply commute_vdwu_vdzw]
  -- rewrite the goal as `(w - u)^M G = 0`
  rw [e13, e24]
  have key : ((vdwu K V) ^ (N₂ + M')) (vResP K n (T1 - T3) - vResM K n (T2 - T4)) = 0 := by
    rw [map_sub, ← vResP_vdwu_pow (hT1.sub hT3), ← vResM_vdwu_pow (hT2.sub hT4), hexp, hexp]
    have hY : ∀ s, TruncB (((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T1 - T3))) := fun s =>
      TruncB.pow (fun _ h => h.dwu) _ (TruncB.pow (fun _ h => h.dzu) _ (hT1.sub hT3))
    have hY' : ∀ s, TruncA (((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T2 - T4))) := fun s =>
      TruncA.pow (fun _ h => h.dwu) _ (TruncA.pow (fun _ h => h.dzu) _ (hT2.sub hT4))
    rw [vResP_finset_sum _ (fun s => (TruncB.pow (fun _ h => h.dzw) s (hY s)).smul _),
      vResM_finset_sum _ (fun s => (TruncA.pow (fun _ h => h.dzw) s (hY' s)).smul _), ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [vResP_smul, vResM_smul, ← smul_sub, vResP_vdzw_pow (hY s), vResM_vdzw_pow (hY' s)]
    have hsM : s ≤ M' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    by_cases hlt : n + s < N₀
    · -- many factors of `z - u`: both arrays vanish
      have hk : M' - s = (M' - s - N₁) + N₁ := by omega
      have y1 : ((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T1 - T3)) = 0 := by
        rw [show T1 - T3 = (T1 - T5) + (T5 - T3) by abel, map_add, map_add, commute_pow_apply
          commute_vdwu_vdzu.symm.symm, z15, map_zero, zero_add, hk, pow_add, Module.End.mul_apply, z53, map_zero,
          map_zero]
      have y2 : ((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T2 - T4)) = 0 := by
        rw [show T2 - T4 = (T2 - T6) + (T6 - T4) by abel, map_add, map_add, hk, pow_add, Module.End.mul_apply, z26,
          map_zero, map_zero, zero_add, ← pow_add, ← hk, commute_pow_apply commute_vdwu_vdzu.symm.symm, z64,
          map_zero]
      rw [y1, y2, vResP_zero, vResM_zero, sub_zero, smul_zero]
    · -- many factors of `z - w`: the residue is a finite sum and the locality of `A, B` kills it
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n + s = k := ⟨(n + s).toNat, by omega⟩
      have hkN : N₀ ≤ k := by omega
      rw [hk, vResM_natCast]
      have hz : ((vdzw K V) ^ k) ((T1 - T2) - (T3 - T4)) = 0 := by
        rw [show k = (k - N₀) + N₀ by omega, pow_add, Module.End.mul_apply, map_sub, z12, z34, sub_zero, map_zero]
      have hw : ((vdzw K V) ^ k) (((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T1 - T3)) -
          ((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T2 - T4))) = 0 := by
        rw [← map_sub, ← map_sub, show T1 - T3 - (T2 - T4) = (T1 - T2) - (T3 - T4) by abel,
          commute_pow_apply commute_vdwu_vdzw.symm, commute_pow_apply commute_vdzw_vdzu, hz, map_zero, map_zero]
      suffices h0 : vResP K k (((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T1 - T3))) =
          vResP K k (((vdwu K V) ^ N₂) (((vdzu K V) ^ (M' - s)) (T2 - T4))) by rw [h0, sub_self, smul_zero]
      ext a m c
      rw [vResP_natCast, vResP_natCast, ← sub_eq_zero, ← Pi.sub_apply, ← Pi.sub_apply, ← Pi.sub_apply, ← map_sub,
        hw]
      rfl
  have := congrArg (fun F => F 0 p q) key
  simp only [vdwu_pow_apply, Pi.zero_apply] at this
  convert this using 2 with i hi

end dong

end Lightlike.CFT
