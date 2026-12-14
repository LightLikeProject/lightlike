import Lightlike.RandomGeometry.RandomMatrix.WignerWords
import Lightlike.RandomGeometry.RandomMatrix.AltTreeWords
import Lightlike.RandomGeometry.RandomMatrix.WishartMoments
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Marchenko–Pastur law by moments

For `p × N` Wishart entries, `(1/p) E tr (X Xᵀ / N)^k` is a sum over closed words of length `2k`
that alternate between `p` row letters and `N` column letters. With the row `i` written as the letter
`2i` and the column `a` as `2a + 1`, these are closed words in `ℕ`, and the Wishart entries, completed
by unused entries of the same array, form Wigner entries in the sense of `WignerMoments`. So the
lemmas of `WignerWords` apply. A word with an edge used once has expectation `0`; the expectations are
bounded; the words with every edge used at least twice have at most `k + 1` letters, with equality
only for tree words, whose expectation is `1`. The alternating tree words are counted in
`AltTreeWords` by the Narayana numbers. With `p / N → λ`:

`(1/p) E tr W^k → Σ_{o=1}^{k} N(k, k + 1 - o) λ^{k - o} = Σ_{j=1}^{k} N(k, j) λ^{j - 1}`.

* `WishartEntries.toWigner`: the Wigner entries for the row bound `p`;
* `wishartMoment_eq_sum`: the word expansion;
* `wishartMomentsConverge`: the theorem.

Used from the other files: `wishartMomentOne` (the first moment is exactly `1`) and
`mpMoment_ne_semicircleMoment` (the limits differ from the semicircle moments at `k = 1` and `k = 2`) in
`WishartMoments`; `card_dyck_evenUps` (Dyck words by up-steps at even positions are counted by the
Narayana numbers) and `card_prefixes` (the reflection count of their prefixes) in `NarayanaDyck`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Lightlike.RandomGeometry.Wigner

namespace Lightlike.RandomGeometry.Wishart

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Where the entry between the letters `r` and `s` sits in the Wishart array, for the row bound `p`:
a row letter `2i` (`i < p`) and a column letter `2a + 1` give `(i, a)`; the other pairs are sent
injectively to the unused row `p`. -/
def kappa (p r s : ℕ) : ℕ × ℕ :=
  if r % 2 = 0 ∧ s % 2 = 1 ∧ r / 2 < p then (r / 2, s / 2)
  else if r % 2 = 1 ∧ s % 2 = 0 ∧ s / 2 < p then (s / 2, r / 2)
  else (p, Nat.pair r s)

/-- The position of each Wigner entry index in the Wishart array; the diagonal goes to row `p + 1`. -/
def kappaIdx (p : ℕ) : EntryIndex → ℕ × ℕ :=
  Sum.elim (fun q => kappa p q.1.1 q.1.2) (fun i => (p + 1, i))

lemma kappaIdx_injective (p : ℕ) : Function.Injective (kappaIdx p) := by
  rintro (⟨⟨r, s⟩, hrs⟩ | i) (⟨⟨r', s'⟩, hrs'⟩ | i') h
  · simp only [kappaIdx, Sum.elim_inl, kappa] at h hrs hrs'
    have key : r = r' ∧ s = s' := by
      split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;>
        simp only [Prod.mk.injEq, Nat.pair_eq_pair] at h <;> omega
    obtain ⟨rfl, rfl⟩ := key
    rfl
  · simp only [kappaIdx, Sum.elim_inl, Sum.elim_inr, kappa] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · simp only [kappaIdx, Sum.elim_inl, Sum.elim_inr, kappa] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · simp only [kappaIdx, Sum.elim_inr, Prod.mk.injEq] at h
    rw [h.2]

namespace WishartEntries

variable (W : WishartEntries μ)

/-- **The Wishart entries as Wigner entries**, for the row bound `p`. -/
noncomputable def toWigner (p : ℕ) : WignerEntries μ where
  Z r s := W.X (kappa p r s).1 (kappa p r s).2
  Y i := W.X (p + 1) i
  indep := by
    have h := W.indep.precomp (kappaIdx_injective p)
    convert h using 2 with e
    rcases e with q | i <;> rfl
  identZ i j _ := (W.ident _ _).trans (W.ident _ _).symm
  identY i := (W.ident _ _).trans (W.ident _ _).symm
  meanZ := (W.ident _ _).integral_eq.trans W.mean
  meanY := (W.ident _ _).integral_eq.trans W.mean
  varZ := ((W.ident _ _).comp (continuous_pow 2).measurable).integral_eq.trans W.var
  momZ k := ((W.ident _ _).comp ((continuous_abs.pow k).measurable)).integrable_iff.2 (W.mom k)
  momY k := ((W.ident _ _).comp ((continuous_abs.pow k).measurable)).integrable_iff.2 (W.mom k)

lemma toWigner_entry_row_col {p i : ℕ} (hi : i < p) (a : ℕ) :
    (W.toWigner p).entry (2 * i) (2 * a + 1) = W.X i a ∧
      (W.toWigner p).entry (2 * a + 1) (2 * i) = W.X i a := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * a + 1) % 2 = 1 := by omega
  have h3 : 2 * i / 2 = i := by omega
  have h4 : (2 * a + 1) / 2 = a := by omega
  constructor <;>
  · unfold WignerEntries.entry
    simp only [toWigner, kappa]
    split_ifs <;> first | (exfalso; omega) | simp_all

end WishartEntries


/-! ## The word expansion -/

lemma val_finRotate {n : ℕ} (t : Fin n) : (finRotate n t : ℕ) = (t + 1) % n := by
  rcases n with _ | n
  · exact t.elim0
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : (t : ℕ) < n := by
      have := Fin.val_lt_last h
      simpa using this
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The closed word of length `2k` of the rows `i` and the columns `a`: `2 i₀, 2 a₀ + 1, 2 i₁, …`. -/
def enc {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) (t : Fin (2 * k)) : ℕ :=
  if (t : ℕ) % 2 = 0 then 2 * (i ⟨t / 2, by omega⟩ : ℕ) else 2 * (a ⟨t / 2, by omega⟩ : ℕ) + 1

/-- The pairs `(s, b)` as the positions `2s + b`. -/
def posEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

lemma posEquiv_val (k : ℕ) (q : Fin k × Fin 2) : (posEquiv k q : ℕ) = 2 * q.1 + q.2 := by
  simp [posEquiv, finProdFinEquiv]
  ring

namespace WishartEntries

variable (W : WishartEntries μ)

/-- The Wigner word of the encoded closed word is the Wishart product. -/
lemma prod_enc {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) (ω : Ω) :
    ∏ t : Fin (2 * k), (W.toWigner p).entry (enc i a t) (enc i a (finRotate (2 * k) t)) ω =
      ∏ s : Fin k, (W.X (i s) (a s) ω * W.X (i (finRotate k s)) (a s) ω) := by
  rw [← (posEquiv k).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  have hs := s.isLt
  have e0 : enc i a (posEquiv k (s, 0)) = 2 * (i s : ℕ) := by
    simp only [enc, posEquiv_val, Fin.val_zero, add_zero]
    rw [ite_eq_left (by omega)]
    congr 3
    ext; simp
  have e1 : enc i a (finRotate (2 * k) (posEquiv k (s, 0))) = 2 * (a s : ℕ) + 1 := by
    have hv : (finRotate (2 * k) (posEquiv k (s, 0)) : ℕ) = 2 * s + 1 := by
      rw [val_finRotate, posEquiv_val]; simp; rw [Nat.mod_eq_of_lt (by omega)]
    simp only [enc, hv]
    rw [ite_eq_right (by omega)]
    congr 4
    ext; simp; omega
  have e2 : enc i a (posEquiv k (s, 1)) = 2 * (a s : ℕ) + 1 := by
    simp only [enc, posEquiv_val, Fin.val_one]
    rw [ite_eq_right (by omega)]
    congr 4
    ext; simp; omega
  have e3 : enc i a (finRotate (2 * k) (posEquiv k (s, 1))) = 2 * (i (finRotate k s) : ℕ) := by
    have hv : (finRotate (2 * k) (posEquiv k (s, 1)) : ℕ) = 2 * (finRotate k s : ℕ) := by
      rw [val_finRotate, posEquiv_val, val_finRotate]
      simp only [Fin.val_one]
      by_cases hl : (s : ℕ) + 1 < k
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl]; ring
      · have : (s : ℕ) + 1 = k := by omega
        rw [this, Nat.mod_self, show 2 * (s : ℕ) + 1 + 1 = 2 * k by omega, Nat.mod_self]
    simp only [enc, hv]
    rw [ite_eq_left (by omega)]
    congr 3
    ext; simp
  rw [e0, e1, e2, e3, (W.toWigner_entry_row_col (i s).isLt (a s)).1,
    (W.toWigner_entry_row_col (i (finRotate k s)).isLt (a s)).2]

/-- **The word expansion of the Wishart moments**: for `k ≥ 1`,
`(1/p) E tr W^k = p⁻¹ N^{-k} Σ_{i, a} E(word of (i, a))`. -/
theorem wishartMoment_eq_sum [IsProbabilityMeasure μ] (p N k : ℕ) (hk : 1 ≤ k) :
    wishartMoment W p N k = (p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k *
      ∑ i : Fin k → Fin p, ∑ a : Fin k → Fin N, (W.toWigner p).wordWeight (enc i a) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hprod : ∀ (i : Fin (n + 1) → Fin p) (ω : Ω),
      ∏ s, wishartMatrix W p N ω (i s) (i (finRotate (n + 1) s)) =
        ((N : ℝ)⁻¹) ^ (n + 1) * ∑ a : Fin (n + 1) → Fin N, ∏ t : Fin (2 * (n + 1)),
          (W.toWigner p).entry (enc i a t) (enc i a (finRotate (2 * (n + 1)) t)) ω := by
    intro i ω
    simp only [wishartMatrix, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Fintype.prod_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => (W.prod_enc i a ω).symm
  unfold wishartMoment
  simp_rw [matrix_trace_pow_succ, hprod]
  rw [integral_finsetSum _ fun i _ => (integrable_finsetSum _ fun a _ =>
    (W.toWigner p).integrable_word (enc i a)).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [integral_finsetSum _ fun a _ => (W.toWigner p).integrable_word (enc i a)]]
  simp_rw [WignerEntries.wordWeight]
  rw [← Finset.mul_sum]
  ring

end WishartEntries


/-! ## The pieces of the assembly -/

/-- The explicit bound of `wordWeightBounded`: `|E(word)| ≤ 1 + k (E|Z₀₁|^k + E|Y₀|^k)`. -/
lemma abs_wordWeight_le [IsProbabilityMeasure μ] (W : WignerEntries μ) {k : ℕ} (w : Fin k → ℕ) :
    |W.wordWeight w| ≤ 1 + k * ((∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ) := by
  have hint : ∀ t : Fin k,
      Integrable (fun ω => |W.entry (w t) (w (finRotate k t)) ω| ^ k) μ :=
    fun t => (W.integrable_abs_entry_pow _ _ k).1
  unfold WignerEntries.wordWeight
  calc |∫ ω, ∏ t, W.entry (w t) (w (finRotate k t)) ω ∂μ|
      ≤ ∫ ω, |∏ t, W.entry (w t) (w (finRotate k t)) ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (1 + ∑ t, |W.entry (w t) (w (finRotate k t)) ω| ^ k) ∂μ :=
        integral_mono (W.integrable_word w).abs ((integrable_const 1).add
          (integrable_finsetSum _ fun t _ => hint t)) fun ω => abs_prod_le_one_add_sum_pow _
    _ = 1 + ∑ t, ∫ ω, |W.entry (w t) (w (finRotate k t)) ω| ^ k ∂μ := by
        rw [integral_add (integrable_const 1) (integrable_finsetSum _ fun t _ => hint t),
          integral_finsetSum _ fun t _ => hint t]
        simp
    _ ≤ 1 + ∑ _t : Fin k, ((∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ) := by
        gcongr with t
        exact (W.integrable_abs_entry_pow _ _ k).2
    _ = 1 + k * ((∫ ω, |W.Z 0 1 ω| ^ k ∂μ) + ∫ ω, |W.Y 0 ω| ^ k ∂μ) := by simp; ring

namespace WishartEntries

variable (W : WishartEntries μ)

/-- **The word expectations are bounded uniformly in the word and in `p`.** -/
lemma abs_wordWeight_toWigner_le [IsProbabilityMeasure μ] (p : ℕ) {k : ℕ} (w : Fin k → ℕ) :
    |(W.toWigner p).wordWeight w| ≤ 1 + k * (2 * ∫ ω, |W.X 0 0 ω| ^ k ∂μ) := by
  have hm : Measurable fun x : ℝ => |x| ^ k := (continuous_abs.pow k).measurable
  have h1 : ∫ ω, |(W.toWigner p).Z 0 1 ω| ^ k ∂μ = ∫ ω, |W.X 0 0 ω| ^ k ∂μ :=
    ((W.ident _ _).comp hm).integral_eq
  have h2 : ∫ ω, |(W.toWigner p).Y 0 ω| ^ k ∂μ = ∫ ω, |W.X 0 0 ω| ^ k ∂μ :=
    ((W.ident _ _).comp hm).integral_eq
  have := abs_wordWeight_le (W.toWigner p) w
  rw [h1, h2] at this
  linarith

end WishartEntries

/-- The letters allowed at position `t`: rows `2i` (`i < p`) at even positions, columns `2a + 1`
(`a < N`) at odd ones. -/
def cls (p N : ℕ) (t : ℕ) : Finset ℕ :=
  if Even t then (range p).image (2 * ·) else (range N).image (fun a => 2 * a + 1)

lemma enc_mem_cls {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) (t : Fin (2 * k)) :
    enc i a t ∈ cls p N t := by
  unfold enc cls
  by_cases h : (t : ℕ) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left (Nat.even_iff.2 h)]
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 (i _).isLt, rfl⟩
  · rw [ite_eq_right h, ite_eq_right (by rwa [Nat.even_iff])]
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 (a _).isLt, rfl⟩

/-- Decoding an alternating word into its rows and columns. -/
def dec {k p N : ℕ} (w : {w : Fin (2 * k) → ℕ // ∀ t : Fin (2 * k), w t ∈ cls p N t}) :
    (Fin k → Fin p) × (Fin k → Fin N) :=
  (fun s => ⟨w.1 ⟨2 * s, by omega⟩ / 2, by
      have := w.2 ⟨2 * s, by omega⟩
      simp only [cls, even_two_mul, ite_true, Finset.mem_image, Finset.mem_range] at this
      obtain ⟨i, hi, he⟩ := this
      omega⟩,
   fun s => ⟨w.1 ⟨2 * s + 1, by omega⟩ / 2, by
      have := w.2 ⟨2 * s + 1, by omega⟩
      simp only [cls, Nat.not_even_two_mul_add_one, ite_false, Finset.mem_image,
        Finset.mem_range] at this
      obtain ⟨i, hi, he⟩ := this
      omega⟩)

lemma dec_enc {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) :
    dec ⟨enc i a, enc_mem_cls i a⟩ = (i, a) := by
  simp only [dec, enc, Prod.mk.injEq]
  constructor
  · funext s
    apply Fin.ext
    simp only
    rw [ite_eq_left (by omega)]
    have : (⟨2 * (s : ℕ) / 2, by omega⟩ : Fin k) = s := Fin.ext (by simp)
    rw [this]; omega
  · funext s
    apply Fin.ext
    simp only
    rw [ite_eq_right (by omega)]
    have : (⟨(2 * (s : ℕ) + 1) / 2, by omega⟩ : Fin k) = s := Fin.ext (by simp; omega)
    rw [this]; omega

lemma enc_dec {k p N : ℕ} (w : {w : Fin (2 * k) → ℕ // ∀ t : Fin (2 * k), w t ∈ cls p N t}) :
    enc (dec w).1 (dec w).2 = w.1 := by
  funext t
  have ht := w.2 t
  simp only [enc, dec]
  by_cases h : (t : ℕ) % 2 = 0
  · rw [ite_eq_left h]
    simp only [cls, ite_eq_left (Nat.even_iff.2 h), Finset.mem_image, Finset.mem_range] at ht
    obtain ⟨i, -, he⟩ := ht
    have : (⟨2 * ((t : ℕ) / 2), by omega⟩ : Fin (2 * k)) = t := Fin.ext (by simp; omega)
    simp only [this]
    omega
  · rw [ite_eq_right h]
    simp only [cls, ite_eq_right (show ¬ Even (t : ℕ) by rwa [Nat.even_iff]), Finset.mem_image,
      Finset.mem_range] at ht
    obtain ⟨i, -, he⟩ := ht
    have : (⟨2 * ((t : ℕ) / 2) + 1, by omega⟩ : Fin (2 * k)) = t := Fin.ext (by simp; omega)
    simp only [this]
    omega

/-- **The tree pairs are counted by the Narayana sum.** -/
lemma card_treePairs {k : ℕ} (hk : 1 ≤ k) (p N : ℕ) :
    Nat.card {q : (Fin k → Fin p) × (Fin k → Fin N) // IsTreeWord (enc q.1 q.2)} =
      ∑ o ∈ Finset.Icc 1 k, NarayanaDyck.narayana k (k + 1 - o) *
        (p.descFactorial (k + 1 - o) * N.descFactorial o) := by
  let R : Finset ℕ := (range p).image (2 * ·)
  let C : Finset ℕ := (range N).image (fun a => 2 * a + 1)
  have hRC : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
    omega
  have hR : #R = p := by
    rw [Finset.card_image_of_injective _ (fun x y (h : 2 * x = 2 * y) => by omega), card_range]
  have hC : #C = N := by
    rw [Finset.card_image_of_injective _ (fun x y (h : 2 * x + 1 = 2 * y + 1) => by omega),
      card_range]
  have h := TreeWords.card_altTreeWords R C hRC hk
  rw [hR, hC] at h
  rw [← h]
  refine Nat.card_congr
    { toFun := fun q => ⟨enc q.1.1 q.1.2, fun t => enc_mem_cls q.1.1 q.1.2 t, q.2⟩
      invFun := fun w => ⟨dec ⟨w.1, w.2.1⟩, by rw [enc_dec]; exact w.2.2⟩
      left_inv := fun q => by
        apply Subtype.ext
        exact dec_enc q.1.1 q.1.2
      right_inv := fun w => by
        apply Subtype.ext
        exact enc_dec ⟨w.1, w.2.1⟩ }


lemma enc_even {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) (s : Fin k) :
    enc i a ⟨2 * s, by omega⟩ = 2 * (i s : ℕ) := by
  simp only [enc]
  rw [ite_eq_left (by omega)]
  have : (⟨2 * (s : ℕ) / 2, by omega⟩ : Fin k) = s := Fin.ext (by simp)
  rw [this]

lemma enc_odd {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) (s : Fin k) :
    enc i a ⟨2 * s + 1, by omega⟩ = 2 * (a s : ℕ) + 1 := by
  simp only [enc]
  rw [ite_eq_right (by omega)]
  have : (⟨(2 * (s : ℕ) + 1) / 2, by omega⟩ : Fin k) = s := Fin.ext (by simp; omega)
  rw [this]

/-- The rows and the columns of a pair are letters of its encoded word. -/
lemma card_image_add_le {k p N : ℕ} (i : Fin k → Fin p) (a : Fin k → Fin N) :
    #(univ.image i) + #(univ.image a) ≤ numLetters (enc i a) := by
  unfold numLetters
  have hi : #(univ.image i) = #((univ.image i).image fun x : Fin p => 2 * (x : ℕ)) :=
    (Finset.card_image_of_injective _ (show Function.Injective fun x : Fin p => 2 * (x : ℕ) from
      fun x y h => Fin.ext (by simp only at h; omega))).symm
  have ha : #(univ.image a) = #((univ.image a).image fun x : Fin N => 2 * (x : ℕ) + 1) :=
    (Finset.card_image_of_injective _ (show Function.Injective fun x : Fin N => 2 * (x : ℕ) + 1 from
      fun x y h => Fin.ext (by simp only at h; omega))).symm
  rw [hi, ha, ← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, enc_even i a s⟩
    · obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h1
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, enc_odd i a s⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, -, h⟩ := Finset.mem_image.1 hx'
    omega

/-- The pairs with at most `k` letters in all. -/
lemma card_few_le {k p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    #{q : (Fin k → Fin p) × (Fin k → Fin N) | #(univ.image q.1) + #(univ.image q.2) ≤ k} ≤
      ∑ L ∈ range (k + 1), (p ^ L * L ^ k) * (N ^ (k - L) * (k - L) ^ k) := by
  classical
  calc _ ≤ #((range (k + 1)).biUnion fun L =>
        ({i : Fin k → Fin p | #(univ.image i) ≤ L} : Finset _) ×ˢ
          ({a : Fin k → Fin N | #(univ.image a) ≤ k - L} : Finset _)) := by
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_filter] at hq
        refine Finset.mem_biUnion.2 ⟨#(univ.image q.1), Finset.mem_range.2 (by omega), ?_⟩
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, le_rfl⟩, Finset.mem_univ _, by omega⟩
    _ ≤ ∑ L ∈ range (k + 1), #(({i : Fin k → Fin p | #(univ.image i) ≤ L} : Finset _) ×ˢ
          ({a : Fin k → Fin N | #(univ.image a) ≤ k - L} : Finset _)) := Finset.card_biUnion_le
    _ ≤ _ := by
        gcongr with L
        rw [Finset.card_product]
        exact Nat.mul_le_mul (card_words_le hp) (card_words_le hN)

namespace WishartEntries

variable (W : WishartEntries μ)

/-- **The decomposition for fixed `p, N`**: the Wishart moment is the tree count over `p N^k`, up to
the uniform word bound times the number of pairs with at most `k` letters, over `p N^k`. -/
lemma abs_wishartMoment_sub_le [IsProbabilityMeasure μ] {k p N : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hN : 1 ≤ N) :
    |wishartMoment W p N k - ((∑ o ∈ Finset.Icc 1 k, NarayanaDyck.narayana k (k + 1 - o) *
        (p.descFactorial (k + 1 - o) * N.descFactorial o) : ℕ) : ℝ) * ((p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k)| ≤
      (1 + ((2 * k : ℕ) : ℝ) * (2 * ∫ ω, |W.X 0 0 ω| ^ (2 * k) ∂μ)) *
        (#{q : (Fin k → Fin p) × (Fin k → Fin N) | #(univ.image q.1) + #(univ.image q.2) ≤ k} : ℝ) *
          ((p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k) := by
  classical
  set Cw := 1 + ((2 * k : ℕ) : ℝ) * (2 * ∫ ω, |W.X 0 0 ω| ^ (2 * k) ∂μ) with hCw
  have hC0 : 0 ≤ Cw :=
    (abs_nonneg _).trans (W.abs_wordWeight_toWigner_le p (fun _ : Fin (2 * k) => 0))
  set f : (Fin k → Fin p) × (Fin k → Fin N) → ℝ := fun q => (W.toWigner p).wordWeight (enc q.1 q.2)
  have hS : ∑ i : Fin k → Fin p, ∑ a : Fin k → Fin N, (W.toWigner p).wordWeight (enc i a) =
      ∑ q, f q := (Fintype.sum_prod_type' _).symm
  have hsplit : ∀ q, f q = (if IsTreeWord (enc q.1 q.2) then 1 else 0) +
      (if IsTreeWord (enc q.1 q.2) then 0 else f q) := by
    intro q
    split_ifs with h
    · simp only [f]
      rw [treeWordWeight Ω μ (W.toWigner p) k _ h, add_zero]
    · simp
  have htree : ∑ q : (Fin k → Fin p) × (Fin k → Fin N),
      (if IsTreeWord (enc q.1 q.2) then (1 : ℝ) else 0) =
      ((∑ o ∈ Finset.Icc 1 k, NarayanaDyck.narayana k (k + 1 - o) *
        (p.descFactorial (k + 1 - o) * N.descFactorial o) : ℕ) : ℝ) := by
    rw [Finset.sum_boole, ← card_treePairs hk p N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hrest : |∑ q, (if IsTreeWord (enc q.1 q.2) then 0 else f q)| ≤
      Cw * #{q : (Fin k → Fin p) × (Fin k → Fin N) | #(univ.image q.1) + #(univ.image q.2) ≤ k} := by
    calc _ ≤ ∑ q, |(if IsTreeWord (enc q.1 q.2) then 0 else f q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : (Fin k → Fin p) × (Fin k → Fin N),
            if #(univ.image q.1) + #(univ.image q.2) ≤ k then Cw else 0 := by
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs with hT hL hL
          · simpa using hC0
          · simp
          · exact W.abs_wordWeight_toWigner_le p _
          · by_contra hne
            have hw0 : f q ≠ 0 := fun h => hne (by simp [h])
            have h1 : ∀ e, edgeCount (enc q.1 q.2) e ≠ 1 := fun e he =>
              hw0 (wordWeightVanishes Ω μ (W.toWigner p) (2 * k) _ ⟨e, he⟩)
            have h2 := vertexBound (2 * k) _ h1
            rw [show 2 * k / 2 = k by omega] at h2
            have h3 : numLetters (enc q.1 q.2) ≠ k + 1 := fun h =>
              hT (vertexBoundEq k _ hk h1 h)
            have h4 := card_image_add_le q.1 q.2
            exact hL (by omega)
      _ = Cw * #{q : (Fin k → Fin p) × (Fin k → Fin N) |
            #(univ.image q.1) + #(univ.image q.2) ≤ k} := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
  rw [W.wishartMoment_eq_sum p N k hk, hS, Finset.sum_congr rfl fun q _ => hsplit q,
    Finset.sum_add_distrib, htree]
  have hpos : 0 ≤ (p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k := by positivity
  rw [show (p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k * (_ + ∑ q, (if IsTreeWord (enc q.1 q.2) then 0 else f q)) -
      _ * ((p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k) =
      (∑ q, (if IsTreeWord (enc q.1 q.2) then 0 else f q)) * ((p : ℝ)⁻¹ * ((N : ℝ)⁻¹) ^ k) by ring,
    abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right hrest hpos

end WishartEntries


/-! ## The limit -/

lemma narayana_eq (k j : ℕ) : narayana k j = NarayanaDyck.narayana k j := rfl

/-- The Marchenko–Pastur moment, summed by the column count `o = k + 1 - j`. -/
lemma mpMoment_eq_sum (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    mpMoment lam k = ∑ o ∈ Finset.Icc 1 k, (NarayanaDyck.narayana k (k + 1 - o) : ℝ) * lam ^ (k - o) := by
  rw [mpMoment, ite_eq_right (by omega)]
  refine Finset.sum_nbij' (fun j => k + 1 - j) (fun o => k + 1 - o) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro o ho; simp only [Finset.mem_Icc] at ho ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj; omega
  · intro o ho; simp only [Finset.mem_Icc] at ho; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [narayana_eq, show k + 1 - (k + 1 - j) = j by omega, show k - (k + 1 - j) = j - 1 by omega]

/-- The ratio `p(N)/N → λ > 0` forces `p(N) → ∞`, `p(N) ≥ 1` and `p(N) ≤ (λ + 1) N` eventually. -/
lemma eventually_p {p : ℕ → ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hp : Tendsto (fun N => (p N : ℝ) / N) atTop (𝓝 lam)) :
    Tendsto p atTop atTop ∧ ∀ᶠ N in atTop, 1 ≤ p N ∧ 1 ≤ N ∧ (p N : ℝ) ≤ (lam + 1) * N := by
  have h1 := hp.eventually (lt_mem_nhds (half_lt_self hlam))
  have h2 := hp.eventually (gt_mem_nhds (lt_add_one lam))
  have hlow : ∀ᶠ N in atTop, lam / 2 * N ≤ (p N : ℝ) := by
    filter_upwards [h1, eventually_ge_atTop 1] with N h1 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [lt_div_iff₀ hN0] at h1
    linarith
  refine ⟨?_, ?_⟩
  · refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ hlow ?_)
    exact (tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  · filter_upwards [h1, h2, eventually_ge_atTop 1] with N h1 h2 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨?_, hN, ?_⟩
    · by_contra h0
      have : p N = 0 := by omega
      rw [this] at h1
      simp only [Nat.cast_zero, zero_div] at h1
      linarith
    · rw [div_lt_iff₀ hN0] at h2
      linarith

/-- **The tree term converges** to the Narayana sum. -/
lemma tendsto_treeTerm {p : ℕ → ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hp : Tendsto (fun N => (p N : ℝ) / N) atTop (𝓝 lam)) (k : ℕ) :
    Tendsto (fun N => ((∑ o ∈ Finset.Icc 1 k, NarayanaDyck.narayana k (k + 1 - o) *
        ((p N).descFactorial (k + 1 - o) * N.descFactorial o) : ℕ) : ℝ) *
          (((p N : ℝ))⁻¹ * ((N : ℝ)⁻¹) ^ k)) atTop
      (𝓝 (∑ o ∈ Finset.Icc 1 k, (NarayanaDyck.narayana k (k + 1 - o) : ℝ) * lam ^ (k - o))) := by
  obtain ⟨hptop, hev⟩ := eventually_p hlam hp
  have hterm : ∀ o ∈ Finset.Icc 1 k, Tendsto (fun N => (NarayanaDyck.narayana k (k + 1 - o) : ℝ) *
      (((p N).descFactorial (k - o + 1) : ℝ) / (p N : ℝ) ^ (k - o + 1) *
        ((N.descFactorial (o - 1 + 1) : ℝ) / (N : ℝ) ^ (o - 1 + 1)) * ((p N : ℝ) / N) ^ (k - o)))
      atTop (𝓝 ((NarayanaDyck.narayana k (k + 1 - o) : ℝ) * lam ^ (k - o))) := by
    intro o _
    have ha := (tendsto_descFactorial_div (k - o)).comp hptop
    have hb := tendsto_descFactorial_div (o - 1)
    have := ((ha.mul hb).mul (hp.pow (k - o))).const_mul (NarayanaDyck.narayana k (k + 1 - o) : ℝ)
    simpa using this
  refine (tendsto_finsetSum _ hterm).congr' ?_
  filter_upwards [hev] with N hN
  obtain ⟨hp1, hN1, -⟩ := hN
  have hp0 : (p N : ℝ) ≠ 0 := by exact_mod_cast (show p N ≠ 0 by omega)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [Finset.mem_Icc] at ho
  rw [show k + 1 - o = k - o + 1 by omega, show o - 1 + 1 = o by omega]
  obtain ⟨d, hd⟩ : ∃ d, k = o + d := ⟨k - o, by omega⟩
  rw [show k - o = d by omega, hd]
  simp only [div_pow, inv_pow]
  field_simp
  ring

/-- **The Marchenko–Pastur law by moments**: if `p / N → λ > 0`, the expected moments
`(1/p) E tr (X Xᵀ / N)^k` converge to the Narayana polynomials `Σ_{j=1}^k N(k, j) λ^{j-1}`. -/
theorem wishartMomentsConverge : WishartMomentsConverge := by
  intro Ω _ μ _ W p lam hlam hp k
  obtain ⟨-, hev⟩ := eventually_p hlam hp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with N hN
    obtain ⟨hp1, -, -⟩ := hN
    have hp0 : (p N : ℝ) ≠ 0 := by exact_mod_cast (show p N ≠ 0 by omega)
    simp [wishartMoment, mpMoment, Matrix.trace_one, hp0]
  rw [mpMoment_eq_sum lam hk]
  set B : ℝ := (lam + 1) ^ k * ((k : ℝ) ^ k * (k : ℝ) ^ k) with hB
  set Cw : ℝ := 1 + ((2 * k : ℕ) : ℝ) * (2 * ∫ ω, |W.X 0 0 ω| ^ (2 * k) ∂μ) with hCw
  have hC0 : 0 ≤ Cw :=
    (abs_nonneg _).trans (W.abs_wordWeight_toWigner_le 0 (fun _ : Fin (2 * k) => 0))
  have hB0 : 0 ≤ B := by positivity
  have hdiff : Tendsto (fun N => wishartMoment W (p N) N k -
      ((∑ o ∈ Finset.Icc 1 k, NarayanaDyck.narayana k (k + 1 - o) *
        ((p N).descFactorial (k + 1 - o) * N.descFactorial o) : ℕ) : ℝ) *
          (((p N : ℝ))⁻¹ * ((N : ℝ)⁻¹) ^ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (Cw * ((k + 1) * B)))
    filter_upwards [hev] with N hN
    obtain ⟨hp1, hN1, hpN⟩ := hN
    have hp0 : (0 : ℝ) < p N := by exact_mod_cast hp1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [Real.norm_eq_abs]
    refine (W.abs_wishartMoment_sub_le hk hp1 hN1).trans ?_
    -- the count of the pairs with at most `k` letters
    have hfew : (#{q : (Fin k → Fin (p N)) × (Fin k → Fin N) |
        #(univ.image q.1) + #(univ.image q.2) ≤ k} : ℝ) ≤ (k + 1) * ((p N : ℝ) * (N : ℝ) ^ (k - 1) * B) := by
      have h := card_few_le (k := k) hp1 hN1
      have h' : (#{q : (Fin k → Fin (p N)) × (Fin k → Fin N) |
          #(univ.image q.1) + #(univ.image q.2) ≤ k} : ℝ) ≤
          ∑ L ∈ range (k + 1), ((p N : ℝ) ^ L * (L : ℝ) ^ k) * ((N : ℝ) ^ (k - L) * ((k - L : ℕ) : ℝ) ^ k) := by
        exact_mod_cast h
      refine h'.trans ?_
      calc _ ≤ ∑ _L ∈ range (k + 1), (p N : ℝ) * (N : ℝ) ^ (k - 1) * B := by
            refine Finset.sum_le_sum fun L hL => ?_
            rw [Finset.mem_range] at hL
            rcases Nat.eq_zero_or_pos L with rfl | hL0
            · simp only [pow_zero, Nat.cast_zero, zero_pow (by omega : k ≠ 0), mul_zero, zero_mul]
              positivity
            · have hpL : (p N : ℝ) ^ L * (N : ℝ) ^ (k - L) ≤ (p N : ℝ) * ((lam + 1) ^ k * (N : ℝ) ^ (k - 1)) := by
                obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
                have h1 : (p N : ℝ) ^ L' ≤ ((lam + 1) * N) ^ L' := by
                  gcongr
                have h2 : (lam + 1) ^ L' ≤ (lam + 1) ^ k :=
                  pow_le_pow_right₀ (by linarith) (by omega)
                have h3 : (N : ℝ) ^ L' * (N : ℝ) ^ (k - (L' + 1)) = (N : ℝ) ^ (k - 1) := by
                  rw [← pow_add]; congr 1; omega
                calc (p N : ℝ) ^ (L' + 1) * (N : ℝ) ^ (k - (L' + 1))
                    = (p N : ℝ) * ((p N : ℝ) ^ L' * (N : ℝ) ^ (k - (L' + 1))) := by ring
                  _ ≤ (p N : ℝ) * (((lam + 1) * N) ^ L' * (N : ℝ) ^ (k - (L' + 1))) := by gcongr
                  _ = (p N : ℝ) * ((lam + 1) ^ L' * ((N : ℝ) ^ L' * (N : ℝ) ^ (k - (L' + 1)))) := by
                      rw [mul_pow]; ring
                  _ ≤ (p N : ℝ) * ((lam + 1) ^ k * (N : ℝ) ^ (k - 1)) := by
                      rw [h3]; gcongr
              have hLk : (L : ℝ) ^ k ≤ (k : ℝ) ^ k := by
                gcongr; exact_mod_cast (show L ≤ k by omega)
              have hkL : ((k - L : ℕ) : ℝ) ^ k ≤ (k : ℝ) ^ k := by
                gcongr; exact_mod_cast (show k - L ≤ k by omega)
              calc (p N : ℝ) ^ L * (L : ℝ) ^ k * ((N : ℝ) ^ (k - L) * ((k - L : ℕ) : ℝ) ^ k)
                  = ((p N : ℝ) ^ L * (N : ℝ) ^ (k - L)) * ((L : ℝ) ^ k * ((k - L : ℕ) : ℝ) ^ k) := by
                    ring
                _ ≤ ((p N : ℝ) * ((lam + 1) ^ k * (N : ℝ) ^ (k - 1))) * ((k : ℝ) ^ k * (k : ℝ) ^ k) := by
                    gcongr
                _ = (p N : ℝ) * (N : ℝ) ^ (k - 1) * B := by rw [hB]; ring
        _ = (k + 1) * ((p N : ℝ) * (N : ℝ) ^ (k - 1) * B) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hpos : 0 ≤ ((p N : ℝ))⁻¹ * ((N : ℝ)⁻¹) ^ k := by positivity
    calc Cw * (#{q : (Fin k → Fin (p N)) × (Fin k → Fin N) |
          #(univ.image q.1) + #(univ.image q.2) ≤ k} : ℝ) * (((p N : ℝ))⁻¹ * ((N : ℝ)⁻¹) ^ k)
        ≤ Cw * ((k + 1) * ((p N : ℝ) * (N : ℝ) ^ (k - 1) * B)) * (((p N : ℝ))⁻¹ * ((N : ℝ)⁻¹) ^ k) := by
          gcongr
      _ = Cw * ((k + 1) * B) / N := by
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          simp only [Nat.add_sub_cancel, inv_pow]
          field_simp
          ring
  have := hdiff.add (tendsto_treeTerm hlam hp k)
  simpa using this

end Lightlike.RandomGeometry.Wishart
