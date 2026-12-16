import Lightlike.TuraevViro.CraneYetterVertex
import Lightlike.TuraevViro.FusionRing
import Lightlike.TuraevViro.Reflect.OrthFull
import Lightlike.FourD.Tests
import Lightlike.TuraevViro.CraneYetterDims

/-!
# The pillow identity of the Crane–Yetter vertex

Glue two copies of one 4-simplex along their whole boundary, the second copy with the reversed orientation (the
"pillow", a two-simplex triangulation of `S⁴` as a Δ-complex). Its Crane–Yetter sum over the colourings of the 10
triangles and 5 tetrahedra of the 4-simplex, with the triangle dimensions `Δ`, the tetrahedron weights `Δ/(θθ)` and the
two vertices `Φ` and `Φ̄`, is `N⁶` at every level `r ≥ 3` (`pillow_sum`).

With the 1-5 identity, which replaces the five 4-simplices of `∂Δ⁵` through one vertex by `N⁴` times the vertex of
the opposite 4-simplex with the reversed orientation, this gives `craneYetter r sphere6 = N^{-9} N⁴ N⁶ = N`, the
Crane–Kauffman–Yetter value of `S⁴` (`craneYetter_sphere6_cky`).

Proof outline: in 6j form (`cyVertexLoc_eq_sixJ`) the outer theta nets of `|Φ|²` cancel those of the tetrahedron
weights; the q-orthogonality of the 6j symbol (`qSixJ_orth_all`) in the five triangle colours that occur in one 6j
symbol each forces the two middle channels to agree; the fusion identity `Σ_c N_{ab}^c [c+1] = [a+1][b+1]`
(`fusion_dim`) sums the remaining ten colours in five pairs, and `Σ_x [x+1]² = N` sums the channel.
-/

open Real Finset Lightlike.FourD Lightlike.FourD.Tests

noncomputable section

namespace Lightlike.TV

/-! ### Helpers: a symmetry and the column orthogonality of the 6j symbol, the braiding phase -/

/-- Exchanging upper and lower entries in the first and third columns of the 6j symbol. -/
lemma qSixJ_flip13 (r j₁ j₂ j₃ j₄ j₅ j₆ : ℕ) : qSixJ r j₁ j₂ j₃ j₄ j₅ j₆ = qSixJ r j₄ j₂ j₆ j₁ j₅ j₃ := by
  rw [← qSixJ_swap23 r j₁ j₂ j₃ j₄ j₅ j₆, ← qSixJ_flip12 r j₁ j₃ j₂ j₄ j₆ j₅, qSixJ_swap23]

lemma qAdm_le_right {r a b x : ℕ} (h : qAdm r a b x) : x ≤ r - 2 := by
  unfold qAdm Lightlike.Pentagon.Tri at h; omega

lemma qAdm_le_left {r a b x : ℕ} (h : qAdm r a b x) : a ≤ r - 2 := by
  unfold qAdm Lightlike.Pentagon.Tri at h; omega

lemma qAdm_le_mid {r a b x : ℕ} (h : qAdm r a b x) : b ≤ r - 2 := by
  unfold qAdm Lightlike.Pentagon.Tri at h; omega

lemma qnum_succ_pos {r x : ℕ} (hr : 2 ≤ r) (hx : x ≤ r - 2) : 0 < qnum r (x + 1) :=
  qnum_pos hr (Nat.succ_pos x) (by omega)

/-- **Column orthogonality**: the sum over the sixth entry, for a middle entry `x ≤ r - 2`. -/
lemma sum_qSixJ_col {r : ℕ} (hr : 2 ≤ r) (A B B' A' x x' : ℕ) (hx : x ≤ r - 2) :
    ∑ c ∈ range (r - 1), qnum r (c + 1) * (qSixJ r A B x B' A' c * qSixJ r A B x' B' A' c) =
      if x = x' ∧ qAdm r B A x ∧ qAdm r B' x A' then (qnum r (x + 1))⁻¹ else 0 := by
  have h := Refl.qSixJ_orth_all hr B' B A A' x x'
  have hq := (qnum_succ_pos hr hx).ne'
  simp only [← qSixJ_flip13] at h
  have e : ∑ c ∈ range (r - 1), qnum r (c + 1) * (qSixJ r A B x B' A' c * qSixJ r A B x' B' A' c) =
      (∑ c ∈ range (r - 1), qnum r (c + 1) * qnum r (x + 1) *
        (qSixJ r A B x B' A' c * qSixJ r A B x' B' A' c)) / qnum r (x + 1) := by
    rw [Finset.sum_div]; refine sum_congr rfl fun c _ => ?_; field_simp
  rw [e, h]; split_ifs <;> simp

/-- The braiding eigenvalue has modulus one. -/
lemma Rbr_mul_conj (r a b c : ℕ) : Rbr r a b c * (starRingEnd ℂ) (Rbr r a b c) = 1 := by
  unfold Rbr
  rw [map_mul, map_pow, map_neg, map_one, ← Complex.exp_conj]
  have hz : ∀ z : ℂ, z.re = 0 → Complex.exp z * Complex.exp ((starRingEnd ℂ) z) = 1 := by
    intro z hz
    rw [← Complex.exp_add]
    have : z + (starRingEnd ℂ) z = 0 := Complex.ext (by simp [hz]) (by simp)
    rw [this, Complex.exp_zero]
  have hre : (Complex.I * π * ((((c * (c + 2) : ℕ) : ℤ) - ((a * (a + 2) : ℕ) : ℤ) - ((b * (b + 2) : ℕ) : ℤ) : ℤ) : ℂ) /
      (4 * r)).re = 0 := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  calc (-1 : ℂ) ^ ((a + b - c) / 2) * Complex.exp _ * ((-1) ^ ((a + b - c) / 2) * Complex.exp _)
      = ((-1 : ℂ) ^ ((a + b - c) / 2) * (-1) ^ ((a + b - c) / 2)) *
          (Complex.exp _ * Complex.exp ((starRingEnd ℂ) _)) := by ring
    _ = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      push_cast at hre ⊢
      exact hz _ hre

/-! ### The core sum over the fifteen colours -/

/-- The colours `a_t` along the cycle of the vertex, with `a₅ = b₀`. -/
def pA (a b : Fin 5 → ℕ) : Fin 6 → ℕ := ![a 0, a 1, a 2, a 3, a 4, b 0]
/-- The colours `b_t` along the cycle of the vertex, with `b₅ = a₀`. -/
def pB (a b : Fin 5 → ℕ) : Fin 6 → ℕ := ![b 0, b 1, b 2, b 3, b 4, a 0]

lemma pA_castSucc (a b : Fin 5 → ℕ) (t : Fin 5) : pA a b t.castSucc = a t := by
  fin_cases t <;> rfl
lemma pB_castSucc (a b : Fin 5 → ℕ) (t : Fin 5) : pB a b t.castSucc = b t := by
  fin_cases t <;> rfl

/-- One factor of the 6j product: the sign and the 6j symbol of the `t`-th tetrahedral net, with sixth entry `cv`. -/
def sixT (r : ℕ) (a b : Fin 5 → ℕ) (x : ℕ) (t : Fin 5) (cv : ℕ) : ℝ :=
  (-1) ^ ((a t + b t + x) / 2) * qSixJ r (a t) (b t) x (pB a b t.succ) (pA a b t.succ) cv

/-- The channel factor `Δ_x λ^{a₀ b₀}_x` on the admissible range. -/
def chanG (r : ℕ) (a b : Fin 5 → ℕ) (x : ℕ) : ℂ :=
  if qAdm r (a 0) (b 0) x then (tlDelta r x : ℂ) * Rbr r (a 0) (b 0) x else 0

/-- The channel sum `S = Σ_x Δ_x λ_x Π_t (sign · 6j)`. -/
def chanS (r : ℕ) (a b c : Fin 5 → ℕ) : ℂ :=
  ∑ x ∈ range (2 * (r - 2) + 1), chanG r a b x * ((∏ t, sixT r a b x t (c t) : ℝ) : ℂ)

/-- The admissibility indicator. -/
def admI (r p q x : ℕ) : ℝ := if qAdm r p q x then 1 else 0

lemma admI_cases (r p q x : ℕ) : admI r p q x = 0 ∨ admI r p q x = 1 := by
  unfold admI; split_ifs <;> simp

lemma qAdm_perm {r p q x : ℕ} : qAdm r q p x ↔ qAdm r p q x := by
  unfold qAdm Lightlike.Pentagon.Tri; omega
lemma qAdm_perm' {r p q x : ℕ} : qAdm r q x p ↔ qAdm r p q x := by
  unfold qAdm Lightlike.Pentagon.Tri; omega

lemma tlDelta_sq (r n : ℕ) : tlDelta r n ^ 2 = qnum r (n + 1) ^ 2 := by
  unfold tlDelta; rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The sum over the sixth entry of one tetrahedral net (column orthogonality). -/
lemma sum_sixT {r : ℕ} (hr : 2 ≤ r) (a b : Fin 5 → ℕ) (x x' : ℕ) (hx : x ≤ r - 2) (t : Fin 5) :
    ∑ cv ∈ range (r - 1), qnum r (cv + 1) * (sixT r a b x t cv * sixT r a b x' t cv) =
      if x = x' then admI r (a t) (b t) x * admI r (pA a b t.succ) (pB a b t.succ) x / qnum r (x + 1)
      else 0 := by
  have e : ∀ cv, qnum r (cv + 1) * (sixT r a b x t cv * sixT r a b x' t cv) =
      ((-1) ^ ((a t + b t + x) / 2) * (-1) ^ ((a t + b t + x') / 2)) *
        (qnum r (cv + 1) * (qSixJ r (a t) (b t) x (pB a b t.succ) (pA a b t.succ) cv *
          qSixJ r (a t) (b t) x' (pB a b t.succ) (pA a b t.succ) cv)) := fun cv => by
    unfold sixT; ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_qSixJ_col hr _ _ _ _ x x' hx]
  by_cases hxx : x = x'
  · subst hxx
    have hε : ((-1 : ℝ) ^ ((a t + b t + x) / 2) * (-1) ^ ((a t + b t + x) / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hε, one_mul, if_pos rfl]
    have e1 : qAdm r (b t) (a t) x ↔ qAdm r (a t) (b t) x := qAdm_perm
    have e2 : qAdm r (pB a b t.succ) x (pA a b t.succ) ↔ qAdm r (pA a b t.succ) (pB a b t.succ) x := qAdm_perm'
    simp only [true_and, e1, e2]
    unfold admI
    split_ifs <;> simp_all [div_eq_mul_inv]
  · simp [hxx]

/-- The five admissibility conditions of the cycle collapse to one per pair. -/
lemma admI_cycle (r : ℕ) (a b : Fin 5 → ℕ) (x : ℕ) :
    admI r (a 0) (b 0) x * ∏ t : Fin 5, (admI r (a t) (b t) x * admI r (pA a b t.succ) (pB a b t.succ) x) =
      ∏ t : Fin 5, admI r (a t) (b t) x := by
  have hb : admI r (b 0) (a 0) x = admI r (a 0) (b 0) x := by unfold admI; simp only [qAdm_perm]
  simp only [Fin.prod_univ_five, pA, pB]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change admI r (a 0) (b 0) x * (admI r (a 0) (b 0) x * admI r (a 1) (b 1) x * (admI r (a 1) (b 1) x * admI r (a 2) (b 2) x) *
      (admI r (a 2) (b 2) x * admI r (a 3) (b 3) x) * (admI r (a 3) (b 3) x * admI r (a 4) (b 4) x) *
      (admI r (a 4) (b 4) x * admI r (b 0) (a 0) x)) = _
  rw [hb]
  rcases admI_cases r (a 0) (b 0) x with h0 | h0 <;> rcases admI_cases r (a 1) (b 1) x with h1 | h1 <;>
    rcases admI_cases r (a 2) (b 2) x with h2 | h2 <;> rcases admI_cases r (a 3) (b 3) x with h3 | h3 <;>
    rcases admI_cases r (a 4) (b 4) x with h4 | h4 <;> simp [h0, h1, h2, h3, h4]

/-- The sum over the five single-6j colours: the two channels agree. -/
lemma sum_c_chan {r : ℕ} (hr : 2 ≤ r) (a b : Fin 5 → ℕ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin 5 => range (r - 1)),
        ((∏ t, qnum r (c t + 1) : ℝ) : ℂ) * (chanS r a b c * (starRingEnd ℂ) (chanS r a b c)) =
      ((∑ x ∈ range (2 * (r - 2) + 1), (qnum r (x + 1) ^ 3)⁻¹ * ∏ t, admI r (a t) (b t) x : ℝ) : ℂ) := by
  have hS : ∀ c, chanS r a b c * (starRingEnd ℂ) (chanS r a b c) =
      ∑ x ∈ range (2 * (r - 2) + 1), ∑ x' ∈ range (2 * (r - 2) + 1),
        chanG r a b x * (starRingEnd ℂ) (chanG r a b x') *
          ((∏ t, sixT r a b x t (c t) * sixT r a b x' t (c t) : ℝ) : ℂ) := fun c => by
    unfold chanS
    rw [map_sum, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    rw [map_mul, Complex.conj_ofReal, Finset.prod_mul_distrib]; push_cast; ring
  simp_rw [hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine sum_congr rfl fun x hxr => ?_
  rw [Finset.sum_comm]
  by_cases hx : qAdm r (a 0) (b 0) x
  · have hxle := qAdm_le_right hx
    have hcol : ∀ x', ∑ c ∈ Fintype.piFinset (fun _ : Fin 5 => range (r - 1)),
          (∏ t, (qnum r (c t + 1) : ℂ)) * (chanG r a b x * (starRingEnd ℂ) (chanG r a b x') *
            ∏ t, ((sixT r a b x t (c t) : ℂ) * (sixT r a b x' t (c t) : ℂ))) =
        chanG r a b x * (starRingEnd ℂ) (chanG r a b x') *
          ∏ t : Fin 5, ((if x = x' then admI r (a t) (b t) x * admI r (pA a b t.succ) (pB a b t.succ) x /
            qnum r (x + 1) else 0 : ℝ) : ℂ) := fun x' => by
      calc _ = chanG r a b x * (starRingEnd ℂ) (chanG r a b x') *
            ∑ c ∈ Fintype.piFinset (fun _ : Fin 5 => range (r - 1)),
              ∏ t, ((qnum r (c t + 1) : ℂ) * ((sixT r a b x t (c t) : ℂ) * (sixT r a b x' t (c t) : ℂ))) := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun c _ => ?_; simp only [Finset.prod_mul_distrib]; ring
        _ = chanG r a b x * (starRingEnd ℂ) (chanG r a b x') *
            ∏ t : Fin 5, ∑ cv ∈ range (r - 1),
              ((qnum r (cv + 1) : ℂ) * ((sixT r a b x t cv : ℂ) * (sixT r a b x' t cv : ℂ))) := by
            rw [Finset.prod_univ_sum]
        _ = _ := by
            congr 1; refine Finset.prod_congr rfl fun t _ => ?_
            rw [← sum_sixT (by omega) a b x x' hxle t]; push_cast; rfl
    rw [sum_congr rfl fun x' _ => hcol x', Finset.sum_eq_single x (fun x' _ hne => by
      rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [if_neg (Ne.symm hne)]; simp), mul_zero])
      (fun h => absurd hxr h)]
    simp only [if_true]
    have hG : chanG r a b x * (starRingEnd ℂ) (chanG r a b x) = ((qnum r (x + 1) ^ 2 : ℝ) : ℂ) := by
      unfold chanG; rw [if_pos hx, map_mul, Complex.conj_ofReal]
      calc (tlDelta r x : ℂ) * Rbr r (a 0) (b 0) x * ((tlDelta r x : ℂ) * (starRingEnd ℂ) (Rbr r (a 0) (b 0) x))
          = ((tlDelta r x ^ 2 : ℝ) : ℂ) * (Rbr r (a 0) (b 0) x * (starRingEnd ℂ) (Rbr r (a 0) (b 0) x)) := by
            push_cast; ring
        _ = _ := by rw [Rbr_mul_conj, mul_one, tlDelta_sq]
    have h0 : admI r (a 0) (b 0) x = 1 := by unfold admI; rw [if_pos hx]
    have hq := (qnum_succ_pos (by omega : 2 ≤ r) hxle).ne'
    have key : qnum r (x + 1) ^ 2 * ∏ t : Fin 5, (admI r (a t) (b t) x * admI r (pA a b t.succ) (pB a b t.succ) x /
        qnum r (x + 1)) = (qnum r (x + 1) ^ 3)⁻¹ * ∏ t, admI r (a t) (b t) x := by
      rw [← admI_cycle r a b x, h0, one_mul, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    rw [hG]
    exact_mod_cast key
  · have h0 : chanG r a b x = 0 := by unfold chanG; rw [if_neg hx]
    have : ∏ t : Fin 5, (admI r (a t) (b t) x : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [admI, hx])
    simp [h0, this]

/-- The sum over one pair of colours: `Σ_{p,q} [p+1][q+1] N_{pq}^x = N [x+1]`. -/
lemma sum_pair {r : ℕ} (hr : 2 ≤ r) (x : ℕ) (hx : x ≤ r - 2) :
    ∑ p ∈ range (r - 1), ∑ q ∈ range (r - 1), qnum r (p + 1) * qnum r (q + 1) * admI r p q x =
      cyN r * qnum r (x + 1) := by
  have h1 : ∀ p ∈ range (r - 1), ∑ q ∈ range (r - 1), qnum r (p + 1) * qnum r (q + 1) * admI r p q x =
      qnum r (p + 1) ^ 2 * qnum r (x + 1) := fun p hp => by
    have hp' : p ≤ r - 2 := by rw [mem_range] at hp; omega
    have := sum_qAdm_qnum hr hp' hx
    calc _ = qnum r (p + 1) * ∑ q ∈ range (r - 1), (if qAdm r p q x then qnum r (q + 1) else 0) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun q _ => ?_; unfold admI; split_ifs <;> ring
      _ = _ := by rw [this]; ring
  rw [sum_congr rfl h1, ← Finset.sum_mul, ← sum_tlDelta_sq hr]
  simp_rw [tlDelta_sq]

lemma sum_pair_zero {r : ℕ} (x : ℕ) (hx : ¬ x ≤ r - 2) (p q : ℕ) : admI r p q x = 0 := by
  unfold admI; rw [if_neg fun h => hx (qAdm_le_right h)]

/-- **The core of the pillow identity.** -/
theorem pillow_core {r : ℕ} (hr : 3 ≤ r) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 5 => range (r - 1)),
      ∑ b ∈ Fintype.piFinset (fun _ : Fin 5 => range (r - 1)),
        ∑ c ∈ Fintype.piFinset (fun _ : Fin 5 => range (r - 1)),
          ((∏ t, qnum r (a t + 1) * qnum r (b t + 1) * qnum r (c t + 1) : ℝ) : ℂ) *
            (chanS r a b c * (starRingEnd ℂ) (chanS r a b c)) = (cyN r : ℂ) ^ 6 := by
  have hr2 : 2 ≤ r := by omega
  set P := Fintype.piFinset (fun _ : Fin 5 => range (r - 1)) with hP
  have step1 : ∀ a b : Fin 5 → ℕ, ∑ c ∈ P, ((∏ t, qnum r (a t + 1) * qnum r (b t + 1) * qnum r (c t + 1) : ℝ) : ℂ) *
        (chanS r a b c * (starRingEnd ℂ) (chanS r a b c)) =
      (((∏ t, qnum r (a t + 1) * qnum r (b t + 1)) *
        ∑ x ∈ range (2 * (r - 2) + 1), (qnum r (x + 1) ^ 3)⁻¹ * ∏ t, admI r (a t) (b t) x : ℝ) : ℂ) := by
    intro a b
    rw [Complex.ofReal_mul, ← sum_c_chan hr2 a b, Finset.mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib]; push_cast; ring
  simp_rw [step1]
  norm_cast
  -- the real sum
  have hpair : ∀ x, ∑ a ∈ P, ∑ b ∈ P, ∏ t, (qnum r (a t + 1) * qnum r (b t + 1) * admI r (a t) (b t) x) =
      (∑ p ∈ range (r - 1), ∑ q ∈ range (r - 1), qnum r (p + 1) * qnum r (q + 1) * admI r p q x) ^ 5 := by
    intro x
    have hb : ∀ a : Fin 5 → ℕ, ∑ b ∈ P, ∏ t, (qnum r (a t + 1) * qnum r (b t + 1) * admI r (a t) (b t) x) =
        ∏ t, ∑ q ∈ range (r - 1), qnum r (a t + 1) * qnum r (q + 1) * admI r (a t) q x := fun a => by
      rw [hP, ← Finset.prod_univ_sum (t := fun _ : Fin 5 => range (r - 1))
        (f := fun t q => qnum r (a t + 1) * qnum r (q + 1) * admI r (a t) q x)]
    simp_rw [hb]
    rw [hP, ← Finset.prod_univ_sum (t := fun _ : Fin 5 => range (r - 1))
      (f := fun _ p => ∑ q ∈ range (r - 1), qnum r (p + 1) * qnum r (q + 1) * admI r p q x),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ a ∈ P, ∑ b ∈ P, (∏ t, qnum r (a t + 1) * qnum r (b t + 1)) *
          ∑ x ∈ range (2 * (r - 2) + 1), (qnum r (x + 1) ^ 3)⁻¹ * ∏ t, admI r (a t) (b t) x
      = ∑ x ∈ range (2 * (r - 2) + 1), (qnum r (x + 1) ^ 3)⁻¹ *
          ∑ a ∈ P, ∑ b ∈ P, ∏ t, (qnum r (a t + 1) * qnum r (b t + 1) * admI r (a t) (b t) x) := by
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun x _ => ?_
        simp only [Finset.prod_mul_distrib]; ring
    _ = ∑ x ∈ range (2 * (r - 2) + 1), if x ≤ r - 2 then cyN r ^ 5 * qnum r (x + 1) ^ 2 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [hpair]
        split_ifs with hx
        · rw [sum_pair hr2 x hx]
          have := (qnum_succ_pos hr2 hx).ne'
          field_simp
        · simp [sum_pair_zero x hx]
    _ = ∑ x ∈ range (r - 1), cyN r ^ 5 * qnum r (x + 1) ^ 2 := by
        rw [← Finset.sum_filter]
        congr 1; ext x; simp only [mem_filter, mem_range]; omega
    _ = cyN r ^ 6 := by
        rw [← Finset.mul_sum, ← sum_tlDelta_sq hr2]; simp_rw [tlDelta_sq]; ring

/-- **The pillow identity.** For every `r ≥ 3`, the sum over the colourings of the faces of one 4-simplex of
`Π Δ(triangles) · Π Δ/(θθ)(tetrahedra) · Φ · Φ̄` is `N⁶`, with `Φ` the Crane–Yetter vertex and `N = cyN r`. -/
theorem pillow_sum (r : ℕ) (hr : 3 ≤ r) :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces delta4).pi (fun _ => range (r - 1)),
      ((∏ f ∈ delta4.tris, (tlDelta r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c f) : ℂ)) *
        (∏ t ∈ delta4.tets, (cyTetWeight r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) t : ℂ)) *
        (cyVertexAt r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) univ 1 *
          cyVertexAt r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) univ (-1))) =
      (cyN r : ℂ) ^ 6 := by
  sorry

end Lightlike.TV
