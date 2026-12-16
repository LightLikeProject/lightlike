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

/-! ### The vertex of the 4-simplex `univ` on `Fin 5` in channel form -/

/-- The colour of the tetrahedron omitting `m`. -/
def colI (col : Finset (Fin 5) → ℕ) (m : Fin 5) : ℕ := col (univ.erase m)

/-- The colours `a_t` read from a colouring (the `a` of `cyVertexLoc`, without `a₅`). -/
def aOf (col : Finset (Fin 5) → ℕ) : Fin 5 → ℕ := ![col {2, 3, 4}, colI col 0, col {1, 2, 3}, colI col 4, col {0, 1, 2}]
/-- The colours `b_t` read from a colouring. -/
def bOf (col : Finset (Fin 5) → ℕ) : Fin 5 → ℕ := ![colI col 3, col {0, 1, 4}, colI col 2, col {0, 3, 4}, colI col 1]
/-- The colours `c_t` read from a colouring (each in one 6j symbol only). -/
def cOf (col : Finset (Fin 5) → ℕ) : Fin 5 → ℕ := ![col {1, 2, 4}, col {1, 3, 4}, col {0, 1, 3}, col {0, 2, 3}, col {0, 2, 4}]

/-- The `x`-independent prefactor of the vertex: the sign and the power of `q^{1/2}`. -/
def vPhase (r : ℕ) (col : Finset (Fin 5) → ℕ) : ℂ :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => col {x, y, z}
  let I := colI col
  let pr : ℕ → ℤ := fun x => ((x * (x + 2) : ℕ) : ℤ)
  let P : ℤ := (-pr (I 4) + pr (I 3) - pr (I 2) - pr (I 0) + pr (j 0 1 3) + pr (j 1 2 3) + pr (j 1 3 4) +
    pr (j 2 3 4)) / 2
  let s : ℤ := (((j 1 2 3 : ℕ) + j 1 3 4 - I 0 : ℤ) + ((j 0 3 4 : ℕ) + j 0 2 3 - I 1 : ℤ) +
    ((j 2 3 4 : ℕ) + j 0 2 4 - I 1 : ℤ) + ((j 0 1 3 : ℕ) + j 0 3 4 - I 2 : ℤ) +
    ((j 0 2 4 : ℕ) + j 0 1 2 - I 3 : ℤ) + ((j 0 1 2 : ℕ) + j 0 2 3 - I 4 : ℤ)) / 2
  (-1 : ℂ) ^ s * qHalf r ^ P

/-- The square roots of the ten outer theta nets. -/
def vRoot (r : ℕ) (col : Finset (Fin 5) → ℕ) : ℝ :=
  ∏ t : Fin 5, (√|tlTheta r (pA (aOf col) (bOf col) t.castSucc) (pA (aOf col) (bOf col) t.succ) (cOf col t)| *
    √|tlTheta r (pB (aOf col) (bOf col) t.succ) (pB (aOf col) (bOf col) t.castSucc) (cOf col t)|)

lemma orderEmbOfFin_univ5 (h : #(univ : Finset (Fin 5)) = 5) (i : Fin 5) : (univ : Finset (Fin 5)).orderEmbOfFin h i = i :=
  (congrFun (Finset.orderEmbOfFin_unique h (f := id) (fun x => mem_univ _) strictMono_id) i).symm

lemma cyVertexAt_univ5 (r : ℕ) (col : Finset (Fin 5) → ℕ) : cyVertexAt r col univ 1 = cyVertexLoc r col (colI col) := by
  unfold cyVertexAt
  have h : #(univ : Finset (Fin 5)) = 5 := by simp
  rw [dif_pos h, if_pos rfl]
  have hmap : ∀ F : Finset (Fin 5), F.map ((univ : Finset (Fin 5)).orderEmbOfFin h).toEmbedding = F := fun F => by
    ext x; simp [orderEmbOfFin_univ5]
  simp only [hmap, orderEmbOfFin_univ5]
  rfl

/-- **The vertex in channel form.** -/
lemma cyVertexAt_univ5_chan {r : ℕ} (hr : 2 ≤ r) (col : Finset (Fin 5) → ℕ) :
    cyVertexAt r col univ 1 = vPhase r col * (vRoot r col : ℂ) * chanS r (aOf col) (bOf col) (cOf col) := by
  rw [cyVertexAt_univ5, cyVertexLoc_eq_sixJ hr]
  unfold cyVertexSixJ vPhase vRoot chanS chanG sixT
  simp only [mul_assoc]
  congr 2
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h1 h2 h2
  · rw [← mul_assoc]; congr 2
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

lemma conj_qHalf (r : ℕ) : (starRingEnd ℂ) (qHalf r) = (qHalf r)⁻¹ := by
  unfold qHalf
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_ofNat]
  ring

lemma vPhase_mul_conj (r : ℕ) (col : Finset (Fin 5) → ℕ) : vPhase r col * (starRingEnd ℂ) (vPhase r col) = 1 := by
  have key : ∀ s P : ℤ, ((-1 : ℂ) ^ s * qHalf r ^ P) * (starRingEnd ℂ) ((-1 : ℂ) ^ s * qHalf r ^ P) = 1 := by
    intro s P
    have hq : qHalf r ≠ 0 := Complex.exp_ne_zero _
    rw [map_mul, map_zpow₀, map_zpow₀, map_neg, map_one, conj_qHalf]
    calc (-1 : ℂ) ^ s * qHalf r ^ P * ((-1) ^ s * (qHalf r)⁻¹ ^ P)
        = ((-1) * (-1) : ℂ) ^ s * (qHalf r * (qHalf r)⁻¹) ^ P := by rw [mul_zpow, mul_zpow]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hq]; norm_num
  exact key _ _

/-- The ten outer triads are admissible. -/
def OuterAdm (r : ℕ) (col : Finset (Fin 5) → ℕ) : Prop :=
  ∀ t : Fin 5, qAdm r (pA (aOf col) (bOf col) t.castSucc) (pA (aOf col) (bOf col) t.succ) (cOf col t) ∧
    qAdm r (pB (aOf col) (bOf col) t.succ) (pB (aOf col) (bOf col) t.castSucc) (cOf col t)

/-- An inadmissible outer triad kills every 6j product, hence the channel sum. -/
lemma chanS_eq_zero {r : ℕ} {col : Finset (Fin 5) → ℕ} (h : ¬ OuterAdm r col) :
    chanS r (aOf col) (bOf col) (cOf col) = 0 := by
  unfold OuterAdm at h
  push_neg at h
  obtain ⟨t, ht⟩ := h
  unfold chanS
  refine Finset.sum_eq_zero fun x _ => ?_
  have : sixT r (aOf col) (bOf col) x t (cOf col t) = 0 := by
    unfold sixT qSixJ
    have hc : ¬ (qAdm r (aOf col t) (bOf col t) x ∧ qAdm r (aOf col t) (pA (aOf col) (bOf col) t.succ) (cOf col t) ∧
        qAdm r (pB (aOf col) (bOf col) t.succ) (bOf col t) (cOf col t) ∧
        qAdm r (pB (aOf col) (bOf col) t.succ) (pA (aOf col) (bOf col) t.succ) x) := by
      rintro ⟨-, h2, h3, -⟩
      rw [pA_castSucc] at ht; rw [pB_castSucc] at ht
      by_cases h4 : qAdm r (aOf col t) (pA (aOf col) (bOf col) t.succ) (cOf col t)
      · exact ht h4 h3
      · exact h4 h2
    rw [if_neg hc, mul_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ t) this]; simp

lemma abs_tlTheta_eq {r : ℕ} (hr : 2 ≤ r) {x y z : ℕ} (h : qAdm r x y z) :
    |tlTheta r x y z| = (-1) ^ ((x + y + z) / 2) * tlTheta r x y z := by
  conv_rhs => rw [tlTheta_sign hr h]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- One tetrahedron weight against the absolute values of its two theta nets. -/
lemma tet_abs {r : ℕ} (hr : 2 ≤ r) {i y z y' z' : ℕ} (h1 : qAdm r i y z) (h2 : qAdm r i y' z') :
    tlDelta r i / (tlTheta r i y z * tlTheta r i y' z') * (|tlTheta r i y z| * |tlTheta r i y' z'|) =
      tlDelta r i * ((-1) ^ ((i + y + z) / 2) * (-1) ^ ((i + y' + z') / 2)) := by
  have n1 := abs_pos.mp (tlTheta_abs_pos hr h1)
  have n2 := abs_pos.mp (tlTheta_abs_pos hr h2)
  rw [abs_tlTheta_eq hr h1, abs_tlTheta_eq hr h2]
  field_simp

set_option maxRecDepth 10000 in
/-- **The weights of one 4-simplex in fifteen colours.** With the ten triads admissible, the triangle dimensions, the
tetrahedron weights and the ten outer theta nets (in absolute value) multiply to the positive dimensions. -/
lemma weight15 {r : ℕ} (hr : 2 ≤ r) (j012 j013 j014 j023 j024 j034 j123 j124 j134 j234 i0 i1 i2 i3 i4 : ℕ)
    (h01 : qAdm r i0 j234 j124) (h02 : qAdm r i0 j134 j123) (h11 : qAdm r i1 j234 j024) (h12 : qAdm r i1 j034 j023)
    (h21 : qAdm r i2 j134 j014) (h22 : qAdm r i2 j034 j013) (h31 : qAdm r i3 j124 j014) (h32 : qAdm r i3 j024 j012)
    (h41 : qAdm r i4 j123 j013) (h42 : qAdm r i4 j023 j012) :
    (tlDelta r j012 * tlDelta r j013 * tlDelta r j014 * tlDelta r j023 * tlDelta r j024 * tlDelta r j034 *
        tlDelta r j123 * tlDelta r j124 * tlDelta r j134 * tlDelta r j234) *
      (tlDelta r i0 / (tlTheta r i0 j234 j124 * tlTheta r i0 j134 j123) *
        (tlDelta r i1 / (tlTheta r i1 j234 j024 * tlTheta r i1 j034 j023)) *
        (tlDelta r i2 / (tlTheta r i2 j134 j014 * tlTheta r i2 j034 j013)) *
        (tlDelta r i3 / (tlTheta r i3 j124 j014 * tlTheta r i3 j024 j012)) *
        (tlDelta r i4 / (tlTheta r i4 j123 j013 * tlTheta r i4 j023 j012))) *
      (|tlTheta r i0 j234 j124| * |tlTheta r i0 j134 j123| * |tlTheta r i1 j234 j024| * |tlTheta r i1 j034 j023| *
        |tlTheta r i2 j134 j014| * |tlTheta r i2 j034 j013| * |tlTheta r i3 j124 j014| * |tlTheta r i3 j024 j012| *
        |tlTheta r i4 j123 j013| * |tlTheta r i4 j023 j012|) =
    (qnum r (j012 + 1) * qnum r (j013 + 1) * qnum r (j014 + 1) * qnum r (j023 + 1) * qnum r (j024 + 1) *
        qnum r (j034 + 1) * qnum r (j123 + 1) * qnum r (j124 + 1) * qnum r (j134 + 1) * qnum r (j234 + 1)) *
      (qnum r (i0 + 1) * qnum r (i1 + 1) * qnum r (i2 + 1) * qnum r (i3 + 1) * qnum r (i4 + 1)) := by
  have reg : ∀ D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 E0 E1 E2 E3 E4 T01 T02 T11 T12 T21 T22 T31 T32 T41 T42 : ℝ,
      (D1 * D2 * D3 * D4 * D5 * D6 * D7 * D8 * D9 * D10) *
        (E0 / (T01 * T02) * (E1 / (T11 * T12)) * (E2 / (T21 * T22)) * (E3 / (T31 * T32)) * (E4 / (T41 * T42))) *
        (|T01| * |T02| * |T11| * |T12| * |T21| * |T22| * |T31| * |T32| * |T41| * |T42|) =
      (D1 * D2 * D3 * D4 * D5 * D6 * D7 * D8 * D9 * D10) *
        ((E0 / (T01 * T02) * (|T01| * |T02|)) * (E1 / (T11 * T12) * (|T11| * |T12|)) *
          (E2 / (T21 * T22) * (|T21| * |T22|)) * (E3 / (T31 * T32) * (|T31| * |T32|)) *
          (E4 / (T41 * T42) * (|T41| * |T42|))) := by
    intros; ring
  rw [reg, tet_abs hr h01 h02, tet_abs hr h11 h12, tet_abs hr h21 h22, tet_abs hr h31 h32, tet_abs hr h41 h42]
  have hev : Even (j012 + j013 + j014 + j023 + j024 + j034 + j123 + j124 + j134 + j234 + (i0 + i1 + i2 + i3 + i4) +
      ((i0 + j234 + j124) / 2 + (i0 + j134 + j123) / 2 + (i1 + j234 + j024) / 2 + (i1 + j034 + j023) / 2 +
        (i2 + j134 + j014) / 2 + (i2 + j034 + j013) / 2 + (i3 + j124 + j014) / 2 + (i3 + j024 + j012) / 2 +
        (i4 + j123 + j013) / 2 + (i4 + j023 + j012) / 2)) := by
    unfold qAdm Lightlike.Pentagon.Tri at h01 h02 h11 h12 h21 h22 h31 h32 h41 h42
    refine ⟨j012 + j013 + j014 + j023 + j024 + j034 + j123 + j124 + j134 + j234 + (i0 + i1 + i2 + i3 + i4), ?_⟩
    omega
  have hs := hev.neg_one_pow (α := ℝ)
  unfold tlDelta
  conv_rhs => rw [← one_mul (qnum r (j012 + 1) * _ * _), ← hs]
  simp only [pow_add]
  generalize (-1 : ℝ) ^ (j012) = s1
  generalize (-1 : ℝ) ^ (j013) = s2
  generalize (-1 : ℝ) ^ (j014) = s3
  generalize (-1 : ℝ) ^ (j023) = s4
  generalize (-1 : ℝ) ^ (j024) = s5
  generalize (-1 : ℝ) ^ (j034) = s6
  generalize (-1 : ℝ) ^ (j123) = s7
  generalize (-1 : ℝ) ^ (j124) = s8
  generalize (-1 : ℝ) ^ (j134) = s9
  generalize (-1 : ℝ) ^ (j234) = s10
  generalize (-1 : ℝ) ^ (i0) = s11
  generalize (-1 : ℝ) ^ (i1) = s12
  generalize (-1 : ℝ) ^ (i2) = s13
  generalize (-1 : ℝ) ^ (i3) = s14
  generalize (-1 : ℝ) ^ (i4) = s15
  generalize (-1 : ℝ) ^ ((i0 + j234 + j124) / 2) = s16
  generalize (-1 : ℝ) ^ ((i0 + j134 + j123) / 2) = s17
  generalize (-1 : ℝ) ^ ((i1 + j234 + j024) / 2) = s18
  generalize (-1 : ℝ) ^ ((i1 + j034 + j023) / 2) = s19
  generalize (-1 : ℝ) ^ ((i2 + j134 + j014) / 2) = s20
  generalize (-1 : ℝ) ^ ((i2 + j034 + j013) / 2) = s21
  generalize (-1 : ℝ) ^ ((i3 + j124 + j014) / 2) = s22
  generalize (-1 : ℝ) ^ ((i3 + j024 + j012) / 2) = s23
  generalize (-1 : ℝ) ^ ((i4 + j123 + j013) / 2) = s24
  generalize (-1 : ℝ) ^ ((i4 + j023 + j012) / 2) = s25
  generalize qnum r (j012 + 1) = s26
  generalize qnum r (j013 + 1) = s27
  generalize qnum r (j014 + 1) = s28
  generalize qnum r (j023 + 1) = s29
  generalize qnum r (j024 + 1) = s30
  generalize qnum r (j034 + 1) = s31
  generalize qnum r (j123 + 1) = s32
  generalize qnum r (j124 + 1) = s33
  generalize qnum r (j134 + 1) = s34
  generalize qnum r (j234 + 1) = s35
  generalize qnum r (i0 + 1) = s36
  generalize qnum r (i1 + 1) = s37
  generalize qnum r (i2 + 1) = s38
  generalize qnum r (i3 + 1) = s39
  generalize qnum r (i4 + 1) = s40
  ring

lemma tris_delta4 : delta4.tris = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3},
    {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} := by decide +kernel

lemma tets_delta4 : delta4.tets = univ.image (fun m : Fin 5 => univ.erase m) := by decide +kernel

lemma erase_univ_inj : Set.InjOn (fun m : Fin 5 => (univ : Finset (Fin 5)).erase m) (univ : Finset (Fin 5)) := by
  intro a _ b _ h; simpa using congrArg (fun s : Finset (Fin 5) => a ∈ s) h

lemma cyTetWeight_erase (r : ℕ) (col : Finset (Fin 5) → ℕ) (m : Fin 5) :
    cyTetWeight r col (univ.erase m) = tlDelta r (colI col m) /
      (tlTheta r (colI col m) (col ((univ.erase m).erase (m.succAbove 0))) (col ((univ.erase m).erase (m.succAbove 2))) *
        tlTheta r (colI col m) (col ((univ.erase m).erase (m.succAbove 1)))
          (col ((univ.erase m).erase (m.succAbove 3)))) := by
  unfold cyTetWeight
  have h : #((univ : Finset (Fin 5)).erase m) = 4 := by simp
  rw [dif_pos h]
  have hv : ∀ i, (univ.erase m).orderEmbOfFin h i = m.succAbove i := fun i =>
    (congrFun (Finset.orderEmbOfFin_unique h (f := m.succAbove) (fun x => by simp [Fin.succAbove_ne])
      (Fin.strictMono_succAbove m)) i).symm
  simp only [hv]
  rfl

lemma vRoot_sq (r : ℕ) (col : Finset (Fin 5) → ℕ) : vRoot r col ^ 2 =
    ∏ t : Fin 5, (|tlTheta r (pA (aOf col) (bOf col) t.castSucc) (pA (aOf col) (bOf col) t.succ) (cOf col t)| *
      |tlTheta r (pB (aOf col) (bOf col) t.succ) (pB (aOf col) (bOf col) t.castSucc) (cOf col t)|) := by
  unfold vRoot
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]

lemma tlTheta_rot (r a b c : ℕ) : tlTheta r b c a = tlTheta r a b c :=
  (tlTheta_swap23 r b a c).trans (tlTheta_swap12 r a b c)
lemma qAdm_12 {r a b c : ℕ} (h : qAdm r a b c) : qAdm r b a c := by unfold qAdm Lightlike.Pentagon.Tri at *; omega
lemma qAdm_23 {r a b c : ℕ} (h : qAdm r a b c) : qAdm r a c b := by unfold qAdm Lightlike.Pentagon.Tri at *; omega
lemma qAdm_rot {r a b c : ℕ} (h : qAdm r a b c) : qAdm r b c a := by unfold qAdm Lightlike.Pentagon.Tri at *; omega

set_option maxRecDepth 10000 in
/-- **The weights against the outer theta nets**: on an admissible colouring, the triangle dimensions, the tetrahedron
weights and the squared outer roots multiply to the positive dimensions of the fifteen colours. -/
lemma weights_root_sq {r : ℕ} (hr : 2 ≤ r) (col : Finset (Fin 5) → ℕ) (hO : OuterAdm r col) :
    (∏ f ∈ delta4.tris, tlDelta r (col f)) * (∏ t ∈ delta4.tets, cyTetWeight r col t) * vRoot r col ^ 2 =
      ∏ t, qnum r (aOf col t + 1) * qnum r (bOf col t + 1) * qnum r (cOf col t + 1) := by
  have hR : ∏ t : Fin 5, qnum r (aOf col t + 1) * qnum r (bOf col t + 1) * qnum r (cOf col t + 1) =
      (qnum r (col {0, 1, 2} + 1) * qnum r (col {0, 1, 3} + 1) * qnum r (col {0, 1, 4} + 1) *
        qnum r (col {0, 2, 3} + 1) * qnum r (col {0, 2, 4} + 1) * qnum r (col {0, 3, 4} + 1) *
        qnum r (col {1, 2, 3} + 1) * qnum r (col {1, 2, 4} + 1) * qnum r (col {1, 3, 4} + 1) *
        qnum r (col {2, 3, 4} + 1)) *
      (qnum r (colI col 0 + 1) * qnum r (colI col 1 + 1) * qnum r (colI col 2 + 1) * qnum r (colI col 3 + 1) *
        qnum r (colI col 4 + 1)) := by
    simp only [Fin.prod_univ_five]
    change (qnum r (col {2, 3, 4} + 1) * qnum r (colI col 3 + 1) * qnum r (col {1, 2, 4} + 1)) *
      (qnum r (colI col 0 + 1) * qnum r (col {0, 1, 4} + 1) * qnum r (col {1, 3, 4} + 1)) *
      (qnum r (col {1, 2, 3} + 1) * qnum r (colI col 2 + 1) * qnum r (col {0, 1, 3} + 1)) *
      (qnum r (colI col 4 + 1) * qnum r (col {0, 3, 4} + 1) * qnum r (col {0, 2, 3} + 1)) *
      (qnum r (col {0, 1, 2} + 1) * qnum r (colI col 1 + 1) * qnum r (col {0, 2, 4} + 1)) = _
    ring
  rw [hR, tris_delta4, tets_delta4, Finset.prod_image erase_univ_inj, vRoot_sq]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton]
  simp only [Fin.prod_univ_five, cyTetWeight_erase]
  have e00 : ((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 0) = {2, 3, 4} := by decide
  have e01 : ((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 1) = {1, 3, 4} := by decide
  have e02 : ((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 2) = {1, 2, 4} := by decide
  have e03 : ((univ : Finset (Fin 5)).erase 0).erase (Fin.succAbove 0 3) = {1, 2, 3} := by decide
  have e10 : ((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 0) = {2, 3, 4} := by decide
  have e11 : ((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 1) = {0, 3, 4} := by decide
  have e12 : ((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 2) = {0, 2, 4} := by decide
  have e13 : ((univ : Finset (Fin 5)).erase 1).erase (Fin.succAbove 1 3) = {0, 2, 3} := by decide
  have e20 : ((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 0) = {1, 3, 4} := by decide
  have e21 : ((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 1) = {0, 3, 4} := by decide
  have e22 : ((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 2) = {0, 1, 4} := by decide
  have e23 : ((univ : Finset (Fin 5)).erase 2).erase (Fin.succAbove 2 3) = {0, 1, 3} := by decide
  have e30 : ((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 0) = {1, 2, 4} := by decide
  have e31 : ((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 1) = {0, 2, 4} := by decide
  have e32 : ((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 2) = {0, 1, 4} := by decide
  have e33 : ((univ : Finset (Fin 5)).erase 3).erase (Fin.succAbove 3 3) = {0, 1, 2} := by decide
  have e40 : ((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 0) = {1, 2, 3} := by decide
  have e41 : ((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 1) = {0, 2, 3} := by decide
  have e42 : ((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 2) = {0, 1, 3} := by decide
  have e43 : ((univ : Finset (Fin 5)).erase 4).erase (Fin.succAbove 4 3) = {0, 1, 2} := by decide
  simp only [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33, e40, e41, e42, e43]
  have h0 := hO 0; have h1 := hO 1; have h2 := hO 2; have h3 := hO 3; have h4 := hO 4
  have t0a : tlTheta r (pA (aOf col) (bOf col) (0 : Fin 5).castSucc) (pA (aOf col) (bOf col) (0 : Fin 5).succ) (cOf col 0) =
      tlTheta r (colI col 0) (col {2, 3, 4}) (col {1, 2, 4}) := tlTheta_swap12 r _ _ _
  have t0b : tlTheta r (pB (aOf col) (bOf col) (0 : Fin 5).succ) (pB (aOf col) (bOf col) (0 : Fin 5).castSucc) (cOf col 0) =
      tlTheta r (colI col 3) (col {1, 2, 4}) (col {0, 1, 4}) := (tlTheta_rot r _ _ _).symm
  have t1a : tlTheta r (pA (aOf col) (bOf col) (1 : Fin 5).castSucc) (pA (aOf col) (bOf col) (1 : Fin 5).succ) (cOf col 1) =
      tlTheta r (colI col 0) (col {1, 3, 4}) (col {1, 2, 3}) := tlTheta_swap23 r _ _ _
  have t1b : tlTheta r (pB (aOf col) (bOf col) (1 : Fin 5).succ) (pB (aOf col) (bOf col) (1 : Fin 5).castSucc) (cOf col 1) =
      tlTheta r (colI col 2) (col {1, 3, 4}) (col {0, 1, 4}) := tlTheta_swap23 r _ _ _
  have t2a : tlTheta r (pA (aOf col) (bOf col) (2 : Fin 5).castSucc) (pA (aOf col) (bOf col) (2 : Fin 5).succ) (cOf col 2) =
      tlTheta r (colI col 4) (col {1, 2, 3}) (col {0, 1, 3}) := tlTheta_swap12 r _ _ _
  have t2b : tlTheta r (pB (aOf col) (bOf col) (2 : Fin 5).succ) (pB (aOf col) (bOf col) (2 : Fin 5).castSucc) (cOf col 2) =
      tlTheta r (colI col 2) (col {0, 3, 4}) (col {0, 1, 3}) := tlTheta_swap12 r _ _ _
  have t3a : tlTheta r (pA (aOf col) (bOf col) (3 : Fin 5).castSucc) (pA (aOf col) (bOf col) (3 : Fin 5).succ) (cOf col 3) =
      tlTheta r (colI col 4) (col {0, 2, 3}) (col {0, 1, 2}) := tlTheta_swap23 r _ _ _
  have t3b : tlTheta r (pB (aOf col) (bOf col) (3 : Fin 5).succ) (pB (aOf col) (bOf col) (3 : Fin 5).castSucc) (cOf col 3) =
      tlTheta r (colI col 1) (col {0, 3, 4}) (col {0, 2, 3}) := rfl
  have t4a : tlTheta r (pA (aOf col) (bOf col) (4 : Fin 5).castSucc) (pA (aOf col) (bOf col) (4 : Fin 5).succ) (cOf col 4) =
      tlTheta r (colI col 3) (col {0, 2, 4}) (col {0, 1, 2}) := (tlTheta_rot r _ _ _).symm
  have t4b : tlTheta r (pB (aOf col) (bOf col) (4 : Fin 5).succ) (pB (aOf col) (bOf col) (4 : Fin 5).castSucc) (cOf col 4) =
      tlTheta r (colI col 1) (col {2, 3, 4}) (col {0, 2, 4}) := tlTheta_swap12 r _ _ _
  rw [t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b, t4a, t4b]
  have a01 : qAdm r (colI col 0) (col {2, 3, 4}) (col {1, 2, 4}) := qAdm_12 h0.1
  have a31 : qAdm r (colI col 3) (col {1, 2, 4}) (col {0, 1, 4}) := qAdm_rot h0.2
  have a02 : qAdm r (colI col 0) (col {1, 3, 4}) (col {1, 2, 3}) := qAdm_23 h1.1
  have a21 : qAdm r (colI col 2) (col {1, 3, 4}) (col {0, 1, 4}) := qAdm_23 h1.2
  have a41 : qAdm r (colI col 4) (col {1, 2, 3}) (col {0, 1, 3}) := qAdm_12 h2.1
  have a22 : qAdm r (colI col 2) (col {0, 3, 4}) (col {0, 1, 3}) := qAdm_12 h2.2
  have a42 : qAdm r (colI col 4) (col {0, 2, 3}) (col {0, 1, 2}) := qAdm_23 h3.1
  have a12 : qAdm r (colI col 1) (col {0, 3, 4}) (col {0, 2, 3}) := h3.2
  have a32 : qAdm r (colI col 3) (col {0, 2, 4}) (col {0, 1, 2}) := qAdm_rot h4.1
  have a11 : qAdm r (colI col 1) (col {2, 3, 4}) (col {0, 2, 4}) := qAdm_12 h4.2
  have W := weight15 hr (col {0, 1, 2}) (col {0, 1, 3}) (col {0, 1, 4}) (col {0, 2, 3}) (col {0, 2, 4}) (col {0, 3, 4})
    (col {1, 2, 3}) (col {1, 2, 4}) (col {1, 3, 4}) (col {2, 3, 4}) (colI col 0) (colI col 1) (colI col 2)
    (colI col 3) (colI col 4) a01 a02 a11 a12 a21 a22 a31 a32 a41 a42
  rw [← W]
  ring

/-- **The pillow summand in channel form.** -/
lemma pillow_summand {r : ℕ} (hr : 2 ≤ r) (col : Finset (Fin 5) → ℕ) :
    (∏ f ∈ delta4.tris, (tlDelta r (col f) : ℂ)) * (∏ t ∈ delta4.tets, (cyTetWeight r col t : ℂ)) *
        (cyVertexAt r col univ 1 * cyVertexAt r col univ (-1)) =
      ((∏ t, qnum r (aOf col t + 1) * qnum r (bOf col t + 1) * qnum r (cOf col t + 1) : ℝ) : ℂ) *
        (chanS r (aOf col) (bOf col) (cOf col) * (starRingEnd ℂ) (chanS r (aOf col) (bOf col) (cOf col))) := by
  rw [cyVertexAt_neg, cyVertexAt_univ5_chan hr]
  by_cases hO : OuterAdm r col
  · rw [← weights_root_sq hr col hO]
    have hp := vPhase_mul_conj r col
    rw [map_mul, map_mul, Complex.conj_ofReal]
    push_cast
    linear_combination ((∏ f ∈ delta4.tris, (tlDelta r (col f) : ℂ)) * (∏ t ∈ delta4.tets, (cyTetWeight r col t : ℂ)) *
      (vRoot r col : ℂ) ^ 2 * (chanS r (aOf col) (bOf col) (cOf col) *
        (starRingEnd ℂ) (chanS r (aOf col) (bOf col) (cOf col)))) * hp
  · rw [chanS_eq_zero hO]; simp

/-- The colouring of the faces of `univ` with the fifteen colours `(a, b, c)` placed as in `aOf`, `bOf`, `cOf`. -/
def colABC (a b c : Fin 5 → ℕ) (f : Finset (Fin 5)) : ℕ :=
  if f = {2, 3, 4} then a 0 else if f = univ.erase 0 then a 1 else if f = {1, 2, 3} then a 2 else
  if f = univ.erase 4 then a 3 else if f = {0, 1, 2} then a 4 else
  if f = univ.erase 3 then b 0 else if f = {0, 1, 4} then b 1 else if f = univ.erase 2 then b 2 else
  if f = {0, 3, 4} then b 3 else if f = univ.erase 1 then b 4 else
  if f = {1, 2, 4} then c 0 else if f = {1, 3, 4} then c 1 else if f = {0, 1, 3} then c 2 else
  if f = {0, 2, 3} then c 3 else if f = {0, 2, 4} then c 4 else 0

lemma colFaces_delta4 : Lightlike.SpinFoam.colFaces delta4 = {{2, 3, 4}, univ.erase 0, {1, 2, 3}, univ.erase 4, {0, 1, 2},
    univ.erase 3, {0, 1, 4}, univ.erase 2, {0, 3, 4}, univ.erase 1, {1, 2, 4}, {1, 3, 4}, {0, 1, 3}, {0, 2, 3},
    {0, 2, 4}} := by decide +kernel

lemma aOf_colABC (a b c : Fin 5 → ℕ) : aOf (colABC a b c) = a := by
  funext t; fin_cases t <;> simp (config := {decide := true}) [aOf, colI, colABC]
lemma bOf_colABC (a b c : Fin 5 → ℕ) : bOf (colABC a b c) = b := by
  funext t; fin_cases t <;> simp (config := {decide := true}) [bOf, colI, colABC]
lemma cOf_colABC (a b c : Fin 5 → ℕ) : cOf (colABC a b c) = c := by
  funext t; fin_cases t <;> simp (config := {decide := true}) [cOf, colABC]

lemma colABC_of (col : Finset (Fin 5) → ℕ) {f : Finset (Fin 5)} (hf : f ∈ Lightlike.SpinFoam.colFaces delta4) :
    colABC (aOf col) (bOf col) (cOf col) f = col f := by
  rw [colFaces_delta4] at hf
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [colABC, aOf, bOf, cOf, colI]

lemma aOf_face (col : Finset (Fin 5) → ℕ) (t : Fin 5) :
    ∃ f ∈ Lightlike.SpinFoam.colFaces delta4, aOf col t = col f := by
  fin_cases t <;> refine ⟨_, ?_, rfl⟩ <;> rw [colFaces_delta4] <;> decide
lemma bOf_face (col : Finset (Fin 5) → ℕ) (t : Fin 5) :
    ∃ f ∈ Lightlike.SpinFoam.colFaces delta4, bOf col t = col f := by
  fin_cases t <;> refine ⟨_, ?_, rfl⟩ <;> rw [colFaces_delta4] <;> decide
lemma cOf_face (col : Finset (Fin 5) → ℕ) (t : Fin 5) :
    ∃ f ∈ Lightlike.SpinFoam.colFaces delta4, cOf col t = col f := by
  fin_cases t <;> refine ⟨_, ?_, rfl⟩ <;> rw [colFaces_delta4] <;> decide

lemma colABC_mem {r : ℕ} {a b c : Fin 5 → ℕ} (ha : ∀ t, a t < r - 1) (hb : ∀ t, b t < r - 1)
    (hc : ∀ t, c t < r - 1) {f : Finset (Fin 5)} (hf : f ∈ Lightlike.SpinFoam.colFaces delta4) :
    colABC a b c f < r - 1 := by
  rw [colFaces_delta4] at hf
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [colABC, ha, hb, hc]

/-- **The pillow identity.** For every `r ≥ 3`, the sum over the colourings of the faces of one 4-simplex of
`Π Δ(triangles) · Π Δ/(θθ)(tetrahedra) · Φ · Φ̄` is `N⁶`, with `Φ` the Crane–Yetter vertex and `N = cyN r`. -/
theorem pillow_sum (r : ℕ) (hr : 3 ≤ r) :
    ∑ c ∈ (Lightlike.SpinFoam.colFaces delta4).pi (fun _ => range (r - 1)),
      ((∏ f ∈ delta4.tris, (tlDelta r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c f) : ℂ)) *
        (∏ t ∈ delta4.tets, (cyTetWeight r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) t : ℂ)) *
        (cyVertexAt r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) univ 1 *
          cyVertexAt r (Lightlike.PR.extS (Lightlike.SpinFoam.colFaces delta4) c) univ (-1))) =
      (cyN r : ℂ) ^ 6 := by
  classical
  set S := Lightlike.SpinFoam.colFaces delta4
  set A := Fintype.piFinset (fun _ : Fin 5 => range (r - 1))
  rw [Finset.sum_congr rfl fun c _ => pillow_summand (by omega) (Lightlike.PR.extS S c), ← pillow_core hr]
  simp_rw [← Finset.sum_product']
  have hext : ∀ c ∈ S.pi (fun _ => range (r - 1)), ∀ f ∈ S, Lightlike.PR.extS S c f < r - 1 := by
    intro c hc f hf
    have := Finset.mem_pi.mp hc f hf
    simp only [Lightlike.PR.extS, dif_pos hf]
    exact mem_range.mp this
  have hcong : ∀ {col col' : Finset (Fin 5) → ℕ}, (∀ f ∈ S, col f = col' f) →
      aOf col = aOf col' ∧ bOf col = bOf col' ∧ cOf col = cOf col' := by
    intro col col' h
    refine ⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_⟩ <;>
      fin_cases t <;> apply h <;> simp only [S, colFaces_delta4] <;> decide
  have hlt : ∀ {col : Finset (Fin 5) → ℕ}, (∀ f ∈ S, col f < r - 1) →
      aOf col ∈ A ∧ bOf col ∈ A ∧ cOf col ∈ A := by
    intro col h
    simp only [A, Fintype.mem_piFinset, mem_range]
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · obtain ⟨f, hf, e⟩ := aOf_face col t; rw [e]; exact h f hf
    · obtain ⟨f, hf, e⟩ := bOf_face col t; rw [e]; exact h f hf
    · obtain ⟨f, hf, e⟩ := cOf_face col t; rw [e]; exact h f hf
  refine Finset.sum_nbij' (fun c => (aOf (Lightlike.PR.extS S c), bOf (Lightlike.PR.extS S c), cOf (Lightlike.PR.extS S c)))
    (fun p => fun f _ => colABC p.1 p.2.1 p.2.2 f) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨h1, h2, h3⟩ := hlt (hext c hc)
    exact mem_product.mpr ⟨h1, mem_product.mpr ⟨h2, h3⟩⟩
  · intro p hp
    simp only [mem_product, A, Fintype.mem_piFinset, mem_range] at hp
    exact Finset.mem_pi.mpr fun f hf => mem_range.mpr (colABC_mem hp.1 hp.2.1 hp.2.2 hf)
  · intro c hc
    funext f hf
    show colABC _ _ _ f = c f hf
    rw [colABC_of _ hf]
    simp only [Lightlike.PR.extS, dif_pos hf]
  · intro p _
    obtain ⟨e1, e2, e3⟩ := hcong (col := Lightlike.PR.extS S (fun f _ => colABC p.1 p.2.1 p.2.2 f))
      (col' := colABC p.1 p.2.1 p.2.2) (fun f hf => by simp only [Lightlike.PR.extS, dif_pos hf])
    simp only [e1, e2, e3, aOf_colABC, bOf_colABC, cOf_colABC]
  · intro c _
    rfl

end Lightlike.TV
