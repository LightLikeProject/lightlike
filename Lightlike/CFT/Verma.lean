import Lightlike.CFT.KacDeterminant

/-!
# The Verma module of the Virasoro algebra and its Shapovalov form

The Verma module `M(c, h)` has the basis `L_{-s₁} ⋯ L_{-s_k} v`, `1 ≤ s₁ ≤ ⋯ ≤ s_k`: the multisets of positive integers
(`verma`, on `Multiset ℕ+ →₀ K`). This is the Poincaré–Birkhoff–Witt basis, built here explicitly:

* the creation operator `L_{-m}` adds the part `m` when `m` is at most the smallest part `a`, and otherwise moves past
  it with `[L_{-m}, L_{-a}] = (a - m) L_{-(m+a)}` (`crL`, `cr`);
* `Lₙ`, `n ≥ 0`, moves through the parts with `[Lₙ, L_{-a}] = (n + a) L_{n-a} + c (n³ - n)/12 δ_{n,a}` and kills `v`
  for `n > 0`, `L₀ v = h v` (`anL`, `an`); `vL k` is `L_k` for every `k ∈ ℤ`.

**The Virasoro relations** `[Lᵢ, Lⱼ] = (i - j) L_{i+j} + c (i³ - i)/12 δ_{i+j,0}` hold on every state (`rel_single`,
`vL_comm`), by induction on the degree: they are the definitions when one index is a creation not above the smallest
part (`rel_def`), and otherwise they pass through `|a + w⟩ = L_{-a}|w⟩` by the Jacobi identity and the cocycle identity.
The support facts used: `L_{-m}` raises the degree by `m` and keeps every part at least `min(m, parts)` (`support_crL`),
`Lₙ` lowers the degree by `n` (`support_anL`). So the Virasoro algebra acts (`rho`, a Lie algebra morphism into the
endomorphisms), and `M(c, h)` is a Lie module with highest-weight vector `v` of central charge `c` and weight `h`
(`vermaVac_isHighestWeight`).

**The Shapovalov form** `B(L_{-s₁} ⋯ L_{-s_k} v, y)` = the coefficient of `v` in `L_{s_k} ⋯ L_{s₁} y` (`shap`) is
contravariant, `B(Lₙ x, y) = B(x, L₋ₙ y)` (`shap_contra_single`, `vermaShap_isContravariant`), with `B(v, v) = 1`
(`vermaShap_vac`). The states `L₋₂ v` and `L₋₁² v` are distinct basis vectors, hence linearly independent
(`verma_level_two_linearIndependent`), and the level-2 Gram determinant of `M(c, h)` is `2(16h³ - 10h² + 2h²c + hc)` for
every `c, h` in a field of characteristic zero (`verma_det_gram_level_two`, from `det_gram_level_two`).
-/

open Finsupp

namespace Lightlike.CFT

section defs

variable (K : Type*) [Field K]

/-- The parts of a basis state in increasing order. -/
def sortParts (s : Multiset ℕ+) : List ℕ+ := s.sort (· ≤ ·)

/-- Adding the part `a` to every state (the creation `L_{-a}` on states whose parts are all `≥ a`). -/
noncomputable def insPart (a : ℕ+) : (Multiset ℕ+ →₀ K) →ₗ[K] (Multiset ℕ+ →₀ K) :=
  Finsupp.lmapDomain K K (a ::ₘ ·)

/-- The creation operator `L_{-m}` on the state with increasingly ordered parts `w`. -/
noncomputable def crL : List ℕ+ → ℕ+ → (Multiset ℕ+ →₀ K)
  | [], m => single {m} 1
  | a :: w, m =>
    if m ≤ a then single (m ::ₘ a ::ₘ (w : Multiset ℕ+)) 1
    else insPart K a (crL w m) + (((a : ℤ) - m : ℤ) : K) • crL w (m + a)

/-- The creation operator `L_{-m}`. -/
noncomputable def cr (m : ℕ+) : (Multiset ℕ+ →₀ K) →ₗ[K] (Multiset ℕ+ →₀ K) :=
  Finsupp.linearCombination K fun s => crL K (sortParts s) m

variable (c h : K)

/-- The operator `Lₙ`, `n ≥ 0`, on the state with increasingly ordered parts `w`. -/
noncomputable def anL : List ℕ+ → ℕ → (Multiset ℕ+ →₀ K)
  | [], n => if n = 0 then h • single 0 1 else 0
  | a :: w, n =>
    cr K a (anL w n) +
      ((n : K) + a) • (if (a : ℕ) ≤ n then anL w (n - a) else crL K w (Nat.toPNat' ((a : ℕ) - n))) +
      (if n = (a : ℕ) then c * ((n : K) ^ 3 - n) / 12 else 0) • single (w : Multiset ℕ+) 1

/-- The operator `Lₙ`, `n ≥ 0`. -/
noncomputable def an (n : ℕ) : (Multiset ℕ+ →₀ K) →ₗ[K] (Multiset ℕ+ →₀ K) :=
  Finsupp.linearCombination K fun s => anL K c h (sortParts s) n

/-- **The generator `Lₖ`** of the Virasoro algebra on the Verma module, `k ∈ ℤ`. -/
noncomputable def vL (k : ℤ) : (Multiset ℕ+ →₀ K) →ₗ[K] (Multiset ℕ+ →₀ K) :=
  if k < 0 then cr K (Nat.toPNat' (-k).toNat) else an K c h k.toNat

end defs

section support

variable {K : Type*} [Field K] {c h : K}

/-- The degree of a state: the sum of its parts. -/
def deg (s : Multiset ℕ+) : ℕ := (s.map (fun p : ℕ+ => (p : ℕ))).sum

lemma deg_cons (a : ℕ+) (s : Multiset ℕ+) : deg (a ::ₘ s) = a + deg s := by simp [deg]

lemma deg_coe (w : List ℕ+) : deg (w : Multiset ℕ+) = (w.map (fun p : ℕ+ => (p : ℕ))).sum := by
  simp [deg]

/-- The states of `L_{-m}` on `w` have degree `deg w + m`, and all their parts are at least `min(m, parts of w)`. -/
lemma support_crL (w : List ℕ+) (m : ℕ+) :
    ∀ t ∈ (crL K w m).support, deg t = deg (w : Multiset ℕ+) + m ∧
      ∀ p ∈ t, (m ≤ p ∨ ∃ q ∈ w, q ≤ p) := by
  induction w generalizing m with
  | nil =>
    intro t ht
    simp only [crL] at ht
    have := Finsupp.support_single_subset ht
    simp only [Finset.mem_singleton] at this
    subst this
    simp [deg]
  | cons a w ih =>
    intro t ht
    simp only [crL] at ht
    split_ifs at ht with hm
    · have := Finsupp.support_single_subset ht
      simp only [Finset.mem_singleton] at this
      subst this
      refine ⟨by simp [deg]; ring, ?_⟩
      intro p hp
      simp only [Multiset.mem_cons, Multiset.mem_coe] at hp
      rcases hp with rfl | rfl | hp
      · exact Or.inl le_rfl
      · exact Or.inr ⟨p, by simp, le_rfl⟩
      · exact Or.inr ⟨p, by simp [hp], le_rfl⟩
    · have hsub := Finsupp.support_add ht
      rw [Finset.mem_union] at hsub
      rcases hsub with h1 | h2
      · -- insPart a (crL w m)
        have := Finsupp.mapDomain_support h1
        rw [Finset.mem_image] at this
        obtain ⟨t', ht', rfl⟩ := this
        obtain ⟨hd, hp⟩ := ih m t' ht'
        refine ⟨by rw [deg_cons, hd]; simp [deg]; ring, ?_⟩
        intro p hp'
        rw [Multiset.mem_cons] at hp'
        rcases hp' with rfl | hp'
        · exact Or.inr ⟨p, by simp, le_rfl⟩
        · rcases hp p hp' with h | ⟨q, hq, hqp⟩
          · exact Or.inl h
          · exact Or.inr ⟨q, by simp [hq], hqp⟩
      · have h2' := Finsupp.support_smul h2
        obtain ⟨hd, hp⟩ := ih (m + a) t h2'
        refine ⟨by rw [hd]; simp [deg]; ring, ?_⟩
        intro p hp'
        rcases hp p hp' with h | ⟨q, hq, hqp⟩
        · exact Or.inr ⟨a, by simp, le_trans (by rw [← PNat.coe_le_coe, PNat.add_coe]; omega) h⟩
        · exact Or.inr ⟨q, by simp [hq], hqp⟩

/-- All parts of all states of `X` are at least `a`. -/
def AllGe (a : ℕ+) (X : Multiset ℕ+ →₀ K) : Prop := ∀ t ∈ X.support, ∀ p ∈ t, a ≤ p

/-- All states of `X` have degree `d`. -/
def Homog (d : ℕ) (X : Multiset ℕ+ →₀ K) : Prop := ∀ t ∈ X.support, deg t = d

lemma sortParts_coe (s : Multiset ℕ+) : ((sortParts s : List ℕ+) : Multiset ℕ+) = s := Multiset.sort_eq _ _

lemma sortParts_cons {a : ℕ+} {s : Multiset ℕ+} (h : ∀ p ∈ s, a ≤ p) : sortParts (a ::ₘ s) = a :: sortParts s :=
  Multiset.sort_cons _ _ _ h

lemma sortParts_zero : sortParts (0 : Multiset ℕ+) = [] := Multiset.sort_zero _

lemma cr_single (m : ℕ+) (s : Multiset ℕ+) : cr K m (single s 1) = crL K (sortParts s) m := by
  simp [cr]

lemma an_single (n : ℕ) (s : Multiset ℕ+) : an K c h n (single s 1) = anL K c h (sortParts s) n := by
  simp [an]

/-- `L_{-a}` on a state whose parts are all `≥ a` adds the part `a`. -/
lemma cr_single_of_le {a : ℕ+} {s : Multiset ℕ+} (h : ∀ p ∈ s, a ≤ p) :
    cr K a (single s 1) = single (a ::ₘ s) 1 := by
  rw [cr_single]
  rcases hs : sortParts s with _ | ⟨b, w⟩
  · have : s = 0 := by rw [← sortParts_coe s, hs]; rfl
    subst this; simp [crL]
  · have hb : b ∈ s := by rw [← sortParts_coe s, hs]; simp
    have hab := h b hb
    simp only [crL, hab, ite_true]
    congr 2
    rw [← sortParts_coe s, hs]; rfl

/-- `L_{-m}` past a smaller first part `a`. -/
lemma cr_single_cons_of_lt {a m : ℕ+} {s : Multiset ℕ+} (h : ∀ p ∈ s, a ≤ p) (ham : a < m) :
    cr K m (single (a ::ₘ s) 1) =
      insPart K a (cr K m (single s 1)) + (((a : ℤ) - m : ℤ) : K) • cr K (m + a) (single s 1) := by
  rw [cr_single, sortParts_cons h, cr_single, cr_single]
  simp only [crL, not_le.mpr ham, ite_false]

lemma insPart_single (a : ℕ+) (s : Multiset ℕ+) (x : K) : insPart K a (single s x) = single (a ::ₘ s) x := by
  simp [insPart]

/-- Adding the part `a` is `L_{-a}` on vectors whose parts are all `≥ a`. -/
lemma insPart_eq_cr {a : ℕ+} {X : Multiset ℕ+ →₀ K} (hX : AllGe a X) : insPart K a X = cr K a X := by
  classical
  rw [← Finsupp.sum_single X]
  rw [map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun t ht => ?_
  show insPart K a (single t (X t)) = cr K a (single t (X t))
  rw [insPart_single, ← smul_single_one (a ::ₘ t), ← cr_single_of_le (hX t ht), ← map_smul, smul_single_one]

end support

section rel

variable {K : Type*} [Field K] {c h : K}

/-- The central term `c (i³ - i)/12`. -/
noncomputable def kap (c : K) (i : ℤ) : K := c * ((i : K) ^ 3 - i) / 12

lemma vL_neg (a : ℕ+) : vL K c h (-(a : ℤ)) = cr K a := by
  have h1 : -(a : ℤ) < 0 := by have := a.pos; omega
  rw [vL, ite_eq_left h1]
  congr 1
  apply PNat.eq
  simp

lemma vL_nat (n : ℕ) : vL K c h (n : ℤ) = an K c h n := by
  rw [vL, ite_eq_right (by omega)]
  simp

/-- `Lₙ` on a state with smallest part `a`. -/
lemma an_single_cons {a : ℕ+} {s : Multiset ℕ+} (hs : ∀ p ∈ s, a ≤ p) (n : ℕ) :
    an K c h n (single (a ::ₘ s) 1) =
      cr K a (an K c h n (single s 1)) + ((n : K) + a) • vL K c h ((n : ℤ) - a) (single s 1) +
        (if (n : ℤ) = a then kap c n else 0) • single s 1 := by
  rw [an_single, sortParts_cons hs, anL, ← an_single, sortParts_coe]
  congr 1
  · congr 1
    split_ifs with ha
    · rw [show (n : ℤ) - a = ((n - a : ℕ) : ℤ) by omega, vL_nat, an_single]
    · rw [vL, ite_eq_left (by omega : (n : ℤ) - a < 0), cr_single]
      congr 2
      apply PNat.eq
      rw [Nat.toPNat'_coe, Nat.toPNat'_coe, ite_eq_left (by omega), ite_eq_left (by omega)]
      omega
  · congr 1
    by_cases hn : n = (a : ℕ)
    · have hn' : (n : ℤ) = a := by exact_mod_cast hn
      simp [hn, kap]
    · have hn' : (n : ℤ) ≠ a := by exact_mod_cast hn
      simp [hn]

/-- **The Virasoro relation `[Lᵢ, Lⱼ] = (i - j) L_{i+j} + c (i³ - i)/12 δ_{i+j,0}` on the vector `x`.** -/
def Rel (c h : K) (i j : ℤ) (x : Multiset ℕ+ →₀ K) : Prop :=
  vL K c h i (vL K c h j x) - vL K c h j (vL K c h i x) =
    ((i - j : ℤ) : K) • vL K c h (i + j) x + (if i + j = 0 then kap c i else 0) • x

lemma rel_of_support {i j : ℤ} {X : Multiset ℕ+ →₀ K} (hX : ∀ t ∈ X.support, Rel c h i j (single t 1)) :
    Rel c h i j X := by
  classical
  unfold Rel at hX ⊢
  conv_lhs => rw [← Finsupp.sum_single X]
  conv_rhs => rw [← Finsupp.sum_single X]
  simp only [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← smul_single_one t (X t)]
  simp only [map_smul]
  rw [← smul_sub, hX t ht, smul_add, smul_comm (X t), smul_comm (X t)]

lemma kap_neg (i : ℤ) : kap c (-i) = -kap c i := by simp [kap]; ring

lemma rel_symm {i j : ℤ} {x : Multiset ℕ+ →₀ K} (hr : Rel c h i j x) : Rel c h j i x := by
  unfold Rel at hr ⊢
  have e : vL K c h j (vL K c h i x) - vL K c h i (vL K c h j x) =
      -(vL K c h i (vL K c h j x) - vL K c h j (vL K c h i x)) := by abel
  rw [e, hr, add_comm j i]
  split_ifs with h0
  · rw [show j = -i by omega, kap_neg]; push_cast; module
  · push_cast; module

/-- **The defining relations**: `Rel i (-a)` on a state whose parts are all `≥ a`. -/
lemma rel_def (i : ℤ) {a : ℕ+} {w : Multiset ℕ+} (hw : ∀ p ∈ w, a ≤ p) :
    Rel c h i (-(a : ℤ)) (single w 1) := by
  unfold Rel
  rw [vL_neg, cr_single_of_le hw]
  rcases lt_or_ge i 0 with hi | hi
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ+, i = -(m : ℤ) := ⟨⟨(-i).toNat, by omega⟩, by simp; omega⟩
    rw [vL_neg]
    have h0 : ¬ (-(m : ℤ) + -(a : ℤ) = 0) := by have := m.pos; have := a.pos; omega
    rw [ite_eq_right h0, zero_smul, add_zero, show -(m : ℤ) + -(a : ℤ) = -((m + a : ℕ+) : ℤ) by simp; ring, vL_neg]
    rcases lt_trichotomy a m with ham | rfl | ham
    · rw [cr_single_cons_of_lt hw ham, insPart_eq_cr]
      · push_cast; module
      · intro t ht p hp
        obtain ⟨-, hp'⟩ := support_crL (K := K) (sortParts w) m t (by rwa [← cr_single])
        rcases hp' p hp with h1 | ⟨q, hq, hqp⟩
        · exact ham.le.trans h1
        · exact (hw q (by rw [← sortParts_coe w]; exact Multiset.mem_coe.mpr hq)).trans hqp
    · rw [cr_single_of_le hw]; simp
    · have hmw : ∀ p ∈ w, m ≤ p := fun p hp => ham.le.trans (hw p hp)
      have hma : ∀ p ∈ a ::ₘ w, m ≤ p := by
        intro p hp; rw [Multiset.mem_cons] at hp; rcases hp with rfl | hp
        · exact ham.le
        · exact hmw p hp
      rw [cr_single_of_le hma, cr_single_of_le hmw, cr_single_cons_of_lt hmw ham, cr_single_of_le hw,
        insPart_single, Multiset.cons_swap, add_comm a m]
      push_cast; module
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
    rw [vL_nat, an_single_cons hw, show (n : ℤ) - -(a : ℤ) = n + a by ring,
      show (n : ℤ) + -(a : ℤ) = n - a by ring]
    simp only [sub_eq_zero]
    push_cast
    abel

lemma deg_sortParts (s : Multiset ℕ+) : deg (sortParts s : Multiset ℕ+) = deg s := by rw [sortParts_coe]

/-- The states of `L_{-m} X` come from states of `X`. -/
lemma support_cr {m : ℕ+} {X : Multiset ℕ+ →₀ K} {t : Multiset ℕ+} (ht : t ∈ (cr K m X).support) :
    ∃ t' ∈ X.support, t ∈ (crL K (sortParts t') m).support := by
  classical
  have hsum : cr K m X = X.sum fun t' x => x • crL K (sortParts t') m := by
    simp [cr, Finsupp.linearCombination_apply]
  rw [hsum] at ht
  obtain ⟨t', ht', hmem⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum ht)
  exact ⟨t', ht', Finsupp.support_smul hmem⟩

/-- `L_{-m}` raises the degree by `m`. -/
lemma homog_cr {m : ℕ+} {d : ℕ} {X : Multiset ℕ+ →₀ K} (hX : Homog d X) : Homog (d + m) (cr K m X) := by
  intro t ht
  obtain ⟨t', ht', hmem⟩ := support_cr ht
  rw [(support_crL (sortParts t') m t hmem).1, deg_sortParts, hX t' ht']

/-- `Lₙ`, `n ≥ 0`, lowers the degree by `n`. -/
lemma support_anL (w : List ℕ+) (n : ℕ) :
    ∀ t ∈ (anL K c h w n).support, deg t + n = deg (w : Multiset ℕ+) := by
  induction w generalizing n with
  | nil =>
    intro t ht
    simp only [anL] at ht
    split_ifs at ht with hn
    · subst hn
      have := Finsupp.support_single_subset (Finsupp.support_smul ht)
      simp only [Finset.mem_singleton] at this
      subst this; simp [deg]
    · simp at ht
  | cons a w ih =>
    intro t ht
    simp only [anL] at ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with h12 | h3
    · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
      · have hh : Homog (deg (w : Multiset ℕ+) - n + a) (cr K a (anL K c h w n)) := by
          apply homog_cr; intro t' ht'; have := ih n t' ht'; omega
        have e := hh t h1
        obtain ⟨t', ht', -⟩ := support_cr h1
        have := ih n t' ht'
        rw [← Multiset.cons_coe, deg_cons]
        omega
      · have h2' := Finsupp.support_smul h2
        rw [← Multiset.cons_coe, deg_cons]
        split_ifs at h2' with ha
        · have := ih (n - a) t h2'; omega
        · have := (support_crL w _ t h2').1
          rw [Nat.toPNat'_coe, ite_eq_left (by omega)] at this
          omega
    · have h3' := Finsupp.support_smul h3
      have := Finsupp.support_single_subset h3'
      simp only [Finset.mem_singleton] at this
      subst this
      rw [← Multiset.cons_coe, deg_cons]
      by_cases hn : n = (a : ℕ)
      · omega
      · simp [hn] at h3

/-- `Lₙ`, `n ≥ 0`, lowers the degree by `n`, on vectors. -/
lemma homog_an {n d : ℕ} {s : Multiset ℕ+} (hs : deg s = d) :
    ∀ t ∈ (an K c h n (single s 1)).support, deg t + n = d := by
  intro t ht
  rw [an_single] at ht
  have := support_anL (c := c) (h := h) (sortParts s) n t ht
  rwa [deg_sortParts, hs] at this

lemma an_single_zero (n : ℕ) : an K c h n (single 0 1) = if n = 0 then h • single 0 1 else 0 := by
  rw [an_single, sortParts_zero, anL]

/-- The relations on the highest-weight state, for `i, j ≥ 0`. -/
lemma rel_zero_state (n p : ℕ) : Rel c h (n : ℤ) (p : ℤ) (single 0 1) := by
  unfold Rel
  rw [vL_nat, vL_nat, show (n : ℤ) + p = ((n + p : ℕ) : ℤ) by push_cast; ring, vL_nat, an_single_zero,
    an_single_zero, an_single_zero]
  by_cases hn : n = 0 <;> by_cases hp : p = 0
  · subst hn; subst hp; simp [kap]
  · subst hn; simp only [hp, ite_true, ite_false, map_smul, map_zero, sub_zero, smul_zero, an_single_zero]
    simp [hp]
  · subst hp; simp only [hn, ite_true, ite_false, map_smul, map_zero, zero_sub, smul_zero, an_single_zero]
    simp [hn]
  · have : n + p ≠ 0 := by omega
    have h2 : ¬ ((n : ℤ) + p = 0) := by omega
    simp [hn, hp, h2]

lemma toPNat'_neg_eq {k : ℤ} (hk : k < 0) : -((Nat.toPNat' (-k).toNat : ℕ+) : ℤ) = k := by
  rw [Nat.toPNat'_coe, ite_eq_left (by omega)]; omega

/-- **The Virasoro relations hold on every basis state.** -/
theorem rel_single (s : Multiset ℕ+) (i j : ℤ) : Rel c h i j (single s 1) := by
  induction hd : deg s using Nat.strong_induction_on generalizing s i j with
  | _ d ih =>
  -- a creation index not above the smallest part: the defining relations
  by_cases hj : j < 0 ∧ ∀ p ∈ s, Nat.toPNat' (-j).toNat ≤ p
  · have := rel_def (c := c) (h := h) i hj.2
    rwa [toPNat'_neg_eq hj.1] at this
  by_cases hi : i < 0 ∧ ∀ p ∈ s, Nat.toPNat' (-i).toNat ≤ p
  · have := rel_def (c := c) (h := h) j hi.2
    rw [toPNat'_neg_eq hi.1] at this
    exact rel_symm this
  rcases hs : sortParts s with _ | ⟨a, w'⟩
  · -- the highest-weight state
    have hs0 : s = 0 := by rw [← sortParts_coe s, hs]; rfl
    subst hs0
    have hi0 : 0 ≤ i := by by_contra hneg; exact hi ⟨by omega, by simp⟩
    have hj0 : 0 ≤ j := by by_contra hneg; exact hj ⟨by omega, by simp⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = p := ⟨j.toNat, by omega⟩
    exact rel_zero_state n p
  -- the smallest part `a`: `|s⟩ = L_{-a} |w⟩`
  set w : Multiset ℕ+ := (w' : Multiset ℕ+) with hwdef
  have hsw : s = a ::ₘ w := by rw [← sortParts_coe s, hs]; rfl
  have hpw := Multiset.pairwise_sort s (· ≤ ·)
  rw [show s.sort (· ≤ ·) = sortParts s from rfl, hs, List.pairwise_cons] at hpw
  have hw : ∀ p ∈ w, a ≤ p := fun p hp => hpw.1 p (Multiset.mem_coe.mp hp)
  have hdw : deg w < d := by rw [← hd, hsw, deg_cons]; have := a.pos; omega
  have hlt : ∀ k : ℤ, ¬ (k < 0 ∧ ∀ p ∈ s, Nat.toPNat' (-k).toNat ≤ p) → k < 0 → a < Nat.toPNat' (-k).toNat := by
    intro k hk hk0
    by_contra hle
    exact hk ⟨hk0, fun p hp => (not_lt.mp hle).trans (by
      rw [hsw, Multiset.mem_cons] at hp; rcases hp with rfl | hp
      · exact le_rfl
      · exact hw p hp)⟩
  set x : Multiset ℕ+ →₀ K := single w 1 with hx
  have hsx : single s 1 = vL K c h (-(a : ℤ)) x := by rw [vL_neg, hx, cr_single_of_le hw, hsw]
  -- `Rel k (-a)` on `L_l x`
  have relA : ∀ k l : ℤ, ¬ (l < 0 ∧ ∀ p ∈ s, Nat.toPNat' (-l).toNat ≤ p) →
      Rel c h k (-(a : ℤ)) (vL K c h l x) := by
    intro k l hl
    apply rel_of_support
    intro t ht
    rcases lt_or_ge l 0 with hl0 | hl0
    · rw [← toPNat'_neg_eq hl0, vL_neg, hx, cr_single] at ht
      have ha' := hlt l hl hl0
      apply rel_def k
      intro p hp
      rcases (support_crL _ _ t ht).2 p hp with h1 | ⟨q, hq, hqp⟩
      · exact ha'.le.trans h1
      · exact (hw q (by rw [← sortParts_coe w]; exact Multiset.mem_coe.mpr hq)).trans hqp
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n := ⟨l.toNat, by omega⟩
      rw [vL_nat] at ht
      have := homog_an (c := c) (h := h) (n := n) rfl t ht
      exact ih (deg t) (by omega) t k (-(a : ℤ)) rfl
  have E1 := rel_def (c := c) (h := h) j hw
  have E2 := relA i j hj
  have E3 := rel_def (c := c) (h := h) i hw
  have E4 := relA j i hi
  have E5 := ih (deg w) hdw w i j rfl
  have E6 := ih (deg w) hdw w (i + -(a : ℤ)) j rfl
  have E7 := ih (deg w) hdw w i (j + -(a : ℤ)) rfl
  have E8 := rel_def (c := c) (h := h) (i + j) hw
  rw [hsx]
  unfold Rel at E1 E2 E3 E4 E5 E6 E7 E8 ⊢
  rw [← hx] at E1 E3 E5 E6 E7 E8
  have E1i := congrArg (vL K c h i) E1
  have E3j := congrArg (vL K c h j) E3
  have E5a := congrArg (vL K c h (-(a : ℤ))) E5
  simp only [map_sub, map_add, map_smul] at E1i E3j E5a
  rw [show i + -(a : ℤ) + j = i + j + -(a : ℤ) by ring] at E6
  rw [show i + (j + -(a : ℤ)) = i + j + -(a : ℤ) by ring] at E7
  by_cases hc : i + j + -(a : ℤ) = 0
  · have hkey : (((i - -(a : ℤ) : ℤ) : K) * kap c (i + -(a : ℤ)) + ((j - -(a : ℤ) : ℤ) : K) * kap c i -
        ((i - j : ℤ) : K) * kap c (i + j)) • x = 0 := by
      have hj' : j = a - i := by omega
      rw [hj']
      simp only [kap]
      push_cast
      ring_nf
      simp
    simp only [hc, ite_true] at E6 E7 E8
    linear_combination (norm := module) E1i + E2 - E3j - E4 + E5a + ((i - -(a : ℤ) : ℤ) : K) • E6 +
      ((j - -(a : ℤ) : ℤ) : K) • E7 - ((i - j : ℤ) : K) • E8 + hkey
  · simp only [hc, ite_false] at E6 E7 E8
    linear_combination (norm := module) E1i + E2 - E3j - E4 + E5a + ((i - -(a : ℤ) : ℤ) : K) • E6 +
      ((j - -(a : ℤ) : ℤ) : K) • E7 - ((i - j : ℤ) : K) • E8

end rel

section module

variable (K : Type*) [Field K] (c h : K)

/-- The relations as operator identities. -/
theorem vL_comm (i j : ℤ) :
    vL K c h i ∘ₗ vL K c h j - vL K c h j ∘ₗ vL K c h i =
      ((i - j : ℤ) : K) • vL K c h (i + j) + (if i + j = 0 then kap c i else 0) • LinearMap.id := by
  apply Finsupp.lhom_ext
  intro s b
  rw [← smul_single_one]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul]
  have := rel_single (c := c) (h := h) s i j
  unfold Rel at this
  rw [this]

/-- The Witt part of the action: `Σ aₙ Lₙ ↦ Σ aₙ vL n`. -/
noncomputable def wittAct : witt K →ₗ[K] Module.End K (Multiset ℕ+ →₀ K) :=
  Finsupp.linearCombination K (fun n => vL K c h n) ∘ₗ (witt.toFinsupp K).toLinearMap

lemma wittAct_wittL (n : ℤ) : wittAct K c h (wittL K n) = vL K c h n := by
  change Finsupp.linearCombination K (fun n => vL K c h n) (Finsupp.single n 1) = _
  simp

/-- The action of the Virasoro algebra on the Verma module: `Lₙ ↦ vL n`, `C ↦ c`. -/
noncomputable def rhoLin : virasoro K →ₗ[K] Module.End K (Multiset ℕ+ →₀ K) where
  toFun x := wittAct K c h ((LieAlgebra.ofProd (virasoroCocycle K)).symm x).1 +
    ((TrivialLieModule.equiv K (witt K) K) ((LieAlgebra.ofProd (virasoroCocycle K)).symm x).2 * c) •
      LinearMap.id
  map_add' x y := by
    simp only [LieAlgebra.of_symm_add, Prod.fst_add, Prod.snd_add, map_add, add_mul, add_smul]
    abel
  map_smul' r x := by
    simp only [LieAlgebra.of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply,
      smul_add, mul_assoc, mul_smul]

lemma wittAct_lie (x y : witt K) (z : Multiset ℕ+ →₀ K) :
    wittAct K c h ⁅x, y⁆ z +
        ((TrivialLieModule.equiv K (witt K) K)
          ((virasoroCocycle K : witt K →ₗ[K] witt K →ₗ[K] wittTriv K) x y) * c) • z =
      wittAct K c h x (wittAct K c h y z) - wittAct K c h y (wittAct K c h x z) := by
  induction x using witt_induction with
  | h0 => simp
  | hadd x x' hx hx' =>
    simp only [add_lie, map_add, LinearMap.add_apply, add_mul, add_smul]
    linear_combination (norm := module) hx + hx'
  | hL m a =>
    induction y using witt_induction with
    | h0 => simp
    | hadd y y' hy hy' =>
      simp only [lie_add, map_add, LinearMap.add_apply, add_mul, add_smul]
      linear_combination (norm := module) hy + hy'
    | hL n b =>
      simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, lie_wittL, wittAct_wittL,
        virasoroCocycle_wittL, LinearEquiv.apply_symm_apply, smul_eq_mul]
      have hc := congrArg (fun f => f z) (vL_comm K c h m n)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hc
      rw [smul_comm a b, ← smul_sub, ← smul_sub, hc, kap]
      split_ifs <;> simp only [smul_add, smul_smul, mul_zero, zero_mul, zero_smul, add_zero]
      all_goals module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **The Virasoro algebra acts on the Verma module.** -/
noncomputable def rho : virasoro K →ₗ⁅K⁆ Module.End K (Multiset ℕ+ →₀ K) :=
  { rhoLin K c h with
    map_lie' := fun {x y} => by
      change rhoLin K c h ⁅x, y⁆ = rhoLin K c h x * rhoLin K c h y - rhoLin K c h y * rhoLin K c h x
      apply LinearMap.ext
      intro z
      simp only [rhoLin, LinearMap.coe_mk, AddHom.coe_mk, LieAlgebra.bracket_ofTwoCocycle,
        Equiv.symm_apply_apply, LieModule.IsTrivial.trivial, sub_zero, add_zero, map_add,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sub_apply, Module.End.mul_apply,
        map_smul]
      rw [wittAct_lie]
      module }

/-- **The Verma module `M(c, h)`** of the Virasoro algebra: the free module on the states `L_{-s₁} ⋯ L_{-s_k} v`. -/
def verma (K : Type*) [Field K] (_c _h : K) : Type _ := Multiset ℕ+ →₀ K

noncomputable instance : AddCommGroup (verma K c h) := inferInstanceAs (AddCommGroup (Multiset ℕ+ →₀ K))
noncomputable instance : Module K (verma K c h) := inferInstanceAs (Module K (Multiset ℕ+ →₀ K))

noncomputable instance : LieRingModule (Module.End K (Multiset ℕ+ →₀ K)) (verma K c h) :=
  Module.End.instLieRingModule (R := K) (M := Multiset ℕ+ →₀ K)

noncomputable instance : LieModule K (Module.End K (Multiset ℕ+ →₀ K)) (verma K c h) :=
  Module.End.instLieModule (R := K) (M := Multiset ℕ+ →₀ K)

noncomputable instance : LieRingModule (virasoro K) (verma K c h) :=
  LieRingModule.compLieHom (verma K c h) (rho K c h)

noncomputable instance : LieModule K (virasoro K) (verma K c h) :=
  LieModule.compLieHom (verma K c h) (rho K c h)

/-- The highest-weight vector `v` of the Verma module. -/
noncomputable def vermaVac : verma K c h := single 0 1

lemma verma_lie (y : virasoro K) (x : verma K c h) : ⁅y, x⁆ = rho K c h y x := rfl

lemma verma_lie_virL (n : ℤ) (x : verma K c h) : ⁅virL K n, x⁆ = vL K c h n x := by
  rw [verma_lie]
  change rhoLin K c h (virL K n) x = _
  simp [rhoLin, virL, wittAct_wittL]

lemma verma_lie_virC (x : verma K c h) : ⁅virC K, x⁆ = c • x := by
  rw [verma_lie]
  change rhoLin K c h (virC K) x = _
  simp [rhoLin, virC]
  rfl

end module

section shapovalov

variable (K : Type*) [Field K] (c h : K)

/-- `B(L_{-s₁} ⋯ L_{-s_k} v, y)` = the coefficient of `v` in `L_{s_k} ⋯ L_{s₁} y`, for the ordered parts `s`. -/
noncomputable def shapL : List ℕ+ → (Multiset ℕ+ →₀ K) →ₗ[K] K
  | [] => Finsupp.lapply 0
  | a :: w => shapL w ∘ₗ vL K c h (a : ℤ)

/-- **The Shapovalov form** of the Verma module. -/
noncomputable def shap : (Multiset ℕ+ →₀ K) →ₗ[K] (Multiset ℕ+ →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun s => shapL K c h (sortParts s)

variable {K c h}

lemma shap_single (s : Multiset ℕ+) : shap K c h (single s 1) = shapL K c h (sortParts s) := by simp [shap]

lemma shap_cons {a : ℕ+} {w : Multiset ℕ+} (hw : ∀ p ∈ w, a ≤ p) (y : Multiset ℕ+ →₀ K) :
    shap K c h (single (a ::ₘ w) 1) y = shap K c h (single w 1) (vL K c h (a : ℤ) y) := by
  rw [shap_single, sortParts_cons hw, shapL, shap_single]; rfl

lemma shap_insPart {a : ℕ+} {Y : Multiset ℕ+ →₀ K} (hY : AllGe a Y) (y : Multiset ℕ+ →₀ K) :
    shap K c h (insPart K a Y) y = shap K c h Y (vL K c h (a : ℤ) y) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single Y]
  conv_rhs => rw [← Finsupp.sum_single Y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [insPart_single, ← smul_single_one (a ::ₘ t), ← smul_single_one t, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, shap_cons (hY t ht)]

/-- The coefficient of `v` vanishes on states of positive degree. -/
lemma lapply_zero_of_homog {d : ℕ} (hd : 0 < d) {X : Multiset ℕ+ →₀ K} (hX : Homog d X) : X 0 = 0 := by
  by_contra hne
  have := hX 0 (Finsupp.mem_support_iff.mpr hne)
  simp [deg] at this; omega

lemma deg_eq_zero {t : Multiset ℕ+} (ht : deg t = 0) : t = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  have : (p : ℕ) ≤ deg t := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hp)
  have := p.pos; omega

/-- The coefficient of `v` in `L₀ y` is `h` times that in `y`. -/
lemma coeff0_an0 (y : Multiset ℕ+ →₀ K) : (an K c h 0 y) 0 = h * y 0 := by
  classical
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (0 : Multiset ℕ+)]
  · rw [← smul_single_one, map_smul, an_single_zero, ite_eq_left rfl, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]; ring
  · intro t _ ht
    rw [← smul_single_one, map_smul, Finsupp.smul_apply]
    have hdt : 0 < deg t := by
      rcases Nat.eq_zero_or_pos (deg t) with h0 | h0
      · exact absurd (deg_eq_zero h0) ht
      · exact h0
    rw [lapply_zero_of_homog hdt (fun t' ht' => by have := homog_an (c := c) (h := h) (n := 0) rfl t' ht'; omega),
      smul_zero]
  · intro h0; rw [Finsupp.notMem_support_iff.mp h0]; simp

/-- The coefficient of `v` in `L_{-m} y` vanishes. -/
lemma coeff0_cr (m : ℕ+) (y : Multiset ℕ+ →₀ K) : (cr K m y) 0 = 0 := by
  classical
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← smul_single_one, map_smul, Finsupp.smul_apply]
  have hpos : 0 < deg t + m := by have := m.pos; omega
  rw [lapply_zero_of_homog hpos (homog_cr (fun t' ht' => by
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at ht'; rw [ht'])), smul_zero]

/-- Contravariance on a vector whose states satisfy it. -/
lemma shap_contra_of_support {n : ℤ} {Z : Multiset ℕ+ →₀ K}
    (hZ : ∀ t ∈ Z.support, ∀ y, shap K c h (vL K c h n (single t 1)) y = shap K c h (single t 1) (vL K c h (-n) y))
    (y : Multiset ℕ+ →₀ K) : shap K c h (vL K c h n Z) y = shap K c h Z (vL K c h (-n) y) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single Z]
  conv_rhs => rw [← Finsupp.sum_single Z]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← smul_single_one t, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hZ t ht y]

/-- **The Shapovalov form is contravariant**: `B(Lₙ x, y) = B(x, L₋ₙ y)` on basis states. -/
theorem shap_contra_single (s : Multiset ℕ+) (n : ℤ) (y : Multiset ℕ+ →₀ K) :
    shap K c h (vL K c h n (single s 1)) y = shap K c h (single s 1) (vL K c h (-n) y) := by
  induction hd : deg s using Nat.strong_induction_on generalizing s n y with
  | _ d ih =>
  have comm := fun i j (z : Multiset ℕ+ →₀ K) => congrArg (fun f => f z) (vL_comm K c h i j)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at comm
  rcases lt_or_ge n 0 with hn | hn
  · -- creation `L_{-k}`
    obtain ⟨k, rfl⟩ : ∃ k : ℕ+, n = -(k : ℤ) := ⟨Nat.toPNat' (-n).toNat, (toPNat'_neg_eq hn).symm⟩
    rw [vL_neg, neg_neg]
    by_cases hk : ∀ p ∈ s, k ≤ p
    · rw [cr_single_of_le hk, shap_cons hk]
    rcases hs : sortParts s with _ | ⟨a, w'⟩
    · exact absurd (fun p hp => by rw [← sortParts_coe s, hs] at hp; simp at hp) hk
    set w : Multiset ℕ+ := (w' : Multiset ℕ+)
    have hsw : s = a ::ₘ w := by rw [← sortParts_coe s, hs]; rfl
    have hpw := Multiset.pairwise_sort s (· ≤ ·)
    rw [show s.sort (· ≤ ·) = sortParts s from rfl, hs, List.pairwise_cons] at hpw
    have hw : ∀ p ∈ w, a ≤ p := fun p hp => hpw.1 p (Multiset.mem_coe.mp hp)
    have hak : a < k := by
      by_contra hle
      exact hk fun p hp => (not_lt.mp hle).trans (by
        rw [hsw, Multiset.mem_cons] at hp; rcases hp with rfl | hp
        · exact le_rfl
        · exact hw p hp)
    have hdw : deg w < d := by rw [← hd, hsw, deg_cons]; have := a.pos; omega
    have hY : AllGe a (cr K k (single w 1)) := by
      intro t ht p hp
      rw [cr_single] at ht
      rcases (support_crL _ _ t ht).2 p hp with h1 | ⟨q, hq, hqp⟩
      · exact hak.le.trans h1
      · exact (hw q (by rw [← sortParts_coe w]; exact Multiset.mem_coe.mpr hq)).trans hqp
    have I1 := ih (deg w) hdw w (-(k : ℤ)) (vL K c h (a : ℤ) y) rfl
    have I2 := ih (deg w) hdw w (-((k + a : ℕ+) : ℤ)) y rfl
    rw [vL_neg, neg_neg] at I1 I2
    rw [hsw, cr_single_cons_of_lt hw hak, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      shap_insPart hY, I1, I2, shap_cons hw]
    have hc := comm (k : ℤ) (a : ℤ) y
    rw [ite_eq_right (by have := k.pos; have := a.pos; omega : ¬ ((k : ℤ) + a = 0)), zero_smul, add_zero,
      show ((k : ℤ) + a) = ((k + a : ℕ+) : ℤ) by simp] at hc
    rw [show vL K c h (k : ℤ) (vL K c h (a : ℤ) y) = vL K c h (a : ℤ) (vL K c h (k : ℤ) y) +
      ((k - a : ℤ) : K) • vL K c h ((k + a : ℕ+) : ℤ) y from by rw [← hc]; abel]
    rw [map_add, map_smul]
    push_cast; ring
  · -- `Lₙ`, `n ≥ 0`
    obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rw [vL_nat]
    rcases hs : sortParts s with _ | ⟨a, w'⟩
    · have hs0 : s = 0 := by rw [← sortParts_coe s, hs]; rfl
      subst hs0
      rw [an_single_zero, shap_single, sortParts_zero, shapL, Finsupp.lapply_apply]
      by_cases hn0 : n = 0
      · subst hn0
        rw [ite_eq_left rfl, map_smul, LinearMap.smul_apply, shap_single, sortParts_zero, shapL,
          Finsupp.lapply_apply, Int.ofNat_zero, neg_zero, show vL K c h 0 = an K c h 0 from vL_nat 0, coeff0_an0,
          smul_eq_mul]
      · rw [ite_eq_right hn0, map_zero, LinearMap.zero_apply]
        have hpos : (0 : ℕ) < n := Nat.pos_of_ne_zero hn0
        rw [show -((n : ℕ) : ℤ) = -((Nat.toPNat' n : ℕ+) : ℤ) by rw [Nat.toPNat'_coe, ite_eq_left hpos], vL_neg,
          coeff0_cr]
    set w : Multiset ℕ+ := (w' : Multiset ℕ+)
    have hsw : s = a ::ₘ w := by rw [← sortParts_coe s, hs]; rfl
    have hpw := Multiset.pairwise_sort s (· ≤ ·)
    rw [show s.sort (· ≤ ·) = sortParts s from rfl, hs, List.pairwise_cons] at hpw
    have hw : ∀ p ∈ w, a ≤ p := fun p hp => hpw.1 p (Multiset.mem_coe.mp hp)
    have hdw : deg w < d := by rw [← hd, hsw, deg_cons]; have := a.pos; omega
    rw [hsw, an_single_cons hw, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, shap_cons hw]
    have J1 : shap K c h (cr K a (an K c h n (single w 1))) y =
        shap K c h (an K c h n (single w 1)) (vL K c h (a : ℤ) y) := by
      rw [← vL_neg]
      have := shap_contra_of_support (c := c) (h := h) (n := -(a : ℤ)) (Z := an K c h n (single w 1))
        (fun t ht y' => ih (deg t) (by have := homog_an (c := c) (h := h) (n := n) rfl t ht; omega) t
          (-(a : ℤ)) y' rfl) y
      rwa [neg_neg] at this
    have J2 := ih (deg w) hdw w (n : ℤ) (vL K c h (a : ℤ) y) rfl
    have J3 := ih (deg w) hdw w ((n : ℤ) - a) y rfl
    rw [vL_nat] at J2
    rw [J1, J2, J3]
    have hc := congrArg (shap K c h (single w 1)) (comm (a : ℤ) (-(n : ℤ)) y)
    simp only [map_sub, map_add, map_smul] at hc
    rw [show -((n : ℤ) - a) = (a : ℤ) + -(n : ℤ) by ring]
    by_cases hna : (n : ℤ) = a
    · rw [ite_eq_left hna]
      rw [ite_eq_left (by omega : (a : ℤ) + -(n : ℤ) = 0), show kap c (a : ℤ) = kap c (n : ℤ) by rw [hna]] at hc
      simp only [smul_eq_mul] at hc ⊢
      push_cast at hc ⊢
      linear_combination -hc
    · rw [ite_eq_right hna]
      rw [ite_eq_right (by omega : ¬ ((a : ℤ) + -(n : ℤ) = 0))] at hc
      simp only [smul_eq_mul] at hc ⊢
      push_cast at hc ⊢
      linear_combination -hc

end shapovalov

section verma

variable (K : Type*) [Field K] (c h : K)

/-- The Shapovalov form on the Verma module. -/
noncomputable def vermaShap : verma K c h →ₗ[K] verma K c h →ₗ[K] K := shap K c h

/-- **The Shapovalov form is contravariant.** -/
theorem vermaShap_isContravariant : IsContravariant (vermaShap K c h) := by
  intro n x y
  rw [verma_lie_virL, verma_lie_virL]
  exact shap_contra_of_support (fun t _ y' => shap_contra_single t n y') y

/-- **`v` is a highest-weight vector** of central charge `c` and weight `h`. -/
theorem vermaVac_isHighestWeight : IsHighestWeight (vermaVac K c h) c h where
  lie_pos n hn := by
    rw [verma_lie_virL]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    rw [vL_nat]
    change an K c h m (single 0 1) = 0
    rw [an_single_zero, ite_eq_right (by omega)]
  lie_zero := by
    rw [verma_lie_virL, show vL K c h 0 = an K c h 0 from vL_nat 0]
    change an K c h 0 (single 0 1) = h • single 0 1
    rw [an_single_zero, ite_eq_left rfl]
    rfl
  lie_C := verma_lie_virC K c h _

/-- `B(v, v) = 1`. -/
theorem vermaShap_vac : vermaShap K c h (vermaVac K c h) (vermaVac K c h) = 1 := by
  change shap K c h (single 0 1) (single 0 1) = 1
  rw [shap_single, sortParts_zero, shapL, Finsupp.lapply_apply, Finsupp.single_eq_same]

lemma verma_Lm2 : ⁅virL K (-2), vermaVac K c h⁆ = (single {2} 1 : Multiset ℕ+ →₀ K) := by
  rw [verma_lie_virL, show (-2 : ℤ) = -((2 : ℕ+) : ℤ) by rfl, vL_neg]
  change cr K 2 (single 0 1) = _
  rw [cr_single_of_le (by simp)]; rfl

lemma verma_Lm1Lm1 :
    ⁅virL K (-1), ⁅virL K (-1), vermaVac K c h⁆⁆ = (single {1, 1} 1 : Multiset ℕ+ →₀ K) := by
  rw [verma_lie_virL, verma_lie_virL, show (-1 : ℤ) = -((1 : ℕ+) : ℤ) by rfl, vL_neg]
  change cr K 1 (cr K 1 (single 0 1)) = _
  rw [cr_single_of_le (by simp), cr_single_of_le (by simp)]; rfl

/-- **The states `L₋₂ v` and `L₋₁² v` are linearly independent** in the Verma module. -/
theorem verma_level_two_linearIndependent :
    LinearIndependent K ![⁅virL K (-2), vermaVac K c h⁆, ⁅virL K (-1), ⁅virL K (-1), vermaVac K c h⁆⁆] := by
  rw [LinearIndependent.pair_iff, verma_Lm2, verma_Lm1Lm1]
  intro s t hst
  have hst' : s • (single {2} 1 : Multiset ℕ+ →₀ K) + t • single {1, 1} 1 = 0 := hst
  have h1 := congrArg (fun f : Multiset ℕ+ →₀ K => f {2}) hst'
  have h2 := congrArg (fun f : Multiset ℕ+ →₀ K => f {1, 1}) hst'
  have hne : ({2} : Multiset ℕ+) ≠ {1, 1} := by decide
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Finsupp.zero_apply,
    hne, hne.symm, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- **The Kac determinant at level 2 of the Verma module `M(c, h)`**: the Gram matrix of the Shapovalov form in the
basis `L₋₂ v`, `L₋₁² v` has determinant `2(16h³ - 10h² + 2h²c + hc)` (Ginsparg, eq. (4.4b)), for every `c, h` in a
field of characteristic zero; the two states are linearly independent (`verma_level_two_linearIndependent`). -/
theorem verma_det_gram_level_two [CharZero K] :
    Matrix.det !![vermaShap K c h ⁅virL K (-2), vermaVac K c h⁆ ⁅virL K (-2), vermaVac K c h⁆,
      vermaShap K c h ⁅virL K (-2), vermaVac K c h⁆ ⁅virL K (-1), ⁅virL K (-1), vermaVac K c h⁆⁆;
      vermaShap K c h ⁅virL K (-1), ⁅virL K (-1), vermaVac K c h⁆⁆ ⁅virL K (-2), vermaVac K c h⁆,
      vermaShap K c h ⁅virL K (-1), ⁅virL K (-1), vermaVac K c h⁆⁆ ⁅virL K (-1), ⁅virL K (-1), vermaVac K c h⁆⁆] =
      2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * c + h * c) := by
  rw [det_gram_level_two (vermaShap_isContravariant K c h) (vermaVac_isHighestWeight K c h), vermaShap_vac]
  ring

/-- **The Kac determinant at level 1 of the Verma module**: `B(L₋₁ v, L₋₁ v) = 2h`. -/
theorem verma_gram_level_one [CharZero K] :
    vermaShap K c h ⁅virL K (-1), vermaVac K c h⁆ ⁅virL K (-1), vermaVac K c h⁆ = 2 * h := by
  rw [gram_level_one (vermaShap_isContravariant K c h) (vermaVac_isHighestWeight K c h), vermaShap_vac, mul_one]

/-- **Trust check, the Ising model `c = 1/2`**: the level-2 Kac determinant of `M(1/2, h)` vanishes exactly at
`h ∈ {0, 1/16, 1/2}`, the weights of the Ising model. -/
theorem verma_det_gram_level_two_ising [CharZero K] (h : K) :
    Matrix.det !![vermaShap K (1 / 2) h ⁅virL K (-2), vermaVac K (1 / 2) h⁆ ⁅virL K (-2), vermaVac K (1 / 2) h⁆,
      vermaShap K (1 / 2) h ⁅virL K (-2), vermaVac K (1 / 2) h⁆ ⁅virL K (-1), ⁅virL K (-1), vermaVac K (1 / 2) h⁆⁆;
      vermaShap K (1 / 2) h ⁅virL K (-1), ⁅virL K (-1), vermaVac K (1 / 2) h⁆⁆ ⁅virL K (-2), vermaVac K (1 / 2) h⁆,
      vermaShap K (1 / 2) h ⁅virL K (-1), ⁅virL K (-1), vermaVac K (1 / 2) h⁆⁆
        ⁅virL K (-1), ⁅virL K (-1), vermaVac K (1 / 2) h⁆⁆] = 0 ↔
      h = 0 ∨ h = 1 / 16 ∨ h = 1 / 2 := by
  rw [verma_det_gram_level_two]
  have e : 2 * (16 * h ^ 3 - 10 * h ^ 2 + 2 * h ^ 2 * (1 / 2) + h * (1 / 2)) =
      32 * (h * ((h - 1 / 16) * (h - 1 / 2))) := by ring
  rw [e, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp

end verma

end Lightlike.CFT
