import Mathlib

/-!
# Recoupling the tetrahedra of a star

An abstract form of the step where the tetrahedron colours of the star of an edge change basis. The 4-simplices of the
star form a finite type `ι`, its tetrahedra a finite type `κ`; the tetrahedron `t` lies in exactly the two 4-simplices
`p t ≠ q t`, and `τ s` are the tetrahedra of `s`. Each 4-simplex has an amplitude `Φ s` that reads the colours of its
own tetrahedra only. The **recoupled amplitude** `recoupled … s I` expands each colour `I t` of a tetrahedron of `s` in
the old basis with the matrix `F s t`. If, for every tetrahedron, the matrices of its two 4-simplices are orthogonal for
the new and old weights, `Σ_c w' t c · F (p t) t c a · F (q t) t c b = δ_{ab} w t a`, the sum over the colours of the
weighted products of the recoupled amplitudes is the one of the old amplitudes (`sum_recoupled`).
-/

open Finset

namespace Lightlike.TV

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The recoupled amplitude** of the 4-simplex `s` at the colours `I`: the old amplitude expanded with the matrices
`F s t` on the tetrahedra of `s` (the colours off `τ s` are fixed to `c₀`, which `Φ s` does not read). -/
noncomputable def recoupled (C : Finset ℕ) (c₀ : ℕ) (τ : ι → Finset κ) (F : ι → κ → ℕ → ℕ → ℂ)
    (Φ : ι → (κ → ℕ) → ℂ) (s : ι) (I : κ → ℕ) : ℂ :=
  ∑ a ∈ Fintype.piFinset (fun _ : κ => C),
    ((∏ t ∈ τ s, F s t (I t) (a t)) * ∏ t ∈ (τ s)ᶜ, if a t = c₀ then 1 else 0) * Φ s a

omit [DecidableEq κ] in
/-- The product over the 4-simplices of a product over their tetrahedra, as a product over the tetrahedra of the two
4-simplices through each. -/
lemma prod_simps_tets {M : Type*} [CommMonoid M] (τ : ι → Finset κ) (p q : κ → ι) (hpq : ∀ t, p t ≠ q t)
    (hτ : ∀ s t, t ∈ τ s ↔ (s = p t ∨ s = q t)) (h : ι → κ → M) :
    ∏ s, ∏ t ∈ τ s, h s t = ∏ t, (h (p t) t * h (q t) t) := by
  rw [prod_comm' (t' := univ) (s' := fun t => {p t, q t}) (fun s t => by
    simp only [mem_univ, true_and, and_true, mem_insert, mem_singleton]; exact hτ s t)]
  exact prod_congr rfl fun t _ => prod_pair (hpq t)

/-- **Recoupling the tetrahedra of a star keeps the sum.** -/
theorem sum_recoupled (C : Finset ℕ) {c₀ : ℕ} (hc₀ : c₀ ∈ C) (τ : ι → Finset κ) (F : ι → κ → ℕ → ℕ → ℂ)
    (Φ : ι → (κ → ℕ) → ℂ) (w w' : κ → ℕ → ℂ) (p q : κ → ι) (hpq : ∀ t, p t ≠ q t)
    (hτ : ∀ s t, t ∈ τ s ↔ (s = p t ∨ s = q t))
    (hloc : ∀ s (I J : κ → ℕ), (∀ t ∈ τ s, I t = J t) → Φ s I = Φ s J)
    (horth : ∀ t, ∀ a ∈ C, ∀ b ∈ C,
      ∑ c ∈ C, w' t c * F (p t) t c a * F (q t) t c b = if a = b then w t a else 0) :
    ∑ I ∈ Fintype.piFinset (fun _ : κ => C), (∏ t, w' t (I t)) * ∏ s, recoupled C c₀ τ F Φ s I =
      ∑ I ∈ Fintype.piFinset (fun _ : κ => C), (∏ t, w t (I t)) * ∏ s, Φ s I := by
  -- the indicator and amplitude part of a family, independent of the colours
  set Y : ι → (κ → ℕ) → ℂ := fun s a => (∏ t ∈ (τ s)ᶜ, if a t = c₀ then 1 else 0) * Φ s a with hY
  -- step 1: expand the products of sums into a sum over families
  have h1 : ∀ I : κ → ℕ, ∏ s, recoupled C c₀ τ F Φ s I =
      ∑ A ∈ Fintype.piFinset (fun _ : ι => Fintype.piFinset (fun _ : κ => C)),
        (∏ s, ∏ t ∈ τ s, F s t (I t) (A s t)) * ∏ s, Y s (A s) := by
    intro I
    unfold recoupled
    rw [prod_univ_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun s _ => by simp only [hY]; ring
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  -- step 2: for a fixed family, the sum over the colours factorises over the tetrahedra
  have h2 : ∀ A ∈ Fintype.piFinset (fun _ : ι => Fintype.piFinset (fun _ : κ => C)),
      ∑ I ∈ Fintype.piFinset (fun _ : κ => C),
        (∏ t, w' t (I t)) * ((∏ s, ∏ t ∈ τ s, F s t (I t) (A s t)) * ∏ s, Y s (A s)) =
      (∏ t, if A (p t) t = A (q t) t then w t (A (p t) t) else 0) * ∏ s, Y s (A s) := by
    intro A hA
    have hAC : ∀ s t, A s t ∈ C := fun s t => Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hA s) t
    have e : ∀ I : κ → ℕ, (∏ t, w' t (I t)) * ((∏ s, ∏ t ∈ τ s, F s t (I t) (A s t)) * ∏ s, Y s (A s)) =
        (∏ t, (w' t (I t) * F (p t) t (I t) (A (p t) t) * F (q t) t (I t) (A (q t) t))) * ∏ s, Y s (A s) := by
      intro I
      rw [prod_simps_tets τ p q hpq hτ (fun s t => F s t (I t) (A s t)), ← mul_assoc, ← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun t _ => by ring
    refine (sum_congr rfl fun I _ => e I).trans ?_
    rw [← sum_mul, ← prod_univ_sum (t := fun _ : κ => C)
      (f := fun t c => w' t c * F (p t) t c (A (p t) t) * F (q t) t c (A (q t) t))]
    congr 1
    exact prod_congr rfl fun t _ => horth t _ (hAC _ _) _ (hAC _ _)
  rw [sum_congr rfl h2]
  symm
  set Aof : (κ → ℕ) → ι → κ → ℕ := fun I s t => if t ∈ τ s then I t else c₀ with hAof
  have hval : ∀ I : κ → ℕ, (∏ t, w t (I t)) * ∏ s, Φ s I =
      (∏ t, if Aof I (p t) t = Aof I (q t) t then w t (Aof I (p t) t) else 0) * ∏ s, Y s (Aof I s) := by
    intro I
    have hpI : ∀ t, Aof I (p t) t = I t := fun t => by
      simp only [hAof]; exact ite_eq_left ((hτ (p t) t).2 (Or.inl rfl))
    have hqI : ∀ t, Aof I (q t) t = I t := fun t => by
      simp only [hAof]; exact ite_eq_left ((hτ (q t) t).2 (Or.inr rfl))
    simp only [hpI, hqI, ite_true]
    congr 1
    refine prod_congr rfl fun s _ => ?_
    simp only [hY]
    rw [prod_eq_one fun t ht => by simp [hAof, mem_compl.1 ht], one_mul]
    exact (hloc s _ _ fun t ht => by simp [hAof, ht]).symm
  refine Finset.sum_bij_ne_zero (fun I _ _ => Aof I) ?_ ?_ ?_ ?_
  · intro I hI _
    rw [Fintype.mem_piFinset]
    intro s
    rw [Fintype.mem_piFinset]
    intro t
    simp only [hAof]
    split_ifs
    · exact Fintype.mem_piFinset.1 hI t
    · exact hc₀
  · intro I _ _ J _ _ h
    funext t
    have := congrFun (congrFun h (p t)) t
    simp only [hAof, (hτ (p t) t).2 (Or.inl rfl), ite_true] at this
    exact this
  · intro A hA hne
    have hdiag : ∀ t, A (p t) t = A (q t) t := by
      intro t
      by_contra hc
      apply hne
      rw [prod_eq_zero (mem_univ t) (ite_eq_right hc), zero_mul]
    have hoff : ∀ s, ∀ t ∉ τ s, A s t = c₀ := by
      intro s t ht
      by_contra hc
      apply hne
      rw [prod_eq_zero (mem_univ s) (by simp only [hY]; rw [prod_eq_zero (mem_compl.2 ht) (ite_eq_right hc), zero_mul]),
        mul_zero]
    have hA' : Aof (fun t => A (p t) t) = A := by
      funext s t
      simp only [hAof]
      by_cases ht : t ∈ τ s
      · rw [ite_eq_left ht]
        rcases (hτ s t).1 ht with rfl | rfl
        · rfl
        · exact hdiag t
      · rw [ite_eq_right ht, hoff s t ht]
    refine ⟨fun t => A (p t) t, ?_, ?_, hA'⟩
    · rw [Fintype.mem_piFinset]
      exact fun t => Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hA (p t)) t
    · rw [hval, hA']; exact hne
  · intro I _ _
    exact hval I

end Lightlike.TV
