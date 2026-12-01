import Lightlike.TemperleyLieb.FusionIdentity
import Lightlike.TemperleyLieb.GramVanish
import Lightlike.TemperleyLieb.Gram
import Mathlib.LinearAlgebra.Lagrange

/-!
# The algebra of two blocks: every `Q x Q` is a polynomial in the junction element (generic `q`)

For `x` in the Temperley–Lieb algebra and `Q = Q(a, b)`: `W_i x V_j = 0` for different channels (the extra caps or cups
are killed by the projector of the channel, `Wop_mul_mul_Vop_ne`) and `W_i x V_i` is a multiple of `p_c`
(`Wop_mul_mul_Vop_self`), so `Q x Q = Σ_i μ_i E_i` (`Qab_sandwich`, from `fusion_identity`). The junction element
`J = Q e_{a-1} Q` acts on `E_i` by `λ_i` (`Jop_mul_Eop`); the eigenvalues being distinct, the Lagrange polynomials give
`Q x Q ∈ span{Q J^t : t ≤ min a b}` (`Qab_sandwich_mem_span`). This is the generic half of the statement that the
negligible part of the fusion at a root of unity has zero trace.
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **Schur for different channels**: `W_i x V_j = 0` for `i ≠ j` and every Temperley–Lieb element `x`. -/
theorem Wop_mul_mul_Vop_ne (q : kˣ) (hδ : loopVal q ≠ 0) {a b i j : ℕ}
    (hd : ∀ t, t ≤ a + b → chebD (loopVal q) t ≠ 0) (hia : i ≤ a) (hib : i ≤ b) (hja : j ≤ a) (hjb : j ≤ b)
    (hij : i ≠ j) {x : Module.End k (ModelSpace k)} (hx : x ∈ CSub q (a + b - 1)) :
    Wop q a b i * x * Vop q a b j = 0 := by
  have hZ : Qab q a b * x * Qab q a b ∈ CSub q (a + b - 1) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Qab_mem q a b) hx) (Qab_mem q a b)
  have e : Wop q a b i * x * Vop q a b j = jwAt q 0 (a + b - 2 * i) * nestCap q (a - i) i *
      (Qab q a b * x * Qab q a b) * nestCup q (a - j) j * jwAt q 0 (a + b - 2 * j) := by
    unfold Wop Vop; simp only [mul_assoc]
  rw [e]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨t, rfl⟩ : ∃ t, j = i + (t + 1) := ⟨j - i - 1, by omega⟩
    have hsplit : nestCup q (a - (i + (t + 1))) (i + (t + 1)) =
        nestCup q (a - i) i * nestCup q (a - (i + (t + 1))) (t + 1) := by
      rw [show i + (t + 1) = (t + 1) + i by ring, nestCup_add, show a - ((t + 1) + i) + (t + 1) = a - i by omega]
    have hY := nestCap_mul_nestCup_mem_gen q (a - i) (a - i) i (a + b - 1) hZ (by omega) (by omega)
    rw [hsplit]
    have := proj_mul_cups_zero (k := k) q hδ (D := a + b - 2 * i) (fun s hs => hd s (by omega))
      (fun s hs => hd s (by omega)) (Z := nestCap q (a - i) i * (Qab q a b * x * Qab q a b) * nestCup q (a - i) i)
      (A := jwAt q 0 (a + b - 2 * (i + (t + 1)))) (by simpa [show a + b - 1 - 2 * i = a + b - 2 * i - 1 by omega] using hY)
      (a - (i + (t + 1))) t (by omega)
    simpa only [mul_assoc] using this
  · obtain ⟨t, rfl⟩ : ∃ t, i = j + (t + 1) := ⟨i - j - 1, by omega⟩
    have hsplit : nestCap q (a - (j + (t + 1))) (j + (t + 1)) =
        nestCap q (a - (j + (t + 1))) (t + 1) * nestCap q (a - j) j := by
      rw [show j + (t + 1) = (t + 1) + j by ring, nestCap_add, show a - ((t + 1) + j) + (t + 1) = a - j by omega]
    have hY := nestCap_mul_nestCup_mem_gen q (a - j) (a - j) j (a + b - 1) hZ (by omega) (by omega)
    rw [hsplit]
    have := caps_mul_proj_zero (k := k) q hδ (D := a + b - 2 * j) (fun s hs => hd s (by omega))
      (fun s hs => hd s (by omega)) (Z := nestCap q (a - j) j * (Qab q a b * x * Qab q a b) * nestCup q (a - j) j)
      (A := jwAt q 0 (a + b - 2 * (j + (t + 1)))) (by simpa [show a + b - 1 - 2 * j = a + b - 2 * j - 1 by omega] using hY)
      (a - (j + (t + 1))) t (by omega)
    simpa only [mul_assoc] using this

/-- **Schur for one channel**: `W_i x V_i` is a multiple of the projector of the channel. -/
theorem Wop_mul_mul_Vop_self (q : kˣ) {a b i : ℕ} (hd : ∀ t, t ≤ a + b → chebD (loopVal q) t ≠ 0)
    (hia : i ≤ a) (hib : i ≤ b) {x : Module.End k (ModelSpace k)} (hx : x ∈ CSub q (a + b - 1)) :
    ∃ ε : k, Wop q a b i * x * Vop q a b i = ε • jwAt q 0 (a + b - 2 * i) := by
  have hZ : Qab q a b * x * Qab q a b ∈ CSub q (a + b - 1) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Qab_mem q a b) hx) (Qab_mem q a b)
  have hY := nestCap_mul_nestCup_mem_gen q (a - i) (a - i) i (a + b - 1) hZ (by omega) (by omega)
  obtain ⟨ε, h1, -⟩ := proj_absorb (k := k) q (D := a + b - 2 * i) (fun s hs => hd s (by omega))
    (Z := nestCap q (a - i) i * (Qab q a b * x * Qab q a b) * nestCup q (a - i) i)
    (by simpa [show a + b - 1 - 2 * i = a + b - 2 * i - 1 by omega] using hY)
  have hid := jwAt_idem (k := k) q (c := a + b - 2 * i) (N := a + b + 1) (by omega) (fun s hs => hd s (by omega))
  refine ⟨ε, ?_⟩
  have e : Wop q a b i * x * Vop q a b i = jwAt q 0 (a + b - 2 * i) *
      (nestCap q (a - i) i * (Qab q a b * x * Qab q a b) * nestCup q (a - i) i * jwAt q 0 (a + b - 2 * i)) := by
    unfold Wop Vop; simp only [mul_assoc]
  rw [e, h1, mul_smul_comm, hid]

/-- **The two-block algebra at generic `q`**: every `Q x Q` is a combination of the channel idempotents. -/
theorem Qab_sandwich [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b : ℕ}
    (hd : ∀ t, t ≤ a + b → chebD (loopVal q) t ≠ 0) (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    {x : Module.End k (ModelSpace k)} (hx : x ∈ CSub q (a + b - 1)) :
    ∃ μ : Fin (min a b + 1) → k, Qab q a b * x * Qab q a b = ∑ i, μ i • Eop q a b i := by
  have hfus := fusion_identity q a b hd hq2
  have hi : ∀ i : Fin (min a b + 1), (i : ℕ) ≤ a ∧ (i : ℕ) ≤ b := fun i => by have := i.2; omega
  choose ε hε using fun i : Fin (min a b + 1) => Wop_mul_mul_Vop_self q hd (hi i).1 (hi i).2 hx
  refine ⟨fun i => ε i * (kapRec q a b i)⁻¹, ?_⟩
  have hVp : ∀ i : Fin (min a b + 1), Vop q a b i * jwAt q 0 (a + b - 2 * i) = Vop q a b i :=
    fun i => Vop_mul_jwAt q a b hd (hi i).1 (hi i).2
  have hEE : ∀ i j : Fin (min a b + 1), Eop q a b i * x * Eop q a b j =
      if i = j then (ε i * (kapRec q a b i)⁻¹) • Eop q a b i else 0 := by
    intro i j
    have e : Eop q a b i * x * Eop q a b j = ((kapRec q a b i)⁻¹ * (kapRec q a b j)⁻¹) •
        (Vop q a b i * (Wop q a b i * x * Vop q a b j) * Wop q a b j) := by
      unfold Eop
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      congr 1; ring
    rw [e]
    split_ifs with h
    · subst h
      rw [hε i, mul_smul_comm, smul_mul_assoc, hVp, smul_smul]
      unfold Eop
      rw [smul_smul]
      congr 1
      ring
    · rw [Wop_mul_mul_Vop_ne q hδ hd (hi i).1 (hi i).2 (hi j).1 (hi j).2 (fun h' => h (Fin.ext h')) hx]
      simp
  rw [hfus, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [hEE, if_pos rfl]
  · intro j _ hj; rw [hEE, if_neg (Ne.symm hj)]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The junction element `J = Q e_{a-1} Q` of two blocks. -/
noncomputable def junctionOp (q : kˣ) (a b : ℕ) : Module.End k (ModelSpace k) := Qab q a b * modelE q (a - 1) * Qab q a b

/-- `J E_i = λ_i E_i`. -/
lemma Jop_mul_Eop (q : kˣ) {a b i : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ t, t ≤ a + b → chebD (loopVal q) t ≠ 0) :
    junctionOp q a b * Eop q a b i = lamRec q a b i • Eop q a b i := by
  unfold junctionOp Eop
  rw [mul_smul_comm, ← mul_assoc, vertex_eigen q i a b ha hb hia hib (fun t ht => hd t (by omega)),
    smul_mul_assoc, smul_comm]

/-- **Every `Q x Q` is a polynomial in the junction element** at generic `q`: it lies in the span of `Q J^t`,
`t ≤ min a b`. -/
theorem Qab_sandwich_mem_span [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : ∀ t, t ≤ a + b → chebD (loopVal q) t ≠ 0) (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    {x : Module.End k (ModelSpace k)} (hx : x ∈ CSub q (a + b - 1)) :
    Qab q a b * x * Qab q a b ∈
      Submodule.span k (Set.range (fun t : Fin (min a b + 1) => Qab q a b * junctionOp q a b ^ (t : ℕ))) := by
  classical
  have hi : ∀ i : Fin (min a b + 1), (i : ℕ) ≤ a ∧ (i : ℕ) ≤ b := fun i => by have := i.2; omega
  have hfus := fusion_identity q a b hd hq2
  have hQidem := Qab_idem (k := k) q a b (fun j hj => hd j (by omega))
  have hJQ : junctionOp q a b * Qab q a b = junctionOp q a b := by unfold junctionOp; rw [mul_assoc, hQidem]
  -- `Q J^t = Σ λ_j^t E_j`
  have hQJ : ∀ t : ℕ, Qab q a b * junctionOp q a b ^ t = ∑ j : Fin (min a b + 1), (lamRec q a b j) ^ t • Eop q a b j := by
    intro t
    induction t with
    | zero => simp [hfus]
    | succ t ih =>
      have hQJ1 : Qab q a b * junctionOp q a b = junctionOp q a b := by unfold junctionOp; rw [← mul_assoc, ← mul_assoc, hQidem]
      rw [pow_succ', ← mul_assoc, hQJ1,
        show junctionOp q a b * junctionOp q a b ^ t = junctionOp q a b * (Qab q a b * junctionOp q a b ^ t) by rw [← mul_assoc, hJQ],
        ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, Jop_mul_Eop q ha hb (hi j).1 (hi j).2 hd, smul_smul, pow_succ, mul_comm]
  set v : Fin (min a b + 1) → k := fun i => lamRec q a b i with hv
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin (min a b + 1))) := by
    intro i _ j _ h
    by_contra hij
    exact lamRec_ne q a b i j (hi i).1 (hi i).2 (hi j).1 (hi j).2 (fun h' => hij (Fin.ext h')) hq2 h
  -- each `E_i` is a combination of the `Q J^t`
  have hE : ∀ i : Fin (min a b + 1), Eop q a b i ∈
      Submodule.span k (Set.range (fun t : Fin (min a b + 1) => Qab q a b * junctionOp q a b ^ (t : ℕ))) := by
    intro i
    set P := Lagrange.basis (Finset.univ : Finset (Fin (min a b + 1))) v i with hP
    have hdeg : P.natDegree < min a b + 1 := by
      rw [hP, Lagrange.natDegree_basis hinj (Finset.mem_univ i)]; simp
    have key : Eop q a b i = ∑ t : Fin (min a b + 1), P.coeff t • (Qab q a b * junctionOp q a b ^ (t : ℕ)) := by
      simp_rw [hQJ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have : ∀ j : Fin (min a b + 1), ∑ t : Fin (min a b + 1), (P.coeff t * lamRec q a b j ^ (t : ℕ)) • Eop q a b j =
          P.eval (v j) • Eop q a b j := by
        intro j
        rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
      simp_rw [this]
      rw [Finset.sum_eq_single i]
      · rw [Lagrange.eval_basis_self hinj (Finset.mem_univ i), one_smul]
      · intro j _ hj; rw [Lagrange.eval_basis_of_ne (Ne.symm hj) (Finset.mem_univ j), zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [key]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  obtain ⟨μ, hμ⟩ := Qab_sandwich q hδ hd hq2 hx
  rw [hμ]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hE i)

end Lightlike.TemperleyLieb
