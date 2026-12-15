import Lightlike.SpinFoam.EPRLStateSum.SortedVertex
import Lightlike.Spin4.NodeProjector

/-!
# The EPRL vertex in the sorted basis, for every Immirzi parameter `|γ| ≤ 1`

The sorted-basis vertex `vertexI γ` of a 4-simplex is the positional EPRL vertex `simpEL γ` summed against the
transition matrices `nodeT` from the sorted to the positional tetrahedron labels. For `|γ| ≤ 1` the SU(2) spins of the
legs of a node are the triangle spins, the node tensors are the EPRL images `Φ(ι)` of the intertwiners
(`eprlNode_eq_phiT`), `Φ` is linear, and `nodeT` turns the positional intertwiners into the sorted one
(`sortT_eq_sum_nodeT`). So the vertex is the Spin(4) contraction of the EPRL images of the sorted intertwiners, with
their legs in the sorted order (`sum_nodeT_simpEL`). -/

open Finset Lightlike.FourD Lightlike.Recoupling Lightlike.SpinFoam Lightlike.Spin4

namespace Lightlike.SpinFoam.EPRLStateSum

/-! ## The two labels of an admissible spin add up to it for `|γ| ≤ 1` -/

/-- For `|γ| ≤ 1` the two Spin(4) labels of an admissible SU(2) spin `J` add up to `J`. -/
theorem eprlN_add_eprlM_of_abs_le {γ : ℝ} (hγ : |γ| ≤ 1) {J : ℕ} (h : EPRLAdmissible γ J) :
    EPRL.eprlN γ J + EPRL.eprlM γ J = J := by
  obtain ⟨hn, hm⟩ := EPRL.isEPRLLabel_eprlN h
  obtain ⟨h1, h2⟩ := abs_le.mp hγ
  have e1 : |1 + γ| = 1 + γ := abs_of_nonneg (by linarith)
  have e2 : |1 - γ| = 1 - γ := abs_of_nonneg (by linarith)
  have : ((EPRL.eprlN γ J + EPRL.eprlM γ J : ℕ) : ℝ) = J := by
    push_cast
    rw [hn, hm]
    simp only [jPlus, jMinus, e1, e2]
    ring
  exact_mod_cast this

/-! ## From the cyclic to the sorted leg order -/

/-- The cyclic leg `c` of the node `a` is the vertex `a + 1 + c`; the sorted leg `l` is `a.succAbove l`. The permutation
`cycPerm a` gives the cyclic position of the sorted leg `l`: `l - a (mod 4)`. -/
def cycPerm (a : Fin 5) : Equiv.Perm (Fin 4) := Equiv.addRight (![0, 3, 2, 1, 0] a)

/-- The cyclic position of the vertex `b` seen from the node `a`. -/
def cycIdx (a b : Fin 5) : Fin 4 := ⟨((b - a - 1 : Fin 5) : ℕ) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The cyclic positions of the vertices `a + 1, …, a + 4` are `0, …, 3`. -/
lemma cycIdx_cyc : ∀ a : Fin 5, cycIdx a (a + 1) = 0 ∧ cycIdx a (a + 2) = 1 ∧ cycIdx a (a + 3) = 2 ∧
    cycIdx a (a + 4) = 3 := by decide

/-- The cyclic position of the sorted leg `l` of the node `a` is `cycPerm a l`. -/
lemma cycIdx_succAbove : ∀ (a : Fin 5) (l : Fin 4), cycIdx a (a.succAbove l) = cycPerm a l := by decide

/-- **The positional intertwiners summed against `nodeT` give the sorted one**, with the legs of the node in the cyclic
order `a + 1, …, a + 4` and the sorted intertwiner reading them through `cycPerm a`. -/
lemma sum_nodeT_fourJT (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p) (a : Fin 5) (k : ℕ) (M : Fin 4 → ℤ) :
    ∑ y ∈ posBox J a, nodeT J a k y * fourJT (J a (a + 1)) (J a (a + 2)) (J a (a + 3)) (J a (a + 4)) y M =
      fourJT (J a (a.succAbove 0)) (J a (a.succAbove 1)) (J a (a.succAbove 2)) (J a (a.succAbove 3)) k
        (M ∘ cycPerm a) := by
  have h := sortT_eq_sum_nodeT J hJ (fun _ => k) a (fun b => M (cycIdx a b))
  obtain ⟨c1, c2, c3, c4⟩ := cycIdx_cyc a
  unfold sortT cycNode at h
  simp only [cycIdx_succAbove, c1, c2, c3, c4] at h
  unfold fourJT
  simp only [Function.comp_apply]
  exact h.symm

/-- **The positional EPRL images summed against `nodeT` give the EPRL image of the sorted intertwiner**, with its legs
in the sorted order. -/
lemma sum_nodeT_phiT (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p) (a : Fin 5) (k : ℕ) (N Q : Fin 4 → ℕ)
    (μ ν : Fin 4 → ℤ) :
    ∑ y ∈ posBox J a, nodeT J a k y *
        phiT N Q (fourJT (J a (a + 1)) (J a (a + 2)) (J a (a + 3)) (J a (a + 4)) y) μ ν =
      phiT (N ∘ cycPerm a) (Q ∘ cycPerm a)
        (fourJT (J a (a.succAbove 0)) (J a (a.succAbove 1)) (J a (a.succAbove 2)) (J a (a.succAbove 3)) k)
        (μ ∘ cycPerm a) (ν ∘ cycPerm a) := by
  rw [phiT_perm]
  simp only [phiT_eq_sum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [← sum_nodeT_fourJT J hJ a k M, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

/-! ## The positional vertex -/

/-- The leg spins of a node are additive in the edge spins. -/
lemma k5Spins_add (n m : Fin 10 → ℕ) (a : Fin 5) : k5Spins (n + m) a = k5Spins n a + k5Spins m a := by
  funext l
  fin_cases a <;> fin_cases l <;> rfl

/-- The EPRL image of the zero tensor is zero. -/
lemma phiT_zero (n m : Fin 4 → ℕ) (μ ν : Fin 4 → ℤ) : phiT n m (fun _ => 0) μ ν = 0 := by
  simp [phiT]

open scoped Classical in
/-- **The positional EPRL vertex as a contraction of EPRL images**: the boundary condition of `simpEL` is absorbed in
the intertwiners, which vanish outside their channel. -/
theorem simpEL_eq_k5Contract4 (γ : ℝ) (Jt : Fin 10 → ℕ) (x : Fin 5 → ℕ) :
    simpEL γ Jt x =
      if ∀ e, EPRLAdmissible γ (Jt e) then
        k5Contract4 (fun e => EPRL.eprlN γ (Jt e)) (fun e => EPRL.eprlM γ (Jt e)) fun a μ ν =>
          (phiT (k5Spins (fun e => EPRL.eprlN γ (Jt e)) a) (k5Spins (fun e => EPRL.eprlM γ (Jt e)) a)
            (fourJT (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 0)
              (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 1)
              (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 2)
              (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 3) (x a)) μ ν : ℂ)
      else 0 := by
  unfold simpEL
  by_cases h1 : (∀ e, EPRLAdmissible γ (Jt e)) ∧
      IsVertexBoundary (fun e => EPRL.eprlN γ (Jt e)) (fun e => EPRL.eprlM γ (Jt e)) x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1.1)]
    unfold eprlVertex k5Contract4
    refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
    congr 1
    refine prod_congr rfl fun a _ => ?_
    beta_reduce
    have hz := h1.2 a
    rw [k5Spins_add] at hz ⊢
    exact eprlNode_eq_phiT _ _ hz _ _
  · by_cases h2 : ∀ e, EPRLAdmissible γ (Jt e)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hB : ¬ IsVertexBoundary (fun e => EPRL.eprlN γ (Jt e)) (fun e => EPRL.eprlM γ (Jt e)) x :=
        fun hB => h1 ⟨h2, hB⟩
      unfold IsVertexBoundary at hB
      obtain ⟨a, ha⟩ := not_forall.mp hB
      unfold k5Contract4
      symm
      apply Finset.sum_eq_zero
      intro μ _
      apply Finset.sum_eq_zero
      intro ν _
      rw [Finset.prod_eq_zero (Finset.mem_univ a), mul_zero]
      beta_reduce
      have h0 : fourJT (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 0)
          (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 1)
          (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 2)
          (k5Spins ((fun e => EPRL.eprlN γ (Jt e)) + fun e => EPRL.eprlM γ (Jt e)) a 3) (x a) = fun _ => 0 :=
        funext fun M => fourJT_eq_zero_of_not_channel _ ha M
      rw [h0, phiT_zero, Complex.ofReal_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

open scoped Classical in
/-- **The sorted-basis EPRL vertex, `|γ| ≤ 1`**: the positional vertex summed against the transition matrices `nodeT`
from the sorted labels `z` is the Spin(4) contraction of the EPRL images of the sorted intertwiners, each reading its
legs in the sorted order (`cycPerm`). -/
theorem sum_nodeT_simpEL (γ : ℝ) (hγ : |γ| ≤ 1) (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p)
    (z : Fin 5 → ℕ) :
    ∑ x ∈ Fintype.piFinset (posBox J), (∏ a, (nodeT J a (z a) (x a) : ℂ)) * simpEL γ (edgeSpins J) x =
      if ∀ e, EPRLAdmissible γ (edgeSpins J e) then
        k5Contract4 (fun e => EPRL.eprlN γ (edgeSpins J e)) (fun e => EPRL.eprlM γ (edgeSpins J e)) fun a μ ν =>
          (phiT (k5Spins (fun e => EPRL.eprlN γ (edgeSpins J e)) a ∘ cycPerm a)
            (k5Spins (fun e => EPRL.eprlM γ (edgeSpins J e)) a ∘ cycPerm a)
            (fourJT (J a (a.succAbove 0)) (J a (a.succAbove 1)) (J a (a.succAbove 2)) (J a (a.succAbove 3)) (z a))
            (μ ∘ cycPerm a) (ν ∘ cycPerm a) : ℂ)
      else 0 := by
  simp only [simpEL_eq_k5Contract4]
  by_cases hA : ∀ e, EPRLAdmissible γ (edgeSpins J e)
  · have hnm : ((fun e => EPRL.eprlN γ (edgeSpins J e)) + fun e => EPRL.eprlM γ (edgeSpins J e)) = edgeSpins J :=
      funext fun e => eprlN_add_eprlM_of_abs_le hγ (hA e)
    simp only [hA, implies_true, ↓reduceIte, hnm]
    refine (k5Contract4_sum _ _ (posBox J) (fun a y => (nodeT J a (z a) y : ℂ))
      (fun a y μ ν => (phiT (k5Spins (fun e => EPRL.eprlN γ (edgeSpins J e)) a)
        (k5Spins (fun e => EPRL.eprlM γ (edgeSpins J e)) a)
        (fourJT (k5Spins (edgeSpins J) a 0) (k5Spins (edgeSpins J) a 1) (k5Spins (edgeSpins J) a 2)
          (k5Spins (edgeSpins J) a 3) y) μ ν : ℂ))).symm.trans ?_
    congr 1
    funext a μ ν
    obtain ⟨k0, k1, k2, k3⟩ := k5Spins_edgeSpins J hJ a
    rw [k0, k1, k2, k3, ← sum_nodeT_phiT J hJ a (z a)]
    push_cast
    rfl
  · simp only [hA, ↓reduceIte, mul_zero, sum_const_zero]

end Lightlike.SpinFoam.EPRLStateSum
