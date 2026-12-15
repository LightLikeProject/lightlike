import Lightlike.SpinFoam.EPRLStateSum.VertexProjector
import Lightlike.SpinFoam.EPRLStateSum.RelabelAmplitude

/-!
# The EPRL state sum as a network of EPRL images, for `|γ| ≤ 1`

For `|γ| ≤ 1` the sorted-basis vertex `vertexI γ` of a 4-simplex is a Spin(4) network: every edge `ab` of the
4-simplex carries a pair of projections `(m⁺, m⁻)` of the self-dual and anti-self-dual spins `(eprlN γ J, eprlM γ J)`
with the invariant forms `ε ⊗ ε`, and every node carries the EPRL image `Φ(ι_k)` of its sorted intertwiner, read in the
sorted order of its legs (`nodeΦ`, `vertexI_eq_network`). On a complex, the sum over the tetrahedron labels turns the
product of the vertices into one network `ZnetG` with a kernel `Σ_k Φ(ι_k) ⊗ Φ(ι_k)` on every tetrahedron, and
`amplitudeI γ` is the sum over the colourings of the face amplitudes times this network (`amplitudeI_eq_sum_ZnetG`), on
the colourings whose triangle spins are EPRL-admissible. This is the `γ`-analogue of `Znet` (`tetSum_network`).
-/

open Finset Lightlike.FourD Lightlike.Recoupling Lightlike.SpinFoam Lightlike.Spin4

namespace Lightlike.SpinFoam.EPRLStateSum

/-! ## The legs of `K₅` in the sorted order -/

/-- The cyclic leg `cycPerm a l` of the node `a` of `K₅` reads the edge to `a.succAbove l`. -/
lemma k5Legs_cycPerm (μ : Fin 10 → ℤ) (a : Fin 5) (l : Fin 4) :
    k5Legs μ a (cycPerm a l) = legProj μ a (a.succAbove l) := by
  fin_cases a <;> fin_cases l <;> rfl

/-- The edge spins of `K₅` in the order of `epair` are those in the order of `epr`. -/
lemma edgeSpins_eq_jE (J : Fin 5 → Fin 5 → ℕ) : edgeSpins J = jE J := by
  funext e
  fin_cases e <;> rfl

/-- The cyclic leg `cycPerm a l` of the node `a` of `K₅` has the spin of the edge to `a.succAbove l`. -/
lemma k5Spins_cycPerm (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p) (a : Fin 5) (l : Fin 4) :
    k5Spins (jE J) a (cycPerm a l) = J a (a.succAbove l) := by
  fin_cases a <;> fin_cases l <;> first | rfl | exact hJ _ _

/-! ## The vertex as a network of EPRL images -/

/-- The self-dual spins `eprlN γ J` of the edges of a 4-simplex. -/
noncomputable def jN (γ : ℝ) (J : Fin 5 → Fin 5 → ℕ) : Fin 5 → Fin 5 → ℕ := fun a b => EPRL.eprlN γ (J a b)

/-- The anti-self-dual spins `eprlM γ J` of the edges of a 4-simplex. -/
noncomputable def jM (γ : ℝ) (J : Fin 5 → Fin 5 → ℕ) : Fin 5 → Fin 5 → ℕ := fun a b => EPRL.eprlM γ (J a b)

/-- The projections of the ten edges of a 4-simplex with spins `J`: `|m_e| ≤ J_e`. -/
def edgeBox (J : Fin 5 → Fin 5 → ℕ) : Finset (Fin 10 → ℤ) :=
  Fintype.piFinset fun e => Icc (-(jE J e : ℤ)) (jE J e)

/-- **The node factor of the EPRL network**: the EPRL image `Φ(ι_k)` of the intertwiner of the node `a` with the label
`k`, read at the self-dual and anti-self-dual projections `p = (m⁺, m⁻)` of its legs, all in the sorted leg order. -/
noncomputable def nodeΦ (γ : ℝ) (J : Fin 5 → Fin 5 → ℕ) (a : Fin 5) (k : ℕ)
    (p : (Fin 10 → ℤ) × (Fin 10 → ℤ)) : ℝ :=
  phiT (fun l => jN γ J a (a.succAbove l)) (fun l => jM γ J a (a.succAbove l))
    (fourJT (J a (a.succAbove 0)) (J a (a.succAbove 1)) (J a (a.succAbove 2)) (J a (a.succAbove 3)) k)
    (fun l => legProj p.1 a (a.succAbove l)) (fun l => legProj p.2 a (a.succAbove l))

lemma jN_symm {γ : ℝ} {J : Fin 5 → Fin 5 → ℕ} (hJ : ∀ p q, J p q = J q p) (p q : Fin 5) :
    jN γ J p q = jN γ J q p := by
  unfold jN; rw [hJ]

lemma jM_symm {γ : ℝ} {J : Fin 5 → Fin 5 → ℕ} (hJ : ∀ p q, J p q = J q p) (p q : Fin 5) :
    jM γ J p q = jM γ J q p := by
  unfold jM; rw [hJ]

open scoped Classical in
/-- **The sorted-basis EPRL vertex as a network, `|γ| ≤ 1`**: the positional vertex summed against `nodeT` is the sum
over the pairs of edge projections of the edge forms times the product of the five node factors `nodeΦ`. -/
theorem sum_nodeT_simpEL_eq_network (γ : ℝ) (hγ : |γ| ≤ 1) (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p)
    (z : Fin 5 → ℕ) :
    ∑ x ∈ Fintype.piFinset (posBox J), (∏ a, (nodeT J a (z a) (x a) : ℂ)) * simpEL γ (edgeSpins J) x =
      if ∀ e, EPRLAdmissible γ (jE J e) then
        ((∑ p ∈ edgeBox (jN γ J) ×ˢ edgeBox (jM γ J),
          edgeW (jN γ J) p.1 * edgeW (jM γ J) p.2 * ∏ a, nodeΦ γ J a (z a) p : ℝ) : ℂ)
      else 0 := by
  rw [sum_nodeT_simpEL γ hγ J hJ z]
  have hn : (fun e => EPRL.eprlN γ (edgeSpins J e)) = jE (jN γ J) := by
    funext e; rw [edgeSpins_eq_jE]; rfl
  have hm : (fun e => EPRL.eprlM γ (edgeSpins J e)) = jE (jM γ J) := by
    funext e; rw [edgeSpins_eq_jE]; rfl
  rw [hn, hm, edgeSpins_eq_jE]
  split_ifs with hA
  · unfold k5Contract4
    rw [sum_product, Complex.ofReal_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun ν _ => ?_
    unfold edgeW
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun a _ => ?_)
    have h1 : k5Spins (jE (jN γ J)) a ∘ cycPerm a = fun l => jN γ J a (a.succAbove l) :=
      funext fun l => k5Spins_cycPerm _ (jN_symm hJ) a l
    have h2 : k5Spins (jE (jM γ J)) a ∘ cycPerm a = fun l => jM γ J a (a.succAbove l) :=
      funext fun l => k5Spins_cycPerm _ (jM_symm hJ) a l
    have h3 : k5Legs μ a ∘ cycPerm a = fun l => legProj μ a (a.succAbove l) :=
      funext fun l => k5Legs_cycPerm μ a l
    have h4 : k5Legs ν a ∘ cycPerm a = fun l => legProj ν a (a.succAbove l) :=
      funext fun l => k5Legs_cycPerm ν a l
    rw [h1, h2, h3, h4]
    rfl
  · rfl

/-! ## The network of a complex -/

section Complex

variable {V : Type*} [LinearOrder V] (γ : ℝ) (K : Complex4 V) (col : Finset V → ℕ)

/-- The node factor of the node `x` of `K`: `nodeΦ` of its 4-simplex at its position. -/
noncomputable def nodeG (x : K.simps × Fin 5) (k : ℕ) (p : (Fin 10 → ℤ) × (Fin 10 → ℤ)) : ℝ :=
  nodeΦ γ (complexJ K col x.1) x.2 k p

/-- The pairs of edge projections of the 4-simplex `s`, for the self-dual and the anti-self-dual spins. -/
noncomputable def pairBox (s : K.simps) : Finset ((Fin 10 → ℤ) × (Fin 10 → ℤ)) :=
  edgeBox (jN γ (complexJ K col s)) ×ˢ edgeBox (jM γ (complexJ K col s))

/-- The edge forms `ε ⊗ ε` of the ten edges of the 4-simplex `s`. -/
noncomputable def edgeG (s : K.simps) (p : (Fin 10 → ℤ) × (Fin 10 → ℤ)) : ℝ :=
  edgeW (jN γ (complexJ K col s)) p.1 * edgeW (jM γ (complexJ K col s)) p.2

/-- The summand of the EPRL network of a complex, for the pairs of edge projections `M s` of its 4-simplices. -/
noncomputable def netTermG (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) : ℝ :=
  (∏ s : K.simps, edgeG γ K col s (M s)) *
    ∏ t : K.tets, ∑ k ∈ tetBoxI K col t, ∏ x ∈ fiberOf K t, nodeG γ K col x k (M x.1)

/-- **The EPRL network of a complex**: the sum of `netTermG` over the pairs of edge projections. -/
noncomputable def ZnetG : ℝ :=
  ∑ M ∈ Fintype.piFinset (pairBox γ K col), netTermG γ K col M

/-- The colouring `col` gives every triangle of every 4-simplex an EPRL-admissible spin. -/
def AdmCol : Prop :=
  ∀ (s : K.simps) (e : Fin 10), EPRLAdmissible γ (jE (complexJ K col s) e)

open scoped Classical in
/-- **The sorted-basis vertex of a 4-simplex of `K` as a network**, for `|γ| ≤ 1`. -/
theorem vertexI_eq_network (hγ : |γ| ≤ 1) (i : K.tets → ℕ) (s : K.simps) :
    vertexI γ K col i s =
      if ∀ e, EPRLAdmissible γ (jE (complexJ K col s) e) then
        ((∑ p ∈ pairBox γ K col s, edgeG γ K col s p * ∏ a, nodeG γ K col (s, a) (i (incTet K (s, a))) p : ℝ) : ℂ)
      else 0 := by
  unfold vertexI
  exact sum_nodeT_simpEL_eq_network γ hγ _ (simplexJ_symm s.1 (K.card_eq _ s.2) col) _

/-- **The tetrahedron-label sum of the vertex networks is the network of the complex.** -/
theorem sum_prod_vertex_eq_ZnetG :
    ∑ i ∈ Fintype.piFinset (tetBoxI K col), ∏ s : K.simps,
        ∑ p ∈ pairBox γ K col s, edgeG γ K col s p * ∏ a, nodeG γ K col (s, a) (i (incTet K (s, a))) p =
      ZnetG γ K col := by
  classical
  have h1 : ∀ i : K.tets → ℕ, ∏ s : K.simps,
      ∑ p ∈ pairBox γ K col s, edgeG γ K col s p * ∏ a, nodeG γ K col (s, a) (i (incTet K (s, a))) p =
      ∑ M ∈ Fintype.piFinset (pairBox γ K col), ∏ s : K.simps,
        (edgeG γ K col s (M s) * ∏ a, nodeG γ K col (s, a) (i (incTet K (s, a))) (M s)) := fun i =>
    Finset.prod_univ_sum (t := pairBox γ K col)
      (f := fun s p => edgeG γ K col s p * ∏ a, nodeG γ K col (s, a) (i (incTet K (s, a))) p)
  simp_rw [h1]
  rw [Finset.sum_comm]
  unfold ZnetG
  refine Finset.sum_congr rfl fun M _ => ?_
  have h2 : ∀ i : K.tets → ℕ, ∏ s : K.simps,
      (edgeG γ K col s (M s) * ∏ a, nodeG γ K col (s, a) (i (incTet K (s, a))) (M s)) =
      (∏ s : K.simps, edgeG γ K col s (M s)) * ∏ x : K.simps × Fin 5, nodeG γ K col x (i (incTet K x)) (M x.1) := by
    intro i
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
  simp_rw [h2]
  rw [← Finset.mul_sum, sum_prod_fibre (incTet K) (tetBoxI K col) (fun x k => nodeG γ K col x k (M x.1))]
  rfl

open scoped Classical in
/-- **The EPRL state sum as a sum of networks, `|γ| ≤ 1`**: the sum over the colourings of the face amplitudes times
the network `ZnetG`, on the colourings with EPRL-admissible spins. -/
theorem amplitudeI_eq_sum_ZnetG (hγ : |γ| ≤ 1) (cut : Finset V → ℕ) :
    amplitudeI γ K cut =
      ∑ c ∈ K.tris.pi (fun f => range (cut f + 1)),
        (∏ f ∈ K.tris, (EPRL.faceAmp γ (Lightlike.PR.extS K.tris c f) : ℂ)) *
          if AdmCol γ K (Lightlike.PR.extS K.tris c) then (ZnetG γ K (Lightlike.PR.extS K.tris c) : ℂ) else 0 := by
  unfold amplitudeI
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [EPRL.edgeAmp, Nat.cast_one, Finset.prod_const_one, mul_one]
  congr 1
  simp only [vertexI_eq_network γ K _ hγ, Fintype.prod_ite_zero]
  unfold AdmCol
  split_ifs with h
  · rw [← sum_prod_vertex_eq_ZnetG, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_prod]
  · simp

end Complex

end Lightlike.SpinFoam.EPRLStateSum
