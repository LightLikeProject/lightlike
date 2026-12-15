import Lightlike.SpinFoam.EPRLStateSum.PairedNetwork

/-!
# The EPRL state sum does not depend on the vertex order, for every Immirzi parameter

`amplitudeI γ K cut` is defined with the vertices of each 4-simplex in increasing order and the tetrahedron labels in the
sorted channel of each tetrahedron. For `|γ| ≤ 1`, a relabelling `σ` of the vertices of a closed 4-complex does not
change it (`amplitudeI_relabel`); at `γ = 1` this is `amplitudeI_one_relabel`.

The range `|γ| ≤ 1` contains the Euclidean range `0 < γ < 1` of the EPRL model. There the SU(2) spins of the legs of a
node are the triangle spins, `eprlN γ J + eprlM γ J = J` for EPRL-admissible `J`, so the change from the sorted to the
positional tetrahedron label (`nodeT`, a recoupling matrix of the spins `J`) is a change of basis of the invariant
tensors on which the EPRL map acts. `|γ| > 1` is excluded because the leg spins become `|γ| J` (not proven false
here); the EPRL vertex for `γ > 1` uses the lowest component of the EPRL map instead
(`Lightlike/Asymptotics/EPRL/EprlHighMap.lean`), which `amplitudeI` does not.

Proof. `amplitudeI γ` is a sum over the admissible colourings of the face amplitudes times a Spin(4) network `ZnetG`
(`amplitudeI_eq_sum_ZnetG`): pairs of self-dual and anti-self-dual projections on the links, and on every tetrahedron the
kernel `Σ_k Φ(ι_k) ⊗ Φ(ι_k)` of the EPRL images of its intertwiners. A relabelling permutes the legs of every node, which
leaves the kernel unchanged (`kernelG_relabel`, from `kernel_perm`), and reverses the links of the inverted pairs of
vertices, which multiplies the network by `(-1)^(n + m) = (-1)^J` per reversed link (`netTermG_relabel`). The total sign
is even on a closed complex (`invSum_total_even`, as at `γ = 1`), and a colouring with an odd tetrahedron has no network
(`ZnetG_eq_zero`).
-/

open Finset Lightlike.FourD Lightlike.Recoupling Lightlike.SpinFoam Lightlike.Spin4

namespace Lightlike.SpinFoam.EPRLStateSum

/-! ## Vanishing of the node factors -/

/-- The projector onto the intertwiners vanishes at a non-admissible projection of a leg. -/
lemma projN_eq_zero (j : Fin 4 → ℕ) (μ μ' : Fin 4 → ℤ) (l : Fin 4) (h : ¬ AdmProj (j l) (μ l)) :
    projN j μ μ' = 0 := by
  unfold projN
  refine sum_eq_zero fun x _ => ?_
  have hI := isInv_fourJT (j 0) (j 1) (j 2) (j 3) x
  rw [hI.eq_zero (i := l) (by fin_cases l <;> simpa using h), zero_mul]

/-- The EPRL image vanishes at a non-admissible self-dual projection of a leg. -/
lemma phiT_eq_zero_left (n m : Fin 4 → ℕ) (T : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4 → ℤ) (l : Fin 4)
    (h : ¬ AdmProj (n l) (μ l)) : phiT n m T μ ν = 0 := by
  unfold phiT
  simp [projN_eq_zero n μ _ l h]

/-- The EPRL image vanishes at a non-admissible anti-self-dual projection of a leg. -/
lemma phiT_eq_zero_right (n m : Fin 4 → ℕ) (T : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4 → ℤ) (l : Fin 4)
    (h : ¬ AdmProj (m l) (ν l)) : phiT n m T μ ν = 0 := by
  unfold phiT
  simp [projN_eq_zero m ν _ l h]

/-- An intertwiner of four legs is zero unless the sum of its spins is even. -/
lemma fourJT_ne_zero_even (j : Fin 4 → ℕ) (k : ℕ) (M : Fin 4 → ℤ) (h : fourJT (j 0) (j 1) (j 2) (j 3) k M ≠ 0) :
    Even (∑ i, j i) := by
  have hI := isInv_fourJT (j 0) (j 1) (j 2) (j 3) k
  have hadm := hI.supp _ h
  have hw := hI.weight _ h
  have h0 := hadm 0
  have h1 := hadm 1
  have h2 := hadm 2
  have h3 := hadm 3
  simp only [AdmProj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true,
    ite_false] at hw
  rw [Fin.sum_univ_four, Nat.even_iff]
  omega

/-! ## The edges of a 4-simplex -/

/-- A property of the ten edge spins is a property of the spins of the pairs of distinct nodes. -/
lemma forall_jE_iff (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p) (P : ℕ → Prop) :
    (∀ e, P (jE J e)) ↔ ∀ p q, p ≠ q → P (J p q) := by
  constructor
  · intro h p q hpq
    rcases lt_or_gt_of_ne hpq with hl | hl
    · have := h (eidx p q)
      unfold jE at this
      rwa [epr_eidx p q hl] at this
    · have := h (eidx q p)
      unfold jE at this
      rw [epr_eidx q p hl] at this
      rwa [hJ]
  · intro h e
    exact h _ _ (ne_of_lt (epr_lt e))

/-- The inversion exponent only reads the spins of distinct nodes. -/
lemma invSum_congr (J J' : Fin 5 → Fin 5 → ℕ) (π : Equiv.Perm (Fin 5)) (h : ∀ p q, p ≠ q → J p q = J' p q) :
    invSum J π = invSum J' π := by
  unfold invSum
  refine sum_congr rfl fun e _ => ?_
  have hne : π (epr e).1 ≠ π (epr e).2 := fun h' => ne_of_lt (epr_lt e) (π.injective h')
  rw [h _ _ hne]

/-- The inversion exponent is additive in the spins. -/
lemma invSum_add (J J' : Fin 5 → Fin 5 → ℕ) (π : Equiv.Perm (Fin 5)) :
    invSum J π + invSum J' π = invSum (fun p q => J p q + J' p q) π := by
  unfold invSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The projections read after a relabelling `π` lie in the box of the relabelled spins. -/
lemma permProj_mem_edgeBox (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p) (π : Equiv.Perm (Fin 5))
    {m : Fin 10 → ℤ} (hm : m ∈ edgeBox J) : permProj π m ∈ edgeBox (fun a b => J (π a) (π b)) := by
  refine Fintype.mem_piFinset.2 fun e => ?_
  exact legProj_mem J hJ m hm (π (epr e).1) (π (epr e).2)

/-- The parity of the edge projections, from the parities read by the nodes. -/
lemma parity_of_reads (J : Fin 5 → Fin 5 → ℕ) (m : Fin 10 → ℤ)
    (h : ∀ (a : Fin 5) (i : Fin 4), ((J a (a.succAbove i) : ℤ) - legProj m a (a.succAbove i)) % 2 = 0) (e : Fin 10) :
    ((jE J e : ℤ) - m e) % 2 = 0 := by
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := (epr e).2) (y := (epr e).1) (ne_of_gt (epr_lt e))
  have := h (epr e).1 i
  rw [hi, legProj_epr] at this
  exact this

variable {V : Type*} [LinearOrder V]

section Network

variable (γ : ℝ) (K : Complex4 V) (σ : V ≃ V) (col : Finset V → ℕ)

lemma nodeG_eq (x : K.simps × Fin 5) (k : ℕ) (p : (Fin 10 → ℤ) × (Fin 10 → ℤ)) :
    nodeG γ K col x k p =
      phiT (fun l => EPRL.eprlN γ (legSpins K col x l)) (fun l => EPRL.eprlM γ (legSpins K col x l))
        (fourJT (legSpins K col x 0) (legSpins K col x 1) (legSpins K col x 2) (legSpins K col x 3) k)
        (legReads K x p.1) (legReads K x p.2) := rfl

/-- **The node factor of the relabelled node** is the old one with the legs permuted by `legPerm`. -/
lemma nodeG_theta (x : K.simps × Fin 5) (k : ℕ) (p : (Fin 10 → ℤ) × (Fin 10 → ℤ)) :
    nodeG γ (relabelComplex K σ) (relabelCol σ col) (theta K σ x) k
        (permProj (phi K σ x.1) p.1, permProj (phi K σ x.1) p.2) =
      phiT ((fun l => EPRL.eprlN γ (legSpins K col x l)) ∘ legPerm K σ x)
        ((fun l => EPRL.eprlM γ (legSpins K col x l)) ∘ legPerm K σ x)
        (fourJT (legSpins K col x (legPerm K σ x 0)) (legSpins K col x (legPerm K σ x 1))
          (legSpins K col x (legPerm K σ x 2)) (legSpins K col x (legPerm K σ x 3)) k)
        (legReads K x p.1 ∘ legPerm K σ x) (legReads K x p.2 ∘ legPerm K σ x) := by
  obtain ⟨s, a⟩ := x
  have hphi : phi K σ s ((phi K σ s).symm a) = a := Equiv.apply_symm_apply _ _
  have hJ : ∀ i : Fin 4, complexJ (relabelComplex K σ) (relabelCol σ col) (fwd K σ s) ((phi K σ s).symm a)
      (((phi K σ s).symm a).succAbove i) = legSpins K col (s, a) (legPerm K σ (s, a) i) := by
    intro i
    rw [complexJ_relabel K σ col s (fwd K σ s) rfl]
    show complexJ K col s (phi K σ s ((phi K σ s).symm a))
      (phi K σ s (((phi K σ s).symm a).succAbove i)) = _
    rw [hphi, phi_succAbove K σ (s, a) i]
    rfl
  have hR : ∀ (m : Fin 10 → ℤ) (i : Fin 4), legProj (permProj (phi K σ s) m) ((phi K σ s).symm a)
      (((phi K σ s).symm a).succAbove i) = legReads K (s, a) m (legPerm K σ (s, a) i) := by
    intro m i
    rw [legProj_permProj, hphi, phi_succAbove K σ (s, a) i]
    rfl
  unfold nodeG nodeΦ jN jM theta
  simp only [Function.comp_def, hJ, hR]

/-- **The kernel of a tetrahedron is unchanged by a relabelling**, for EPRL-admissible leg spins with `|γ| ≤ 1`. -/
theorem kernelG_relabel (x₁ x₂ : K.simps × Fin 5) (h : incTet K x₁ = incTet K x₂)
    (hnm : ∀ l, EPRL.eprlN γ (legSpins K col x₁ l) + EPRL.eprlM γ (legSpins K col x₁ l) = legSpins K col x₁ l)
    (p₁ p₂ : (Fin 10 → ℤ) × (Fin 10 → ℤ)) :
    ∑ k ∈ tetBoxI (relabelComplex K σ) (relabelCol σ col) (tetFwd K σ (incTet K x₁)),
        nodeG γ (relabelComplex K σ) (relabelCol σ col) (theta K σ x₁)
            k (permProj (phi K σ x₁.1) p₁.1, permProj (phi K σ x₁.1) p₁.2) *
          nodeG γ (relabelComplex K σ) (relabelCol σ col) (theta K σ x₂)
            k (permProj (phi K σ x₂.1) p₂.1, permProj (phi K σ x₂.1) p₂.2) =
      ∑ k ∈ tetBoxI K col (incTet K x₁), nodeG γ K col x₁ k p₁ * nodeG γ K col x₂ k p₂ := by
  rw [Finset.sum_congr rfl fun k _ => by
    rw [nodeG_theta γ K σ col x₁ k p₁, nodeG_theta γ K σ col x₂ k p₂]]
  simp only [nodeG_eq γ K col]
  have hj : legSpins K col x₂ = legSpins K col x₁ := by
    funext i; rw [legSpins_eq_tetLeg, legSpins_eq_tetLeg, h]
  have hp : legPerm K σ x₂ = legPerm K σ x₁ := (legPerm_eq K σ x₁ x₂ h).symm
  rw [hj, hp]
  have hbox : tetBoxI (relabelComplex K σ) (relabelCol σ col) (tetFwd K σ (incTet K x₁)) =
      range (legSpins K col x₁ (legPerm K σ x₁ 0) + legSpins K col x₁ (legPerm K σ x₁ 1) + 1) := by
    unfold tetBoxI
    rw [tetLeg_relabel, tetLeg_relabel, legSpins_eq_tetLeg, legSpins_eq_tetLeg]
    rfl
  have hbox' : tetBoxI K col (incTet K x₁) = range (legSpins K col x₁ 0 + legSpins K col x₁ 1 + 1) := by
    unfold tetBoxI
    rw [legSpins_eq_tetLeg, legSpins_eq_tetLeg]
  rw [hbox, hbox']
  have hk := kernel_perm (fun l => EPRL.eprlN γ (legSpins K col x₁ l)) (fun l => EPRL.eprlM γ (legSpins K col x₁ l))
    (legPerm K σ x₁) (legReads K x₁ p₁.1) (legReads K x₁ p₁.2) (legReads K x₂ p₂.1) (legReads K x₂ p₂.2)
  have hs : (fun l => EPRL.eprlN γ (legSpins K col x₁ l)) + (fun l => EPRL.eprlM γ (legSpins K col x₁ l)) =
      legSpins K col x₁ := funext hnm
  rw [hs] at hk
  exact hk

/-- Every leg of every node reads admissible self-dual and anti-self-dual projections. -/
def GoodG (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) : Prop :=
  ∀ (x : K.simps × Fin 5) (i : Fin 4), AdmProj (EPRL.eprlN γ (legSpins K col x i)) (legReads K x (M x.1).1 i) ∧
    AdmProj (EPRL.eprlM γ (legSpins K col x i)) (legReads K x (M x.1).2 i)

/-- The reparametrisation of the families of pairs of edge projections of `K` as families of `relabelComplex K σ`. -/
noncomputable def projRelabelG (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) :
    (relabelComplex K σ).simps → (Fin 10 → ℤ) × (Fin 10 → ℤ) :=
  fun s' => (permProj (phi K σ (bwd K σ s')) (M (bwd K σ s')).1, permProj (phi K σ (bwd K σ s')) (M (bwd K σ s')).2)

lemma projRelabelG_fwd (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) (s : K.simps) :
    projRelabelG K σ M (fwd K σ s) = (permProj (phi K σ s) (M s).1, permProj (phi K σ s) (M s).2) := by
  unfold projRelabelG
  simp only [bwd_fwd]

lemma jN_relabel (s : K.simps) :
    jN γ (complexJ (relabelComplex K σ) (relabelCol σ col) (fwd K σ s)) =
      fun a b => jN γ (complexJ K col s) (phi K σ s a) (phi K σ s b) := by
  funext a b
  unfold jN
  rw [complexJ_relabel K σ col s (fwd K σ s) rfl]
  rfl

lemma jM_relabel (s : K.simps) :
    jM γ (complexJ (relabelComplex K σ) (relabelCol σ col) (fwd K σ s)) =
      fun a b => jM γ (complexJ K col s) (phi K σ s a) (phi K σ s b) := by
  funext a b
  unfold jM
  rw [complexJ_relabel K σ col s (fwd K σ s) rfl]
  rfl

/-- **The edge forms of a relabelled 4-simplex**: `(-1)` to the inversion exponents of the two spins, on parity-valid
projections. -/
lemma edgeG_relabel (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) (hg : GoodG γ K col M) (s : K.simps) :
    edgeG γ (relabelComplex K σ) (relabelCol σ col) (fwd K σ s) (projRelabelG K σ M (fwd K σ s)) =
      (-1 : ℝ) ^ (invSum (jN γ (complexJ K col s)) (phi K σ s) + invSum (jM γ (complexJ K col s)) (phi K σ s)) *
        edgeG γ K col s (M s) := by
  have hJ : ∀ p q, complexJ K col s p q = complexJ K col s q p := simplexJ_symm s.1 (K.card_eq _ s.2) col
  have hp1 : ∀ e, ((jE (jN γ (complexJ K col s)) e : ℤ) - (M s).1 e) % 2 = 0 :=
    parity_of_reads (jN γ (complexJ K col s)) (M s).1 fun a i => (hg (s, a) i).1.2.2
  have hp2 : ∀ e, ((jE (jM γ (complexJ K col s)) e : ℤ) - (M s).2 e) % 2 = 0 :=
    parity_of_reads (jM γ (complexJ K col s)) (M s).2 fun a i => (hg (s, a) i).2.2.2
  rw [projRelabelG_fwd]
  unfold edgeG edgeW
  rw [jN_relabel, jM_relabel]
  dsimp only
  rw [edgeW_permProj _ (jN_symm hJ) _ _ hp1, edgeW_permProj _ (jM_symm hJ) _ _ hp2, pow_add]
  ring

/-- A node whose factor vanishes for every label kills the summand. -/
lemma netTermG_eq_zero_of_node (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) (x : K.simps × Fin 5)
    (h : ∀ k, nodeG γ K col x k (M x.1) = 0) : netTermG γ K col M = 0 := by
  unfold netTermG
  rw [mul_eq_zero]
  right
  refine Finset.prod_eq_zero (Finset.mem_univ (incTet K x)) ?_
  refine Finset.sum_eq_zero fun k _ => ?_
  exact Finset.prod_eq_zero (i := x) (by simp [fiberOf]) (h k)

/-- For `|γ| ≤ 1` the two labels of every leg of an admissibly coloured complex add up to its spin. -/
lemma legSpins_add (hγ : |γ| ≤ 1) (hA : AdmCol γ K col) (x : K.simps × Fin 5) (l : Fin 4) :
    EPRL.eprlN γ (legSpins K col x l) + EPRL.eprlM γ (legSpins K col x l) = legSpins K col x l :=
  eprlN_add_eprlM_of_abs_le hγ ((forall_jE_iff _ (simplexJ_symm x.1.1 (K.card_eq _ x.1.2) col) _).1 (hA x.1) x.2
    (x.2.succAbove l) (Fin.succAbove_ne x.2 l).symm)

/-- **The summand of the network of a relabelled complex**, `|γ| ≤ 1`: the old summand times `(-1)` to the
inversion exponents of the self-dual and the anti-self-dual spins. -/
theorem netTermG_relabel (hγ : |γ| ≤ 1) (hK : K.IsClosed4) (hA : AdmCol γ K col)
    (M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)) :
    netTermG γ (relabelComplex K σ) (relabelCol σ col) (projRelabelG K σ M) =
      (-1 : ℝ) ^ (∑ s : K.simps,
          (invSum (jN γ (complexJ K col s)) (phi K σ s) + invSum (jM γ (complexJ K col s)) (phi K σ s))) *
        netTermG γ K col M := by
  by_cases hg : GoodG γ K col M
  · unfold netTermG
    have hE : ∏ s' : (relabelComplex K σ).simps,
        edgeG γ (relabelComplex K σ) (relabelCol σ col) s' (projRelabelG K σ M s') =
        (-1 : ℝ) ^ (∑ s : K.simps,
          (invSum (jN γ (complexJ K col s)) (phi K σ s) + invSum (jM γ (complexJ K col s)) (phi K σ s))) *
          ∏ s : K.simps, edgeG γ K col s (M s) := by
      rw [← Equiv.prod_comp (fwdEquiv K σ)]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      exact edgeG_relabel γ K σ col M hg s
    have hN : ∏ t' : (relabelComplex K σ).tets, ∑ k ∈ tetBoxI (relabelComplex K σ) (relabelCol σ col) t',
        ∏ x' ∈ fiberOf (relabelComplex K σ) t',
          nodeG γ (relabelComplex K σ) (relabelCol σ col) x' k (projRelabelG K σ M x'.1) =
        ∏ t : K.tets, ∑ k ∈ tetBoxI K col t, ∏ x ∈ fiberOf K t, nodeG γ K col x k (M x.1) := by
      rw [← Equiv.prod_comp (tetEquiv K σ)]
      refine Finset.prod_congr rfl fun t _ => ?_
      show ∑ k ∈ tetBoxI (relabelComplex K σ) (relabelCol σ col) (tetFwd K σ t),
          ∏ x' ∈ fiberOf (relabelComplex K σ) (tetFwd K σ t),
            nodeG γ (relabelComplex K σ) (relabelCol σ col) x' k (projRelabelG K σ M x'.1) = _
      obtain ⟨x₁, x₂, hne, hfib⟩ := fiberOf_eq_pair K hK t
      have h1 : incTet K x₁ = t := by
        have : x₁ ∈ fiberOf K t := by rw [hfib]; simp
        simpa [fiberOf] using this
      have h2 : incTet K x₂ = t := by
        have : x₂ ∈ fiberOf K t := by rw [hfib]; simp
        simpa [fiberOf] using this
      have hne' : theta K σ x₁ ≠ theta K σ x₂ := fun h => hne (theta_injective K σ h)
      rw [fiberOf_tetFwd, hfib, Finset.image_insert, Finset.image_singleton]
      simp only [Finset.prod_pair hne', Finset.prod_pair hne]
      have := kernelG_relabel γ K σ col x₁ x₂ (h1.trans h2.symm) (legSpins_add γ K col hγ hA x₁) (M x₁.1) (M x₂.1)
      rw [h1] at this
      subst h1
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      show nodeG γ (relabelComplex K σ) (relabelCol σ col) (theta K σ x₁) k (projRelabelG K σ M (fwd K σ x₁.1)) *
          nodeG γ (relabelComplex K σ) (relabelCol σ col) (theta K σ x₂) k (projRelabelG K σ M (fwd K σ x₂.1)) = _
      rw [projRelabelG_fwd, projRelabelG_fwd]
    rw [hE, hN]
    ring
  · obtain ⟨x, i, hbad⟩ : ∃ (x : K.simps × Fin 5) (i : Fin 4),
        ¬ (AdmProj (EPRL.eprlN γ (legSpins K col x i)) (legReads K x (M x.1).1 i) ∧
          AdmProj (EPRL.eprlM γ (legSpins K col x i)) (legReads K x (M x.1).2 i)) := by
      by_contra h
      exact hg fun x i => by_contra fun h' => h ⟨x, i, h'⟩
    have hz : ∀ (n m : Fin 4 → ℕ) (T : (Fin 4 → ℤ) → ℝ), n = (fun l => EPRL.eprlN γ (legSpins K col x l)) →
        m = (fun l => EPRL.eprlM γ (legSpins K col x l)) →
        phiT n m T (legReads K x (M x.1).1) (legReads K x (M x.1).2) = 0 := by
      rintro n m T rfl rfl
      by_cases h1 : AdmProj (EPRL.eprlN γ (legSpins K col x i)) (legReads K x (M x.1).1 i)
      · exact phiT_eq_zero_right _ _ T _ _ i fun h2 => hbad ⟨h1, h2⟩
      · exact phiT_eq_zero_left _ _ T _ _ i h1
    have h0 : netTermG γ K col M = 0 :=
      netTermG_eq_zero_of_node γ K col M x fun k => by rw [nodeG_eq]; exact hz _ _ _ rfl rfl
    have h1 : netTermG γ (relabelComplex K σ) (relabelCol σ col) (projRelabelG K σ M) = 0 := by
      refine netTermG_eq_zero_of_node _ _ _ _ (theta K σ x) fun k => ?_
      show nodeG γ (relabelComplex K σ) (relabelCol σ col) (theta K σ x) k (projRelabelG K σ M (fwd K σ x.1)) = 0
      rw [projRelabelG_fwd, nodeG_theta, phiT_perm]
      exact hz _ _ _ rfl rfl
    rw [h0, h1, mul_zero]

lemma projRelabelG_mem {M : K.simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)} (hM : M ∈ Fintype.piFinset (pairBox γ K col)) :
    projRelabelG K σ M ∈ Fintype.piFinset (pairBox γ (relabelComplex K σ) (relabelCol σ col)) := by
  refine Fintype.mem_piFinset.2 fun s' => ?_
  obtain ⟨s, rfl⟩ : ∃ s, s' = fwd K σ s := ⟨bwd K σ s', (fwd_bwd K σ s').symm⟩
  have hJ := simplexJ_symm s.1 (K.card_eq _ s.2) col
  have hMs := mem_product.1 (Fintype.mem_piFinset.1 hM s)
  rw [projRelabelG_fwd]
  unfold pairBox
  rw [jN_relabel, jM_relabel, mem_product]
  exact ⟨permProj_mem_edgeBox _ (jN_symm hJ) _ hMs.1, permProj_mem_edgeBox _ (jM_symm hJ) _ hMs.2⟩

lemma projRelabelG_symm_mem {M' : (relabelComplex K σ).simps → (Fin 10 → ℤ) × (Fin 10 → ℤ)}
    (hM : M' ∈ Fintype.piFinset (pairBox γ (relabelComplex K σ) (relabelCol σ col))) :
    (fun s : K.simps => (permProj (phi K σ s).symm (M' (fwd K σ s)).1, permProj (phi K σ s).symm (M' (fwd K σ s)).2)) ∈
      Fintype.piFinset (pairBox γ K col) := by
  refine Fintype.mem_piFinset.2 fun s => ?_
  have hJ := simplexJ_symm s.1 (K.card_eq _ s.2) col
  have hMs := Fintype.mem_piFinset.1 hM (fwd K σ s)
  unfold pairBox at hMs ⊢
  rw [jN_relabel, jM_relabel, mem_product] at hMs
  have h1 := permProj_mem_edgeBox _ (fun p q => jN_symm hJ _ _) (phi K σ s).symm hMs.1
  have h2 := permProj_mem_edgeBox _ (fun p q => jM_symm hJ _ _) (phi K σ s).symm hMs.2
  simp only [Equiv.apply_symm_apply] at h1 h2
  exact mem_product.2 ⟨h1, h2⟩

/-- **The network of a relabelled closed complex**, `|γ| ≤ 1`: the sign `(-1)^(inversion exponents)` times the network
of `K`. -/
theorem ZnetG_relabel (hγ : |γ| ≤ 1) (hK : K.IsClosed4) (hA : AdmCol γ K col) :
    ZnetG γ (relabelComplex K σ) (relabelCol σ col) =
      (-1 : ℝ) ^ (∑ s : K.simps,
          (invSum (jN γ (complexJ K col s)) (phi K σ s) + invSum (jM γ (complexJ K col s)) (phi K σ s))) *
        ZnetG γ K col := by
  unfold ZnetG
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun M' s => (permProj (phi K σ s).symm (M' (fwd K σ s)).1,
      permProj (phi K σ s).symm (M' (fwd K σ s)).2)) (projRelabelG K σ) ?_ ?_ ?_ ?_ ?_
  · intro M' hM'
    exact projRelabelG_symm_mem γ K σ col hM'
  · intro M hM
    exact projRelabelG_mem γ K σ col hM
  · intro M' _
    funext s'
    obtain ⟨s, rfl⟩ : ∃ s, s' = fwd K σ s := ⟨bwd K σ s', (fwd_bwd K σ s').symm⟩
    rw [projRelabelG_fwd]
    simp only [permProj_permProj_symm]
  · intro M _
    funext s
    simp only [projRelabelG_fwd, permProj_symm_permProj]
  · intro M' _
    have h := netTermG_relabel γ K σ col hγ hK hA (fun s => (permProj (phi K σ s).symm (M' (fwd K σ s)).1,
      permProj (phi K σ s).symm (M' (fwd K σ s)).2))
    have hM'eq : projRelabelG K σ (fun s => (permProj (phi K σ s).symm (M' (fwd K σ s)).1,
        permProj (phi K σ s).symm (M' (fwd K σ s)).2)) = M' := by
      funext s'
      obtain ⟨s, rfl⟩ : ∃ s, s' = fwd K σ s := ⟨bwd K σ s', (fwd_bwd K σ s').symm⟩
      rw [projRelabelG_fwd]
      simp only [permProj_permProj_symm]
    rw [hM'eq] at h
    exact h

/-- **A colouring whose tetrahedron sums are not all even has no EPRL network.** -/
theorem ZnetG_eq_zero (hK : K.IsClosed4) (hp : ¬ TetPar K col) : ZnetG γ K col = 0 := by
  unfold TetPar at hp
  simp only [not_forall, exists_prop] at hp
  obtain ⟨g, hg, hodd⟩ := hp
  obtain ⟨x₁, x₂, hne, hfib⟩ := fiberOf_eq_pair K hK ⟨g, hg⟩
  have h1 : incTet K x₁ = ⟨g, hg⟩ := by
    have : x₁ ∈ fiberOf K ⟨g, hg⟩ := by rw [hfib]; simp
    simpa [fiberOf] using this
  unfold ZnetG
  refine Finset.sum_eq_zero fun M _ => netTermG_eq_zero_of_node γ K col M x₁ fun k => ?_
  rw [nodeG_eq]
  have h0 : fourJT (legSpins K col x₁ 0) (legSpins K col x₁ 1) (legSpins K col x₁ 2) (legSpins K col x₁ 3) k =
      fun _ => 0 := by
    funext N
    by_contra hne'
    have := fourJT_ne_zero_even (legSpins K col x₁) k N hne'
    rw [sum_legSpins, h1] at this
    exact hodd this
  rw [h0, phiT_zero]

/-- On an admissibly coloured complex, the inversion exponents of the two labels add up to that of the spins. -/
lemma sum_invSum_jN_jM (hγ : |γ| ≤ 1) (hA : AdmCol γ K col) :
    ∑ s : K.simps, (invSum (jN γ (complexJ K col s)) (phi K σ s) + invSum (jM γ (complexJ K col s)) (phi K σ s)) =
      ∑ s : K.simps, invSum (complexJ K col s) (phi K σ s) := by
  refine sum_congr rfl fun s _ => ?_
  rw [invSum_add]
  exact invSum_congr _ _ _ fun p q hpq =>
    eprlN_add_eprlM_of_abs_le hγ ((forall_jE_iff _ (simplexJ_symm s.1 (K.card_eq _ s.2) col) _).1 (hA s) p q hpq)

/-- **The EPRL network is invariant under a relabelling of the vertices**, `|γ| ≤ 1`. -/
theorem ZnetG_relabel_eq (hγ : |γ| ≤ 1) (hK : K.IsClosed4) (hA : AdmCol γ K col) :
    ZnetG γ (relabelComplex K σ) (relabelCol σ col) = ZnetG γ K col := by
  rw [ZnetG_relabel γ K σ col hγ hK hA, sum_invSum_jN_jM γ K σ col hγ hA]
  by_cases hp : TetPar K col
  · rw [(invSum_total_even K σ hK col hp).neg_one_pow, one_mul]
  · rw [ZnetG_eq_zero γ K col hK hp, mul_zero]

/-- The admissibility of a colouring is carried by the relabelling. -/
lemma admCol_relabel : AdmCol γ (relabelComplex K σ) (relabelCol σ col) ↔ AdmCol γ K col := by
  have hJ : ∀ s : K.simps, ∀ p q, complexJ K col s p q = complexJ K col s q p :=
    fun s => simplexJ_symm s.1 (K.card_eq _ s.2) col
  have hJ' : ∀ s' : (relabelComplex K σ).simps, ∀ p q,
      complexJ (relabelComplex K σ) (relabelCol σ col) s' p q =
        complexJ (relabelComplex K σ) (relabelCol σ col) s' q p :=
    fun s' => simplexJ_symm s'.1 ((relabelComplex K σ).card_eq _ s'.2) _
  unfold AdmCol
  constructor
  · intro h s
    rw [forall_jE_iff _ (hJ s)]
    intro p q hpq
    have := (forall_jE_iff _ (hJ' (fwd K σ s)) _).1 (h (fwd K σ s)) ((phi K σ s).symm p) ((phi K σ s).symm q)
      ((phi K σ s).symm.injective.ne hpq)
    rw [complexJ_relabel K σ col s (fwd K σ s) rfl] at this
    change EPRLAdmissible γ (complexJ K col s (phi K σ s ((phi K σ s).symm p)) (phi K σ s ((phi K σ s).symm q)))
      at this
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · intro h s'
    obtain ⟨s, rfl⟩ : ∃ s, s' = fwd K σ s := ⟨bwd K σ s', (fwd_bwd K σ s').symm⟩
    rw [forall_jE_iff _ (hJ' _)]
    intro p q hpq
    rw [complexJ_relabel K σ col s (fwd K σ s) rfl]
    exact (forall_jE_iff _ (hJ s) _).1 (h s) _ _ ((phi K σ s).injective.ne hpq)

/-- The face amplitudes are carried by the relabelling. -/
lemma faceProd_relabel_γ :
    ∏ f' ∈ (relabelComplex K σ).tris, (EPRL.faceAmp γ (relabelCol σ col f') : ℂ) =
      ∏ f ∈ K.tris, (EPRL.faceAmp γ (col f) : ℂ) := by
  rw [tris_relabel, Finset.prod_image (fun a _ b _ h => Finset.map_injective σ.toEmbedding h)]
  refine Finset.prod_congr rfl fun f _ => ?_
  unfold relabelCol
  rw [map_map_symm]

end Network

/-- **The EPRL state sum is independent of the order of the vertices, for every Immirzi parameter `|γ| ≤ 1`.** For a
closed 4-complex `K`, every relabelling `σ` of its vertices and every cutoff `cut` on the triangles, the amplitude of the
relabelled complex with the relabelled cutoff equals the amplitude of `K`. -/
theorem amplitudeI_relabel (γ : ℝ) (hγ : |γ| ≤ 1) (K : Complex4 V) (σ : V ≃ V) (hK : K.IsClosed4) (cut : Finset V → ℕ) :
    amplitudeI γ (relabelComplex K σ) (fun f => cut (f.map σ.symm.toEmbedding)) = amplitudeI γ K cut := by
  classical
  rw [amplitudeI_eq_sum_ZnetG γ _ hγ, amplitudeI_eq_sum_ZnetG γ K hγ]
  refine sum_colourings_relabel K σ cut
    (fun col => (∏ f ∈ K.tris, (EPRL.faceAmp γ (col f) : ℂ)) * if AdmCol γ K col then (ZnetG γ K col : ℂ) else 0)
    (fun col => (∏ f ∈ (relabelComplex K σ).tris, (EPRL.faceAmp γ (col f) : ℂ)) *
      if AdmCol γ (relabelComplex K σ) col then (ZnetG γ (relabelComplex K σ) col : ℂ) else 0) fun col => ?_
  simp only [faceProd_relabel_γ γ K σ col]
  by_cases h : AdmCol γ K col
  · simp only [h, (admCol_relabel γ K σ col).2 h, ↓reduceIte, ZnetG_relabel_eq γ K σ col hγ hK h]
  · simp only [h, mt (admCol_relabel γ K σ col).1 h, ↓reduceIte]

/-- **Non-vacuity of `amplitudeI_relabel`**: its hypotheses hold for `γ = 1/2` on the boundary of the 5-simplex, with
the transposition of two vertices and the cutoff `1` on every triangle. -/
theorem amplitudeI_relabel_sphere :
    amplitudeI (1 / 2) (relabelComplex (Complex4.sphere (Finset.univ : Finset (Fin 6))) (Equiv.swap 0 1)) (fun _ => 1) =
      amplitudeI (1 / 2) (Complex4.sphere (Finset.univ : Finset (Fin 6))) (fun _ => 1) :=
  amplitudeI_relabel (1 / 2) (by rw [abs_of_pos (by norm_num)]; norm_num) _ _ (Complex4.isClosed4_sphere (by simp))
    (fun _ => 1)

end Lightlike.SpinFoam.EPRLStateSum
