import Lightlike.Canonical.SpinNetworkCompact.Gauge

/-!
# Spin networks for a compact group: invariance and the gauge average of a product coefficient

The gauge action on the product coefficients is a double sum over the matrix indices (`gauge_phiLp`); spin
networks are gauge invariant (`spinNetwork_mem_gaugeInv`); and the gauge average of a product coefficient is the
spin network of the averaged vertex tensors (`gaugeAvg_phiLp`), which are intertwiners (`isVertexInt_avgInt`).
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [IsProbabilityMeasure μ]

variable {V E : Type} [Fintype E] (src tgt : E → V) [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The matrix entry `π(g)_{ab}` of the class representative, with the group element first. -/
def entry (π : IrrClass G) (g : G) (a b : (rep π).ι) : ℂ := coeff π a b g

/-- The product coefficient as a continuous function. -/
def phiC (n : E → IrrClass G) (i j : Idx n) : C(E → G, ℂ) := ⟨phi n i j, continuous_phi n i j⟩

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
lemma integrable_of_continuous' {f : G → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- One edge: `phiEdge π i j (a b c⁻¹)` expanded through multiplicativity. -/
lemma phiEdge_mul (π : IrrClass G) (i j : (rep π).ι) (a b c : G) :
    phiEdge π i j (a * b * c⁻¹) =
      ∑ q : (rep π).ι × (rep π).ι, (entry π a i q.1 * entry π c⁻¹ q.2 j) * phiEdge π q.1 q.2 b := by
  have key : coeff π i j (a * b * c⁻¹) =
      ∑ q : (rep π).ι × (rep π).ι, entry π a i q.1 * coeff π q.1 q.2 b * entry π c⁻¹ q.2 j := by
    rw [Fintype.sum_prod_type]
    simp only [entry, coeff, (rep π).ρ.mat_mul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
  unfold phiEdge
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

omit [Fintype V] in
/-- A product of double sums is a double sum of products. -/
lemma prod_sum_sum {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Type} [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] (F : ∀ i, A i → B i → ℂ) :
    ∏ i, ∑ a, ∑ b, F i a b = ∑ k : (∀ i, A i), ∑ l : (∀ i, B i), ∏ i, F i (k i) (l i) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum]

omit [Fintype V] [DecidableEq V] in
/-- **The gauge action on the product coefficients**, as a double sum over the magnetic indices:
`gauge g φ_{ij} = Σ_{kl} (Π_e D(g_{src e})_{i_e k_e} D(g_{tgt e}⁻¹)_{l_e j_e}) φ_{kl}`. -/
lemma gauge_phiLp (g : V → G) (n : E → IrrClass G) (i j : Idx n) :
    gauge μ src tgt g (phiLp μ n i j) = ∑ k : Idx n, ∑ l : Idx n,
      (∏ e, entry (n e) (g (src e)) (i e) (k e) *
        entry (n e) (g (tgt e))⁻¹ (l e) (j e)) • phiLp μ n k l := by
  have hC : (phiC n i j).comp ⟨act src tgt g, continuous_act src tgt g⟩ = ∑ k : Idx n, ∑ l : Idx n,
      (∏ e, entry (n e) (g (src e)) (i e) (k e) *
        entry (n e) (g (tgt e))⁻¹ (l e) (j e)) • phiC n k l := by
    ext h
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiC]
    unfold phi act
    simp_rw [phiEdge_mul, Fintype.sum_prod_type]
    rw [prod_sum_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.prod_mul_distrib]
  change gauge μ src tgt g (ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ (phiC n i j)) = _
  rw [gauge_toLp, hC]
  simp only [map_sum, map_smul]
  rfl

/-- Index assignments of all edges are index assignments of the outgoing edges at every vertex. -/
def outEquiv (n : E → IrrClass G) : Idx n ≃ ∀ v, OutIdx src n v where
  toFun i := fun _ e => i e.1
  invFun K := fun e => K (src e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv K := by funext v e; obtain ⟨e, rfl⟩ := e; rfl

/-- Index assignments of all edges are index assignments of the incoming edges at every vertex. -/
def inEquiv (n : E → IrrClass G) : Idx n ≃ ∀ v, InIdx tgt n v where
  toFun i := fun _ e => i e.1
  invFun K := fun e => K (tgt e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv K := by funext v e; obtain ⟨e, rfl⟩ := e; rfl

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Summing a product over the vertices over all index assignments: the sum splits vertex by vertex. -/
lemma sum_sum_prod_vertex (n : E → IrrClass G) (F : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) :
    ∑ i : Idx n, ∑ j : Idx n, ∏ v, F v (fun e => i e.1) (fun e => j e.1) = ∏ v, ∑ a, ∑ b, F v a b := by
  rw [prod_sum_sum]
  rw [← (outEquiv src n).sum_comp]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [← (inEquiv tgt n).sum_comp]
  rfl

omit [DecidableEq E] in
/-- A product over the edges, regrouped by vertices. -/
lemma prod_edge_eq_prod_vertex (A B : E → ℂ) :
    ∏ e, (A e * B e) = ∏ v, ((∏ e : {e // src e = v}, A e) * ∏ e : {e // tgt e = v}, B e) := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_fiberwise src A,
    Fintype.prod_fiberwise tgt B]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The coefficient of a spin network after a gauge transformation, vertex by vertex. -/
lemma sum_vertexCoeff_mul (n : E → IrrClass G) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ)
    (hι : ∀ v, IsVertexInt src tgt n v (ι v)) (g : V → G) (k l : Idx n) :
    ∑ i : Idx n, ∑ j : Idx n, vertexCoeff src tgt n ι i j *
      ∏ e, (entry (n e) (g (src e)) (i e) (k e) * entry (n e) (g (tgt e))⁻¹ (l e) (j e)) =
      vertexCoeff src tgt n ι k l := by
  have hreg : ∀ i j : Idx n, vertexCoeff src tgt n ι i j *
      ∏ e, (entry (n e) (g (src e)) (i e) (k e) * entry (n e) (g (tgt e))⁻¹ (l e) (j e)) =
      ∏ v, (ι v (fun e => i e.1) (fun e => j e.1) *
        (∏ e : {e // src e = v}, entry (n e) (g v) (i e) (k e)) *
        ∏ e : {e // tgt e = v}, entry (n e) (g v)⁻¹ (l e) (j e)) := fun i j => by
    rw [prod_edge_eq_prod_vertex src tgt (fun e => entry (n e) (g (src e)) (i e) (k e))
      (fun e => entry (n e) (g (tgt e))⁻¹ (l e) (j e)), vertexCoeff, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h1 : ∏ e : {e // src e = v}, entry (n e) (g (src e)) (i e) (k e) =
        ∏ e : {e // src e = v}, entry (n e) (g v) (i e) (k e) :=
      Finset.prod_congr rfl fun e _ => by rw [e.2]
    have h2 : ∏ e : {e // tgt e = v}, entry (n e) (g (tgt e))⁻¹ (l e) (j e) =
        ∏ e : {e // tgt e = v}, entry (n e) (g v)⁻¹ (l e) (j e) :=
      Finset.prod_congr rfl fun e _ => by rw [e.2]
    rw [h1, h2]; ring
  simp_rw [hreg]
  rw [sum_sum_prod_vertex src tgt n (fun v a b => ι v a b *
    (∏ e : {e // src e = v}, entry (n e) (g v) (a e) (k e)) *
      ∏ e : {e // tgt e = v}, entry (n e) (g v)⁻¹ (l e) (b e))]
  exact Finset.prod_congr rfl fun v _ => hι v (g v) _ _

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Exchanging two pairs of sums. -/
lemma sum4_comm {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M] (X : α → α → β → β → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, X i j k l = ∑ k, ∑ l, ∑ i, ∑ j, X i j k l :=
  calc ∑ i, ∑ j, ∑ k, ∑ l, X i j k l = ∑ i, ∑ k, ∑ j, ∑ l, X i j k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, X i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, X i j k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, X i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Spin-network functions are gauge invariant.** -/
theorem spinNetwork_mem_gaugeInv (n : E → IrrClass G) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ)
    (hι : ∀ v, IsVertexInt src tgt n v (ι v)) : spinNetwork μ src tgt n ι ∈ gaugeInv μ src tgt := by
  intro g
  have hL : gauge μ src tgt g (spinNetwork μ src tgt n ι) = ∑ k : Idx n, ∑ l : Idx n,
      (∑ i : Idx n, ∑ j : Idx n, vertexCoeff src tgt n ι i j *
        ∏ e, (entry (n e) (g (src e)) (i e) (k e) *
          entry (n e) (g (tgt e))⁻¹ (l e) (j e))) • phiLp μ n k l := by
    unfold spinNetwork
    simp only [map_sum, map_smul, gauge_phiLp, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact sum4_comm _
  rw [hL]
  unfold spinNetwork
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [sum_vertexCoeff_mul src tgt n ι hι g k l]

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- `D(x y)_{ab} = Σ_c D(x)_{ac} D(y)_{cb}`. -/
lemma entry_mul (π : IrrClass G) (x y : G) (a b : (rep π).ι) :
    entry π (x * y) a b = ∑ c, entry π x a c * entry π y c b := by
  simp only [entry, coeff, (rep π).ρ.mat_mul, Matrix.mul_apply]

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_entry (π : IrrClass G) (a b : (rep π).ι) : Continuous fun x : G => entry π x a b :=
  (rep π).ρ.continuous_mat_apply a b

/-- The averaged vertex tensors: `w_v(a, b) = ∫ Π_{out} D(x)_{i_e a_e} Π_{in} D(x⁻¹)_{b_e j_e} dx`. -/
def avgInt (n : E → IrrClass G) (i j : Idx n) (v : V) (a : OutIdx src n v) (b : InIdx tgt n v) : ℂ :=
  ∫ x, (∏ e : {e // src e = v}, entry (n e) x (i e) (a e)) *
    ∏ e : {e // tgt e = v}, entry (n e) x⁻¹ (b e) (j e) ∂μ

omit [Fintype V] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The integrand of the averaged vertex tensors is continuous. -/
lemma continuous_vertexIntegrand (n : E → IrrClass G) (i j : Idx n) (v : V) (a : OutIdx src n v)
    (b : InIdx tgt n v) :
    Continuous fun x : G => (∏ e : {e // src e = v}, entry (n e) x (i e) (a e)) *
      ∏ e : {e // tgt e = v}, entry (n e) x⁻¹ (b e) (j e) :=
  (continuous_finsetProd _ fun _ _ => continuous_entry _ _ _).mul
    (continuous_finsetProd _ fun _ _ => (continuous_entry _ _ _).comp continuous_inv)

omit [Fintype V] [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The pointwise identity behind the invariance of the averaged vertex tensors. -/
lemma vertex_sum_mul (n : E → IrrClass G) (i j : Idx n) (v : V) (x g : G) (k : OutIdx src n v)
    (l : InIdx tgt n v) :
    ∑ a : OutIdx src n v, ∑ b : InIdx tgt n v,
      (∏ e : {e // src e = v}, entry (n e) x (i e) (a e)) *
        (∏ e : {e // tgt e = v}, entry (n e) x⁻¹ (b e) (j e)) *
        (∏ e : {e // src e = v}, entry (n e) g (a e) (k e)) *
        (∏ e : {e // tgt e = v}, entry (n e) g⁻¹ (l e) (b e)) =
      (∏ e : {e // src e = v}, entry (n e) (x * g) (i e) (k e)) *
        ∏ e : {e // tgt e = v}, entry (n e) (x * g)⁻¹ (l e) (j e) := by
  have h1 : ∑ a : OutIdx src n v, (∏ e : {e // src e = v}, entry (n e) x (i e) (a e)) *
      (∏ e : {e // src e = v}, entry (n e) g (a e) (k e)) =
      ∏ e : {e // src e = v}, entry (n e) (x * g) (i e) (k e) := by
    simp_rw [entry_mul, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun (e : {e // src e = v}) c => entry (n e) x (i e) c * entry (n e) g c (k e)).symm
  have h2 : ∑ b : InIdx tgt n v, (∏ e : {e // tgt e = v}, entry (n e) g⁻¹ (l e) (b e)) *
      (∏ e : {e // tgt e = v}, entry (n e) x⁻¹ (b e) (j e)) =
      ∏ e : {e // tgt e = v}, entry (n e) (x * g)⁻¹ (l e) (j e) := by
    simp_rw [mul_inv_rev, entry_mul, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun (e : {e // tgt e = v}) c => entry (n e) g⁻¹ (l e) c * entry (n e) x⁻¹ c (j e)).symm
  rw [← h1, ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype V] [SecondCountableTopology G] in
/-- **The averaged vertex tensors are intertwiners** (right invariance of the Haar measure). -/
lemma isVertexInt_avgInt (n : E → IrrClass G) (i j : Idx n) (v : V) :
    IsVertexInt src tgt n v (avgInt μ src tgt n i j v) := by
  intro g k l
  set Gf : G → ℂ := fun y => (∏ e : {e // src e = v}, entry (n e) y (i e) (k e)) *
    ∏ e : {e // tgt e = v}, entry (n e) y⁻¹ (l e) (j e) with hGf
  set F : OutIdx src n v → InIdx tgt n v → G → ℂ := fun a b x =>
    (∏ e : {e // src e = v}, entry (n e) x (i e) (a e)) *
      (∏ e : {e // tgt e = v}, entry (n e) x⁻¹ (b e) (j e)) with hF
  have hFc : ∀ a b, Continuous (F a b) := fun a b => continuous_vertexIntegrand src tgt n i j v a b
  have hRHS : avgInt μ src tgt n i j v k l = ∫ x, Gf x ∂μ := rfl
  have hLHS : ∀ a b, avgInt μ src tgt n i j v a b = ∫ x, F a b x ∂μ := fun a b => rfl
  rw [hRHS, ← integral_mul_right_eq_self Gf g]
  simp only [hLHS]
  have hpt : ∀ x : G, Gf (x * g) = ∑ a, ∑ b, F a b x *
      (∏ e : {e // src e = v}, entry (n e) g (a e) (k e)) *
      (∏ e : {e // tgt e = v}, entry (n e) g⁻¹ (l e) (b e)) := fun x =>
    (vertex_sum_mul src tgt n i j v x g k l).symm
  simp only [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_mul_const, integral_mul_const]
      rfl
    · intro b _
      exact integrable_of_continuous' μ (((hFc a b).mul continuous_const).mul continuous_const)
  · intro a _
    exact integrable_finsetSum _ fun b _ =>
      integrable_of_continuous' μ (((hFc a b).mul continuous_const).mul continuous_const)

/-- **The gauge average of a product coefficient is a spin network**, with the averaged vertex tensors. -/
lemma gaugeAvg_phiLp (n : E → IrrClass G) (i j : Idx n) :
    gaugeAvg μ src tgt (phiLp μ n i j) = spinNetwork μ src tgt n (avgInt μ src tgt n i j) := by
  have hc : ∀ k l : Idx n, Continuous fun g : V → G => ∏ e, (entry (n e) (g (src e)) (i e) (k e) *
      entry (n e) (g (tgt e))⁻¹ (l e) (j e)) := fun k l =>
    continuous_finsetProd _ fun e _ => ((continuous_entry _ _ _).comp (continuous_apply (src e))).mul
      ((continuous_entry _ _ _).comp ((continuous_apply (tgt e)).inv))
  have hint : ∀ k l : Idx n, Integrable (fun g : V → G => ∏ e, (entry (n e) (g (src e)) (i e) (k e) *
      entry (n e) (g (tgt e))⁻¹ (l e) (j e))) (haarPi μ V) := fun k l =>
    (hc k l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoef : ∀ k l : Idx n, ∫ g, ∏ e, (entry (n e) (g (src e)) (i e) (k e) *
      entry (n e) (g (tgt e))⁻¹ (l e) (j e)) ∂haarPi μ V = vertexCoeff src tgt n (avgInt μ src tgt n i j) k l := by
    intro k l
    have hreg : ∀ g : V → G, ∏ e, (entry (n e) (g (src e)) (i e) (k e) *
        entry (n e) (g (tgt e))⁻¹ (l e) (j e)) =
        ∏ v, ((∏ e : {e // src e = v}, entry (n e) (g v) (i e) (k e)) *
          ∏ e : {e // tgt e = v}, entry (n e) (g v)⁻¹ (l e) (j e)) := fun g => by
      rw [prod_edge_eq_prod_vertex src tgt (fun e => entry (n e) (g (src e)) (i e) (k e))
        (fun e => entry (n e) (g (tgt e))⁻¹ (l e) (j e))]
      refine Finset.prod_congr rfl fun v _ => ?_
      congr 1
      · exact Finset.prod_congr rfl fun e _ => by rw [e.2]
      · exact Finset.prod_congr rfl fun e _ => by rw [e.2]
    simp_rw [hreg]
    unfold haarPi
    rw [integral_fintype_prod_eq_prod (fun v (x : G) => (∏ e : {e // src e = v},
      entry (n e) x (i e) (k e)) * ∏ e : {e // tgt e = v}, entry (n e) x⁻¹ (l e) (j e))]
    rfl
  unfold gaugeAvg spinNetwork
  simp_rw [gauge_phiLp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).smul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint k l).smul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_const, hcoef]


/-! ## Inner products of spin networks -/

omit [DecidableEq E] in
/-- The product coefficients of one colouring are orthonormal. -/
lemma inner_phiLp_same (n : E → IrrClass G) (i j k l : Idx n) :
    inner ℂ (phiLp μ n i j) (phiLp μ n k l) = if i = k ∧ j = l then 1 else 0 := by
  classical
  rw [phiLp_eq_phiALp, phiLp_eq_phiALp, orthonormal_iff_ite.1 (orthonormal_phiALp μ)]
  have hiff : ((fun e => (⟨n e, (i e, j e)⟩ : CoeffIdx G)) = fun e => ⟨n e, (k e, l e)⟩) ↔
      (i = k ∧ j = l) := by
    constructor
    · intro h
      have he : ∀ e, i e = k e ∧ j e = l e := fun e => by simpa using congrFun h e
      exact ⟨funext fun e => (he e).1, funext fun e => (he e).2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp only [mt hiff.1 h, h, ite_false]

omit [DecidableEq E] in
/-- Product coefficients of different colourings are orthogonal. -/
lemma inner_phiLp_ne {n m : E → IrrClass G} (hnm : n ≠ m) (i j : Idx n) (k l : Idx m) :
    inner ℂ (phiLp μ n i j) (phiLp μ m k l) = 0 := by
  classical
  rw [phiLp_eq_phiALp, phiLp_eq_phiALp, orthonormal_iff_ite.1 (orthonormal_phiALp μ)]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false]
  intro h
  exact hnm (funext fun e => congrArg Sigma.fst (congrFun h e))

/-- The inner product of two coefficient expansions in the product coefficients of one colouring. -/
lemma inner_sum_phiLp_same (n : E → IrrClass G) (a c : Idx n → Idx n → ℂ) :
    inner ℂ (∑ i, ∑ j, a i j • phiLp μ n i j) (∑ k, ∑ l, c k l • phiLp μ n k l) =
      ∑ i, ∑ j, starRingEnd ℂ (a i j) * c i j := by
  classical
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_phiLp_same, ite_and, mul_ite,
    mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_ite_eq', mul_comm]

/-- Expansions in the product coefficients of different colourings are orthogonal. -/
lemma inner_sum_phiLp_ne {n m : E → IrrClass G} (h : n ≠ m) (a : Idx n → Idx n → ℂ) (c : Idx m → Idx m → ℂ) :
    inner ℂ (∑ i, ∑ j, a i j • phiLp μ n i j) (∑ k, ∑ l, c k l • phiLp μ m k l) = 0 := by
  simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_phiLp_ne μ h]

/-- The inner product of two spin networks of one colouring is the product over the vertices of the Frobenius inner
products of their vertex tensors. -/
lemma inner_spinNetwork_same (n : E → IrrClass G) (ι κ : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) :
    inner ℂ (spinNetwork μ src tgt n ι) (spinNetwork μ src tgt n κ) =
      ∏ v, ∑ x, ∑ y, starRingEnd ℂ (ι v x y) * κ v x y := by
  unfold spinNetwork
  rw [inner_sum_phiLp_same]
  simp only [vertexCoeff, map_prod, ← Finset.prod_mul_distrib]
  exact sum_sum_prod_vertex src tgt n fun v x y => starRingEnd ℂ (ι v x y) * κ v x y

omit [DecidableEq V] in
/-- Spin networks of different colourings are orthogonal. -/
lemma inner_spinNetwork_ne {n m : E → IrrClass G} (h : n ≠ m) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ)
    (κ : ∀ v, OutIdx src m v → InIdx tgt m v → ℂ) :
    inner ℂ (spinNetwork μ src tgt n ι) (spinNetwork μ src tgt m κ) = 0 := by
  unfold spinNetwork
  exact inner_sum_phiLp_ne μ h _ _

omit [T2Space G] [μ.IsHaarMeasure] in
/-- A spin network is multilinear in its vertex tensors: expanded in families `b v`, it is the sum over the choices
of one basis tensor per vertex. -/
lemma spinNetwork_expand (n : E → IrrClass G) {K : V → Type} [∀ v, Fintype (K v)] [∀ v, DecidableEq (K v)]
    (b : ∀ v, K v → OutIdx src n v → InIdx tgt n v → ℂ) (c : ∀ v, K v → ℂ) :
    spinNetwork μ src tgt n (fun v => ∑ k, c v k • b v k) =
      ∑ k : (∀ v, K v), (∏ v, c v (k v)) • spinNetwork μ src tgt n fun v => b v (k v) := by
  unfold spinNetwork vertexCoeff
  have h : ∀ i j : Idx n, ∏ v, (∑ k, c v k • b v k) (fun e => i e.1) (fun e => j e.1) =
      ∑ k : (∀ v, K v), (∏ v, c v (k v)) * ∏ v, b v (k v) (fun e => i e.1) (fun e => j e.1) := by
    intro i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  simp only [h, Finset.sum_smul, Finset.smul_sum, smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]

end

end Lightlike.Canonical.SpinNetworkCompact
