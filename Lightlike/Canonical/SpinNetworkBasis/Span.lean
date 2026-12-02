import Lightlike.Canonical.SpinNetworkBasis.GaugeSpan

/-!
# Spin networks span the gauge-invariant functions

For a finite directed graph, vertices `V`, edges `E`, source and target maps `src tgt : E → V` (loops, multiple
edges and isolated vertices allowed), and the gauge action `gauge g` of `g : V → SU(2)` on `L²(SU(2)^E)`:

* **The gauge average is the orthogonal projection onto the gauge-invariant functions**
  (`gaugeAvg_eq_starProjection`): `P f = ∫_{SU(2)^V} gauge(g) f dg` (Bochner integral against the product Haar
  measure) is the orthogonal projection of `f` onto `gaugeInv`. The integrand is continuous in `g`
  (`continuous_gauge`: first for continuous `f`, then by density and because each `gauge g` is an isometry).
* **Spin networks span the gauge-invariant functions** (`gaugeInv_eq_closure_spinNetwork`; Baez,
  arXiv:gr-qc/9411007, Lemma 3): the closed span of the spin-network functions `spinNetwork n ι` (a colouring `n` of
  the edges, `n e` twice the spin, and intertwiners `ι_v` at the vertices, `IsVertexInt`) is `gaugeInv`.
  Spin networks are invariant (`spinNetwork_mem_gaugeInv`, by regrouping the edge products by vertices), and the
  gauge average of each product coefficient `φ_{ij}` is a spin network whose vertex tensors are Haar averages
  (`gaugeAvg_phiLp`, Fubini over `SU(2)^V`; `isVertexInt_avgInt`), so `P f = f` expanded in the Hilbert basis
  `phiHilbertBasis` lies in the closure. Non-vacuity: the zero colouring with constant intertwiners is the constant
  function `1` (`spinNetwork_zero_one`).

**Representation choices.** Spins are doubled naturals, and intertwiners are invariant coefficient tensors on the
magnetic indices of the edges at a vertex (row indices of outgoing edges, column indices of incoming ones),
contracted with the matrix entries of the holonomies, rather than invariant vectors of abstract tensor products.
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkBasis

open Lightlike Lightlike.Spin4 Lightlike.HarmonicAnalysis

noncomputable section

variable {V E : Type} [Fintype E] (src tgt : E → V)

/-! ## The gauge average -/

omit [Fintype E] in
/-- The gauge action is jointly continuous in the gauge transformation and the holonomies. -/
lemma continuous_act_uncurry :
    Continuous fun p : (V → SU2) × (E → SU2) => act src tgt p.1 p.2 :=
  continuous_pi fun e => (((continuous_apply (src e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul ((continuous_apply (tgt e)).comp continuous_fst).inv

/-- For a continuous function `a`, `g ↦ gauge g a` is continuous into `L²`. -/
lemma continuous_gauge_toLp (a : C(E → SU2, ℂ)) :
    Continuous fun g : V → SU2 => gauge src tgt g (ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ a) := by
  simp_rw [gauge_toLp]
  have hc : Continuous fun g : V → SU2 => a.comp ⟨act src tgt g, continuous_act src tgt g⟩ := by
    have := (ContinuousMap.curry (⟨fun p : (V → SU2) × (E → SU2) => a (act src tgt p.1 p.2),
      a.continuous.comp (continuous_act_uncurry src tgt)⟩ : C((V → SU2) × (E → SU2), ℂ))).continuous
    convert this using 1
    funext g; ext x; rfl
  exact (ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ).continuous.comp hc

/-- **The gauge action is strongly continuous**: `g ↦ gauge g f` is continuous into `L²` for every `f`. -/
theorem continuous_gauge (f : Lp ℂ 2 (haarPi E)) : Continuous fun g : V → SU2 => gauge src tgt g f := by
  have hd : DenseRange (ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) (μ := haarPi E) (by norm_num)
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha⟩ := hd.exists_dist_lt f (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.tendsto_nhds.1 ((continuous_gauge_toLp src tgt a).tendsto g₀) (ε / 3) (by positivity)]
    with g hg
  set a' := ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ a
  calc dist (gauge src tgt g f) (gauge src tgt g₀ f)
      ≤ dist (gauge src tgt g f) (gauge src tgt g a') + dist (gauge src tgt g a') (gauge src tgt g₀ a') +
          dist (gauge src tgt g₀ a') (gauge src tgt g₀ f) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [(gauge src tgt g).dist_map, (gauge src tgt g₀).dist_map, dist_comm a' f]
        gcongr
    _ = ε := by ring

/-- The gauge-invariant subspace is closed. -/
lemma isClosed_gaugeInv : IsClosed (gaugeInv src tgt : Set (Lp ℂ 2 (haarPi E))) := by
  have : (gaugeInv src tgt : Set (Lp ℂ 2 (haarPi E))) = ⋂ g : V → SU2, {f | gauge src tgt g f = f} := by
    ext f; simp [mem_gaugeInv]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (gauge src tgt g).continuous continuous_id

instance : CompleteSpace (gaugeInv src tgt) := (isClosed_gaugeInv src tgt).completeSpace_coe

omit [Fintype E] in
/-- `act g ∘ act h = act (g h)`. -/
lemma act_act (g h : V → SU2) (x : E → SU2) : act src tgt g (act src tgt h x) = act src tgt (g * h) x := by
  funext e
  simp only [act, Pi.mul_apply, mul_inv_rev]
  group

/-- `gauge h ∘ gauge g = gauge (g h)`. -/
lemma gauge_gauge (g h : V → SU2) (f : Lp ℂ 2 (haarPi E)) :
    gauge src tgt h (gauge src tgt g f) = gauge src tgt (g * h) f := by
  refine Lp.ext ?_
  have h1 := gauge_ae src tgt h (gauge src tgt g f)
  have h2 := (measurePreserving_act src tgt h).quasiMeasurePreserving.ae_eq_comp (gauge_ae src tgt g f)
  have h3 := gauge_ae src tgt (g * h) f
  filter_upwards [h1, h2, h3] with x e1 e2 e3
  rw [e1, e3]
  simp only [Function.comp_apply] at e2 ⊢
  rw [e2, act_act]

variable [Fintype V]

/-- The product Haar measure on `SU(2)^V` is right invariant. -/
instance haarPi_isMulRightInvariant : (haarPi V).IsMulRightInvariant := by
  unfold haarPi; infer_instance

/-- The integrand of the gauge average is integrable. -/
lemma integrable_gauge (f : Lp ℂ 2 (haarPi E)) :
    Integrable (fun g : V → SU2 => gauge src tgt g f) (haarPi V) :=
  (continuous_gauge src tgt f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The gauge average** `P f = ∫_{SU(2)^V} gauge(g) f dg`, against the product Haar measure. -/
def gaugeAvg (f : Lp ℂ 2 (haarPi E)) : Lp ℂ 2 (haarPi E) := ∫ g, gauge src tgt g f ∂(haarPi V)

/-- The gauge average of a function is gauge invariant (right invariance of the Haar measure). -/
lemma gaugeAvg_mem_gaugeInv (f : Lp ℂ 2 (haarPi E)) : gaugeAvg src tgt f ∈ gaugeInv src tgt := by
  intro h
  unfold gaugeAvg
  rw [← (gauge src tgt h).integral_comp_comm]
  simp_rw [gauge_gauge]
  exact integral_mul_right_eq_self (fun g => gauge src tgt g f) h

/-- The gauge average of a function orthogonal to the gauge-invariant ones is orthogonal to them. -/
lemma gaugeAvg_mem_orthogonal {r : Lp ℂ 2 (haarPi E)} (hr : r ∈ (gaugeInv src tgt)ᗮ) :
    gaugeAvg src tgt r ∈ (gaugeInv src tgt)ᗮ := by
  intro w hw
  unfold gaugeAvg
  rw [← integral_inner (integrable_gauge src tgt r) w]
  have : ∀ g : V → SU2, inner ℂ w (gauge src tgt g r) = 0 := fun g => by
    rw [← hw g, LinearIsometry.inner_map_map]
    exact hr w hw
  simp [this]

/-- **The gauge average is the orthogonal projection onto the gauge-invariant functions** (for every finite
directed graph). -/
theorem gaugeAvg_eq_starProjection (f : Lp ℂ 2 (haarPi E)) :
    gaugeAvg src tgt f = (gaugeInv src tgt).starProjection f := by
  set K := gaugeInv src tgt
  set q := K.starProjection f
  have hq : q ∈ K := K.starProjection_apply_mem f
  have hr : f - q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
  have hsplit : f = q + (f - q) := by abel
  have hq' : gaugeAvg src tgt q = q := by
    unfold gaugeAvg
    simp_rw [show ∀ g : V → SU2, gauge src tgt g q = q from fun g => hq g]
    simp
  have hr' : gaugeAvg src tgt (f - q) = 0 := by
    have h1 := gaugeAvg_mem_gaugeInv src tgt (f - q)
    have h2 := gaugeAvg_mem_orthogonal src tgt hr
    exact (Submodule.mem_bot ℂ).1 (K.inf_orthogonal_eq_bot ▸ ⟨h1, h2⟩)
  have hadd : gaugeAvg src tgt f = gaugeAvg src tgt q + gaugeAvg src tgt (f - q) := by
    unfold gaugeAvg
    rw [← integral_add (integrable_gauge src tgt q) (integrable_gauge src tgt (f - q))]
    congr 1
    funext g
    rw [← map_add, ← hsplit]
  rw [hadd, hq', hr', add_zero]


/-! ## Spin-network functions -/

variable [DecidableEq V] [DecidableEq E]

/-- The matrix entry `D^n(g)_{ab}` of the spin-`n/2` representation, as a complex number: equal by definition to
`SU2.spinMat n g a b`. The `ℂ`-valued name avoids applying a `Matrix` under implicit transparency in rewrites. -/
def spinEntry (n : ℕ) (g : SU2) (a b : Fin (n + 1)) : ℂ := SU2.spinMat n g a b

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
lemma gauge_phiLp (g : V → SU2) (n : E → ℕ) (i j : Idx n) :
    gauge src tgt g (phiLp n i j) = ∑ k : Idx n, ∑ l : Idx n,
      (∏ e, spinEntry (n e) (g (src e)) (i e) (k e) *
        spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) • phiLp n k l := by
  have hC : (phiC n i j).comp ⟨act src tgt g, continuous_act src tgt g⟩ = ∑ k : Idx n, ∑ l : Idx n,
      (∏ e, spinEntry (n e) (g (src e)) (i e) (k e) *
        spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) • phiC n k l := by
    ext h
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiC, spinEntry]
    unfold phi act
    simp_rw [phiEdge_mul, Fintype.sum_prod_type]
    rw [prod_sum_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.prod_mul_distrib]
  unfold phiLp
  rw [gauge_toLp, hC]
  simp only [map_sum, map_smul]

/-- Magnetic indices of the edges leaving `v`: the row indices of their holonomies. -/
abbrev OutIdx (n : E → ℕ) (v : V) : Type := (e : {e // src e = v}) → Fin (n e + 1)

/-- Magnetic indices of the edges entering `v`: the column indices of their holonomies. -/
abbrev InIdx (n : E → ℕ) (v : V) : Type := (e : {e // tgt e = v}) → Fin (n e + 1)

/-- **An intertwiner at the vertex `v`** for the colouring `n`: a coefficient tensor on the indices of the edges at
`v` that is invariant under `g ∈ SU(2)`, acting by `D(g)` on the row indices of the outgoing edges and by
`D(g⁻¹)` on the column indices of the incoming edges (as the gauge action `act` does). -/
def IsVertexInt (n : E → ℕ) (v : V) (ι : OutIdx src n v → InIdx tgt n v → ℂ) : Prop :=
  ∀ (g : SU2) (k : OutIdx src n v) (l : InIdx tgt n v),
    ∑ i, ∑ j, ι i j * (∏ e : {e // src e = v}, spinEntry (n e) g (i e) (k e)) *
      (∏ e : {e // tgt e = v}, spinEntry (n e) g⁻¹ (l e) (j e)) = ι k l

/-- The coefficient of `φ_{ij}` in a spin network: the product over the vertices of the intertwiners, evaluated on
the indices of the edges at each vertex. -/
def vertexCoeff (n : E → ℕ) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) (i j : Idx n) : ℂ :=
  ∏ v, ι v (fun e => i e.1) (fun e => j e.1)

/-- **The spin-network function** of the colouring `n` (spin `n e / 2` on the edge `e`) and the vertex tensors
`ι`: `Σ_{ij} (Π_v ι_v) φ_{ij}`, the contraction of `⊗_e D^{n_e}(h_e)` with the vertex tensors. -/
def spinNetwork (n : E → ℕ) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) : Lp ℂ 2 (haarPi E) :=
  ∑ i : Idx n, ∑ j : Idx n, vertexCoeff src tgt n ι i j • phiLp n i j

/-- Index assignments of all edges are index assignments of the outgoing edges at every vertex. -/
def outEquiv (n : E → ℕ) : Idx n ≃ ∀ v, OutIdx src n v where
  toFun i := fun _ e => i e.1
  invFun K := fun e => K (src e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv K := by funext v e; obtain ⟨e, rfl⟩ := e; rfl

/-- Index assignments of all edges are index assignments of the incoming edges at every vertex. -/
def inEquiv (n : E → ℕ) : Idx n ≃ ∀ v, InIdx tgt n v where
  toFun i := fun _ e => i e.1
  invFun K := fun e => K (tgt e) ⟨e, rfl⟩
  left_inv _ := rfl
  right_inv K := by funext v e; obtain ⟨e, rfl⟩ := e; rfl

/-- Summing a product over the vertices over all index assignments: the sum splits vertex by vertex. -/
lemma sum_sum_prod_vertex (n : E → ℕ) (F : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) :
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

/-- The coefficient of a spin network after a gauge transformation, vertex by vertex. -/
lemma sum_vertexCoeff_mul (n : E → ℕ) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ)
    (hι : ∀ v, IsVertexInt src tgt n v (ι v)) (g : V → SU2) (k l : Idx n) :
    ∑ i : Idx n, ∑ j : Idx n, vertexCoeff src tgt n ι i j *
      ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) * spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) =
      vertexCoeff src tgt n ι k l := by
  have hreg : ∀ i j : Idx n, vertexCoeff src tgt n ι i j *
      ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) * spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) =
      ∏ v, (ι v (fun e => i e.1) (fun e => j e.1) *
        (∏ e : {e // src e = v}, spinEntry (n e) (g v) (i e) (k e)) *
        ∏ e : {e // tgt e = v}, spinEntry (n e) (g v)⁻¹ (l e) (j e)) := fun i j => by
    rw [prod_edge_eq_prod_vertex src tgt (fun e => spinEntry (n e) (g (src e)) (i e) (k e))
      (fun e => spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)), vertexCoeff, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h1 : ∏ e : {e // src e = v}, spinEntry (n e) (g (src e)) (i e) (k e) =
        ∏ e : {e // src e = v}, spinEntry (n e) (g v) (i e) (k e) :=
      Finset.prod_congr rfl fun e _ => by rw [e.2]
    have h2 : ∏ e : {e // tgt e = v}, spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e) =
        ∏ e : {e // tgt e = v}, spinEntry (n e) (g v)⁻¹ (l e) (j e) :=
      Finset.prod_congr rfl fun e _ => by rw [e.2]
    rw [h1, h2]; ring
  simp_rw [hreg]
  rw [sum_sum_prod_vertex src tgt n (fun v a b => ι v a b *
    (∏ e : {e // src e = v}, spinEntry (n e) (g v) (a e) (k e)) *
      ∏ e : {e // tgt e = v}, spinEntry (n e) (g v)⁻¹ (l e) (b e))]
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
theorem spinNetwork_mem_gaugeInv (n : E → ℕ) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ)
    (hι : ∀ v, IsVertexInt src tgt n v (ι v)) : spinNetwork src tgt n ι ∈ gaugeInv src tgt := by
  intro g
  have hL : gauge src tgt g (spinNetwork src tgt n ι) = ∑ k : Idx n, ∑ l : Idx n,
      (∑ i : Idx n, ∑ j : Idx n, vertexCoeff src tgt n ι i j *
        ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) *
          spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e))) • phiLp n k l := by
    unfold spinNetwork
    simp only [map_sum, map_smul, gauge_phiLp, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact sum4_comm _
  rw [hL]
  unfold spinNetwork
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [sum_vertexCoeff_mul src tgt n ι hι g k l]


omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- `D(x y)_{ab} = Σ_c D(x)_{ac} D(y)_{cb}`. -/
lemma spinEntry_mul (n : ℕ) (x y : SU2) (a b : Fin (n + 1)) :
    spinEntry n (x * y) a b = ∑ c, spinEntry n x a c * spinEntry n y c b := by
  simp only [spinEntry, Submonoid.coe_mul, SU2.spinMat_mul, Matrix.mul_apply]

omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
lemma continuous_spinEntry (n : ℕ) (a b : Fin (n + 1)) : Continuous fun x : SU2 => spinEntry n x a b :=
  Spin4.continuous_spinMat_apply n a b

/-- The averaged vertex tensors: `w_v(a, b) = ∫ Π_{out} D(x)_{i_e a_e} Π_{in} D(x⁻¹)_{b_e j_e} dx`. -/
def avgInt (n : E → ℕ) (i j : Idx n) (v : V) (a : OutIdx src n v) (b : InIdx tgt n v) : ℂ :=
  ∫ x, (∏ e : {e // src e = v}, spinEntry (n e) x (i e) (a e)) *
    ∏ e : {e // tgt e = v}, spinEntry (n e) x⁻¹ (b e) (j e) ∂haarSU2

omit [Fintype V] [DecidableEq E] in
/-- The integrand of the averaged vertex tensors is continuous. -/
lemma continuous_vertexIntegrand (n : E → ℕ) (i j : Idx n) (v : V) (a : OutIdx src n v)
    (b : InIdx tgt n v) :
    Continuous fun x : SU2 => (∏ e : {e // src e = v}, spinEntry (n e) x (i e) (a e)) *
      ∏ e : {e // tgt e = v}, spinEntry (n e) x⁻¹ (b e) (j e) :=
  (continuous_finsetProd _ fun _ _ => continuous_spinEntry _ _ _).mul
    (continuous_finsetProd _ fun _ _ => (continuous_spinEntry _ _ _).comp continuous_inv)

omit [Fintype V] in
/-- The pointwise identity behind the invariance of the averaged vertex tensors. -/
lemma vertex_sum_mul (n : E → ℕ) (i j : Idx n) (v : V) (x g : SU2) (k : OutIdx src n v)
    (l : InIdx tgt n v) :
    ∑ a : OutIdx src n v, ∑ b : InIdx tgt n v,
      (∏ e : {e // src e = v}, spinEntry (n e) x (i e) (a e)) *
        (∏ e : {e // tgt e = v}, spinEntry (n e) x⁻¹ (b e) (j e)) *
        (∏ e : {e // src e = v}, spinEntry (n e) g (a e) (k e)) *
        (∏ e : {e // tgt e = v}, spinEntry (n e) g⁻¹ (l e) (b e)) =
      (∏ e : {e // src e = v}, spinEntry (n e) (x * g) (i e) (k e)) *
        ∏ e : {e // tgt e = v}, spinEntry (n e) (x * g)⁻¹ (l e) (j e) := by
  have h1 : ∑ a : OutIdx src n v, (∏ e : {e // src e = v}, spinEntry (n e) x (i e) (a e)) *
      (∏ e : {e // src e = v}, spinEntry (n e) g (a e) (k e)) =
      ∏ e : {e // src e = v}, spinEntry (n e) (x * g) (i e) (k e) := by
    simp_rw [spinEntry_mul, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun (e : {e // src e = v}) c => spinEntry (n e) x (i e) c * spinEntry (n e) g c (k e)).symm
  have h2 : ∑ b : InIdx tgt n v, (∏ e : {e // tgt e = v}, spinEntry (n e) g⁻¹ (l e) (b e)) *
      (∏ e : {e // tgt e = v}, spinEntry (n e) x⁻¹ (b e) (j e)) =
      ∏ e : {e // tgt e = v}, spinEntry (n e) (x * g)⁻¹ (l e) (j e) := by
    simp_rw [mul_inv_rev, spinEntry_mul, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun (e : {e // tgt e = v}) c => spinEntry (n e) g⁻¹ (l e) c * spinEntry (n e) x⁻¹ c (j e)).symm
  rw [← h1, ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

omit [Fintype V] in
/-- **The averaged vertex tensors are intertwiners** (right invariance of the Haar measure). -/
lemma isVertexInt_avgInt (n : E → ℕ) (i j : Idx n) (v : V) :
    IsVertexInt src tgt n v (avgInt src tgt n i j v) := by
  intro g k l
  set G : SU2 → ℂ := fun y => (∏ e : {e // src e = v}, spinEntry (n e) y (i e) (k e)) *
    ∏ e : {e // tgt e = v}, spinEntry (n e) y⁻¹ (l e) (j e) with hG
  set F : OutIdx src n v → InIdx tgt n v → SU2 → ℂ := fun a b x =>
    (∏ e : {e // src e = v}, spinEntry (n e) x (i e) (a e)) *
      (∏ e : {e // tgt e = v}, spinEntry (n e) x⁻¹ (b e) (j e)) with hF
  have hFc : ∀ a b, Continuous (F a b) := fun a b => continuous_vertexIntegrand src tgt n i j v a b
  have hRHS : avgInt src tgt n i j v k l = ∫ x, G x ∂haarSU2 := rfl
  have hLHS : ∀ a b, avgInt src tgt n i j v a b = ∫ x, F a b x ∂haarSU2 := fun a b => rfl
  rw [hRHS, ← integral_mul_right_eq_self G g]
  simp only [hLHS]
  have hpt : ∀ x : SU2, G (x * g) = ∑ a, ∑ b, F a b x *
      (∏ e : {e // src e = v}, spinEntry (n e) g (a e) (k e)) *
      (∏ e : {e // tgt e = v}, spinEntry (n e) g⁻¹ (l e) (b e)) := fun x =>
    (vertex_sum_mul src tgt n i j v x g k l).symm
  simp only [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_mul_const, integral_mul_const]
    · intro b _
      exact Spin4.integrable_of_continuous (((hFc a b).mul continuous_const).mul continuous_const)
  · intro a _
    exact integrable_finsetSum _ fun b _ =>
      Spin4.integrable_of_continuous (((hFc a b).mul continuous_const).mul continuous_const)

/-- **The gauge average of a product coefficient is a spin network**, with the averaged vertex tensors. -/
lemma gaugeAvg_phiLp (n : E → ℕ) (i j : Idx n) :
    gaugeAvg src tgt (phiLp n i j) = spinNetwork src tgt n (avgInt src tgt n i j) := by
  have hc : ∀ k l : Idx n, Continuous fun g : V → SU2 => ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) *
      spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) := fun k l =>
    continuous_finsetProd _ fun e _ => ((continuous_spinEntry _ _ _).comp (continuous_apply (src e))).mul
      ((continuous_spinEntry _ _ _).comp ((continuous_apply (tgt e)).inv))
  have hint : ∀ k l : Idx n, Integrable (fun g : V → SU2 => ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) *
      spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e))) (haarPi V) := fun k l =>
    (hc k l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcoef : ∀ k l : Idx n, ∫ g, ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) *
      spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) ∂haarPi V = vertexCoeff src tgt n (avgInt src tgt n i j) k l := by
    intro k l
    have hreg : ∀ g : V → SU2, ∏ e, (spinEntry (n e) (g (src e)) (i e) (k e) *
        spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e)) =
        ∏ v, ((∏ e : {e // src e = v}, spinEntry (n e) (g v) (i e) (k e)) *
          ∏ e : {e // tgt e = v}, spinEntry (n e) (g v)⁻¹ (l e) (j e)) := fun g => by
      rw [prod_edge_eq_prod_vertex src tgt (fun e => spinEntry (n e) (g (src e)) (i e) (k e))
        (fun e => spinEntry (n e) (g (tgt e))⁻¹ (l e) (j e))]
      refine Finset.prod_congr rfl fun v _ => ?_
      congr 1
      · exact Finset.prod_congr rfl fun e _ => by rw [e.2]
      · exact Finset.prod_congr rfl fun e _ => by rw [e.2]
    simp_rw [hreg]
    unfold haarPi
    rw [integral_fintype_prod_eq_prod (fun v (x : SU2) => (∏ e : {e // src e = v},
      spinEntry (n e) x (i e) (k e)) * ∏ e : {e // tgt e = v}, spinEntry (n e) x⁻¹ (l e) (j e))]
    rfl
  unfold gaugeAvg spinNetwork
  simp_rw [gauge_phiLp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).smul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint k l).smul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_const, hcoef]

/-- **Spin networks span the gauge-invariant functions** (Baez, arXiv:gr-qc/9411007, Lemma 3): for every finite
directed graph, the closed span of the spin-network functions, over all colourings `n` of the edges and all
intertwiners `ι_v` at the vertices, is the gauge-invariant subspace of `L²(SU(2)^E)`.

Representation choices: the spins are doubled naturals (`n e` is twice the spin of `e`), and the intertwiners are
invariant coefficient tensors on the magnetic indices of the edges at each vertex (`IsVertexInt`), contracted with
the matrix entries of the edge holonomies (`spinNetwork`), rather than invariant vectors of abstract tensor
products. -/
theorem gaugeInv_eq_closure_spinNetwork :
    (Submodule.span ℂ {f | ∃ (n : E → ℕ) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ),
      (∀ v, IsVertexInt src tgt n v (ι v)) ∧ f = spinNetwork src tgt n ι}).topologicalClosure =
      gaugeInv src tgt := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_gaugeInv src tgt)
    rw [Submodule.span_le]
    rintro f ⟨n, ι, hι, rfl⟩
    exact spinNetwork_mem_gaugeInv src tgt n ι hι
  · intro f hf
    have hP : (gaugeInv src tgt).starProjection f = f := Submodule.starProjection_eq_self_iff.2 hf
    have hsum := ((gaugeInv src tgt).starProjection).hasSum ((phiHilbertBasis E).hasSum_repr f)
    rw [hP] at hsum
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun s => Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun a _ => ?_))
    simp only [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [phiHilbertBasis_apply, ← gaugeAvg_eq_starProjection]
    exact ⟨a.1, avgInt src tgt a.1 a.2.1 a.2.2, fun v => isVertexInt_avgInt src tgt a.1 a.2.1 a.2.2 v,
      gaugeAvg_phiLp src tgt a.1 a.2.1 a.2.2⟩


omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The spin-`0` representation is trivial (the same as `SU2.spinMat_zero'`, proved here from the definition so that
this file does not import the completeness theorem of `Lightlike/SU2/Completeness.lean`). -/
lemma spinEntry_zero (g : SU2) (a b : Fin 1) : spinEntry 0 g a b = 1 := by
  have hk : SU2.kron 0 (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext s t
    rw [Subsingleton.elim s t, Matrix.one_apply_eq, SU2.kron_apply, Finset.univ_eq_empty, Finset.prod_empty]
  have h1 : SU2.spinMat 0 (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [SU2.spinMat, hk, Matrix.mul_one, SU2.emb_conjTranspose_mul_emb]
  rw [Subsingleton.elim a b]
  simp [spinEntry, h1]

omit [Fintype V] in
/-- The constant tensor `1` is an intertwiner at every vertex for the zero colouring. -/
lemma isVertexInt_zero_one (v : V) : IsVertexInt src tgt (0 : E → ℕ) v (fun _ _ => 1) := by
  intro g k l
  simp [spinEntry_zero]

omit [DecidableEq V] in
/-- **Non-vacuity**: the spin network of the zero colouring with the constant intertwiners is the constant
function `1`. -/
theorem spinNetwork_zero_one :
    spinNetwork src tgt (0 : E → ℕ) (fun _ _ _ => 1) = ContinuousMap.toLp (E := ℂ) 2 (haarPi E) ℂ 1 := by
  have hphi : ∀ i j : Idx (0 : E → ℕ), phiC 0 i j = 1 := fun i j => by
    ext h
    simp only [phiC, ContinuousMap.coe_mk, phi, ContinuousMap.one_apply]
    refine Finset.prod_eq_one fun e _ => ?_
    have h := spinEntry_zero (h e) (i e) (j e)
    simp only [spinEntry] at h
    simp [phiEdge, h]
  simp [spinNetwork, vertexCoeff, phiLp, hphi]


/-! ## Trust check: a non-invariant function is not in the span -/

/-- The one-edge graph `0 → 1`. -/
abbrev edgeSrc : Unit → Fin 2 := fun _ => 0

/-- The one-edge graph `0 → 1`. -/
abbrev edgeTgt : Unit → Fin 2 := fun _ => 1

/-- The normalised spin-1/2 matrix element `√2 D^{1/2}(h)_{00}` of the edge holonomy. -/
def halfElement : Lp ℂ 2 (haarPi Unit) := phiLp (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0)

/-- The gauge transformation `−1` at the source flips the sign of the spin-1/2 matrix element. -/
lemma gauge_negOne_halfElement :
    gauge edgeSrc edgeTgt ![SU2.negOne, 1] halfElement = -halfElement := by
  have hC : (phiC (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0)).comp
      ⟨act edgeSrc edgeTgt ![SU2.negOne, 1], continuous_act edgeSrc edgeTgt ![SU2.negOne, 1]⟩ =
      -phiC (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0) := by
    ext h
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.neg_apply, phiC, phi, act,
      Fintype.prod_unique, phiEdge, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one,
      mul_one, Submonoid.coe_mul, SU2.spinMat_mul, SU2.spinMat_negOne]
    simp
  unfold halfElement phiLp
  rw [gauge_toLp, hC, map_neg]

/-- **A non-invariant function is not in the span** (spin `1/2` on one edge): the spin-1/2 matrix element of the
holonomy of the edge `0 → 1` is not in the closed span of the spin-network functions of that graph. -/
theorem halfElement_not_mem_closure_spinNetwork :
    halfElement ∉ (Submodule.span ℂ {f | ∃ (n : Unit → ℕ) (ι : ∀ v, OutIdx edgeSrc n v → InIdx edgeTgt n v → ℂ),
      (∀ v, IsVertexInt edgeSrc edgeTgt n v (ι v)) ∧ f = spinNetwork edgeSrc edgeTgt n ι}).topologicalClosure := by
  rw [gaugeInv_eq_closure_spinNetwork]
  intro hf
  have h1 := hf ![SU2.negOne, 1]
  rw [gauge_negOne_halfElement] at h1
  have h2 : (2 : ℂ) • halfElement = 0 := by
    rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel _
  have h3 : halfElement = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hn := (orthonormal_phiLp (E := Unit)).1 ⟨fun _ => 1, fun _ => 0, fun _ => 0⟩
  simp only at hn
  rw [show phiLp (fun _ : Unit => 1) (fun _ => 0) (fun _ => 0) = halfElement from rfl, h3, norm_zero] at hn
  exact zero_ne_one hn

end

end Lightlike.Canonical.SpinNetworkBasis
