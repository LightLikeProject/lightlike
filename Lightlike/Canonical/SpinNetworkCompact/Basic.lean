import Lightlike.HarmonicAnalysis.PeterWeylHilbert
import Lightlike.HarmonicAnalysis.PeterWeylClassFunctions

/-!
# Spin networks for a compact group: the gauge action and the spin-network functions

A graph is a vertex type `V`, a finite edge type `E` and source and target maps `src tgt : E → V`. Let `G` be a
compact Hausdorff second-countable group with Haar probability measure `μ`. A gauge transformation `g : V → G`
acts on holonomies by `(act g h)_e = g_{src e} · h_e · g_{tgt e}⁻¹`; this preserves the product Haar measure
(`measurePreserving_act`), so it gives isometries `gauge g` of `L²(G^E)`, and `gaugeInv` is the subspace fixed by
all of them.

A colouring `n : E → IrrClass G` puts an equivalence class of irreducible unitary representations on each edge,
with its chosen representative `rep (n e)`. The normalised product coefficients are
`φ_{ij}(h) = ∏_e √(dim n_e) · (n_e)(h_e)_{i_e j_e}` (`phiLp`). An intertwiner at a vertex is an invariant
coefficient tensor on the indices of the edges at the vertex (`IsVertexInt`), and the spin network of a colouring
and of intertwiners at the vertices is `Σ_{ij} (∏_v ι_v) φ_{ij}` (`spinNetwork`).

Supporting definitions for `gaugeInv_eq_closure_spinNetwork` and `spinNetwork_orthonormal_basis`
(Lightlike/Canonical/SpinNetworkCompact/Basis.lean).
-/

open MeasureTheory

namespace Lightlike.Canonical.SpinNetworkCompact

open Lightlike Lightlike.HarmonicAnalysis

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- The product Haar probability measure on `G^E`. -/
def haarPi (E : Type) [Fintype E] : Measure (E → G) := Measure.pi fun _ => μ

instance (E : Type) [Fintype E] : IsProbabilityMeasure (haarPi μ E) := by
  unfold haarPi; infer_instance

variable {V E : Type} [Fintype E] (src tgt : E → V)

/-- The gauge action on holonomies: `(act g h)_e = g_{src e} h_e g_{tgt e}⁻¹`. Baez (gr-qc/9411007) uses the
inverse convention `g_{tgt e} h_e g_{src e}⁻¹`; the two are exchanged by `h ↦ h⁻¹` together with `ρ ↔ ρ*`, and this
one is that of the `SU(2)` spin-network files. -/
def act (g : V → G) (h : E → G) : E → G := fun e => g (src e) * h e * (g (tgt e))⁻¹

omit [SecondCountableTopology G] in
/-- The gauge action preserves the product Haar measure. -/
lemma measurePreserving_act (g : V → G) :
    MeasurePreserving (act src tgt g) (haarPi μ E) (haarPi μ E) := by
  unfold haarPi act
  exact measurePreserving_pi (fun _ => μ) (fun _ => μ)
    (f := fun e x => g (src e) * x * (g (tgt e))⁻¹)
    (fun e => (measurePreserving_mul_right μ (g (tgt e))⁻¹).comp
      (measurePreserving_mul_left μ (g (src e))))

/-- The gauge transformation `g` as a linear isometry of `L²(G^E)`: `f ↦ f ∘ act g`. -/
def gauge (g : V → G) : Lp ℂ 2 (haarPi μ E) →ₗᵢ[ℂ] Lp ℂ 2 (haarPi μ E) :=
  Lp.compMeasurePreservingₗᵢ ℂ (act src tgt g) (measurePreserving_act μ src tgt g)

/-- The gauge-invariant subspace of `L²(G^E)`: the classes fixed by every gauge transformation. -/
def gaugeInv : Submodule ℂ (Lp ℂ 2 (haarPi μ E)) where
  carrier := {f | ∀ g : V → G, gauge μ src tgt g f = f}
  add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g]
  zero_mem' := fun g => map_zero _
  smul_mem' := fun c {a} ha g => by rw [map_smul, ha g]

/-- The chosen representative of a class of irreducible representations. -/
abbrev rep (π : IrrClass G) : IrrRep G := Quotient.out π

/-- The matrix coefficient `g ↦ π(g)_{ij}` of the chosen representative. -/
def coeff (π : IrrClass G) (i j : (rep π).ι) (g : G) : ℂ := (rep π).ρ.mat g i j

/-- The normalised matrix coefficient `√(dim π) · π(g)_{ij}`. -/
def phiEdge (π : IrrClass G) (i j : (rep π).ι) (g : G) : ℂ :=
  ((Real.sqrt (Fintype.card (rep π).ι) : ℝ) : ℂ) * coeff π i j g

/-- Indices of a colouring `n`: on each edge `e` an index of the representative of `n e`. -/
abbrev Idx (n : E → IrrClass G) : Type := ∀ e, (rep (n e)).ι

/-- The product coefficient `h ↦ ∏_e √(dim n_e) · (n_e)(h_e)_{i_e j_e}` on `G^E`. -/
def phi (n : E → IrrClass G) (i j : Idx n) (h : E → G) : ℂ :=
  ∏ e, phiEdge (n e) (i e) (j e) (h e)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma continuous_phi (n : E → IrrClass G) (i j : Idx n) : Continuous (phi n i j) := by
  unfold phi phiEdge coeff
  exact continuous_finsetProd _ fun e _ =>
    continuous_const.mul (((rep (n e)).ρ.continuous_mat_apply (i e) (j e)).comp (continuous_apply e))

/-- The product coefficient as an element of `L²(G^E)`. -/
def phiLp (n : E → IrrClass G) (i j : Idx n) : Lp ℂ 2 (haarPi μ E) :=
  ContinuousMap.toLp (E := ℂ) 2 (haarPi μ E) ℂ ⟨phi n i j, continuous_phi n i j⟩

variable [DecidableEq V] [DecidableEq E]

/-- Indices of the edges leaving `v`: the row indices of their holonomies. -/
abbrev OutIdx (n : E → IrrClass G) (v : V) : Type := (e : {e // src e = v}) → (rep (n e.1)).ι

/-- Indices of the edges entering `v`: the column indices of their holonomies. -/
abbrev InIdx (n : E → IrrClass G) (v : V) : Type := (e : {e // tgt e = v}) → (rep (n e.1)).ι

/-- **An intertwiner at the vertex `v`** for the colouring `n`: a coefficient tensor on the indices of the edges at
`v` that is invariant under `g ∈ G`, acting by `n_e(g)` on the row indices of the outgoing edges and by
`n_e(g⁻¹)` on the column indices of the incoming edges (as the gauge action `act` does). -/
def IsVertexInt (n : E → IrrClass G) (v : V) (ι : OutIdx src n v → InIdx tgt n v → ℂ) : Prop :=
  ∀ (g : G) (k : OutIdx src n v) (l : InIdx tgt n v),
    ∑ i, ∑ j, ι i j * (∏ e : {e // src e = v}, coeff (n e.1) (i e) (k e) g) *
      (∏ e : {e // tgt e = v}, coeff (n e.1) (l e) (j e) g⁻¹) = ι k l

variable [Fintype V]

/-- The coefficient of `φ_{ij}` in a spin network: the product over the vertices of the intertwiners, evaluated on
the indices of the edges at each vertex. -/
def vertexCoeff (n : E → IrrClass G) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) (i j : Idx n) : ℂ :=
  ∏ v, ι v (fun e => i e.1) (fun e => j e.1)

/-- **The spin-network function** of the colouring `n` and the vertex tensors `ι`: `Σ_{ij} (∏_v ι_v) φ_{ij}`,
the contraction of `⊗_e n_e(h_e)` with the vertex tensors. -/
def spinNetwork (n : E → IrrClass G) (ι : ∀ v, OutIdx src n v → InIdx tgt n v → ℂ) : Lp ℂ 2 (haarPi μ E) :=
  ∑ i : Idx n, ∑ j : Idx n, vertexCoeff src tgt n ι i j • phiLp μ n i j

end

end Lightlike.Canonical.SpinNetworkCompact
