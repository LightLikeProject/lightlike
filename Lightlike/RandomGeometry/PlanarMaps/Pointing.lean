import Lightlike.RandomGeometry.PlanarMaps.Statements

/-!
# Pointing a rooted quadrangulation

A planar quadrangulation with `n` faces has `2n` edges, and every face is a cycle of length `4` of the
face permutation, so it has `n` faces and, by Euler's formula, `n + 2` vertices. Rooted maps have no
nontrivial relabelling that fixes them, so pointing (choosing a vertex) multiplies the number of rooted
quadrangulations by `n + 2`.

* `numCycles_eq_of_four`: a permutation whose cycles all have length `4` has `#darts / 4` cycles;
* `numCycles_σ_quadrangulation`: a planar quadrangulation with `n` faces has `n + 2` vertices.
-/

open Equiv Finset

namespace Lightlike.RandomGeometry.PlanarMap

/-- The cycle of `x` under a permutation with `φ⁴ x = x` is `{x, φ x, φ² x, φ³ x}`. -/
lemma sameCycle_iff_of_four {D : Type*} (φ : Perm D) (h4 : ∀ x, (φ ^ 4) x = x) (x y : D) :
    φ.SameCycle x y ↔ ∃ k < 4, (φ ^ k) x = y := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(i % 4).toNat, by omega, ?_⟩
    have hφ : φ ^ 4 = 1 := Equiv.ext fun z => by simpa using h4 z
    have hi : i = 4 * (i / 4) + (((i % 4).toNat : ℕ) : ℤ) := by omega
    conv_rhs => rw [hi, zpow_add, zpow_mul, zpow_natCast]
    rw [show ((φ : Perm D) ^ (4 : ℤ)) = 1 by exact_mod_cast hφ, one_zpow, one_mul]
  · rintro ⟨k, -, rfl⟩
    exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)

/-- **A permutation whose cycles all have length `4`** has `#D / 4` cycles: `4 · #cycles = #D`. -/
lemma four_mul_numCycles {D : Type*} [Fintype D] [DecidableEq D] (φ : Perm D) (h4 : ∀ x, (φ ^ 4) x = x)
    (h1 : ∀ x, φ x ≠ x) (h2 : ∀ x, (φ ^ 2) x ≠ x) : 4 * numCycles φ = Fintype.card D := by
  classical
  have h3 : ∀ x, (φ ^ 3) x ≠ x := by
    intro x hx
    apply h1 x
    have := congrArg φ hx
    rw [← Perm.mul_apply, ← pow_succ', h4] at this
    exact this.symm
  -- the class of `x` has exactly four elements
  let cls : D → Finset D := fun x => univ.filter (φ.SameCycle x)
  have hcls : ∀ x, cls x = (univ : Finset (Fin 4)).image fun k : Fin 4 => (φ ^ (k : ℕ)) x := by
    intro x
    ext y
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      sameCycle_iff_of_four φ h4]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ => ⟨k, k.isLt, h⟩⟩
  have hinj : ∀ x, Function.Injective fun k : Fin 4 => (φ ^ (k : ℕ)) x := by
    intro x a b hab
    simp only at hab
    by_contra hne
    -- reduce to `φ^d x = x` with `d ∈ {1, 2, 3}`
    have key : ∀ a b : Fin 4, (a : ℕ) < b → (φ ^ (a : ℕ)) x = (φ ^ (b : ℕ)) x → False := by
      intro a b hlt h
      have hd : (φ ^ ((b : ℕ) - a)) ((φ ^ (a : ℕ)) x) = (φ ^ (a : ℕ)) x := by
        rw [← Perm.mul_apply, pow_sub_mul_pow φ hlt.le]
        exact h.symm
      have hb := b.isLt
      rcases (show (b : ℕ) - a = 1 ∨ (b : ℕ) - a = 2 ∨ (b : ℕ) - a = 3 by omega) with h' | h' | h' <;>
        rw [h'] at hd
      · exact h1 _ (by simpa using hd)
      · exact h2 _ hd
      · exact h3 _ hd
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    · exact key a b hlt hab
    · exact key b a hlt hab.symm
  have hcard4 : ∀ x, #(cls x) = 4 := by
    intro x
    rw [hcls, Finset.card_image_of_injective _ (hinj x), Finset.card_univ, Fintype.card_fin]
  -- count the darts by their classes
  have : Fintype (Quotient (Perm.SameCycle.setoid φ)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_image (Quotient.mk (Perm.SameCycle.setoid φ))
    (univ : Finset D)
  have himg : (univ : Finset D).image (Quotient.mk (Perm.SameCycle.setoid φ)) = univ := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact Quotient.exists_rep q
  have hfib : ∀ q ∈ (univ : Finset D).image (Quotient.mk (Perm.SameCycle.setoid φ)),
      #{a ∈ (univ : Finset D) | Quotient.mk (Perm.SameCycle.setoid φ) a = q} = 4 := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [← hcard4 x]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
    rw [Quotient.eq]
    exact ⟨fun h => Perm.SameCycle.symm h, fun h => Perm.SameCycle.symm h⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, himg, Finset.card_univ, smul_eq_mul,
    Finset.card_univ] at hsum
  rw [numCycles, Nat.card_eq_fintype_card]
  omega

namespace PreMap

/-- **A planar quadrangulation with `n` faces has `n + 2` vertices** (Euler's formula). -/
theorem numCycles_σ_of_quadrangulation {n : ℕ} (m : PreMap (2 * n)) (hP : m.IsPlanar)
    (hQ : m.IsQuadrangulation) : numCycles m.σ = n + 2 := by
  have hφ : 4 * numCycles m.φ = 2 * (2 * n) := by
    rw [four_mul_numCycles m.φ (fun x => (hQ x).1) (fun x => (hQ x).2.1) (fun x => (hQ x).2.2),
      Fintype.card_fin]
  have he := hP.2
  unfold euler at he
  push_cast at he
  omega

end PreMap


/-! ## Counting by free relabelling actions -/

/-- For a free action of a finite group, the type is the orbits times the group. -/
lemma card_eq_of_free {G X : Type*} [Group G] [Finite G] [MulAction G X] [Finite X]
    (hfree : ∀ x : X, MulAction.stabilizer G x = ⊥) :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  have horb : ∀ x : X, Nat.card (MulAction.orbit G x) = Nat.card G := fun x => by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x), hfree x,
      Nat.card_congr (QuotientGroup.quotientBot (G := G)).toEquiv]
  have : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma,
    Finset.sum_congr rfl fun ω _ => horb _, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]

variable {N : ℕ} (P : PreMap N → Prop)

/-- The relabelling action on rooted maps with a property invariant under relabelling. -/
@[reducible] def rootedAct (hP : ∀ ρ m, P m → P (m.relabel ρ)) :
    MulAction (Perm (Fin (2 * N))) ({m // P m} × Fin (2 * N)) where
  smul ρ a := (⟨a.1.1.relabel ρ, hP ρ _ a.1.2⟩, ρ a.2)
  one_smul _ := Prod.ext (Subtype.ext (PreMap.relabel_one _)) rfl
  mul_smul ρ ρ' _ := Prod.ext (Subtype.ext (PreMap.relabel_mul ρ' ρ _)) rfl

/-- The vertex of a dart, as the set of darts in its cycle of `σ`. -/
def vtx (σ : Perm (Fin (2 * N))) (x : Fin (2 * N)) : Finset (Fin (2 * N)) :=
  univ.filter (σ.SameCycle x)

lemma vtx_eq_iff (σ : Perm (Fin (2 * N))) (x y : Fin (2 * N)) : vtx σ x = vtx σ y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    have : y ∈ vtx σ x := by
      rw [h]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Perm.SameCycle.refl _ _⟩
    simpa [vtx] using this
  · intro h
    ext z
    simp only [vtx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma vtx_relabel (ρ : Perm (Fin (2 * N))) (σ : Perm (Fin (2 * N))) (x : Fin (2 * N)) :
    vtx (ρ * σ * ρ⁻¹) (ρ x) = (vtx σ x).map ρ.toEmbedding := by
  ext z
  simp only [vtx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  rw [show z = ρ (ρ.symm z) by simp, Perm.sameCycle_conj]
  simp

/-- Rooted maps with a vertex given as a set of darts. -/
def PtSet : Type :=
  {t : ({m // P m} × Fin (2 * N)) × Finset (Fin (2 * N)) // ∃ x, t.2 = vtx t.1.1.1.σ x}

instance : Finite (PtSet P) := by unfold PtSet; infer_instance

/-- The relabelling action on rooted maps with a vertex. -/
@[reducible] def pointedAct (hP : ∀ ρ m, P m → P (m.relabel ρ)) : MulAction (Perm (Fin (2 * N))) (PtSet P) where
  smul ρ t := ⟨((⟨t.1.1.1.1.relabel ρ, hP ρ _ t.1.1.1.2⟩, ρ t.1.1.2), t.1.2.map ρ.toEmbedding), by
    obtain ⟨x, hx⟩ := t.2
    exact ⟨ρ x, by rw [hx, ← vtx_relabel]; rfl⟩⟩
  one_smul t := Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (PreMap.relabel_one _)) rfl)
    (by ext z; change z ∈ Finset.map _ _ ↔ _; rw [Finset.mem_map_equiv]; rfl))
  mul_smul ρ ρ' t := Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (PreMap.relabel_mul ρ' ρ _)) rfl)
    (by ext z; change z ∈ Finset.map _ _ ↔ z ∈ Finset.map _ (Finset.map _ _)
        rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_map_equiv]; rfl))


lemma card_vtxSets (σ : Perm (Fin (2 * N))) :
    Nat.card {V : Finset (Fin (2 * N)) // ∃ x, V = vtx σ x} = numCycles σ := by
  rw [numCycles]
  symm
  refine Nat.card_eq_of_bijective (Quotient.lift (fun x => (⟨vtx σ x, x, rfl⟩ :
    {V : Finset (Fin (2 * N)) // ∃ x, V = vtx σ x})) fun x y h =>
      Subtype.ext ((vtx_eq_iff σ x y).2 h)) ⟨?_, ?_⟩
  · intro q q'
    induction q using Quotient.ind with | _ x => ?_
    induction q' using Quotient.ind with | _ y => ?_
    intro h
    exact Quotient.sound ((vtx_eq_iff σ x y).1 (congrArg Subtype.val h))
  · rintro ⟨V, x, rfl⟩
    exact ⟨Quotient.mk _ x, rfl⟩

variable {P}

lemma stabilizer_rooted (hP : ∀ ρ m, P m → P (m.relabel ρ)) (hc : ∀ m, P m → m.IsConnected)
    (a : {m // P m} × Fin (2 * N)) :
    @MulAction.stabilizer _ _ _ (rootedAct P hP) a = ⊥ := by
  let _ := rootedAct P hP
  ext ρ
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    have h1 := congrArg (fun b : {m // P m} × Fin (2 * N) => b.1.1) h
    have h2 := congrArg (fun b : {m // P m} × Fin (2 * N) => b.2) h
    exact PreMap.eq_one_of_relabel_eq (hc _ a.1.2) h1 h2
  · rintro rfl; exact one_smul _ _

lemma stabilizer_pointed (hP : ∀ ρ m, P m → P (m.relabel ρ)) (hc : ∀ m, P m → m.IsConnected)
    (t : PtSet P) : @MulAction.stabilizer _ _ _ (pointedAct P hP) t = ⊥ := by
  let _ := pointedAct P hP
  ext ρ
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    have h1 := congrArg (fun b : PtSet P => b.1.1.1.1) h
    have h2 := congrArg (fun b : PtSet P => b.1.1.2) h
    exact PreMap.eq_one_of_relabel_eq (hc _ t.1.1.1.2) h1 h2
  · rintro rfl; exact one_smul _ _

lemma card_ptSet {c : ℕ} (hV : ∀ m, P m → numCycles m.σ = c) :
    Nat.card (PtSet P) = Nat.card ({m // P m} × Fin (2 * N)) * c := by
  classical
  have : Fintype ({m // P m} × Fin (2 * N)) := Fintype.ofFinite _
  let e : PtSet P ≃ Σ a : {m // P m} × Fin (2 * N), {V : Finset (Fin (2 * N)) // ∃ x, V = vtx a.1.1.σ x} :=
    { toFun := fun t => ⟨t.1.1, t.1.2, t.2⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl fun a _ => (card_vtxSets a.1.1.σ).trans (hV _ a.1.2), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- Rooted maps up to relabelling are the orbits of the relabelling action. -/
lemma card_rooted_quot (hP : ∀ ρ m, P m → P (m.relabel ρ)) :
    Nat.card (Quotient (rootedSetoid N P)) =
      Nat.card (@MulAction.orbitRel.Quotient _ _ _ (rootedAct P hP)) := by
  let _ := rootedAct P hP
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ?_)
  simp only [Equiv.refl_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  change (∃ ρ : Perm (Fin (2 * N)), b.1.1 = a.1.1.relabel ρ ∧ b.2 = ρ a.2) ↔ _
  constructor
  · rintro ⟨ρ, h1, h2⟩
    refine ⟨ρ⁻¹, ?_⟩
    have : ρ • a = b := Prod.ext (Subtype.ext h1.symm) h2.symm
    rw [← this, inv_smul_smul]
  · rintro ⟨ρ, h⟩
    refine ⟨ρ⁻¹, ?_, ?_⟩
    · rw [← h]
      show b.1.1 = (b.1.1.relabel ρ).relabel ρ⁻¹
      rw [← PreMap.relabel_mul, inv_mul_cancel, PreMap.relabel_one]
    · rw [← h]
      show b.2 = ρ⁻¹ (ρ b.2)
      simp

/-- Rooted pointed maps up to relabelling are the orbits of the action on vertex sets. -/
lemma card_pointed_quot (hP : ∀ ρ m, P m → P (m.relabel ρ)) :
    Nat.card (Quotient (pointedSetoid N P)) =
      Nat.card (@MulAction.orbitRel.Quotient _ _ _ (pointedAct P hP)) := by
  let _ := pointedAct P hP
  let mk : {m // P m} × Fin (2 * N) × Fin (2 * N) → PtSet P := fun a =>
    ⟨((a.1, a.2.1), vtx a.1.1.σ a.2.2), a.2.2, rfl⟩
  have hact : ∀ (ρ : Perm (Fin (2 * N))) (a b : {m // P m} × Fin (2 * N) × Fin (2 * N)),
      ρ • mk a = mk b ↔ b.1.1 = a.1.1.relabel ρ ∧ b.2.1 = ρ a.2.1 ∧ b.1.1.σ.SameCycle b.2.2 (ρ a.2.2) := by
    intro ρ a b
    constructor
    · intro h
      have h1 := congrArg (fun t : PtSet P => t.1.1.1.1) h
      have h2 := congrArg (fun t : PtSet P => t.1.1.2) h
      have h3 := congrArg (fun t : PtSet P => t.1.2) h
      simp only [mk] at h1 h2 h3
      change a.1.1.relabel ρ = b.1.1 at h1
      change ρ a.2.1 = b.2.1 at h2
      change (vtx a.1.1.σ a.2.2).map ρ.toEmbedding = vtx b.1.1.σ b.2.2 at h3
      refine ⟨h1.symm, h2.symm, ?_⟩
      rw [← vtx_relabel, show ρ * a.1.1.σ * ρ⁻¹ = b.1.1.σ by rw [← h1]; rfl] at h3
      exact ((vtx_eq_iff _ _ _).1 h3).symm
    · rintro ⟨h1, h2, h3⟩
      apply Subtype.ext
      refine Prod.ext (Prod.ext (Subtype.ext h1.symm) h2.symm) ?_
      change (vtx a.1.1.σ a.2.2).map ρ.toEmbedding = vtx b.1.1.σ b.2.2
      rw [← vtx_relabel, show ρ * a.1.1.σ * ρ⁻¹ = b.1.1.σ by rw [h1]; rfl]
      exact (vtx_eq_iff _ _ _).2 h3.symm
  refine Nat.card_eq_of_bijective (Quotient.lift (fun a => (Quotient.mk _ (mk a) :
    MulAction.orbitRel.Quotient (Perm (Fin (2 * N))) (PtSet P))) fun a b h => ?_) ⟨?_, ?_⟩
  · obtain ⟨ρ, h⟩ := h
    exact (@Quotient.sound _ (MulAction.orbitRel _ _) (mk b) (mk a)
      (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨ρ, (hact ρ a b).2 h⟩))).symm
  · intro q q'
    induction q using Quotient.ind with | _ a => ?_
    induction q' using Quotient.ind with | _ b => ?_
    intro h
    obtain ⟨ρ, hρ⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact h)
    exact (@Quotient.sound _ (pointedSetoid N P) b a ⟨ρ, (hact ρ b a).1 hρ⟩).symm
  · intro q
    induction q using Quotient.ind with | _ t => ?_
    obtain ⟨⟨⟨a, r⟩, V⟩, x, hx⟩ := t
    refine ⟨Quotient.mk _ (a, r, x), ?_⟩
    show Quotient.mk _ (mk (a, r, x)) = _
    congr 1
    exact Subtype.ext (Prod.ext rfl hx.symm)


/-- **Pointing multiplies by the number of vertices**: for a relabelling-invariant class of connected
maps that all have `c` vertices, rooted pointed classes are `c` times rooted classes. -/
theorem card_pointed_eq_mul (hP : ∀ ρ m, P m → P (m.relabel ρ)) (hc : ∀ m, P m → m.IsConnected)
    {c : ℕ} (hV : ∀ m, P m → numCycles m.σ = c) :
    Nat.card (Quotient (pointedSetoid N P)) = c * Nat.card (Quotient (rootedSetoid N P)) := by
  have h1 := @card_eq_of_free _ _ _ _ (pointedAct P hP) _ (stabilizer_pointed hP hc)
  have h2 := @card_eq_of_free _ _ _ _ (rootedAct P hP) _ (stabilizer_rooted hP hc)
  have h3 := card_ptSet (P := P) hV
  rw [card_pointed_quot hP, card_rooted_quot hP]
  have hG : 0 < Nat.card (Perm (Fin (2 * N))) := Nat.card_pos
  rw [h1, h2] at h3
  exact (Nat.eq_of_mul_eq_mul_right hG (h3.trans (mul_right_comm _ _ _))).trans (mul_comm _ _)

namespace PreMap

lemma isQuadrangulation_relabel {n : ℕ} (ρ : Perm (Fin (2 * n))) {m : PreMap n}
    (h : m.IsQuadrangulation) : (m.relabel ρ).IsQuadrangulation := by
  intro x
  have hk : ∀ k : ℕ, ((m.relabel ρ).φ ^ k) x = ρ ((m.φ ^ k) (ρ⁻¹ x)) := by
    intro k
    rw [φ_relabel, show ρ * m.φ * ρ⁻¹ = MulAut.conj ρ m.φ from rfl, ← map_pow]
    rfl
  obtain ⟨h4, h1, h2⟩ := h (ρ⁻¹ x)
  refine ⟨?_, ?_, ?_⟩
  · rw [hk, h4]; simp
  · intro he
    apply h1
    have := hk 1
    rw [pow_one, pow_one] at this
    rw [this] at he
    apply ρ.injective
    rw [he]
    simp
  · intro he
    apply h2
    rw [hk] at he
    apply ρ.injective
    rw [he]
    simp

end PreMap

/-- **Pointing a rooted planar quadrangulation**: there are `n + 2` times as many rooted pointed planar
quadrangulations with `n` faces as rooted ones. -/
theorem cardPointedQuadrangulation : CardPointedQuadrangulation := by
  intro n _
  exact card_pointed_eq_mul
    (fun ρ m h => ⟨PreMap.isPlanar_relabel ρ h.1, PreMap.isQuadrangulation_relabel ρ h.2⟩)
    (fun m h => h.1.1) (fun m h => PreMap.numCycles_σ_of_quadrangulation m h.1 h.2)

end Lightlike.RandomGeometry.PlanarMap
