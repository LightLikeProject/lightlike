import Lightlike.TuraevViro.CraneYetterRelabel
import Mathlib.GroupTheory.Perm.Sign

/-!
# Ordering independence of the Crane–Yetter state sum from adjacent transpositions

**Ordering independence for a fixed geometric orientation**: the state sum of a closed oriented 4-complex does not change
under a relabelling `f` of its vertices, injective on the vertices, when the orientation is transported with it
(`transport`). This file reduces the statement for an arbitrary `f` to the transposition of two adjacent values of
`Fin (n + 1)` (`craneYetter_relabel_of_swaps`): an order-preserving map onto `Fin n` at both ends
(`craneYetter_relabel_of_strictMonoOn`), and in between a permutation of `Fin n`, a product of adjacent transpositions
(`Equiv.Perm.mclosure_swap_castSucc_succ`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- The state sum reads the orientation only on the 4-simplices. -/
lemma craneYetter_congr_orient (r : ℕ) (K : Complex4 V) {o o' : Finset V → ℤ} (h : ∀ s ∈ K.simps, o s = o' s) :
    craneYetter r K o = craneYetter r K o' := by
  unfold craneYetter craneYetterWeight
  congr 1
  refine sum_congr rfl fun c _ => ?_
  congr 1
  exact prod_congr rfl fun s hs => by rw [h s hs]

/-- Relabellings that agree on the vertices are equal. -/
lemma relabel_congr (K : Complex4 V) {f g : V → W} (hf : Set.InjOn f K.verts) (hg : Set.InjOn g K.verts)
    (h : ∀ v ∈ K.verts, f v = g v) : K.relabel f hf = K.relabel g hg := by
  ext1
  simp only [Complex4.relabel]
  refine image_congr fun s hs => ?_
  exact image_congr fun v hv => h v (Complex4.mem_verts.2 ⟨s, hs, hv⟩)

/-- **Every tetrahedron of the relabelled complex lies in two 4-simplices** if this holds for `K`. -/
lemma star_relabel {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) (hcl : ∀ t ∈ K.tets, #(K.star t) = 2) :
    ∀ t' ∈ (K.relabel f hf).tets, #((K.relabel f hf).star t') = 2 := by
  intro t' ht'
  have htets : (K.relabel f hf).tets = K.tets.image (Finset.image f) := faces_relabel K hf 3
  rw [htets] at ht'
  obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
  have hst : (K.relabel f hf).star (t.image f) = (K.star t).image (Finset.image f) := by
    ext s'
    simp only [Complex4.mem_star, mem_image, Complex4.relabel]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hsub⟩
      refine ⟨s, ⟨hs, ?_⟩, rfl⟩
      intro v hv
      have : f v ∈ s.image f := hsub (mem_image_of_mem f hv)
      obtain ⟨u, hu, huv⟩ := mem_image.1 this
      have hvK : v ∈ K.verts := faces_sub_verts ht v hv
      have huK : u ∈ K.verts := Complex4.mem_verts.2 ⟨s, hs, hu⟩
      rwa [hf huK hvK huv] at hu
    · rintro ⟨s, ⟨hs, hsub⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, image_subset_image hsub⟩
  rw [hst, card_image_of_injOn (fun x hx y hy h => image_injOn_faces hf (k := 4) (l := 4)
    (by rw [Complex4.faces_four]; exact (Complex4.mem_star.1 hx).1)
    (by rw [Complex4.faces_four]; exact (Complex4.mem_star.1 hy).1) h), hcl t ht]

/-- **The swap step**: ordering independence for the transposition of two adjacent values, the input of the
reduction. -/
def SwapInvariance (r : ℕ) : Prop :=
  ∀ (n : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ), K.IsOrientation o →
    (∀ t ∈ K.tets, #(K.star t) = 2) → ∀ i : Fin n,
      craneYetter r (K.relabel (Equiv.swap i.castSucc i.succ) (Equiv.injective _).injOn)
        (transport K (Equiv.swap i.castSucc i.succ) o) = craneYetter r K o

/-- **The swap step on a class `P` of complexes**: ordering independence for the transposition of two adjacent values,
for the complexes of `P` (for example those whose edge links are triangulated 2-spheres). -/
def SwapInvarianceOn (r : ℕ) (P : ∀ n : ℕ, Complex4 (Fin (n + 1)) → Prop) : Prop :=
  ∀ (n : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ), K.IsOrientation o →
    (∀ t ∈ K.tets, #(K.star t) = 2) → P n K → ∀ i : Fin n,
      craneYetter r (K.relabel (Equiv.swap i.castSucc i.succ) (Equiv.injective _).injOn)
        (transport K (Equiv.swap i.castSucc i.succ) o) = craneYetter r K o

/-- The swap step for all complexes is the swap step on the class of all complexes. -/
lemma swapInvarianceOn_true {r : ℕ} (h : SwapInvariance r) : SwapInvarianceOn r fun _ _ => True :=
  fun n K o ho hcl _ i => h n K o ho hcl i

/-- Transporting through a composite relabelling. -/
lemma craneYetter_relabel_comp (r : ℕ) {U : Type*} [LinearOrder U] (K : Complex4 V) {f : V → W}
    (hf : Set.InjOn f K.verts) {g : W → U} (hg : Set.InjOn g (K.relabel f hf).verts) (o : Finset V → ℤ) :
    craneYetter r (K.relabel (g ∘ f) (injOn_comp_relabel hf hg)) (transport K (g ∘ f) o) =
      craneYetter r ((K.relabel f hf).relabel g hg) (transport (K.relabel f hf) g (transport K f o)) := by
  rw [relabel_relabel K hf hg]
  refine craneYetter_congr_orient r _ fun s' hs' => ?_
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
  rw [← transport_transport hf hg hs, image_image]

/-- **Ordering independence for a permutation of `Fin (n + 1)`** on a class `P` of complexes closed under permutations
of the vertices, from the swap step on `P`. -/
theorem craneYetter_relabel_permOn (r : ℕ) {P : ∀ n : ℕ, Complex4 (Fin (n + 1)) → Prop}
    (hP : ∀ n (K : Complex4 (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1))), P n K → P n (K.relabel σ σ.injective.injOn))
    (hsw : SwapInvarianceOn r P) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    ∀ (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ), K.IsOrientation o →
      (∀ t ∈ K.tets, #(K.star t) = 2) → P n K →
        craneYetter r (K.relabel σ σ.injective.injOn) (transport K σ o) = craneYetter r K o := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro K o ho hcl hPK
    exact hsw n K o ho hcl hPK i
  | one =>
    intro K o _ _ _
    exact craneYetter_relabel_of_strictMonoOn r _ (fun a _ b _ h => h) o
  | mul x y _ _ hx hy =>
    intro K o ho hcl hPK
    have hyK : Set.InjOn y K.verts := y.injective.injOn
    have hxK : Set.InjOn x (K.relabel y hyK).verts := x.injective.injOn
    have e : K.relabel (x * y) (x * y).injective.injOn = K.relabel (x ∘ y) (injOn_comp_relabel hyK hxK) :=
      relabel_congr K _ _ fun v _ => rfl
    rw [e]
    show craneYetter r _ (transport K (x ∘ y) o) = _
    rw [craneYetter_relabel_comp r K hyK hxK o]
    rw [hx (K.relabel y hyK) (transport K y o) (ho.transport hyK) (star_relabel hyK hcl) (hP n K y hPK),
      hy K o ho hcl hPK]

/-- **Ordering independence for a permutation of `Fin (n + 1)`**, from the swap step. -/
theorem craneYetter_relabel_perm (r : ℕ) (hsw : SwapInvariance r) (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    ∀ (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ), K.IsOrientation o →
      (∀ t ∈ K.tets, #(K.star t) = 2) →
        craneYetter r (K.relabel σ σ.injective.injOn) (transport K σ o) = craneYetter r K o :=
  fun K o ho hcl => craneYetter_relabel_permOn r (P := fun _ _ => True) (fun _ _ _ _ => trivial)
    (swapInvarianceOn_true hsw) n σ K o ho hcl trivial

lemma tSign_congr {f g : V → W} {s : Finset V} (h : ∀ v ∈ s, f v = g v) : tSign f s = tSign g s := by
  unfold tSign invZ
  congr 1
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [h a ha, h b hb]

lemma transport_congr {K : Complex4 V} {f g : V → W} (h : ∀ v ∈ K.verts, f v = g v) (o : Finset V → ℤ) :
    transport K f o = transport K g o := by
  funext s'
  unfold transport
  have hs : ∀ s ∈ K.simps, s.image f = s.image g := fun s hs =>
    image_congr fun v hv => h v (Complex4.mem_verts.2 ⟨s, hs, hv⟩)
  rw [show K.simps.filter (fun s => s.image f = s') = K.simps.filter (fun s => s.image g = s') from
    filter_congr fun s hs' => by rw [hs s hs']]
  exact sum_congr rfl fun s hs => by
    rw [tSign_congr fun v hv => h v (Complex4.mem_verts.2 ⟨s, (mem_filter.1 hs).1, hv⟩)]

/-- The state sum of a complex without 4-simplices is `1`. -/
lemma craneYetter_of_simps_eq_empty (r : ℕ) {K : Complex4 V} (h : K.simps = ∅) (o : Finset V → ℤ) :
    craneYetter r K o = 1 := by
  have hf : ∀ k, K.faces k = ∅ := fun k => by unfold Complex4.faces; rw [h, biUnion_empty]
  unfold craneYetter craneYetterWeight Lightlike.SpinFoam.colFaces
  simp [hf, h]

lemma simps_eq_empty_of_verts {K : Complex4 V} (h : K.verts = ∅) : K.simps = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  have h5 := K.card_eq s hs
  obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by omega)
  have : v ∈ K.verts := Complex4.mem_verts.2 ⟨s, hs, hv⟩
  rw [h] at this; exact Finset.notMem_empty v this

/-- The position of a vertex in a finite set, as an order-preserving map onto `Fin n`. -/
noncomputable def posMap {S : Finset V} {m : ℕ} (h : #S = m + 1) (x : V) : Fin (m + 1) :=
  if hx : x ∈ S then (S.orderIsoOfFin h).symm ⟨x, hx⟩ else 0

lemma posMap_strictMonoOn {S : Finset V} {m : ℕ} (h : #S = m + 1) : StrictMonoOn (posMap h) S := by
  intro x hx y hy hxy
  unfold posMap
  rw [dite_eq_left (show x ∈ S from hx), dite_eq_left (show y ∈ S from hy)]
  exact (S.orderIsoOfFin h).symm.strictMono (show (⟨x, hx⟩ : S) < ⟨y, hy⟩ from hxy)

lemma posMap_injOn {S : Finset V} {m : ℕ} (h : #S = m + 1) : Set.InjOn (posMap h) S :=
  (posMap_strictMonoOn h).injOn

/-- **Ordering independence for a fixed geometric orientation on a class `P` of complexes**, from the swap step on `P`:
the state sum of an oriented 4-complex in which every tetrahedron lies in exactly two 4-simplices, and whose relabellings
onto `Fin (m + 1)` lie in `P` (a class closed under permutations of the vertices), does not change under a relabelling
of its vertices, injective on the vertices, with the transported orientation. -/
theorem craneYetter_relabel_of_swapsOn (r : ℕ) {P : ∀ n : ℕ, Complex4 (Fin (n + 1)) → Prop}
    (hP : ∀ n (K : Complex4 (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1))), P n K → P n (K.relabel σ σ.injective.injOn))
    (hsw : SwapInvarianceOn r P) (K : Complex4 V) {o : Finset V → ℤ}
    (ho : K.IsOrientation o) (hcl : ∀ t ∈ K.tets, #(K.star t) = 2)
    (hPK : ∀ m (g : V → Fin (m + 1)) (hg : Set.InjOn g K.verts), P m (K.relabel g hg)) {f : V → W}
    (hf : Set.InjOn f K.verts) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o := by
  rcases Nat.eq_zero_or_pos #K.verts with h0 | hpos
  · have hK := simps_eq_empty_of_verts (card_eq_zero.1 h0)
    have hK' : (K.relabel f hf).simps = ∅ := by simp [Complex4.relabel, hK]
    rw [craneYetter_of_simps_eq_empty r hK, craneYetter_of_simps_eq_empty r hK']
  obtain ⟨m, hm⟩ : ∃ m, #K.verts = m + 1 := ⟨#K.verts - 1, by omega⟩
  have hm' : #(K.relabel f hf).verts = m + 1 := by rw [verts_relabel, card_image_of_injOn hf, hm]
  set ι := posMap hm
  set ι' := posMap hm'
  have hι : Set.InjOn ι K.verts := posMap_injOn hm
  have hι' : Set.InjOn ι' (K.relabel f hf).verts := posMap_injOn hm'
  -- the permutation between the two position maps
  let eS : K.verts ≃ (K.relabel f hf).verts := Equiv.ofBijective
    (fun x => ⟨f x, by rw [verts_relabel]; exact mem_image_of_mem f x.2⟩)
    ⟨fun x y h => Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)), fun y => by
      have hy : (y : W) ∈ K.verts.image f := by rw [← verts_relabel K f hf]; exact y.2
      obtain ⟨x, hx, hxy⟩ := mem_image.1 hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let e : Equiv.Perm (Fin (m + 1)) :=
    ((K.verts.orderIsoOfFin hm).toEquiv.trans eS).trans ((K.relabel f hf).verts.orderIsoOfFin hm').symm.toEquiv
  have he : ∀ x ∈ K.verts, e (ι x) = ι' (f x) := by
    intro x hx
    have hfx : f x ∈ (K.relabel f hf).verts := by rw [verts_relabel]; exact mem_image_of_mem f hx
    simp only [e, ι, ι', posMap, dite_eq_left hx, dite_eq_left hfx, Equiv.trans_apply, OrderIso.coe_toEquiv,
      OrderIso.apply_symm_apply, eS]
    rfl
  have hιe : Set.InjOn e (K.relabel ι hι).verts := e.injective.injOn
  have hcomp1 := craneYetter_relabel_comp r K hι hιe o
  have hcomp2 := craneYetter_relabel_comp r K hf hι' o
  have hcongr : K.relabel (e ∘ ι) (injOn_comp_relabel hι hιe) = K.relabel (ι' ∘ f) (injOn_comp_relabel hf hι') :=
    relabel_congr K _ _ fun x hx => he x hx
  have htr : transport K (e ∘ ι) o = transport K (ι' ∘ f) o := transport_congr (fun x hx => he x hx) o
  calc craneYetter r (K.relabel f hf) (transport K f o)
      = craneYetter r ((K.relabel f hf).relabel ι' hι') (transport (K.relabel f hf) ι' (transport K f o)) :=
        (craneYetter_relabel_of_strictMonoOn r hι' (posMap_strictMonoOn hm') _).symm
    _ = craneYetter r (K.relabel (ι' ∘ f) (injOn_comp_relabel hf hι')) (transport K (ι' ∘ f) o) := hcomp2.symm
    _ = craneYetter r (K.relabel (e ∘ ι) (injOn_comp_relabel hι hιe)) (transport K (e ∘ ι) o) := by
        rw [hcongr, htr]
    _ = craneYetter r ((K.relabel ι hι).relabel e hιe) (transport (K.relabel ι hι) e (transport K ι o)) := hcomp1
    _ = craneYetter r (K.relabel ι hι) (transport K ι o) := by
        exact craneYetter_relabel_permOn r hP hsw m e (K.relabel ι hι) (transport K ι o) (ho.transport hι)
          (star_relabel hι hcl) (hPK m ι hι)
    _ = craneYetter r K o := craneYetter_relabel_of_strictMonoOn r hι (posMap_strictMonoOn hm) o

/-- **Ordering independence for a fixed geometric orientation**, from the swap step: the state sum of an oriented
4-complex in which every tetrahedron lies in exactly two 4-simplices does not change under a relabelling of its vertices,
injective on the vertices, with the transported orientation. -/
theorem craneYetter_relabel_of_swaps (r : ℕ) (hsw : SwapInvariance r) (K : Complex4 V) {o : Finset V → ℤ}
    (ho : K.IsOrientation o) (hcl : ∀ t ∈ K.tets, #(K.star t) = 2) {f : V → W} (hf : Set.InjOn f K.verts) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_swapsOn r (P := fun _ _ => True) (fun _ _ _ _ => trivial) (swapInvarianceOn_true hsw) K ho hcl
    (fun _ _ _ => trivial) hf

/-! ### Swaps of two values that share no 4-simplex -/

/-- The transposition of two adjacent values keeps the order of every set that does not contain both. -/
lemma swap_strictMonoOn {n : ℕ} (i : Fin n) {s : Set (Fin (n + 1))} (h : ¬ (i.castSucc ∈ s ∧ i.succ ∈ s)) :
    StrictMonoOn (Equiv.swap i.castSucc i.succ) s := by
  intro x hx y hy hxy
  have hab : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := by simp
  have n1 : ¬ ((x : ℕ) = i.castSucc ∧ (y : ℕ) = i.succ) := fun ⟨e1, e2⟩ =>
    h ⟨Fin.ext e1 ▸ hx, Fin.ext e2 ▸ hy⟩
  have n2 : ¬ ((x : ℕ) = i.succ ∧ (y : ℕ) = i.castSucc) := fun ⟨e1, e2⟩ =>
    h ⟨Fin.ext e2 ▸ hy, Fin.ext e1 ▸ hx⟩
  rw [Fin.lt_def] at hxy ⊢
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp only [Fin.ext_iff] at * <;> omega

/-- **Two adjacent values that share no 4-simplex**: their transposition keeps the state sum. -/
theorem craneYetter_swap_of_not_edge (r : ℕ) {n : ℕ} (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ)
    (i : Fin n) (h : ∀ s ∈ K.simps, ¬ (i.castSucc ∈ s ∧ i.succ ∈ s)) :
    craneYetter r (K.relabel (Equiv.swap i.castSucc i.succ) (Equiv.injective _).injOn)
      (transport K (Equiv.swap i.castSucc i.succ) o) = craneYetter r K o :=
  craneYetter_relabel_of_strictMonoOn_simps r _
    (fun s hs => swap_strictMonoOn i (s := (s : Set _)) (by simpa only [Finset.mem_coe] using h s hs)) o

end Lightlike.TV
