import Lightlike.FourD.Orientation

/-!
# Relabelling the vertices of a 4-complex

A map `f : V → W` between linearly ordered vertex types that is injective on the vertices of `K` relabels `K`
(`Complex4.relabel`). The orientation of a 4-simplex is a sign relative to the increasing order of its vertices
(`IsOrientation`), so a relabelling that changes the order of the vertices of `s` changes this reference by the sign
`tSign f s` of the permutation that `f` induces on the sorted vertices of `s` (`(-1)` to the number of pairs of `s` whose
order `f` reverses). **The transported orientation** `transport f K o` multiplies by this sign: it is the same geometric
orientation in the new labels (`IsOrientation.transport`). The signs compose (`tSign_comp`), and an order-preserving
relabelling has sign `1` (`tSign_of_strictMonoOn`).
-/

open Finset

namespace Lightlike.FourD

variable {V W U : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-! ### Signs mod 2 -/

/-- `(-1)^x` for `x` in `ℤ/2`. -/
def sgnZ (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma sgnZ_add (x y : ZMod 2) : sgnZ (x + y) = sgnZ x * sgnZ y := by
  fin_cases x <;> fin_cases y <;> decide

lemma sgnZ_zero : sgnZ 0 = 1 := rfl

lemma sgnZ_mul_self (x : ZMod 2) : sgnZ x * sgnZ x = 1 := by fin_cases x <;> decide

lemma neg_one_pow_eq_sgnZ (n : ℕ) : (-1 : ℤ) ^ n = sgnZ (n : ZMod 2) := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (ZMod.natCast_eq_zero_iff_even).2 h]; rfl
  · rw [h.neg_one_pow]
    have : (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 h
    rw [this]; rfl

/-- The indicator of a proposition in `ℤ/2`. -/
def ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

omit [LinearOrder V] in
lemma natCast_card_filter [DecidableEq V] (s : Finset V) (P : V → Prop) [DecidablePred P] :
    ((#(s.filter P) : ℕ) : ZMod 2) = ∑ u ∈ s, ind (P u) := by
  rw [card_filter]; push_cast; rfl

/-! ### The sign of a relabelling on one simplex -/

/-- The number (mod 2) of pairs of `s` whose order `f` reverses. -/
def invZ (f : V → W) (s : Finset V) : ZMod 2 := ∑ a ∈ s, ∑ b ∈ s, ind (a < b ∧ f b < f a)

/-- **The sign of the permutation that `f` induces on the sorted vertices of `s`.** -/
def tSign (f : V → W) (s : Finset V) : ℤ := sgnZ (invZ f s)

lemma tSign_mul_self (f : V → W) (s : Finset V) : tSign f s * tSign f s = 1 := sgnZ_mul_self _

lemma tSign_eq_one_or (f : V → W) (s : Finset V) : tSign f s = 1 ∨ tSign f s = -1 := by
  unfold tSign sgnZ; split_ifs <;> simp

lemma invZ_insert (f : V → W) {A : Finset V} {v : V} (hv : v ∉ A) :
    invZ f (insert v A) = invZ f A + ∑ u ∈ A, (ind (v < u ∧ f u < f v) + ind (u < v ∧ f v < f u)) := by
  unfold invZ
  rw [sum_insert hv, sum_insert hv]
  simp only [ind, lt_irrefl, false_and, ite_false, zero_add]
  rw [sum_congr rfl fun a _ => sum_insert hv, sum_add_distrib, sum_add_distrib]
  ring

/-- **The incidence numbers in the new labels**: `inc (f s) (f v) = inc s v · tSign f s · tSign f (s ∖ v)`. -/
theorem inc_image (f : V → W) {s : Finset V} (hf : Set.InjOn f s) {v : V} (hv : v ∈ s) :
    inc (s.image f) (f v) = inc s v * tSign f s * tSign f (s.erase v) := by
  have hs : s = insert v (s.erase v) := (insert_erase hv).symm
  have hA : v ∉ s.erase v := notMem_erase v s
  -- the positions as sums of indicators
  have hpos' : ((pos (s.image f) (f v) : ℕ) : ZMod 2) = ∑ u ∈ s.erase v, ind (f u < f v) := by
    unfold pos
    rw [filter_image, card_image_of_injOn (hf.mono (filter_subset _ _)), natCast_card_filter]
    conv_lhs => rw [hs]
    rw [sum_insert hA]
    simp [ind]
  have hpos : ((pos s v : ℕ) : ZMod 2) = ∑ u ∈ s.erase v, ind (u < v) := by
    unfold pos
    rw [natCast_card_filter]
    conv_lhs => rw [hs]
    rw [sum_insert hA]
    simp [ind]
  have hinv : invZ f s = invZ f (s.erase v) +
      ∑ u ∈ s.erase v, (ind (v < u ∧ f u < f v) + ind (u < v ∧ f v < f u)) := by
    conv_lhs => rw [hs]
    exact invZ_insert f hA
  -- the pointwise identity for u ≠ v
  have hpt : ∀ u ∈ s.erase v, ind (f u < f v) + ind (u < v) =
      ind (v < u ∧ f u < f v) + ind (u < v ∧ f v < f u) := by
    intro u hu
    have huv : u ≠ v := ne_of_mem_erase hu
    have hfuv : f u ≠ f v := fun h => huv (hf (mem_of_mem_erase hu) hv h)
    unfold ind
    rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne hfuv with h2 | h2 <;>
      simp [h1, h2, lt_asymm h1, lt_asymm h2]; decide
  unfold inc tSign
  rw [neg_one_pow_eq_sgnZ, neg_one_pow_eq_sgnZ, hpos', hpos, hinv, sgnZ_add]
  have hsum : ∑ u ∈ s.erase v, ind (f u < f v) =
      ∑ u ∈ s.erase v, ind (u < v) + ∑ u ∈ s.erase v, (ind (v < u ∧ f u < f v) + ind (u < v ∧ f v < f u)) := by
    rw [← sum_congr rfl hpt, sum_add_distrib]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [add_comm (∑ u ∈ s.erase v, ind (f u < f v)), ← add_assoc, h2, zero_add]
  rw [hsum, sgnZ_add]
  have h' := sgnZ_mul_self (invZ f (s.erase v))
  linear_combination (-(sgnZ (∑ u ∈ s.erase v, ind (u < v)) *
    sgnZ (∑ u ∈ s.erase v, (ind (v < u ∧ f u < f v) + ind (u < v ∧ f v < f u))))) * h'

lemma image_erase_injOn (f : V → W) {s : Finset V} (hf : Set.InjOn f s) {v : V} (hv : v ∈ s) :
    (s.erase v).image f = (s.image f).erase (f v) := by
  ext y
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨x, ⟨hxv, hx⟩, rfl⟩
    exact ⟨fun h => hxv (hf hx hv h), x, hx, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hy (h ▸ rfl), hx⟩, rfl⟩

/-- The incidence number of a simplex and a face in the new labels. -/
theorem relSign_image (f : V → W) {s : Finset V} (hf : Set.InjOn f s) {v : V} (hv : v ∈ s) :
    relSign (s.image f) ((s.erase v).image f) = relSign s (s.erase v) * tSign f s * tSign f (s.erase v) := by
  have him : (s.erase v).image f = (s.image f).erase (f v) := by
    rw [image_erase_injOn f hf hv]
  rw [him, relSign_erase (mem_image_of_mem f hv), relSign_erase hv, inc_image f hf hv]

/-- An order-preserving relabelling has sign `1`. -/
theorem tSign_of_strictMonoOn (f : V → W) {s : Finset V} (hf : StrictMonoOn f s) : tSign f s = 1 := by
  unfold tSign invZ
  rw [show (∑ a ∈ s, ∑ b ∈ s, ind (a < b ∧ f b < f a)) = 0 from ?_]
  · rfl
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  unfold ind
  rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
  rintro ⟨hab, hba⟩
  exact lt_asymm (hf ha hb hab) hba

/-! ### Relabelling a complex -/

/-- **The relabelling of `K` by a map injective on its vertices.** -/
def Complex4.relabel (K : Complex4 V) (f : V → W) (hf : Set.InjOn f K.verts) : Complex4 W where
  simps := K.simps.image (Finset.image f)
  card_eq s' hs' := by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    rw [card_image_of_injOn (hf.mono fun x hx => Complex4.mem_verts.2 ⟨s, hs, hx⟩), K.card_eq s hs]

omit [LinearOrder W] in
lemma injOn_of_mem_simps [DecidableEq W] {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) {s : Finset V} (hs : s ∈ K.simps) :
    Set.InjOn f s := hf.mono fun _ hx => Complex4.mem_verts.2 ⟨s, hs, hx⟩

/-- Two 4-simplices with the same image are equal. -/
lemma image_inj_of_simps {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) {s t : Finset V}
    (hs : s ∈ K.simps) (ht : t ∈ K.simps) (h : s.image f = t.image f) : s = t := by
  have hsv : (s : Set V) ⊆ K.verts := fun x hx => Complex4.mem_verts.2 ⟨s, hs, hx⟩
  have htv : (t : Set V) ⊆ K.verts := fun x hx => Complex4.mem_verts.2 ⟨t, ht, hx⟩
  ext x
  constructor
  · intro hx
    have : f x ∈ t.image f := h ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [hf (htv hy) (hsv hx) hyx] at hy
  · intro hx
    have : f x ∈ s.image f := h.symm ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [hf (hsv hy) (htv hx) hyx] at hy

/-- **The transported orientation**: the same geometric orientation in the new labels. -/
def transport (K : Complex4 V) (f : V → W) (o : Finset V → ℤ) (s' : Finset W) : ℤ :=
  ∑ s ∈ K.simps.filter (fun s => s.image f = s'), o s * tSign f s

lemma transport_image {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) (o : Finset V → ℤ) {s : Finset V}
    (hs : s ∈ K.simps) : transport K f o (s.image f) = o s * tSign f s := by
  unfold transport
  rw [show K.simps.filter (fun t => t.image f = s.image f) = {s} from ?_, sum_singleton]
  ext t
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨ht, h⟩ => image_inj_of_simps hf ht hs h, fun h => by subst h; exact ⟨hs, rfl⟩⟩

/-- **A transported orientation is an orientation.** -/
theorem Complex4.IsOrientation.transport {K : Complex4 V} {o : Finset V → ℤ} (ho : K.IsOrientation o) {f : V → W}
    (hf : Set.InjOn f K.verts) : (K.relabel f hf).IsOrientation (Lightlike.FourD.transport K f o) where
  sign s' hs' := by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    rw [transport_image hf o hs]
    rcases ho.sign s hs with h | h <;> rcases tSign_eq_one_or f s with h' | h' <;> simp [h, h']
  coherent s1' hs1' s2' hs2' hne t' ht' h1 h2 := by
    obtain ⟨s1, hs1, rfl⟩ := mem_image.1 hs1'
    obtain ⟨s2, hs2, rfl⟩ := mem_image.1 hs2'
    have hne' : s1 ≠ s2 := fun h => hne (h ▸ rfl)
    obtain ⟨u, hu, hut⟩ := Complex4.mem_faces.1 ht'
    have h4 : #t' = 4 := hut.2
    -- t' is the image of the face t1 = s1 ∖ v1 of s1
    have hc1 : #(s1.image f) = #t' + 1 := by
      rw [card_image_of_injOn (injOn_of_mem_simps hf hs1), K.card_eq s1 hs1, h4]
    obtain ⟨w1, hw1, hw1t⟩ := exists_eq_erase h1 hc1
    obtain ⟨v1, hv1, rfl⟩ := mem_image.1 hw1
    have hc2 : #(s2.image f) = #t' + 1 := by
      rw [card_image_of_injOn (injOn_of_mem_simps hf hs2), K.card_eq s2 hs2, h4]
    obtain ⟨w2, hw2, hw2t⟩ := exists_eq_erase h2 hc2
    obtain ⟨v2, hv2, rfl⟩ := mem_image.1 hw2
    rw [← image_erase_injOn f (injOn_of_mem_simps hf hs1) hv1] at hw1t
    rw [← image_erase_injOn f (injOn_of_mem_simps hf hs2) hv2] at hw2t
    -- the two faces have the same image, hence are equal
    have hsub1 : s1.erase v1 ⊆ s1 := erase_subset _ _
    have hsub2 : s2.erase v2 ⊆ s2 := erase_subset _ _
    have hteq : s1.erase v1 = s2.erase v2 := by
      have hv : ∀ x ∈ s1.erase v1, x ∈ K.verts := fun x hx => Complex4.mem_verts.2 ⟨s1, hs1, hsub1 hx⟩
      have hv' : ∀ x ∈ s2.erase v2, x ∈ K.verts := fun x hx => Complex4.mem_verts.2 ⟨s2, hs2, hsub2 hx⟩
      ext x
      constructor
      · intro hx
        have : f x ∈ (s2.erase v2).image f := hw2t ▸ hw1t ▸ mem_image_of_mem f hx
        obtain ⟨y, hy, hyx⟩ := mem_image.1 this
        rwa [hf (hv' y hy) (hv x hx) hyx] at hy
      · intro hx
        have : f x ∈ (s1.erase v1).image f := hw1t ▸ hw2t ▸ mem_image_of_mem f hx
        obtain ⟨y, hy, hyx⟩ := mem_image.1 this
        rwa [hf (hv y hy) (hv' x hx) hyx] at hy
    have ht : s1.erase v1 ∈ K.tets := Complex4.mem_faces.2 ⟨s1, hs1, hsub1, by
      rw [card_erase_of_mem hv1, K.card_eq s1 hs1]⟩
    have hco := ho.coherent s1 hs1 s2 hs2 hne' (s1.erase v1) ht hsub1 (hteq ▸ hsub2)
    rw [hw1t, transport_image hf o hs1, transport_image hf o hs2, relSign_image f (injOn_of_mem_simps hf hs1) hv1]
    rw [show (s1.erase v1).image f = (s2.erase v2).image f by rw [hteq],
      relSign_image f (injOn_of_mem_simps hf hs2) hv2, ← hteq]
    have e1 := tSign_mul_self f s1
    have e2 := tSign_mul_self f s2
    linear_combination (tSign f (s1.erase v1)) * hco +
      (tSign f (s1.erase v1) * o s1 * relSign s1 (s1.erase v1)) * e1 +
      (tSign f (s1.erase v1) * o s2 * relSign s2 (s1.erase v1)) * e2

/-! ### Composition -/

lemma ind_lt_add_ind_gt {a b : V} (h : a ≠ b) : ind (a < b) + ind (b < a) = 1 := by
  rcases lt_or_gt_of_ne h with h1 | h1 <;> simp [ind, h1, lt_asymm h1]

/-- A double sum over a finite set with zero diagonal, as a sum over the pairs `a < b` of both orders. -/
lemma sum_pairs {s : Finset V} (F : V → V → ZMod 2) (hd : ∀ a, F a a = 0) :
    ∑ a ∈ s, ∑ b ∈ s, F a b = ∑ a ∈ s, ∑ b ∈ s, ind (a < b) * (F a b + F b a) := by
  have h1 : ∑ a ∈ s, ∑ b ∈ s, ind (a < b) * F b a = ∑ a ∈ s, ∑ b ∈ s, ind (b < a) * F a b := sum_comm
  simp_rw [mul_add, sum_add_distrib, h1, ← sum_add_distrib, ← add_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab; simp [hd]
  · rw [ind_lt_add_ind_gt hab, one_mul]

/-- **The signs compose**: `tSign (g ∘ f) s = tSign f s · tSign g (f s)`. -/
theorem tSign_comp (f : V → W) (g : W → U) {s : Finset V} (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    tSign (g ∘ f) s = tSign f s * tSign g (s.image f) := by
  unfold tSign
  rw [← sgnZ_add]
  congr 1
  have himg : invZ g (s.image f) = ∑ a ∈ s, ∑ b ∈ s, ind (f a < f b ∧ g (f b) < g (f a)) := by
    unfold invZ
    rw [sum_image (fun x hx y hy h => hf hx hy h)]
    exact sum_congr rfl fun a _ => sum_image (fun x hx y hy h => hf hx hy h)
  rw [himg]
  unfold invZ
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  conv_lhs => rw [sum_pairs _ (fun a => by simp [ind])]
  conv_rhs => rw [sum_pairs _ (fun a => by simp [ind])]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases hab : a < b
  · have hfne : f a ≠ f b := fun h => (ne_of_lt hab) (hf ha hb h)
    have hgne : g (f a) ≠ g (f b) := fun h => hfne (hg (mem_image_of_mem f ha) (mem_image_of_mem f hb) h)
    simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne hfne with h1 | h1 <;> rcases lt_or_gt_of_ne hgne with h2 | h2 <;>
      simp [ind, hab, lt_asymm hab, h1, h2, lt_asymm h1, lt_asymm h2] <;> decide
  · simp [ind, hab]

/-- The relabelled complex has the image of the vertices. -/
lemma verts_relabel (K : Complex4 V) (f : V → W) (hf : Set.InjOn f K.verts) :
    (K.relabel f hf).verts = K.verts.image f := by
  ext y
  simp only [Complex4.mem_verts, Complex4.relabel, mem_image]
  constructor
  · rintro ⟨s', ⟨s, hs, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
  · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
    exact ⟨s.image f, ⟨s, hs, rfl⟩, mem_image_of_mem f hx⟩

omit [LinearOrder U] in
lemma injOn_comp_relabel [DecidableEq U] {K : Complex4 V} {f : V → W} (hf : Set.InjOn f K.verts) {g : W → U}
    (hg : Set.InjOn g (K.relabel f hf).verts) : Set.InjOn (g ∘ f) K.verts := by
  intro x hx y hy h
  rw [verts_relabel] at hg
  exact hf hx hy (hg (mem_image_of_mem f hx) (mem_image_of_mem f hy) h)

/-- **Relabellings compose.** -/
theorem relabel_relabel (K : Complex4 V) {f : V → W} (hf : Set.InjOn f K.verts) {g : W → U}
    (hg : Set.InjOn g (K.relabel f hf).verts) :
    (K.relabel f hf).relabel g hg = K.relabel (g ∘ f) (injOn_comp_relabel hf hg) := by
  ext1
  simp only [Complex4.relabel, image_image]
  refine image_congr fun s _ => ?_
  simp [image_image]

/-- **Transports compose** on the 4-simplices. -/
theorem transport_transport {K : Complex4 V} {o : Finset V → ℤ} {f : V → W} (hf : Set.InjOn f K.verts) {g : W → U}
    (hg : Set.InjOn g (K.relabel f hf).verts) {s : Finset V} (hs : s ∈ K.simps) :
    transport (K.relabel f hf) g (transport K f o) ((s.image f).image g) =
      transport K (g ∘ f) o (s.image (g ∘ f)) := by
  have hs' : s.image f ∈ (K.relabel f hf).simps := mem_image_of_mem _ hs
  rw [transport_image hg _ hs', transport_image hf o hs, transport_image (injOn_comp_relabel hf hg) o hs,
    tSign_comp f g (injOn_of_mem_simps hf hs) (injOn_of_mem_simps hg hs')]
  ring

/-! ### An adjacent transposition -/

/-- The transposition of the values `i` and `i + 1` reverses exactly one pair: its sign on `s` is `-1` iff `s` contains
both. -/
theorem tSign_swap {n : ℕ} (i : Fin n) (s : Finset (Fin (n + 1))) :
    tSign (Equiv.swap i.castSucc i.succ) s = if i.castSucc ∈ s ∧ i.succ ∈ s then -1 else 1 := by
  have key : ∀ a b : Fin (n + 1), (a < b ∧ Equiv.swap i.castSucc i.succ b < Equiv.swap i.castSucc i.succ a) ↔
      (a = i.castSucc ∧ b = i.succ) := by
    intro a b
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    constructor
    · intro h
      split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp only [Fin.lt_def, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · rintro ⟨rfl, rfl⟩
      simp [Fin.lt_def, Fin.ext_iff]
  unfold tSign invZ
  simp_rw [ind, key]
  by_cases h : i.castSucc ∈ s ∧ i.succ ∈ s
  · rw [ite_eq_left h]
    rw [sum_eq_single_of_mem i.castSucc h.1 (fun a _ ha => sum_eq_zero fun b _ => by simp [ha])]
    rw [sum_eq_single_of_mem i.succ h.2 (fun b _ hb => by simp [hb])]
    simp; rfl
  · rw [ite_eq_right h]
    rw [sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_]
    · rfl
    · rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; exact h ⟨ha, hb⟩

end Lightlike.FourD
