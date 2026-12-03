import Lightlike.TuraevViro.NetBraid
import Lightlike.TuraevViro.CraneYetterStarSum

/-!
# Removing the crossings of a crossed gluing

The inverse bundle crossing undoes the bundle crossing from either side (`bundleX_mul_inv`, with main's
`bundleX_inv_mul`). So a dual vertex followed by the inverse crossing of its legs, inside a closed word at a root of
unity, is the inverse twist eigenvalue times the dual vertex with its legs exchanged (`closedVal_slot_braid_W_inv`), the
companion of `closedVal_slot_braid_W`. Splitting a node at a slot into continuous families (`NodeKind.word_split_root`),
both crossings of a crossed slot come off as twist eigenvalues (`NodeKind.word_slot_unbraid`). Through a crossed gluing
of an edge star the legs match in reverse order (`StarTree.legs_parent_swap`), so a crossed node on the assignment of a
colouring is a phase times the Crane–Yetter vertex of that colouring (`StarTree.vVal_gOf_crossed`).
-/

open Lightlike.TemperleyLieb Filter Topology Finset

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The crossings of a strand moved past a block, then the inverse crossings moving it back, cancel. -/
lemma strandT_mul_bundleX_inv_one (a : kˣ) (t : ℕ) : ∀ m,
    strandT (a : k) (eA a) t m * bundleX ((a : k)⁻¹) (eA a) t 1 m = 1
  | 0 => by simp [bundleX, strandT]
  | m + 1 => by
    have hc : cross (a : k) (eA a) (t + m) * cross ((a : k)⁻¹) (eA a) (t + m) = 1 := by
      have := cross_mul_crossInv (a := (a : k)) a.ne_zero (isTL_eA a) (t + m)
      simpa [crossInv, cross, inv_inv] using this
    simp only [bundleX, strandT, one_mul]
    rw [show t + m + 0 = t + m by ring, mul_assoc, ← mul_assoc (cross _ _ _), hc, one_mul,
      strandT_mul_bundleX_inv_one a t m]

/-- **The bundle crossing undoes the inverse bundle crossing**: `X(s; m, b) · X⁻(s; b, m) = 1`. -/
theorem bundleX_mul_inv (a : kˣ) (s m : ℕ) : ∀ b,
    bundleX (a : k) (eA a) s m b * bundleX ((a : k)⁻¹) (eA a) s b m = 1
  | 0 => by simp [bundleX, bundleX_zero_block_gen]
  | b + 1 => by
    rw [bundleX_split_last (isTL_eA_inv a) s b m, bundleX]
    calc strandT (a : k) (eA a) (s + b) m * bundleX (a : k) (eA a) s m b *
          (bundleX ((a : k)⁻¹) (eA a) s b m * bundleX ((a : k)⁻¹) (eA a) (s + b) 1 m)
        = strandT (a : k) (eA a) (s + b) m * (bundleX (a : k) (eA a) s m b * bundleX ((a : k)⁻¹) (eA a) s b m) *
            bundleX ((a : k)⁻¹) (eA a) (s + b) 1 m := by simp only [mul_assoc]
      _ = 1 := by rw [bundleX_mul_inv a s m b, mul_one, strandT_mul_bundleX_inv_one]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ} {θ₀ : ℝ}

/-- **The inverse braiding of a dual vertex in a closed word at a root of unity**: with a costate `T` above the slot at
`s` and a state `B` below it, `⟨T · sh_s (W(b, m; i) X⁻(0; m, b)) · B⟩ = λ(m, b; i)⁻¹ ⟨T · sh_s W(m, b; i) · B⟩`. -/
theorem closedVal_slot_braid_W_inv (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t m b i : ℕ} (him : i ≤ m)
    (hib : i ≤ b) (hm : m ≤ r - 2) (hb : b ≤ r - 2) (he : m + b - 2 * i ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hTc : EntryCont (s + (m + b - 2 * i) + t) 0 T θ₀) (hBc : EntryCont 0 (s + (m + b) + t) B θ₀) :
    closedVal (T θ₀ * sh s (Wop (qE θ₀) b m i *
        bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 m b) * B θ₀) =
      (twistEig (aHalf θ₀) m b i)⁻¹ * closedVal (T θ₀ * sh s (Wop (qE θ₀) m b i) * B θ₀) := by
  have he' : ∀ θ, eA (aHalf θ) = (modelE (qE θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    funext j; simp only [eA, aHalf_sq]
  -- the state with the inverse crossing absorbed
  set B' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    sh s (bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) 0 m b) * B θ with hB'
  have cX : EntryCont (s + (m + b) + t) (s + (m + b) + t)
      (fun θ => sh s (bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) 0 m b : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
    have h := entryCont_bundleX_inv (N := s + (m + b) + t) θ₀ s m b (by omega)
    refine h.congr fun θ => ?_
    rw [← he' θ, sh_bundleX_gen]
  have hB'c : EntryCont 0 (s + (b + m) + t) B' θ₀ := (cX.mul hBc).cast_counts rfl (by omega)
  have key := closedVal_slot_braid_W hθ₀ hr (s := s) (t := t) him hib hm hb he hTc hB'c
  have hlam : twistEig (aHalf θ₀) m b i ≠ 0 := by
    have ha : ((aHalf θ₀ : ℂˣ) : ℂ) ≠ 0 := (aHalf θ₀).ne_zero
    unfold twistEig
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero ha))))
      (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (inv_ne_zero ha))))
  -- the crossing and the inverse crossing cancel on the left side of `key`
  have hcancel : bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 b m *
      bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 m b = 1 := by
    rw [← he' θ₀, Units.val_inv_eq_inv_val]; exact bundleX_mul_inv (aHalf θ₀) 0 b m
  have hL : closedVal (T θ₀ * sh s (Wop (qE θ₀) m b i * bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 b m) *
      B' θ₀) = closedVal (T θ₀ * sh s (Wop (qE θ₀) m b i) * B θ₀) := by
    simp only [hB', sh_mul, mul_assoc]
    rw [← mul_assoc (sh s (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 b m : Module.End ℂ (ModelSpace ℂ))),
      ← sh_mul, hcancel, sh_one, one_mul]
  have hR : closedVal (T θ₀ * sh s (Wop (qE θ₀) b m i) * B' θ₀) = closedVal (T θ₀ * sh s (Wop (qE θ₀) b m i *
      bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 m b) * B θ₀) := by
    simp only [hB', sh_mul, mul_assoc]
  rw [← hR]
  rw [hL] at key
  rw [key, inv_mul_cancel_left₀ hlam]

/-- **A node splits at any slot** into continuous families: the word with `X` in the slot `m̂` is `A · sh_s X · B`, with
`A` a costate on the end side and `B` a state on the start side of the slot. -/
theorem NodeKind.word_split_root (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (θ₀ : ℝ) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (κ.srcW J m' + w) (κ.tgtW J m' + w) (fun θ => D θ m') θ₀) :
    ∃ A B : ℝ → Module.End ℂ (ModelSpace ℂ), ∃ t : ℕ,
      (∀ θ X, κ.word J θ (Function.update (D θ) m X) = A θ * sh (slotPos J m) X * B θ) ∧
      (∀ w, EntryCont (slotPos J m + κ.tgtW J m + t + w) w A θ₀) ∧
      (∀ w, EntryCont w (slotPos J m + κ.srcW J m + t + w) B θ₀) := by
  simp only [NodeKind.srcW_eq, NodeKind.tgtW_eq] at hD hDc ⊢
  by_cases h : κ.refl
  · simp only [h, ↓reduceIte] at hD hDc ⊢
    obtain ⟨A, B, t, heq, -, -, hA, hB⟩ := net15jDR_split_root J κ.inv θ₀ m hD hDc
    exact ⟨A, B, t, fun θ X => by simp only [NodeKind.word, h, ↓reduceIte]; exact heq θ X, hA, hB⟩
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hD hDc ⊢
    obtain ⟨A, B, t, heq, -, -, hA, hB⟩ := net15jDQ_split_root J κ.inv θ₀ m hD hDc
    exact ⟨A, B, t, fun θ X => by simp only [NodeKind.word, h, ↓reduceIte, Bool.false_eq_true]; exact heq θ X, hA, hB⟩

/-- **Removing the two crossings of a crossed slot** of a node at a root of unity: the slot word
`X(0; u, v) · V(u, v; i) · W(p₂, p₁; j) · X⁻(0; p₁, p₂)` (end legs `(v, u)`, start legs `(p₁, p₂)`) is
`λ(u, v; i) λ(p₁, p₂; j)⁻¹` times the dumbbell `V(v, u; i) · W(p₁, p₂; j)` of the slot's own legs. -/
theorem NodeKind.word_slot_unbraid (κ : NodeKind) (J : Finset (Fin 5) → ℕ) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (κ.srcW J m' + w) (κ.tgtW J m' + w) (fun θ => D θ m') θ₀)
    {u v p₁ p₂ i j : ℕ} (ht : κ.slotTgt J m = (v, u)) (hs : κ.slotSrc J m = (p₁, p₂)) (hiu : i ≤ u) (hiv : i ≤ v)
    (hjp : j ≤ p₁) (hjq : j ≤ p₂) (hu : u ≤ r - 2) (hv : v ≤ r - 2) (hp : p₁ ≤ r - 2) (hq : p₂ ≤ r - 2)
    (he : u + v - 2 * i = p₁ + p₂ - 2 * j) (hlev : u + v - 2 * i ≤ r - 2) :
    closedVal (κ.word J θ₀ (Function.update (D θ₀) m
        (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 u v * Vop (qE θ₀) u v i *
          (Wop (qE θ₀) p₂ p₁ j * bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 p₁ p₂)))) =
      twistEig (aHalf θ₀) u v i * (twistEig (aHalf θ₀) p₁ p₂ j)⁻¹ *
        closedVal (κ.word J θ₀ (Function.update (D θ₀) m (Vop (qE θ₀) v u i * Wop (qE θ₀) p₁ p₂ j))) := by
  obtain ⟨A, B, t, heq, hA, hB⟩ := κ.word_split_root J θ₀ m hD hDc
  set s := slotPos J m
  have htW : κ.tgtW J m = v + u := by unfold NodeKind.tgtW; rw [ht]
  have hsW : κ.srcW J m = p₁ + p₂ := by unfold NodeKind.srcW; rw [hs]
  have hd0 : ∀ k, k < r - 1 → chebD (loopVal (qE θ₀)) k ≠ 0 := fun k hk => hθ₀.chebD_ne hr (by omega)
  set e := u + v - 2 * i with hedef
  -- continuity of the pieces
  have cA : EntryCont (s + (u + v) + t) 0 A θ₀ := (hA 0).cast_counts (by rw [htW]; omega) rfl
  have cB : EntryCont 0 (s + (p₁ + p₂) + t) B θ₀ := (hB 0).cast_counts rfl (by rw [hsW]; omega)
  have cW : EntryCont (s + e + t + 2 * j) (s + e + t)
      (fun θ => sh s (Wop (qE θ) p₂ p₁ j : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Wop (N := r - 1) θ₀ hjq hjp (by omega) (by omega) (by omega) (by omega) hd0
  have cX : EntryCont (s + (p₁ + p₂) + t) (s + (p₁ + p₂) + t)
      (fun θ => sh s (bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) 0 p₁ p₂ : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
    have h := entryCont_bundleX_inv (N := s + (p₁ + p₂) + t) θ₀ s p₁ p₂ (by omega)
    refine h.congr fun θ => ?_
    have he' : eA (aHalf θ) = (modelE (qE θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) := by
      funext k; simp only [eA, aHalf_sq]
    rw [← he', sh_bundleX_gen]
  have cV : EntryCont (s + e + t) (s + e + t + 2 * i)
      (fun θ => sh s (Vop (qE θ) v u i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Vop (N := r - 1) θ₀ hiv hiu (by omega) (by omega) (by omega) (by omega) hd0
  -- first the vertex crossing
  have hB' : EntryCont 0 (s + e + t) (fun θ => sh s (Wop (qE θ) p₂ p₁ j *
      bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) 0 p₁ p₂) * B θ) θ₀ :=
    have cX' : EntryCont (s + e + t + 2 * j) (s + e + t + 2 * j) (fun θ =>
        sh s (bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) 0 p₁ p₂ : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
      cX.cast_counts (by omega) (by omega)
    have cB' : EntryCont 0 (s + e + t + 2 * j) B θ₀ := cB.cast_counts rfl (by omega)
    ((cW.mul cX').mul cB').congr fun θ => by simp only [sh_mul, mul_assoc]
  have k1 := closedVal_slot_braid hθ₀ hr (s := s) (t := t) hiu hiv hu hv hlev
    (T := A) (B := fun θ => sh s (Wop (qE θ) p₂ p₁ j *
      bundleX (((aHalf θ)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ)) 0 p₁ p₂) * B θ) cA hB'
  -- then the dual vertex crossing
  have hT' : EntryCont (s + (p₁ + p₂ - 2 * j) + t) 0 (fun θ => A θ * sh s (Vop (qE θ) v u i)) θ₀ :=
    (cA.mul (cV.cast_counts rfl (by omega))).cast_counts (by omega) rfl
  have k2 := closedVal_slot_braid_W_inv hθ₀ hr (s := s) (t := t) (m := p₁) (b := p₂) hjp hjq hp hq (by omega)
    (T := fun θ => A θ * sh s (Vop (qE θ) v u i)) (B := B) hT' cB
  rw [heq, heq]
  have l1 : A θ₀ * sh s (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 u v * Vop (qE θ₀) u v i *
      (Wop (qE θ₀) p₂ p₁ j * bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 p₁ p₂)) * B θ₀ =
      A θ₀ * sh s (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 u v * Vop (qE θ₀) u v i) *
        (sh s (Wop (qE θ₀) p₂ p₁ j * bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 p₁ p₂) * B θ₀) := by
    simp only [sh_mul, mul_assoc]
  have l2 : A θ₀ * sh s (Vop (qE θ₀) v u i) * (sh s (Wop (qE θ₀) p₂ p₁ j *
      bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 p₁ p₂) * B θ₀) =
      A θ₀ * sh s (Vop (qE θ₀) v u i) * sh s (Wop (qE θ₀) p₂ p₁ j *
        bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 p₁ p₂) * B θ₀ := by simp only [mul_assoc]
  have l3 : A θ₀ * sh s (Vop (qE θ₀) v u i) * sh s (Wop (qE θ₀) p₁ p₂ j) * B θ₀ =
      A θ₀ * sh s (Vop (qE θ₀) v u i * Wop (qE θ₀) p₁ p₂ j) * B θ₀ := by simp only [sh_mul, mul_assoc]
  rw [l1, k1, l2, k2, l3]
  ring

namespace StarTree

variable {V : Type*} [LinearOrder V] {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
  (col : Finset V → ℕ) (o : Finset V → ℤ)

/-- **Through a crossed gluing the legs match in reverse order**: the start and end legs of the parent's slot are the end
and start legs of the child's slot, each pair exchanged. -/
lemma legs_parent_swap {c : Fin #S} (hc : starNode S c ≠ T.root) (hx : T.xUp hS c = true) :
    (T.toGlue hS col o).src (T.parentIdx c) (T.pslot hS c) = ((T.toGlue hS col o).tgt c (T.cslot hS c)).swap ∧
      (T.toGlue hS col o).tgt (T.parentIdx c) (T.pslot hS c) = ((T.toGlue hS col o).src c (T.cslot hS c)).swap := by
  have hk := T.isKid_parent hS hc
  have ht4 : #(T.upTet c) = 4 := T.parent_tet _ (starNode_mem S c) hc
  have htc : slotTet (starNode S c) (hS _ (starNode_mem S c)) (T.cslot hS c) = T.upTet c := by
    unfold cslot
    exact slotTet_slotOf _ _ (by rw [upTet]; exact Finset.inter_subset_left) ht4
  have htp : slotTet (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _)) (T.pslot hS c) = T.upTet c := by
    rw [← hk.2.2, upTet, T.starNode_parentIdx hc]
  have hpar : ((T.pslot hS c : Fin 5) : ℕ) % 2 ≠ ((T.cslot hS c : Fin 5) : ℕ) % 2 := by
    simpa [xUp] using hx
  have hrefl := T.refl_child hS col o hc
  have eqf : ∀ (u : Finset V) (hu : #u = 4) (j : Fin 4), u = T.upTet c →
      u.erase (u.orderEmbOfFin hu j) = (T.upTet c).erase ((T.upTet c).orderEmbOfFin ht4 j) := by
    rintro u hu j rfl; rfl
  have face : ∀ (x : Fin #S) (mx : Fin 5), slotTet (starNode S x) (hS _ (starNode_mem S x)) mx = T.upTet c →
      ∀ j : Fin 4, tetFace (starNode S x) (hS _ (starNode_mem S x)) mx j =
        (T.upTet c).erase ((T.upTet c).orderEmbOfFin ht4 j) := by
    intro x mx hx j
    rw [tetFace_eq]; exact eqf _ _ j hx
  have hLp := slotLow_vert col _ (hS _ (starNode_mem S (T.parentIdx c))) (T.pslot hS c)
  have hUp := slotUp_vert col _ (hS _ (starNode_mem S (T.parentIdx c))) (T.pslot hS c)
  have hLc := slotLow_vert col _ (hS _ (starNode_mem S c)) (T.cslot hS c)
  have hUc := slotUp_vert col _ (hS _ (starNode_mem S c)) (T.cslot hS c)
  simp only [face _ _ htp, face _ _ htc] at hLp hUp hLc hUc
  have eJp : (T.toGlue hS col o).J (T.parentIdx c) =
      revJ (vertJ col (starNode S (T.parentIdx c)) (hS _ (starNode_mem S _))) := rfl
  have eJc : (T.toGlue hS col o).J c = revJ (vertJ col (starNode S c) (hS _ (starNode_mem S _))) := rfl
  simp only [GlueTree.src, GlueTree.tgt, NodeKind.slotSrc, NodeKind.slotTgt, eJp, eJc, hrefl]
  rcases Nat.mod_two_eq_zero_or_one ((T.pslot hS c : Fin 5) : ℕ) with h1 | h1
  · have h2 : ((T.cslot hS c : Fin 5) : ℕ) % 2 = 1 := by omega
    simp only [h1, h2, zero_ne_one, ↓reduceIte] at hLp hUp hLc hUc
    cases ((T.toGlue hS col o).kind (T.parentIdx c)).refl <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLp, hUp, hLc, hUc, Prod.swap_prod_mk] <;>
      exact ⟨trivial, trivial⟩
  · have h2 : ((T.cslot hS c : Fin 5) : ℕ) % 2 = 0 := by omega
    simp only [h1, h2, zero_ne_one, ↓reduceIte] at hLp hUp hLc hUc
    cases ((T.toGlue hS col o).kind (T.parentIdx c)).refl <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLp, hUp, hLc, hUc, Prod.swap_prod_mk] <;>
      exact ⟨trivial, trivial⟩

/-- Off the slot towards the parent, the slot words of a node on the assignment of a colouring are the dumbbells of that
colouring. -/
lemma vWords_gOf_off (θ₀ : ℝ) (col' : Finset V → ℕ) (c : Fin #S) (m : Fin 5)
    (hm0 : ¬ (starNode S c ≠ T.root ∧ m = T.cslot hS c))
    (hagree : col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
      col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) ∨ m ∈ (T.toGlue hS col o).kidSet c)
    (hadm : Net15jAdmissible ((T.toGlue hS col o).J c) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))))) :
    T.vWords hS col o θ₀ (T.gOf hS col o col') c m =
      ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c)
        (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ₀ m := by
  have hI' : ∀ m, revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))) m =
      col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) := fun m => revI_vertI_apply _ _ _ m
  unfold vWords
  by_cases hm : m ∈ (T.toGlue hS col o).kidSet c
  · simp only [hm, ↓reduceIte, GlueTree.chanDumb, gOf]
    obtain ⟨t1, t2⟩ := kind_triads ((T.toGlue hS col o).kind c) hadm m
    rw [hI'] at t1 t2
    obtain ⟨e1, -, -⟩ := t1.arms
    obtain ⟨e2, -, -⟩ := t2.arms
    exact NodeKind.dumb_eq_colDumb _ _ θ₀ m (by unfold arms15 at *; unfold GlueTree.src at *; omega)
      (by unfold arms15 at *; unfold GlueTree.tgt at *; omega)
      (by unfold arms15 at *; unfold GlueTree.src GlueTree.tgt at *; omega)
      (by rw [hI']; unfold arms15 at *; unfold GlueTree.src at *; omega)
  · simp only [hm, ↓reduceIte, hm0, GlueTree.nodeDumb, NodeKind.colDumb]
    have hc : col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
        col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) := hagree.resolve_right hm
    rw [hI', hc]
    rfl

/-- The colour dumbbells of an admissible colouring are words of their slots. -/
lemma isTLWord_colDumb (κ : NodeKind) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (hT : Net15jAdmissible J I) (θ : ℝ)
    (m : Fin 5) : IsTLWord (qE θ) (κ.srcW J m) (κ.tgtW J m) (κ.colDumb J I θ m) := by
  obtain ⟨t1, t2⟩ := kind_triads κ hT m
  obtain ⟨e1, x1, y1⟩ := t1.arms
  obtain ⟨e2, x2, y2⟩ := t2.arms
  exact κ.isTLWord_dumb J θ m x1 y1 x2 y2 (by unfold arms15 at *; omega)

/-- The colour dumbbells of an admissible colouring within the level have continuous entries. -/
lemma entryCont_colDumb (κ : NodeKind) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (hT : Net15jAdmissible J I)
    {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (m : Fin 5) (w : ℕ) : EntryCont (κ.srcW J m + w) (κ.tgtW J m + w) (fun θ => κ.colDumb J I θ m) θ₀ := by
  obtain ⟨t1, t2⟩ := kind_triads κ hT m
  obtain ⟨e1, x1, y1⟩ := t1.arms
  obtain ⟨e2, x2, y2⟩ := t2.arms
  have := hI m
  exact κ.entryCont_dumb J hθ₀ hr hJ m x1 y1 x2 y2 (by omega)
    (by omega) w

/-- **A crossed node on the assignment of a colouring is a phase times the Crane–Yetter vertex of that colouring** at
`θ₀ = -π/r`: the crossings of its slot towards the parent come off as `λ(u, v; i) λ(p₁, p₂; j)⁻¹`, `(u, v)` the start legs
of the parent's slot and `(p₁, p₂)` those of the node's slot, `i`, `j` the channels of the colour of the tetrahedron. -/
theorem vVal_gOf_crossed (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
      a = b ∨ a = c ∨ b = c) {r : ℕ} (hr : 2 ≤ r) (col' : Finset V → ℕ) (c : Fin #S)
    (hcr : starNode S c ≠ T.root) (hxc : T.xUp hS c = true)
    (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F)
    (hagree : ∀ m, m ≠ T.cslot hS c → col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
      col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) ∨ m ∈ (T.toGlue hS col o).kidSet c)
    (hadm : ∀ n : Fin #S, Net15jAdmissible ((T.toGlue hS col o).J n)
      (revI (vertI col' (starNode S n) (hS _ (starNode_mem S n)))))
    (hJG : ∀ s, (T.toGlue hS col o).J c s ≤ r - 2)
    (hinv : ((T.toGlue hS col o).kind c).inv = true ↔ o (starNode S c) ≠ 1)
    (hT : Net15jAdmissible (vertJ col' (starNode S c) (hS _ (starNode_mem S c)))
      (vertI col' (starNode S c) (hS _ (starNode_mem S c))))
    (hJ : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2)
    (hI : ∀ m, revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))) m ≤ r - 2)
    (hq : ∀ a b e : ℕ, IsTriad a b e → a ≤ r - 2 → b ≤ r - 2 → e ≤ r - 2 → qAdm r a b e) :
    T.vVal hS col o (-(Real.pi / r)) (T.gOf hS col o col') c =
      twistEig (aHalf (-(Real.pi / r))) ((T.toGlue hS col o).src (T.parentIdx c) (T.pslot hS c)).1
          ((T.toGlue hS col o).src (T.parentIdx c) (T.pslot hS c)).2
          (T.gOf hS col o col' (T.parentIdx c, T.pslot hS c)).1 *
        (twistEig (aHalf (-(Real.pi / r))) ((T.toGlue hS col o).src c (T.cslot hS c)).1
          ((T.toGlue hS col o).src c (T.cslot hS c)).2
          ((T.toGlue hS col o).endChan (T.parentIdx c) (T.pslot hS c)
            (T.gOf hS col o col' (T.parentIdx c, T.pslot hS c)).1))⁻¹ *
        cyVertexAt r col' (starNode S c) (o (starNode S c)) := by
  set θ₀ := -(Real.pi / r) with hθdef
  have hθ₀ : IsRootAngle r θ₀ := Or.inr rfl
  set p := T.parentIdx c
  set ps := T.pslot hS c
  set cs := T.cslot hS c
  have hk := T.isKid_parent hS hcr
  have hkp : ps ∈ (T.toGlue hS col o).kidSet p := (T.toGlue_kidSet hS col o).2 ⟨c, hk⟩
  have hkid := T.kid_parent hS col o hpm hcr
  have hcs : cs ∉ (T.toGlue hS col o).kidSet c := by
    have hn := T.toGlue_hcons hS col o hpm _ _ _ _ _ _ hkid
    intro hmem
    have := (Finset.mem_filter.1 hmem).2
    rw [hn] at this
    exact absurd this (by simp)
  have htet : slotTet (starNode S p) (hS _ (starNode_mem S p)) ps =
      slotTet (starNode S c) (hS _ (starNode_mem S c)) cs :=
    (T.toGlue_kid hS col o hkid).2.symm
  obtain ⟨hsp, htp⟩ := T.legs_parent_swap hS col o hcr hxc
  set u := ((T.toGlue hS col o).src p ps).1
  set v := ((T.toGlue hS col o).src p ps).2
  set p₁ := ((T.toGlue hS col o).src c cs).1
  set p₂ := ((T.toGlue hS col o).src c cs).2
  have ht : ((T.toGlue hS col o).kind c).slotTgt ((T.toGlue hS col o).J c) cs = (v, u) := by
    have : (T.toGlue hS col o).tgt c cs = ((T.toGlue hS col o).src p ps).swap := by rw [hsp, Prod.swap_swap]
    exact this
  have hs : ((T.toGlue hS col o).kind c).slotSrc ((T.toGlue hS col o).J c) cs = (p₁, p₂) := rfl
  have htp' : (T.toGlue hS col o).tgt p ps = (p₂, p₁) := by rw [htp]; rfl
  -- the colour of the tetrahedron and its channels
  set e := col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) cs) with hedef
  have hIe : (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) cs = e := revI_vertI_apply _ _ _ cs
  obtain ⟨tS, tT⟩ := kind_triads ((T.toGlue hS col o).kind c) (hadm c) cs
  rw [hs, hIe] at tS
  rw [ht, hIe] at tT
  have hT1 := tS; have hT2 := tT
  unfold IsTriad at hT1 hT2
  have hgp : (T.gOf hS col o col' (p, ps)).1 = arms15 u v e := by
    simp only [gOf, hkp, ↓reduceIte]; rw [htet]
  set i := (T.gOf hS col o col' (p, ps)).1 with hidef
  have hjj : (T.toGlue hS col o).endChan p ps i = arms15 p₁ p₂ e := by
    unfold GlueTree.endChan; rw [htp', hgp]; unfold arms15 at *; simp only at *; omega
  -- the slot words: the colour dumbbells off the parent slot, the crossed dumbbell there
  have hvw : T.vWords hS col o θ₀ (T.gOf hS col o col') c =
      Function.update (fun m => ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ₀ m) cs
        (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 u v * Vop (qE θ₀) u v i *
          (Wop (qE θ₀) p₂ p₁ (arms15 p₁ p₂ e) * bundleX (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ) (modelE (qE θ₀)) 0 p₁ p₂)) := by
    funext m
    by_cases hm : m = cs
    · subst hm
      rw [Function.update_self]
      have he' : eA (aHalf θ₀) = (modelE (qE θ₀) : ℕ → Module.End ℂ (ModelSpace ℂ)) := by
        funext k; simp only [eA, aHalf_sq]
      have hcseq : cs = T.cslot hS c := rfl
      have hcs' : T.cslot hS c ∉ (T.toGlue hS col o).kidSet c := hcs
      simp only [vWords, hcs', hcseq, ↓reduceIte, ne_eq, hcr, not_false_eq_true, true_and, and_self, GlueTree.crossDumb, legCross,
        hxc, crossCoef, Bool.false_eq_true, ↓reduceIte, he', mul_assoc]
      rw [show (T.toGlue hS col o).tgt (T.parentIdx c) (T.pslot hS c) = (p₂, p₁) from htp',
        show (T.toGlue hS col o).endChan (T.parentIdx c) (T.pslot hS c)
          (T.gOf hS col o col' (T.parentIdx c, T.pslot hS c)).1 = arms15 p₁ p₂ e from hjj]
    · rw [Function.update_of_ne hm]
      exact T.vWords_gOf_off hS col o θ₀ col' c m (fun h => hm h.2) (hagree m hm) (hadm c)
  -- the crossings come off
  have hlegs : (((T.toGlue hS col o).kind c).slotSrc ((T.toGlue hS col o).J c) cs).1 ≤ r - 2 ∧ (((T.toGlue hS col o).kind c).slotSrc ((T.toGlue hS col o).J c) cs).2 ≤ r - 2 ∧ (((T.toGlue hS col o).kind c).slotTgt ((T.toGlue hS col o).J c) cs).1 ≤ r - 2 ∧
      (((T.toGlue hS col o).kind c).slotTgt ((T.toGlue hS col o).J c) cs).2 ≤ r - 2 := by
    obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le ((T.toGlue hS col o).J c) hJG cs
    unfold NodeKind.slotSrc NodeKind.slotTgt
    split_ifs
    · exact ⟨u1, u2, l1, l2⟩
    · exact ⟨l1, l2, u1, u2⟩
  rw [hs, ht] at hlegs
  obtain ⟨hp1, hp2, hv2, hu2⟩ := hlegs
  have hie : i = arms15 u v e := hgp
  have hlev : e ≤ r - 2 := by rw [← hIe]; exact hI cs
  have hD : ∀ θ m', m' ≠ cs → IsTLWord (qE θ) (((T.toGlue hS col o).kind c).srcW ((T.toGlue hS col o).J c) m') (((T.toGlue hS col o).kind c).tgtW ((T.toGlue hS col o).J c) m') (((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ m') :=
    fun θ m' _ => isTLWord_colDumb ((T.toGlue hS col o).kind c) (hadm c) θ m'
  have hDc : ∀ m', m' ≠ cs → ∀ w, EntryCont (((T.toGlue hS col o).kind c).srcW ((T.toGlue hS col o).J c) m' + w) (((T.toGlue hS col o).kind c).tgtW ((T.toGlue hS col o).J c) m' + w)
      (fun θ => ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ m') θ₀ := fun m' _ w => entryCont_colDumb ((T.toGlue hS col o).kind c) (hadm c) hθ₀ hr hJG hI m' w
  have key := ((T.toGlue hS col o).kind c).word_slot_unbraid ((T.toGlue hS col o).J c) hθ₀ hr cs (D := fun θ m => ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ m) hD hDc ht hs
    (i := i) (j := arms15 p₁ p₂ e) (by rw [hie]; unfold arms15; omega) (by rw [hie]; unfold arms15; omega)
    (by unfold arms15; omega) (by unfold arms15; omega) hu2 hv2 hp1 hp2
    (by rw [hie]; unfold arms15; omega) (by rw [hie]; unfold arms15; omega)
  -- the uncrossed dumbbell is the colour dumbbell of the slot
  have hcd : Vop (qE θ₀) v u i * Wop (qE θ₀) p₁ p₂ (arms15 p₁ p₂ e) = ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ₀ cs := by
    unfold NodeKind.colDumb NodeKind.dumb
    rw [hs, ht, hIe, hie]
    simp only
    congr 2
    unfold arms15; omega
  -- the colour dumbbells: the Crane–Yetter vertex, as for an uncrossed node
  have hcv : closedVal (((T.toGlue hS col o).kind c).word ((T.toGlue hS col o).J c) θ₀
      (fun m => ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c)
        (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) θ₀ m)) =
      cyVertexAt r col' (starNode S c) (o (starNode S c)) := by
    have hJJ := revJ_vertJ_congr col htri (starNode S c) (hS _ (starNode_mem S c))
    have hadm' : Net15jAdmissible (revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c)))) (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) :=
      (net15jAdmissible_congr hJJ).1 (hadm c)
    have eJ : ((T.toGlue hS col o).J c) = revJ (vertJ col (starNode S c) (hS _ (starNode_mem S c))) := rfl
    rw [NodeKind.closedVal_word_colDumb _ _ _ (hadm c), eJ, net15jQ_congr _ _ _ hJJ,
      ← NodeKind.closedVal_word_colDumb _ _ _ hadm']
    obtain ⟨q4t, q2t, q4b, q2b, q1t, q0t, q3t, q1b, q0b, q3b⟩ := hadm'
    have hb : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2 := hJ
    exact NodeKind.closedVal_word_colDumb_cyVertexAt _ hr col' (starNode S c) (hS _ (starNode_mem S c)) _ hinv hT hJ hI
      (hq _ _ _ q3b (hb _) (hb _) (hI _)) (hq _ _ _ q0b (hb _) (hb _) (hI _)) (hq _ _ _ q1b (hb _) (hb _) (hI _))
      (hq _ _ _ q3t (hb _) (hb _) (hI _)) (hq _ _ _ q0t (hb _) (hb _) (hI _)) (hq _ _ _ q1t (hb _) (hb _) (hI _))
      (hq _ _ _ q2b (hb _) (hb _) (hI _)) (hq _ _ _ q2t (hb _) (hb _) (hI _)) (hq _ _ _ q4b (hb _) (hb _) (hI _))
      (hq _ _ _ q4t (hb _) (hb _) (hI _))
  unfold vVal
  rw [hvw, key, hcd, Function.update_eq_self, hjj, hcv]

end StarTree

end Lightlike.TV
