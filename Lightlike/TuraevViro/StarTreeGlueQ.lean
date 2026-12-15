import Lightlike.TuraevViro.CraneYetterCrossRemove
import Lightlike.TuraevViro.CraneYetterVertexZero
import Lightlike.TuraevViro.CraneYetterPrefactorTwist

/-!
# Glued trees: independence of the colours of the glued tetrahedra, and nodes on the assignment of a colouring

* The glued word of a tree reads the colouring of a node only through its triangles and the tetrahedra of its slots
  that are not glued (`GlueTree.glueWord_two_congr`); the network words depend on the triangle colours `J` only
  through the ten values `J {x, y, z}` (the `_congrJ` lemmas).
* The closed node on the assignment of a colouring is its Crane–Yetter vertex (`StarTree.vVal_gOf'`), a crossed node
  is a phase times it (`StarTree.vVal_gOf_crossed'`), with the ten triads of the node at the level (`Net15jQAdm`) in
  place of the global hypothesis that every triad within the level is admissible, which fails for `r ≥ 4`.
-/

open Lightlike.TemperleyLieb Filter Topology Finset

namespace Lightlike.TV

section jcongr

variable {J J' : Finset (Fin 5) → ℕ} (h : ∀ x y z : Fin 5, J {x, y, z} = J' {x, y, z})
include h

lemma slotLow_congrJ : slotLow J = slotLow J' := by unfold slotLow; simp only [h]

lemma slotUp_congrJ : slotUp J = slotUp J' := by unfold slotUp; simp only [h]

lemma slotPos_congrJ : slotPos J = slotPos J' := by unfold slotPos; simp only [h]

lemma net15jShape_congrJ : net15jShape J = net15jShape J' := by unfold net15jShape; simp only [h]

lemma lowW_congrJ : Blk15.lowW J = Blk15.lowW J' := by
  funext m; simp only [Blk15.lowW, slotLow_congrJ h]

lemma upW_congrJ : Blk15.upW J = Blk15.upW J' := by
  funext m; simp only [Blk15.upW, slotUp_congrJ h]

lemma outW_congrJ : Blk15.outW J = Blk15.outW J' := by
  funext b w; cases b <;> simp only [Blk15.outW, lowW_congrJ h, upW_congrJ h]

lemma chainW_congrJ : chainW J = chainW J' := by
  funext L w
  induction L with
  | nil => rfl
  | cons b L ih => simp only [chainW, ih, outW_congrJ h]

lemma net15jPre_congrJ : net15jPre J = net15jPre J' := by
  funext m; simp only [net15jPre, net15jShape_congrJ h]

lemma net15jSuf_congrJ : net15jSuf J = net15jSuf J' := by
  funext m; simp only [net15jSuf, net15jShape_congrJ h]

lemma net15jPad_congrJ : net15jPad J = net15jPad J' := by
  funext m
  simp only [net15jPad, chainW_congrJ h, net15jSuf_congrJ h, slotPos_congrJ h, lowW_congrJ h]

lemma evalQ_congrJ : Blk15.evalQ (k := ℂ) J = Blk15.evalQ J' := by
  funext q c D b; cases b <;> simp only [Blk15.evalQ, slotPos_congrJ h]

lemma evalR_congrJ : Blk15.evalR (k := ℂ) J = Blk15.evalR J' := by
  funext q c D b; cases b <;> simp only [Blk15.evalR, slotPos_congrJ h]

lemma net15jDQ_congrJ : net15jDQ (k := ℂ) J = net15jDQ J' := by
  funext q c D; simp only [net15jDQ, net15jShape_congrJ h, evalQ_congrJ h]

lemma net15jDR_congrJ : net15jDR (k := ℂ) J = net15jDR J' := by
  funext q c D; simp only [net15jDR, net15jShape_congrJ h, evalR_congrJ h]

lemma net15jOpenAtQ_congrJ : net15jOpenAtQ (k := ℂ) J = net15jOpenAtQ J' := by
  funext a c D m
  simp only [net15jOpenAtQ, net15jPreOpQ, net15jSufOpQ, slotPos_congrJ h, lowW_congrJ h, upW_congrJ h,
    net15jPad_congrJ h, net15jPre_congrJ h, net15jSuf_congrJ h, evalQ_congrJ h]

lemma net15jOpenAtR_congrJ : net15jOpenAtR (k := ℂ) J = net15jOpenAtR J' := by
  funext a c D m
  simp only [net15jOpenAtR, net15jPreOpR, net15jSufOpR, slotPos_congrJ h, lowW_congrJ h, upW_congrJ h,
    net15jPad_congrJ h, net15jPre_congrJ h, net15jSuf_congrJ h, evalR_congrJ h]

lemma NodeKind.slotSrc_congrJ (κ : NodeKind) : κ.slotSrc J = κ.slotSrc J' := by
  funext m; simp only [NodeKind.slotSrc, slotLow_congrJ h, slotUp_congrJ h]

lemma NodeKind.slotTgt_congrJ (κ : NodeKind) : κ.slotTgt J = κ.slotTgt J' := by
  funext m; simp only [NodeKind.slotTgt, slotLow_congrJ h, slotUp_congrJ h]

lemma NodeKind.word_congrJ (κ : NodeKind) : κ.word J = κ.word J' := by
  funext θ D; simp only [NodeKind.word, net15jDQ_congrJ h, net15jDR_congrJ h]

lemma NodeKind.openW_congrJ (κ : NodeKind) : κ.openW J = κ.openW J' := by
  funext θ D m; simp only [NodeKind.openW, net15jOpenAtQ_congrJ h, net15jOpenAtR_congrJ h]

lemma NodeKind.dumb_congrJ (κ : NodeKind) : κ.dumb J = κ.dumb J' := by
  funext θ m i j
  simp only [NodeKind.dumb, NodeKind.slotTgt_congrJ h, NodeKind.slotSrc_congrJ h]

end jcongr

section evalUpdate

lemma not_slot_pre (J : Finset (Fin 5) → ℕ) (m : Fin 5) : ∀ b ∈ net15jPre J m, b ≠ Blk15.slot m := by
  intro b hb h
  exact (not_mem_pre_suf J m).1 (List.mem_map.2 ⟨b, hb, by rw [h]; rfl⟩)

lemma not_slot_suf (J : Finset (Fin 5) → ℕ) (m : Fin 5) : ∀ b ∈ net15jSuf J m, b ≠ Blk15.slot m := by
  intro b hb h
  exact (not_mem_pre_suf J m).2 (List.mem_map.2 ⟨b, hb, by rw [h]; rfl⟩)

lemma evalQ_update_eq (J : Finset (Fin 5) → ℕ) (q : ℂˣ) (c : ℂ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ))
    (m : Fin 5) (X : Module.End ℂ (ModelSpace ℂ)) (L : List Blk15) (hL : ∀ b ∈ L, b ≠ Blk15.slot m) :
    L.map (Blk15.evalQ J q c (Function.update D m X)) = L.map (Blk15.evalQ J q c D) :=
  List.map_congr_left fun b hb => by
    cases b with
    | slot m' =>
      have hm : m' ≠ m := fun h => hL _ hb (by rw [h])
      simp only [Blk15.evalQ, Function.update_of_ne hm]
    | _ => rfl

lemma evalR_update_eq (J : Finset (Fin 5) → ℕ) (q : ℂˣ) (c : ℂ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ))
    (m : Fin 5) (X : Module.End ℂ (ModelSpace ℂ)) (L : List Blk15) (hL : ∀ b ∈ L, b ≠ Blk15.slot m) :
    L.map (Blk15.evalR J q c (Function.update D m X)) = L.map (Blk15.evalR J q c D) :=
  List.map_congr_left fun b hb => by
    cases b with
    | slot m' =>
      have hm : m' ≠ m := fun h => hL _ hb (by rw [h])
      simp only [Blk15.evalR, Function.update_of_ne hm]
    | _ => rfl

lemma net15jOpenAtQ_update (J : Finset (Fin 5) → ℕ) (a : ℂˣ) (c : ℂ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ))
    (m : Fin 5) (X : Module.End ℂ (ModelSpace ℂ)) :
    net15jOpenAtQ J a c (Function.update D m X) m = net15jOpenAtQ J a c D m := by
  unfold net15jOpenAtQ net15jPreOpQ net15jSufOpQ
  rw [evalQ_update_eq J (a ^ 2) c D m X _ (not_slot_pre J m), evalQ_update_eq J (a ^ 2) c D m X _ (not_slot_suf J m)]

lemma net15jOpenAtR_update (J : Finset (Fin 5) → ℕ) (a : ℂˣ) (c : ℂ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ))
    (m : Fin 5) (X : Module.End ℂ (ModelSpace ℂ)) :
    net15jOpenAtR J a c (Function.update D m X) m = net15jOpenAtR J a c D m := by
  unfold net15jOpenAtR net15jPreOpR net15jSufOpR
  rw [evalR_update_eq J (a ^ 2) c D m X _ (fun b hb => not_slot_suf J m b (List.mem_reverse.1 hb)),
    evalR_update_eq J (a ^ 2) c D m X _ (fun b hb => not_slot_pre J m b (List.mem_reverse.1 hb))]

lemma NodeKind.openW_update (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (θ : ℝ)
    (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5) (X : Module.End ℂ (ModelSpace ℂ)) :
    κ.openW J θ (Function.update D m X) m = κ.openW J θ D m := by
  unfold NodeKind.openW
  split_ifs
  · exact net15jOpenAtR_update _ _ _ _ _ _
  · exact net15jOpenAtQ_update _ _ _ _ _ _

/-- **The opened word ignores the slot it is opened at.** -/
lemma NodeKind.openW_congr (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (θ : ℝ)
    (D D' : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5) (hD : ∀ m'', m'' ≠ m → D m'' = D' m'') :
    κ.openW J θ D m = κ.openW J θ D' m := by
  have h : D' = Function.update D m (D' m) := by
    funext j
    by_cases hj : j = m
    · subst hj; simp
    · rw [Function.update_of_ne hj, hD j hj]
  rw [h, NodeKind.openW_update]

end evalUpdate

section glueIndep

lemma GlueTree.glueD_succ_some {N : ℕ} (G : GlueTree N) (θ : ℝ) (d : ℕ) {n : Fin N} {m : Fin 5} {c : Fin N}
    {m' : Fin 5} {xl xu : Bool} (h : G.kid n m = some (c, m', xl, xu)) :
    G.glueD θ (d + 1) n m =
      Qab (qE θ) (G.tgt n m).1 (G.tgt n m).2 * legCross θ true xu (G.src c m') *
        (G.kind c).openW (G.J c) θ (G.glueD θ d c) m' * legCross θ false xl (G.src n m) *
          Qab (qE θ) (G.src n m).1 (G.src n m).2 := by
  simp only [GlueTree.glueD, h]

/-- **The slot words of a glued tree at depth two do not read** the colours of the tetrahedra opened at, nor the
values of `J` off the triangles: two trees with the same kinds and glued slots, the same triangle colours, and the same
tetrahedron colours at the slots of the node that are not glued and at the slots of its children other than the ones
opened at, have the same slot words. -/
lemma GlueTree.glueD_two_congr {N : ℕ} (G G' : GlueTree N) (hk : ∀ n, G.kind n = G'.kind n)
    (hkid : ∀ n m, G.kid n m = G'.kid n m) (hJ : ∀ n x y z, G.J n {x, y, z} = G'.J n {x, y, z}) (θ : ℝ) (n : Fin N)
    (h0 : ∀ m, G.kid n m = none → G.I n m = G'.I n m)
    (h1 : ∀ m c m' xl xu, G.kid n m = some (c, m', xl, xu) →
      (∀ m'', G.kid c m'' = none) ∧ ∀ m'', m'' ≠ m' → G.I c m'' = G'.I c m'') (m : Fin 5) :
    G.glueD θ 2 n m = G'.glueD θ 2 n m := by
  have hsrc : ∀ n m, G.src n m = G'.src n m := fun n m => by
    simp only [GlueTree.src, hk n, NodeKind.slotSrc_congrJ (hJ n)]
  have htgt : ∀ n m, G.tgt n m = G'.tgt n m := fun n m => by
    simp only [GlueTree.tgt, hk n, NodeKind.slotTgt_congrJ (hJ n)]
  have hnd : ∀ n m, G.I n m = G'.I n m → G.nodeDumb θ n m = G'.nodeDumb θ n m := fun n m hI => by
    simp only [GlueTree.nodeDumb, hk n, NodeKind.dumb_congrJ (hJ n), hsrc, htgt, hI]
  cases hkm : G.kid n m with
  | none =>
    have hkm' : G'.kid n m = none := by rw [← hkid, hkm]
    rw [G.glueD_of_kid_none θ hkm 2, G'.glueD_of_kid_none θ hkm' 2]
    exact hnd n m (h0 m hkm)
  | some val =>
    obtain ⟨c, m', xl, xu⟩ := val
    have hkm' : G'.kid n m = some (c, m', xl, xu) := by rw [← hkid, hkm]
    obtain ⟨hnone, hI⟩ := h1 m c m' xl xu hkm
    rw [G.glueD_succ_some θ 1 hkm, G'.glueD_succ_some θ 1 hkm']
    have hD : ∀ m'', m'' ≠ m' → G.glueD θ 1 c m'' = G'.glueD θ 1 c m'' := by
      intro m'' hm''
      have h2 : G'.kid c m'' = none := by rw [← hkid]; exact hnone m''
      rw [G.glueD_of_kid_none θ (hnone m'') 1, G'.glueD_of_kid_none θ h2 1]
      exact hnd c m'' (hI m'' hm'')
    rw [hsrc n m, htgt n m, hsrc c m', hk c, NodeKind.openW_congrJ (hJ c),
      NodeKind.openW_congr _ _ _ _ _ _ hD]

lemma GlueTree.glueWord_two_congr {N : ℕ} (G G' : GlueTree N) (hk : ∀ n, G.kind n = G'.kind n)
    (hkid : ∀ n m, G.kid n m = G'.kid n m) (hJ : ∀ n x y z, G.J n {x, y, z} = G'.J n {x, y, z}) (θ : ℝ)
    (n : Fin N) (h0 : ∀ m, G.kid n m = none → G.I n m = G'.I n m)
    (h1 : ∀ m c m' xl xu, G.kid n m = some (c, m', xl, xu) →
      (∀ m'', G.kid c m'' = none) ∧ ∀ m'', m'' ≠ m' → G.I c m'' = G'.I c m'') :
    G.glueWord θ 2 n = G'.glueWord θ 2 n := by
  unfold GlueTree.glueWord
  rw [hk n, NodeKind.word_congrJ (hJ n), show G.glueD θ 2 n = G'.glueD θ 2 n from
    funext (GlueTree.glueD_two_congr G G' hk hkid hJ θ n h0 h1)]

end glueIndep

section qadm

lemma isTriad_of_qAdm {r a b c : ℕ} (h : qAdm r a b c) : IsTriad a b c := by
  unfold qAdm Lightlike.Pentagon.Tri at h; unfold IsTriad; omega

lemma revJ_revJ (J : Finset (Fin 5) → ℕ) : revJ (revJ J) = J := by
  funext F
  unfold revJ
  rw [Finset.map_map]
  have : Fin.revPerm.toEmbedding.trans Fin.revPerm.toEmbedding = Function.Embedding.refl (Fin 5) := by
    ext i; simp
  rw [this, Finset.map_refl]

lemma revI_revI (I : Fin 5 → ℕ) : revI (revI I) = I := by
  funext k; simp [revI]

lemma net15jAdmissible_of_rev {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (h : Net15jAdmissible (revJ J) (revI I)) : Net15jAdmissible J I := by
  have := net15jAdmissible_rev _ _ h
  rwa [revJ_revJ, revI_revI] at this

lemma net15jAdmissible_of_qAdm {r : ℕ} {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdm r J I) :
    Net15jAdmissible J I := by
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := h
  exact ⟨isTriad_of_qAdm q4t, isTriad_of_qAdm q2t, isTriad_of_qAdm q4b, isTriad_of_qAdm q2b,
    isTriad_of_qAdm q1t, isTriad_of_qAdm q0t, isTriad_of_qAdm q3t, isTriad_of_qAdm q1b, isTriad_of_qAdm q0b,
    isTriad_of_qAdm q3b⟩

end qadm

section twistRatio

/-- **The phase of a crossed slot**: `(-1)^((u + v - p₁ - p₂)/2) a^((p₁(p₁+2) + p₂(p₂+2) - u(u+2) - v(v+2))/2)`. -/
noncomputable def crossPhase (a : ℂˣ) (u v p₁ p₂ : ℕ) : ℂ :=
  (-1 : ℂ) ^ ((((u + v : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ)) / 2) *
    ((a : ℂˣ) : ℂ) ^ ((((p₁ * (p₁ + 2) + p₂ * (p₂ + 2) : ℕ) : ℤ) - ((u * (u + 2) + v * (v + 2) : ℕ) : ℤ)) / 2)

/-- **The ratio of the twist eigenvalues of the two ends of a crossed slot is a phase**: for the channels `arms15 u v e`
and `arms15 p₁ p₂ e` of two triads with the same band `e`,
`λ(u, v; i) λ(p₁, p₂; j)⁻¹ = (-1)^((u + v - p₁ - p₂)/2) a^((p₁(p₁+2) + p₂(p₂+2) - u(u+2) - v(v+2))/2)`. -/
lemma twistRatio (a : ℂˣ) {u v p₁ p₂ e : ℕ} (h1 : IsTriad u v e) (h2 : IsTriad p₁ p₂ e) :
    twistEig a u v (arms15 u v e) * (twistEig a p₁ p₂ (arms15 p₁ p₂ e))⁻¹ = crossPhase a u v p₁ p₂ := by
  unfold crossPhase
  obtain ⟨i, hi⟩ : ∃ i, i = arms15 u v e := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = arms15 p₁ p₂ e := ⟨_, rfl⟩
  unfold IsTriad at h1 h2
  unfold arms15 at hi hj
  have hi2 : 2 * i + e = u + v := by omega
  have hj2 : 2 * j + e = p₁ + p₂ := by omega
  rw [show arms15 u v e = i from hi.symm, show arms15 p₁ p₂ e = j from hj.symm,
    twistEig_eq_zpow a (by omega : i ≤ u) (by omega : i ≤ v),
    twistEig_eq_zpow a (by omega : j ≤ p₁) (by omega : j ≤ p₂)]
  have e1 : (((u + v : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ)) / 2 = (i : ℤ) - j := by
    have : (((u + v : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ)) = 2 * ((i : ℤ) - j) := by push_cast; omega
    rw [this]; omega
  have hp2 : (p₂ : ℤ) = 2 * j + u + v - 2 * i - p₁ := by omega
  have e2 : (((p₁ * (p₁ + 2) + p₂ * (p₂ + 2) : ℕ) : ℤ) - ((u * (u + 2) + v * (v + 2) : ℕ) : ℤ)) / 2 =
      ((((p₁ : ℤ) + 2) * j - ((p₁ : ℤ) - 2 * j) * ((p₂ : ℤ) - j))) -
        ((((u : ℤ) + 2) * i - ((u : ℤ) - 2 * i) * ((v : ℤ) - i))) := by
    have : (((p₁ * (p₁ + 2) + p₂ * (p₂ + 2) : ℕ) : ℤ) - ((u * (u + 2) + v * (v + 2) : ℕ) : ℤ)) =
        2 * (((((p₁ : ℤ) + 2) * j - ((p₁ : ℤ) - 2 * j) * ((p₂ : ℤ) - j))) -
          ((((u : ℤ) + 2) * i - ((u : ℤ) - 2 * i) * ((v : ℤ) - i)))) := by
      push_cast
      rw [hp2]
      ring
    rw [this]; omega
  rw [e1, e2]
  have ha : (a : ℂ) ≠ 0 := a.ne_zero
  have hm : (-1 : ℂ) ≠ 0 := by norm_num
  rw [zpow_sub₀ hm, zpow_sub₀ ha, inv_zpow, inv_zpow]
  field_simp

end twistRatio

namespace StarTree

variable {V : Type*} [LinearOrder V] {S : Finset (Finset V)} (T : StarTree S) (hS : ∀ s ∈ S, #s = 5)
  (col : Finset V → ℕ) (o : Finset V → ℤ)

/-- **The colour dumbbells of a node are its Crane–Yetter vertex** when the ten triads of its reversed colouring are
admissible at the level. -/
lemma closedVal_colDumb_eq_cyVertexAt' {r : ℕ} (hr : 2 ≤ r) (col' : Finset V → ℕ) (c : Fin #S)
    (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F)
    (hadm : Net15jAdmissible ((T.toGlue hS col o).J c)
      (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))))
    (hinv : ((T.toGlue hS col o).kind c).inv = true ↔ o (starNode S c) ≠ 1)
    (hJ : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2)
    (hI : ∀ m, revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))) m ≤ r - 2)
    (hQ : Net15jQAdm r (revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))))
      (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))))) :
    closedVal (((T.toGlue hS col o).kind c).word ((T.toGlue hS col o).J c) (-(Real.pi / r))
      (fun m => ((T.toGlue hS col o).kind c).colDumb ((T.toGlue hS col o).J c)
        (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) (-(Real.pi / r)) m)) =
      cyVertexAt r col' (starNode S c) (o (starNode S c)) := by
  have hJJ := revJ_vertJ_congr col htri (starNode S c) (hS _ (starNode_mem S c))
  have hadm' : Net15jAdmissible (revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))))
      (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c)))) :=
    (net15jAdmissible_congr hJJ).1 hadm
  have eJ : (T.toGlue hS col o).J c = revJ (vertJ col (starNode S c) (hS _ (starNode_mem S c))) := rfl
  rw [NodeKind.closedVal_word_colDumb _ _ _ hadm, eJ, net15jQ_congr _ _ _ hJJ,
    ← NodeKind.closedVal_word_colDumb _ _ _ hadm']
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := hQ
  exact NodeKind.closedVal_word_colDumb_cyVertexAt _ hr col' (starNode S c) (hS _ (starNode_mem S c)) _ hinv
    (net15jAdmissible_of_rev hadm') hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t

/-- **An uncrossed node on the assignment of a colouring is the Crane–Yetter vertex of that colouring** at
`θ₀ = -π/r`, with the ten triads of the node at the level in place of a global triad hypothesis. -/
theorem vVal_gOf' (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
      a = b ∨ a = c ∨ b = c) {r : ℕ} (hr : 2 ≤ r) (col' : Finset V → ℕ) (c : Fin #S)
    (hx : starNode S c = T.root ∨ T.xUp hS c = false)
    (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F)
    (hagree : ∀ m, col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
      col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) ∨ m ∈ (T.toGlue hS col o).kidSet c ∨
        (starNode S c ≠ T.root ∧ m = T.cslot hS c))
    (hadm : ∀ n : Fin #S, Net15jAdmissible ((T.toGlue hS col o).J n)
      (revI (vertI col' (starNode S n) (hS _ (starNode_mem S n)))))
    (hinv : ((T.toGlue hS col o).kind c).inv = true ↔ o (starNode S c) ≠ 1)
    (hJ : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2)
    (hI : ∀ m, revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))) m ≤ r - 2)
    (hQ : Net15jQAdm r (revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))))
      (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))))) :
    T.vVal hS col o (-(Real.pi / r)) (T.gOf hS col o col') c = cyVertexAt r col' (starNode S c) (o (starNode S c)) := by
  unfold vVal
  rw [T.vWords_gOf hS col o hpm _ col' c hx hagree hadm]
  exact T.closedVal_colDumb_eq_cyVertexAt' hS col o hr col' c htri (hadm c) hinv hJ hI hQ

/-- **A crossed node on the assignment of a colouring is a phase times the Crane–Yetter vertex of that colouring**, with the ten vertex triads of the node within the level in place of a global triad hypothesis at
`θ₀ = -π/r`: the crossings of its slot towards the parent come off as `λ(u, v; i) λ(p₁, p₂; j)⁻¹`, `(u, v)` the start legs
of the parent's slot and `(p₁, p₂)` those of the node's slot, `i`, `j` the channels of the colour of the tetrahedron. -/
theorem vVal_gOf_crossed' (hpm : ∀ t : Finset V, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t ⊆ a → t ⊆ b → t ⊆ c → #t = 4 →
      a = b ∨ a = c ∨ b = c) {r : ℕ} (hr : 2 ≤ r) (col' : Finset V → ℕ) (c : Fin #S)
    (hcr : starNode S c ≠ T.root) (hxc : T.xUp hS c = true)
    (htri : ∀ F : Finset V, #F ≤ 3 → col' F = col F)
    (hagree : ∀ m, m ≠ T.cslot hS c → col' (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) =
      col (slotTet (starNode S c) (hS _ (starNode_mem S c)) m) ∨ m ∈ (T.toGlue hS col o).kidSet c)
    (hadm : ∀ n : Fin #S, Net15jAdmissible ((T.toGlue hS col o).J n)
      (revI (vertI col' (starNode S n) (hS _ (starNode_mem S n)))))
    (hJG : ∀ s, (T.toGlue hS col o).J c s ≤ r - 2)
    (hinv : ((T.toGlue hS col o).kind c).inv = true ↔ o (starNode S c) ≠ 1)
    (hJ : ∀ F, revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))) F ≤ r - 2)
    (hI : ∀ m, revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))) m ≤ r - 2)
    (hQ : Net15jQAdm r (revJ (vertJ col' (starNode S c) (hS _ (starNode_mem S c))))
      (revI (vertI col' (starNode S c) (hS _ (starNode_mem S c))))) :
    T.vVal hS col o (-(Real.pi / r)) (T.gOf hS col o col') c =
      crossPhase (aHalf (-(Real.pi / r))) ((T.toGlue hS col o).src (T.parentIdx c) (T.pslot hS c)).1
          ((T.toGlue hS col o).src (T.parentIdx c) (T.pslot hS c)).2 ((T.toGlue hS col o).src c (T.cslot hS c)).1
          ((T.toGlue hS col o).src c (T.cslot hS c)).2 *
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
      cyVertexAt r col' (starNode S c) (o (starNode S c)) :=
    T.closedVal_colDumb_eq_cyVertexAt' hS col o hr col' c htri (hadm c) hinv hJ hI hQ
  have hfin : twistEig (aHalf θ₀) u v i * (twistEig (aHalf θ₀) p₁ p₂ (arms15 p₁ p₂ e))⁻¹ =
      crossPhase (aHalf θ₀) u v p₁ p₂ := by
    rw [hie]
    refine twistRatio _ ?_ ?_
    · unfold IsTriad at tT ⊢; omega
    · exact tS
  unfold vVal
  rw [hvw, key, hcd, Function.update_eq_self, hcv, hfin]

end StarTree

section weakGlue

variable {N : ℕ} (G : GlueTree N)

/-- The legs of a slot are triads with its tetrahedron colour, at both ends. -/
def GlueTree.SlotTri (n : Fin N) (m : Fin 5) : Prop :=
  IsTriad (G.src n m).1 (G.src n m).2 (G.I n m) ∧ IsTriad (G.tgt n m).1 (G.tgt n m).2 (G.I n m)

/-- **The slot hypotheses of the glued tree at the node `n`, read only where the tetrahedron colour is read**: the
slots of `n` that are not glued are triads within the level, and the networks glued into `n` have no glued slots of
their own, and triads within the level at the slots other than the one they are opened at. -/
structure GlueTree.WeakT (r : ℕ) (n : Fin N) : Prop where
  tri : ∀ m, G.kid n m = none → G.SlotTri n m ∧ G.I n m ≤ r - 2
  kid : ∀ m c m' xl xu, G.kid n m = some (c, m', xl, xu) → ∀ m'', m'' ≠ m' →
    G.kid c m'' = none ∧ G.SlotTri c m'' ∧ G.I c m'' ≤ r - 2

variable {G}

lemma GlueTree.slotTri_of_isTriad {n : Fin N} {m : Fin 5}
    (h : IsTriad (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 (G.I n m) ∧
      IsTriad (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 (G.I n m)) : G.SlotTri n m := by
  obtain ⟨hl, hu⟩ := h
  unfold GlueTree.SlotTri GlueTree.src GlueTree.tgt NodeKind.slotSrc NodeKind.slotTgt
  split_ifs
  · exact ⟨hu, hl⟩
  · exact ⟨hl, hu⟩

lemma GlueTree.slotTri_of_qAdm {r : ℕ} {n : Fin N} {m : Fin 5}
    (h : qAdm r (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 (G.I n m) ∧
      qAdm r (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 (G.I n m)) : G.SlotTri n m :=
  G.slotTri_of_isTriad ⟨isTriad_of_qAdm h.1, isTriad_of_qAdm h.2⟩

lemma GlueTree.srcTgtTriad_iff (n : Fin N) (m : Fin 5) (w : ℕ) :
    (IsTriad (G.src n m).1 (G.src n m).2 w ∧ IsTriad (G.tgt n m).1 (G.tgt n m).2 w) ↔
      (IsTriad (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 w ∧
        IsTriad (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 w) := by
  unfold GlueTree.src GlueTree.tgt NodeKind.slotSrc NodeKind.slotTgt
  split_ifs <;> tauto

lemma net15jAdmissible_of_slots {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (h : ∀ m : Fin 5, IsTriad (slotLow J m).1 (slotLow J m).2 (I m) ∧ IsTriad (slotUp J m).1 (slotUp J m).2 (I m)) :
    Net15jAdmissible J I :=
  ⟨(h 4).2, (h 2).2, (h 4).1, (h 2).1, (h 1).2, (h 0).2, (h 3).2, (h 1).1, (h 0).1, (h 3).1⟩

lemma GlueTree.isTLWord_nodeDumb' {n : Fin N} {m : Fin 5} (h : G.SlotTri n m) (θ : ℝ) :
    IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (G.nodeDumb θ n m) := by
  obtain ⟨hs, ht⟩ := h
  obtain ⟨es, xs, ys⟩ := hs.arms
  obtain ⟨et, xt, yt⟩ := ht.arms
  exact (G.kind n).isTLWord_dumb (G.J n) θ m xs ys xt yt
    (by (try unfold arms15 at *); (try unfold GlueTree.src GlueTree.tgt at *); omega)

lemma GlueTree.entryCont_nodeDumb' {n : Fin N} {m : Fin 5} (h : G.SlotTri n m) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hIm : G.I n m ≤ r - 2) (w : ℕ) :
    EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => G.nodeDumb θ n m) θ₀ := by
  obtain ⟨hs, ht⟩ := h
  obtain ⟨es, xs, ys⟩ := hs.arms
  obtain ⟨et, xt, yt⟩ := ht.arms
  exact (G.kind n).entryCont_dumb (G.J n) hθ₀ hr (hJ n) m xs ys xt yt
    (by (try unfold GlueTree.src GlueTree.tgt at *); omega) (by (try unfold GlueTree.src at *); omega) w

variable {r : ℕ}

/-- The crossed opened word of a glued slot is a word from the start to the end of the slot, at depth one. -/
lemma GlueTree.isTLWord_glueX_one (hfit : G.Fits) {n : Fin N} (hW : G.WeakT r n) (θ : ℝ) {m : Fin 5} {c : Fin N}
    {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) :
    IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (G.glueX θ 1 c m' xl xu n m) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hO := (G.kind c).isTLWord_openW (G.J c) θ (G.glueD θ 1 c) m' (fun m'' hm'' => by
    obtain ⟨hkn, htri, -⟩ := hW.kid m c m' xl xu hk m'' hm''
    rw [G.glueD_of_kid_none θ hkn 1]
    exact G.isTLWord_nodeDumb' htri θ)
  have hXu := isTLWord_legCross θ true xu (G.src c m')
  have hXl := isTLWord_legCross θ false xl (G.src n m)
  have e1 : (G.kind c).tgtW (G.J c) m' = G.srcW n m := h1
  have e2 : (G.kind c).srcW (G.J c) m' = G.tgtW n m := h2
  have e3 : (G.src c m').1 + (G.src c m').2 = G.tgtW n m := h2
  rw [e1, e2] at hO
  rw [e3] at hXu
  exact (hXu.mul hO).mul hXl

lemma GlueTree.entryCont_glueX_one (hfit : G.Fits) {n : Fin N} (hW : G.WeakT r n) {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu)) (w : ℕ) :
    EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => G.glueX θ 1 c m' xl xu n m) θ₀ := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hO := (G.kind c).entryCont_openW (G.J c) θ₀ m' (D := fun θ => G.glueD θ 1 c)
    (fun m'' hm'' w' => by
      obtain ⟨hkn, htri, hle⟩ := hW.kid m c m' xl xu hk m'' hm''
      refine (G.entryCont_nodeDumb' htri hθ₀ hr hJ hle w').congr fun θ => ?_
      rw [G.glueD_of_kid_none θ hkn 1]) w
  have hXu := entryCont_legCross θ₀ true xu (G.src c m') w
  have hXl := entryCont_legCross θ₀ false xl (G.src n m) w
  have e1 : (G.kind c).tgtW (G.J c) m' = G.srcW n m := h1
  have e2 : (G.kind c).srcW (G.J c) m' = G.tgtW n m := h2
  have e3 : (G.src c m').1 + (G.src c m').2 + w = G.tgtW n m + w := by rw [← h2]; rfl
  have e4 : (G.src n m).1 + (G.src n m).2 + w = G.srcW n m + w := rfl
  rw [e1, e2] at hO
  rw [e3] at hXu
  rw [e4] at hXl
  exact ((hXu.mul hO).mul hXl).congr fun θ => rfl

/-- Every slot word of the glued tree at depth two is a Temperley–Lieb word from the start to the end of its slot. -/
lemma GlueTree.isTLWord_glueD_two (hfit : G.Fits) {n : Fin N} (hW : G.WeakT r n) (θ : ℝ) (m : Fin 5) :
    IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (G.glueD θ 2 n m) := by
  cases hk : G.kid n m with
  | none =>
    rw [G.glueD_of_kid_none θ hk 2]
    exact G.isTLWord_nodeDumb' (hW.tri m hk).1 θ
  | some val =>
    obtain ⟨c, m', xl, xu⟩ := val
    obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
    rw [G.glueD_succ_of_kid θ 1 hk]
    have hQu := isTLWord_Qab (k := ℂ) (qE θ) (G.tgt n m).1 (G.tgt n m).2
    have hQl := isTLWord_Qab (k := ℂ) (qE θ) (G.src n m).1 (G.src n m).2
    have hX := G.isTLWord_glueX_one hfit hW θ hk
    have e3 : (G.tgt n m).1 + (G.tgt n m).2 = G.tgtW n m := rfl
    have e4 : (G.src n m).1 + (G.src n m).2 = G.srcW n m := rfl
    rw [e3] at hQu
    rw [e4] at hQl
    exact (hQu.mul hX).mul hQl

lemma GlueTree.entryCont_glueD_two (hfit : G.Fits) {n : Fin N} (hW : G.WeakT r n) {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (m : Fin 5) (w : ℕ) :
    EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => G.glueD θ 2 n m) θ₀ := by
  have hd : ∀ j, j ≤ r - 2 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr hj
  cases hk : G.kid n m with
  | none =>
    refine (G.entryCont_nodeDumb' (hW.tri m hk).1 hθ₀ hr hJ (hW.tri m hk).2 w).congr fun θ => ?_
    rw [G.glueD_of_kid_none θ hk 2]
  | some val =>
    obtain ⟨c, m', xl, xu⟩ := val
    obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
    obtain ⟨s1, s2, t1, t2⟩ := G.src_tgt_le hJ n m
    have hX := G.entryCont_glueX_one hfit hW hθ₀ hr hJ hk w
    have hQu := entryCont_Qab (N := (G.tgt n m).1 + (G.tgt n m).2 + w) (a := (G.tgt n m).1) (b := (G.tgt n m).2)
      (by omega) θ₀ (fun j hj => hd j (le_trans hj (max_le t1 t2)))
    have hQl := entryCont_Qab (N := (G.src n m).1 + (G.src n m).2 + w) (a := (G.src n m).1) (b := (G.src n m).2)
      (by omega) θ₀ (fun j hj => hd j (le_trans hj (max_le s1 s2)))
    have e3 : (G.tgt n m).1 + (G.tgt n m).2 + w = G.tgtW n m + w := rfl
    have e4 : (G.src n m).1 + (G.src n m).2 + w = G.srcW n m + w := rfl
    rw [e3] at hQu
    rw [e4] at hQl
    exact ((hQu.mul hX).mul hQl).congr fun θ => by rw [G.glueD_succ_of_kid θ 1 hk]

/-- **A glued slot whose end and start legs have no common channel within the level kills the glued word.** The slot of
the root `n` carries the network `c`; the other slots carry any words that are Temperley–Lieb words with continuous
entries. -/
theorem GlueTree.closedVal_glueSlot_zero (hfit : G.Fits) {n : Fin N} (hW : G.WeakT r n) {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu))
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m'', m'' ≠ m → IsTLWord (qE θ) (G.srcW n m'') (G.tgtW n m'') (D θ m''))
    (hDc : ∀ m'', m'' ≠ m → ∀ w, EntryCont (G.srcW n m'' + w) (G.tgtW n m'' + w) (fun θ => D θ m'') θ₀)
    (hno : ∀ i ∈ chanR r (G.src n m).1 (G.src n m).2, ∀ j ∈ chanR r (G.tgt n m).1 (G.tgt n m).2,
      (G.src n m).1 + (G.src n m).2 - 2 * i ≠ (G.tgt n m).1 + (G.tgt n m).2 - 2 * j) :
    closedVal ((G.kind n).word (G.J n) θ₀ (Function.update (D θ₀) m (G.glueD θ₀ 2 n m))) = 0 := by
  have hr : 2 ≤ r := by omega
  have hX := fun θ => G.isTLWord_glueX_one hfit hW θ hk
  have key := (G.kind n).word_slot_glue_root (G.J n) hθ₀ hr m (D := D) hD hDc (hJ n) hX
    (G.entryCont_glueX_one hfit hW hθ₀ hr hJ hk) _ (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))
  rw [G.glueD_succ_of_kid θ₀ 1 hk]
  refine key.trans (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_)
  exact if_neg (hno i hi j hj)

end weakGlue

end Lightlike.TV
