import Lightlike.GR.MHVGeneric

/-!
# The local non-degeneracy conditions of the Parke-Taylor induction

`lcond M j τ (a, b)`: the conditions of one step of the induction at `M + 3` gluons (tags `τ`, indices `a`, `b`;
the constant `1` outside the index ranges), and `farData_of_lcond`: at a good kinematics where all of them are
nonzero, the hypotheses `FarData` of the far step of `trueAmp_eq_ptN` hold.
-/

open Finset Matrix Set

noncomputable section

namespace Lightlike.SpinorHelicity

/-- The momenta of a kinematics. -/
def momK (K : Kin) : ℕ → Fin 4 → ℂ := fun t => nullMom (K.1 t) (K.2 t)

/-- The channel invariant `P_{a..b}²`. -/
def cChan (a b : ℕ) (K : Kin) : ℂ := mdot (momRange (momK K) a b) (momRange (momK K) a b)

/-- `P_{1..b} · r`. -/
def cPr (b : ℕ) (K : Kin) : ℂ := mdot (chanP K.1 K.2 b) (rvec K.1 K.2)

/-- The cross-multiplied difference of the poles of the channels `[1, d]` and `[1, d']`. -/
def cInj (d d' : ℕ) (K : Kin) : ℂ := cChan 1 d K * cPr d' K - cChan 1 d' K * cPr d K

/-- The channels of the propagator conditions at `M + 3` gluons. -/
def ChanOK (M a b : ℕ) : Prop := (a = 1 ∧ 2 ≤ b ∧ b ≤ M + 1) ∨ (a ≠ 1 ∧ a < b ∧ b ≤ M + 1 ∧ ¬ (a = 0 ∧ b = M + 1))

instance (M a b : ℕ) : Decidable (ChanOK M a b) := by unfold ChanOK; infer_instance

/-- **The local conditions** of one step of the induction at `M + 3` gluons with the second negative gluon at `j`
(the constant `1` outside the index ranges). -/
def lcond (M j τ a b : ℕ) : Kin → ℂ :=
  match τ with
  | 0 => fun K => squareBr e1 (K.1 1)
  | 1 => if 2 ≤ j then fun K => squareBr e1 (K.1 j) else 1
  | 2 => fun K => squareBr (K.1 1) (K.1 0)
  | 3 => if 2 ≤ j then fun K => squareBr (K.1 1) (K.1 j) else 1
  | 4 => fun K => squareBr (K.1 1) (K.1 2)
  | 5 => if 2 ≤ a ∧ a ≤ M + 1 then cPr a else 1
  | 6 => if ChanOK M a b then cChan a b else 1
  | 7 => if 2 ≤ a ∧ a < b ∧ b ≤ M + 1 then cInj a b else 1
  | 8 => if 3 ≤ a ∧ a ≤ M + 1 then fun K => sandwich (K.2 0) (poleMomC K.1 K.2 a) (K.1 1) else 1
  | 9 => if 3 ≤ a ∧ a ≤ M + 1 ∧ a < j then
      fun K => sandwich (hatOneC K.1 K.2 a) (poleMomC K.1 K.2 a) (K.1 1) else 1
  | 10 => if 3 ≤ a ∧ a ≤ M + 1 ∧ 2 ≤ b ∧ b ≤ a ∧ (a < j ∨ b = j) then
      fun K => sandwich (K.2 b) (poleMomC K.1 K.2 a) (K.1 1) else 1
  | 11 => if 2 ≤ j ∧ 3 ≤ a ∧ a ≤ M + 1 ∧ j ≤ a then fun K => angleBr (K.2 j) (hatOneC K.1 K.2 a) else 1
  | 12 => if 1 ≤ a ∧ a ≤ M then cChan 0 a else 1
  | 13 => if a ≤ M + 2 then fun K => angleBr e1 (K.2 a) else 1
  | _ => 1

/-- The set of the local conditions. -/
def LocalF (M j : ℕ) : Set (Kin → ℂ) := Set.range fun q : ℕ × ℕ × ℕ => lcond M j q.1 q.2.1 q.2.2

lemma countable_LocalF (M j : ℕ) : (LocalF M j).Countable := Set.countable_range _

lemma lcond_mem (M j τ a b : ℕ) : lcond M j τ a b ∈ LocalF M j := ⟨(τ, a, b), rfl⟩

lemma ite_apply_ne {c : Prop} [Decidable c] {f : Kin → ℂ} {K : Kin} (h : (if c then f else 1) K ≠ 0) (hc : c) :
    f K ≠ 0 := by
  simpa [hc] using h

/-! ### The pole of the channel `[1, d]` -/

lemma momRange_shiftedMom_one (l lt : ℕ → Fin 2 → ℂ) (z : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    momRange (shiftedMom l lt z) 1 d = chanP l lt d - z • rvec l lt := by
  unfold chanP rvec momRange
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1), Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1)]
  have hrest : ∑ t ∈ Ico (1 + 1) (d + 1), shiftedMom l lt z t = ∑ t ∈ Ico (1 + 1) (d + 1), nullMom (l t) (lt t) :=
    Finset.sum_congr rfl fun t ht => by
      have := (Finset.mem_Ico.1 ht).1
      simp [shiftedMom, show t ≠ 0 by omega, show t ≠ 1 by omega]
  rw [hrest]
  simp only [shiftedMom, one_ne_zero, ite_false, ite_true, nullMom_sub_smul_snd]
  abel

lemma zpole_eq (l lt : ℕ → Fin 2 → ℂ) (d : ℕ) :
    zpole l lt d = mdot (chanP l lt d) (chanP l lt d) / (2 * mdot (chanP l lt d) (rvec l lt)) := by
  rw [zpole, shiftedMom_zero]
  simp only [chanP, rvec]
  rw [neg_mul, neg_div_neg_eq]

lemma mdot_rvec_self (l lt : ℕ → Fin 2 → ℂ) : mdot (rvec l lt) (rvec l lt) = 0 := mdot_nullMom_self _ _

lemma mdot_smul_left' (c : ℂ) (u v : Fin 4 → ℂ) : mdot (c • u) v = c * mdot u v := by
  simp only [mdot, Pi.smul_apply, smul_eq_mul]; ring

lemma mdot_smul_right' (c : ℂ) (u v : Fin 4 → ℂ) : mdot u (c • v) = c * mdot u v := by
  simp only [mdot, Pi.smul_apply, smul_eq_mul]; ring

/-- **At its pole the shifted channel momentum is null.** -/
lemma mdot_pole_self (l lt : ℕ → Fin 2 → ℂ) {d : ℕ} (hd : 1 ≤ d) (hD : mdot (chanP l lt d) (rvec l lt) ≠ 0) :
    mdot (momRange (shiftedMom l lt (zpole l lt d)) 1 d) (momRange (shiftedMom l lt (zpole l lt d)) 1 d) = 0 := by
  rw [momRange_shiftedMom_one l lt _ hd, zpole_eq]
  simp only [sub_eq_add_neg, mdot_add_left, mdot_add_right, mdot_neg_left, mdot_neg_right, mdot_smul_left',
    mdot_smul_right', mdot_rvec_self, mdot_comm (rvec l lt) (chanP l lt d)]
  field_simp
  ring

/-- `2 (P·r) P̂ = poleMomC`. -/
lemma poleMomC_eq (l lt : ℕ → Fin 2 → ℂ) {d : ℕ} (hd : 1 ≤ d) (hD : mdot (chanP l lt d) (rvec l lt) ≠ 0) :
    poleMomC l lt d = (2 * mdot (chanP l lt d) (rvec l lt)) • momRange (shiftedMom l lt (zpole l lt d)) 1 d := by
  rw [momRange_shiftedMom_one l lt _ hd, zpole_eq, poleMomC, smul_sub, smul_smul]
  congr 2
  field_simp

/-- `2 (P·r) ⟨1̂| = hatOneC`. -/
lemma hatOneC_eq (l lt : ℕ → Fin 2 → ℂ) (d : ℕ) (hD : mdot (chanP l lt d) (rvec l lt) ≠ 0) :
    hatOneC l lt d = (2 * mdot (chanP l lt d) (rvec l lt)) • ltHat lt (zpole l lt d) 1 := by
  rw [ltHat, ite_eq_left (rfl : 1 = 1), zpole_eq, hatOneC, smul_sub, smul_smul]
  congr 2
  field_simp

lemma angleBr_smul_right (x y : Fin 2 → ℂ) (c : ℂ) : angleBr x (c • y) = c * angleBr x y := by
  simp only [angleBr_eq, Pi.smul_apply, smul_eq_mul]; ring

/-- A null momentum factorizes. -/
lemma exists_nullMom_of_mdot_self {p : Fin 4 → ℂ} (h : mdot p p = 0) : ∃ x y, p = nullMom x y := by
  obtain ⟨x, y, hxy⟩ := (mdot_self_eq_zero_iff p).1 h
  refine ⟨x, y, ?_⟩
  rw [← momOf_momBispinor p, hxy]; rfl

/-! ### The far step -/

/-- **The local conditions give the hypotheses of the far step**: at a good kinematics of `m + 4` gluons where all
the local conditions are nonzero, `FarData m j` holds (references `|q] = ⟨q| = e₁`). -/
theorem farData_of_lcond {m j : ℕ} (hj : 2 ≤ j) (hjm : j ≤ m + 3) {K : Kin} (hK : KinOK (m + 1) K)
    (hc : ∀ τ a b, lcond (m + 1) j τ a b K ≠ 0) : FarData m j K.1 K.2 := by
  obtain ⟨l, lt⟩ := K
  simp only at hK hc ⊢
  have hbr := hK.2
  have hD : ∀ b, 2 ≤ b → b ≤ m + 2 → mdot (chanP l lt b) (rvec l lt) ≠ 0 := fun b hb hbm =>
    ite_apply_ne (hc 5 b 0) ⟨hb, hbm⟩
  have hsw : ∀ x y : Fin 2 → ℂ, angleBr x y ≠ 0 → angleBr y x ≠ 0 := fun x y h => by
    rw [angleBr_swap]; exact neg_ne_zero.2 h
  -- the pole spinors
  have hex : ∀ d, ∃ x y : Fin 2 → ℂ, 3 ≤ d → d ≤ m + 2 →
      momRange (shiftedMom l lt (zpole l lt d)) 1 d = nullMom x y := by
    intro d
    by_cases hd : 3 ≤ d ∧ d ≤ m + 2
    · obtain ⟨x, y, h⟩ := exists_nullMom_of_mdot_self (mdot_pole_self l lt (by omega) (hD d (by omega) hd.2))
      exact ⟨x, y, fun _ _ => h⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩
  choose lP ltP hP using hex
  -- the sandwiches of the pole momentum
  have hsand : ∀ d, 3 ≤ d → d ≤ m + 2 → ∀ u, sandwich u (poleMomC l lt d) (l 1) ≠ 0 →
      squareBr (l 1) (lP d) ≠ 0 ∧ angleBr (ltP d) u ≠ 0 := by
    intro d hd hdm u hu
    rw [poleMomC_eq l lt (by omega) (hD d (by omega) hdm), sandwich_smul, hP d hd hdm, sandwich_nullMom] at hu
    have := right_ne_zero_of_mul hu
    rw [neg_ne_zero] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  have hz : ∀ d, 3 ≤ d → d ≤ m + 2 → sandwich (lt 0) (poleMomC l lt d) (l 1) ≠ 0 := fun d hd hdm =>
    ite_apply_ne (hc 8 d 0) ⟨hd, hdm⟩
  refine ⟨⟨e1, e1, ?_⟩, hbr 0 2 (by omega) (by omega) (by omega), (hc 4 0 0 : _),
    fun a b hab => hbr a b (by omega) (by omega) (fun h => hab (Fin.ext h)), lP, ltP,
    fun d hd hdm => hP d hd hdm, fun d hd hdm => hsw _ _ (hsand d hd hdm _ (hz d hd hdm)).2,
    fun d hd hdm => (hsand d hd hdm _ (hz d hd hdm)).1, ?_, ?_⟩
  · -- `TrueKin`
    have hS0 := shiftedMom_zero l lt
    refine ⟨hj, hjm, (hc 0 0 0 : _), ?_, fun b hb hbm => ?_, fun a b hab hb ha1 hn => ?_, ?_, ?_,
      fun t ht htm _ => ?_, (hc 2 0 0 : _), ?_, hbr 0 1 (by omega) (by omega) (by omega),
      fun t ht htm htj => hbr 0 t (by omega) htm (by omega), fun d hd hdm => ?_, fun d d' hd hdm hd' hdm' h => ?_⟩
    · exact ite_apply_ne (hc 13 0 0) (by omega)
    · rw [hS0]; exact hD b hb hbm
    · rw [hS0]; exact ite_apply_ne (hc 6 a b) (Or.inr ⟨ha1, hab, hb, hn⟩)
    · rw [hS0]; exact hK.1
    · have := hc 1 0 0; simp only [lcond, hj, ite_true] at this; exact this
    · exact ite_apply_ne (hc 13 t 0) htm
    · have := hc 3 0 0; simp only [lcond, hj, ite_true] at this; exact this
    · rw [hS0]; exact ite_apply_ne (hc 6 1 d) (Or.inl ⟨rfl, hd, hdm⟩)
    · by_contra hne
      have key : ∀ a b, 2 ≤ a → a < b → b ≤ m + 2 → zpole l lt a = zpole l lt b → False := by
        intro a b ha hab hb hzz
        have hi := ite_apply_ne (hc 7 a b) ⟨ha, hab, hb⟩
        rw [zpole_eq, zpole_eq] at hzz
        have hDa := hD a ha (by omega)
        have hDb := hD b (by omega) hb
        apply hi
        simp only [cInj, cChan, cPr]
        rw [show momK (l, lt) = fun t => nullMom (l t) (lt t) from rfl]
        simp only [chanP] at hzz hDa hDb ⊢
        rw [div_eq_div_iff (mul_ne_zero two_ne_zero hDa) (mul_ne_zero two_ne_zero hDb)] at hzz
        unfold rvec at hzz hDa hDb ⊢
        linear_combination hzz / 2
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact key d d' hd h' hdm' h
      · exact key d' d hd' h' hdm h.symm
  · -- the pole spinors against the shifted legs, `d < j`
    intro d hd hdm hdj s hs hsd
    by_cases hs1 : s = 1
    · subst hs1
      have h9 := ite_apply_ne (hc 9 d 0) ⟨hd, hdm, hdj⟩
      have := (hsand d hd hdm _ h9).2
      rw [hatOneC_eq l lt d (hD d (by omega) hdm), angleBr_smul_right] at this
      exact right_ne_zero_of_mul this
    · have h10 := ite_apply_ne (hc 10 d s) ⟨hd, hdm, by omega, hsd, Or.inl hdj⟩
      have := (hsand d hd hdm _ h10).2
      simpa [ltHat, hs1] using this
  · -- `j ≤ d`
    intro d hd hdm hjd
    refine ⟨fun s hs hsd hsj => ?_, ?_⟩
    · by_cases hs1 : s = 1
      · subst hs1
        have h11 := ite_apply_ne (hc 11 d 0) ⟨hj, hd, hdm, hjd⟩
        rw [hatOneC_eq l lt d (hD d (by omega) hdm), angleBr_smul_right] at h11
        exact right_ne_zero_of_mul h11
      · simp only [ltHat, hs1, ite_false]
        exact hbr j s (by omega) (by omega) (Ne.symm hsj)
    · have h10 := ite_apply_ne (hc 10 d j) ⟨hd, hdm, hj, hjd, Or.inr rfl⟩
      exact hsw _ _ (hsand d hd hdm _ h10).2

/-! ### The conditions along the reductions -/

/-- **The conditions of the whole induction** at `m + 3` gluons with the second negative gluon at `j`: the local
conditions of each step, pulled back along the reductions and the cyclic relabellings of `Gmax`. -/
def Fset : ℕ → ℕ → Set (Kin → ℂ)
  | 0, _ => ∅
  | m + 1, j => if 2 ≤ j then LocalF (m + 1) j ∪ (fun g => g ∘ red) '' Fset m (j - 1)
      else LocalF (m + 1) 1 ∪
        (fun g => g ∘ rot (m + 1)) '' (LocalF (m + 1) (m + 3) ∪ (fun g => g ∘ red) '' Fset m (m + 2))

lemma countable_Fset : ∀ m j, (Fset m j).Countable
  | 0, _ => by simp [Fset]
  | m + 1, j => by
    unfold Fset
    split_ifs
    · exact (countable_LocalF _ _).union ((countable_Fset m _).image _)
    · exact (countable_LocalF _ _).union
        (((countable_LocalF _ _).union ((countable_Fset m _).image _)).image _)

/-- **Where all the conditions are nonzero, the kinematics lie in the maximal closed class `Gmax`.** -/
theorem gmax_of_Fset : ∀ m j, 1 ≤ j → j ≤ m + 2 → ∀ K : Kin, KinOK m K → (∀ g ∈ Fset m j, g K ≠ 0) →
    Gmax m j K.1 K.2
  | 0, j, hj, hjm, K, hK, _ =>
    ⟨⟨hj, hjm⟩, hK.1, hK.2 0 1 (by omega) (by omega) (by omega), hK.2 1 2 (by omega) (by omega) (by omega),
      hK.2 2 0 (by omega) (by omega) (by omega)⟩
  | m + 1, j, hj, hjm, K, hK, hF => by
    unfold Gmax
    refine ⟨⟨hj, hjm⟩, ?_⟩
    by_cases h2 : 2 ≤ j
    · rw [ite_eq_left h2]
      have hF' : ∀ g ∈ LocalF (m + 1) j ∪ (fun g => g ∘ red) '' Fset m (j - 1), g K ≠ 0 := by
        intro g hg; apply hF; unfold Fset; rw [ite_eq_left h2]; exact hg
      refine ⟨farData_of_lcond h2 hjm hK fun τ a b => hF' _ (Or.inl (lcond_mem _ _ τ a b)), ?_⟩
      exact gmax_of_Fset m (j - 1) (by omega) (by omega) (red K) hK.red
        fun g hg => hF' (g ∘ red) (Or.inr ⟨g, hg, rfl⟩)
    · rw [ite_eq_right h2]
      have hj1 : j = 1 := by omega
      subst hj1
      have hF' : ∀ g ∈ LocalF (m + 1) 1 ∪ (fun g => g ∘ rot (m + 1)) ''
          (LocalF (m + 1) (m + 3) ∪ (fun g => g ∘ red) '' Fset m (m + 2)), g K ≠ 0 := by
        intro g hg; apply hF; unfold Fset; rw [ite_eq_right h2]; exact hg
      refine ⟨⟨hK.1, fun d hd hdm => ?_⟩, fun a b hab => hK.2 a b (by omega) (by omega) (fun h => hab (Fin.ext h)),
        ?_, ?_⟩
      · exact ite_apply_ne (hF' _ (Or.inl (lcond_mem (m + 1) 1 12 d 0))) ⟨hd, hdm⟩
      · exact farData_of_lcond (j := m + 3) (by omega) le_rfl hK.rot fun τ a b =>
          hF' _ (Or.inr ⟨lcond (m + 1) (m + 3) τ a b, Or.inl (lcond_mem _ _ τ a b), rfl⟩)
      · exact gmax_of_Fset m (m + 2) (by omega) le_rfl (red (rot (m + 1) K)) hK.rot.red
          fun g hg => hF' ((g ∘ red) ∘ rot (m + 1)) (Or.inr ⟨g ∘ red, Or.inr ⟨g, hg, rfl⟩, rfl⟩)

end Lightlike.SpinorHelicity
