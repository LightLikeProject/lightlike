import Lightlike.GR.MHVGenericCond

/-!
# Density of the maximal closed class

Every condition of `Fset m j` is analytic along the chart and nonzero at one free point of `Ugen (m + 3)`
(`Fset_good`), so `Gmax m j` contains a dense subset of `Ugen (m + 3)` (`subset_closure_gmax`).
-/

open Finset Matrix Set

noncomputable section

namespace Lightlike.SpinorHelicity

/-- Analytic along every good analytic kinematic map. -/
def AnaCond (m : ℕ) (g : Kin → ℂ) : Prop := ∀ N Φ, AnaKin N m Φ → AnaS (fun x => g (Φ x))

/-- Nonzero at the kinematics of one generic free point. -/
def WitX (m : ℕ) (g : Kin → ℂ) : Prop := ∃ x ∈ Ugen (m + 3), g (kin m x) ≠ 0

/-! ### Restriction of kinematics vanishing beyond the gluons -/

/-- The free data of a kinematics. -/
def restrictK (N : ℕ) (K : Kin) : Free N := (fun a => K.1 a, fun a => K.2 a)

lemma extN_restrictK_fst {m : ℕ} {K : Kin} (hz : ZB m K) : extN (restrictK (m + 3) K).1 = K.1 := by
  funext t; unfold extN restrictK
  by_cases ht : t < m + 3
  · simp [ht]
  · simp [ht, (hz t (by omega)).1]

lemma extN_restrictK_snd {m : ℕ} {K : Kin} (hz : ZB m K) : extN (restrictK (m + 3) K).2 = K.2 := by
  funext t; unfold extN restrictK
  by_cases ht : t < m + 3
  · simp [ht]
  · simp [ht, (hz t (by omega)).2]

/-- **A good kinematics vanishing beyond the gluons is the chart of its free data.** -/
lemma kin_restrictK {m : ℕ} {K : Kin} (hK : KinOK m K) (hz : ZB m K) :
    kin m (restrictK (m + 3) K) = K ∧ restrictK (m + 3) K ∈ Ugen (m + 3) := by
  refine ⟨?_, fun a b hab => hK.2 a b (by omega) (by omega) (fun h => hab (Fin.ext h))⟩
  simp only [kin, extN_restrictK_fst hz, extN_restrictK_snd hz]
  exact Prod.ext (funext (solveL_eq_of_cons (hK.2 0 1 (by omega) (by omega) (by omega)) hK.1)) rfl

lemma ZB_kin (m : ℕ) (x : Free (m + 3)) : ZB m (kin m x) := fun t ht => by
  simp [kin, solveL_of_two_le _ _ (show 2 ≤ t by omega), extN, show ¬ t < m + 3 by omega]

lemma ZB.rot {m : ℕ} {K : Kin} (hz : ZB m K) : ZB m (rot m K) := fun t ht => by
  simp only [SpinorHelicity.rot, rotLabels, show ¬ t < m + 2 by omega, show t ≠ m + 2 by omega, ite_false]; exact hz t ht

lemma ZB.unrot {m : ℕ} {K : Kin} (hz : ZB m K) : ZB m (unrot m K) := fun t ht => by
  simp only [SpinorHelicity.unrot, unrotLabels, show t ≠ 0 by omega, show ¬ t ≤ m + 2 by omega, ite_false]; exact hz t ht

lemma kinOK_kin {m : ℕ} {x : Free (m + 3)} (hx : x ∈ Ugen (m + 3)) : KinOK m (kin m x) := (anaKin_kin m).ok x hx

/-- **Witnesses along the cyclic relabelling.** -/
lemma WitX.rot {m : ℕ} {g : Kin → ℂ} (h : WitX m g) : WitX m (g ∘ rot m) := by
  obtain ⟨x, hx, hg⟩ := h
  have hK := kinOK_kin hx
  obtain ⟨e, hu⟩ := kin_restrictK hK.unrot (ZB_kin m x).unrot
  exact ⟨_, hu, by simpa [Function.comp, e, rot_unrot] using hg⟩

/-- **Witnesses along the reduction**: a generic free point of `m + 3` gluons is the reduction of one of `m + 4`. -/
lemma WitX.red {m : ℕ} {g : Kin → ℂ} (h : WitX m g) : WitX (m + 1) (g ∘ red) := by
  obtain ⟨x, hx, hg⟩ := h
  have hK := kinOK_kin hx
  have hz := ZB_kin m x
  obtain ⟨K, hK', hz', hred⟩ := exists_red_eq hK hz
  obtain ⟨e, hu⟩ := kin_restrictK hK' hz'
  exact ⟨_, hu, by simpa [Function.comp, e, hred] using hg⟩

/-! ### Locality of the local conditions -/

/-- Two kinematics agreeing on the gluons `0, …, M + 2`. -/
def Agree (M : ℕ) (K K' : Kin) : Prop := ∀ t ≤ M + 2, K.1 t = K'.1 t ∧ K.2 t = K'.2 t

lemma Agree.momRange {M : ℕ} {K K' : Kin} (h : Agree M K K') {a b : ℕ} (hb : b ≤ M + 2) :
    momRange (fun t => nullMom (K.1 t) (K.2 t)) a b = momRange (fun t => nullMom (K'.1 t) (K'.2 t)) a b :=
  momRange_congr fun t _ htb => by rw [(h t (by omega)).1, (h t (by omega)).2]

lemma Agree.chanP {M : ℕ} {K K' : Kin} (h : Agree M K K') {d : ℕ} (hd : d ≤ M + 2) :
    chanP K.1 K.2 d = chanP K'.1 K'.2 d := h.momRange hd

lemma Agree.rvec {M : ℕ} {K K' : Kin} (h : Agree M K K') : rvec K.1 K.2 = rvec K'.1 K'.2 := by
  unfold SpinorHelicity.rvec; rw [(h 1 (by omega)).1, (h 0 (by omega)).2]

lemma Agree.poleMomC {M : ℕ} {K K' : Kin} (h : Agree M K K') {d : ℕ} (hd : d ≤ M + 2) :
    poleMomC K.1 K.2 d = poleMomC K'.1 K'.2 d := by
  unfold SpinorHelicity.poleMomC; rw [h.chanP hd, h.rvec]

lemma Agree.hatOneC {M : ℕ} {K K' : Kin} (h : Agree M K K') {d : ℕ} (hd : d ≤ M + 2) :
    hatOneC K.1 K.2 d = hatOneC K'.1 K'.2 d := by
  unfold SpinorHelicity.hatOneC; rw [h.chanP hd, h.rvec, (h 1 (by omega)).2, (h 0 (by omega)).2]

lemma lcond_congr {M j : ℕ} (hj : j ≤ M + 2) (τ a b : ℕ) {K K' : Kin} (h : Agree M K K') :
    lcond M j τ a b K = lcond M j τ a b K' := by
  have h1 := fun t (ht : t ≤ M + 2) => (h t ht).1
  have h2 := fun t (ht : t ≤ M + 2) => (h t ht).2
  have hm : momK K = fun t => nullMom (K.1 t) (K.2 t) := rfl
  have hm' : momK K' = fun t => nullMom (K'.1 t) (K'.2 t) := rfl
  match τ with
  | 0 => simp only [lcond]; rw [h1 1 (by omega)]
  | 1 =>
    simp only [lcond]; split_ifs
    · dsimp only; rw [h1 j hj]
    · rfl
  | 2 => simp only [lcond]; rw [h1 1 (by omega), h1 0 (by omega)]
  | 3 =>
    simp only [lcond]; split_ifs
    · dsimp only; rw [h1 1 (by omega), h1 j hj]
    · rfl
  | 4 => simp only [lcond]; rw [h1 1 (by omega), h1 2 (by omega)]
  | 5 =>
    simp only [lcond]; split_ifs with hc
    · simp only [cPr]; rw [h.chanP (by omega), h.rvec]
    · rfl
  | 6 =>
    simp only [lcond]; split_ifs with hc
    · unfold ChanOK at hc; simp only [cChan]; rw [hm, hm', h.momRange (by omega)]
    · rfl
  | 7 =>
    simp only [lcond]; split_ifs with hc
    · simp only [cInj, cChan, cPr]
      rw [hm, hm', h.momRange (b := a) (by omega), h.momRange (b := b) (by omega), h.chanP (d := a) (by omega),
        h.chanP (d := b) (by omega), h.rvec]
    · rfl
  | 8 =>
    simp only [lcond]; split_ifs with hc
    · dsimp only; rw [h.poleMomC (by omega), h2 0 (by omega), h1 1 (by omega)]
    · rfl
  | 9 =>
    simp only [lcond]; split_ifs with hc
    · dsimp only; rw [h.poleMomC (by omega), h.hatOneC (by omega), h1 1 (by omega)]
    · rfl
  | 10 =>
    simp only [lcond]; split_ifs with hc
    · dsimp only; rw [h.poleMomC (by omega), h2 b (by omega), h1 1 (by omega)]
    · rfl
  | 11 =>
    simp only [lcond]; split_ifs with hc
    · dsimp only; rw [h.hatOneC (by omega), h2 j hj]
    · rfl
  | 12 =>
    simp only [lcond]; split_ifs with hc
    · simp only [cChan]; rw [hm, hm', h.momRange (by omega)]
    · rfl
  | 13 =>
    simp only [lcond]; split_ifs with hc
    · dsimp only; rw [h2 a hc]
    · rfl
  | n + 14 => simp only [lcond, Pi.one_apply]

lemma solveL_congr_le {M t : ℕ} {l l' lt lt' : ℕ → Fin 2 → ℂ} (hl : ∀ s, 2 ≤ s → s ≤ M + 2 → l s = l' s)
    (hlt : ∀ s ≤ M + 2, lt s = lt' s) (ht : t ≤ M + 2) : solveL M l lt t = solveL M l' lt' t := by
  have hs : ∀ c : Fin 2 → ℂ, ∀ e : Fin 2 → ℂ,
      ∑ s ∈ Ico 2 (M + 3), (angleBr (lt s) c / e 0) • l s = ∑ s ∈ Ico 2 (M + 3), (angleBr (lt' s) c / e 0) • l' s :=
    fun c e => Finset.sum_congr rfl fun s hs => by
      have := Finset.mem_Ico.1 hs; rw [hl s this.1 (by omega), hlt s (by omega)]
  unfold solveL
  split_ifs with h0 h1
  · rw [hlt 0 (by omega), hlt 1 (by omega)]
    congr 1; exact Finset.sum_congr rfl fun s hs => by
      have := Finset.mem_Ico.1 hs; rw [hl s this.1 (by omega), hlt s (by omega)]
  · rw [hlt 0 (by omega), hlt 1 (by omega)]
    congr 1; exact Finset.sum_congr rfl fun s hs => by
      have := Finset.mem_Ico.1 hs; rw [hl s this.1 (by omega), hlt s (by omega)]
  · exact hl t (by omega) ht

lemma agree_kin_restrictK {M : ℕ} {K : Kin} (hK : KinOK M K) : Agree M (kin M (restrictK (M + 3) K)) K := by
  intro t ht
  have hx : ∀ s ≤ M + 2, extN (restrictK (M + 3) K).2 s = K.2 s := fun s hs => by
    simp [extN, restrictK, show s < M + 3 by omega]
  have hx1 : ∀ s ≤ M + 2, extN (restrictK (M + 3) K).1 s = K.1 s := fun s hs => by
    simp [extN, restrictK, show s < M + 3 by omega]
  refine ⟨?_, hx t ht⟩
  simp only [kin]
  rw [solveL_congr_le (fun s _ hs => hx1 s hs) hx ht]
  exact solveL_eq_of_cons (hK.2 0 1 (by omega) (by omega) (by omega)) hK.1 t

/-- The witness kinematics of `MHVWitness`. -/
def wK (M : ℕ) (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ) : Kin := (solveL M (wL S v) wLt, wLt)

lemma kinOK_wK (M : ℕ) (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ) : KinOK M (wK M S v) :=
  ⟨momRange_wMom_total M S v, fun _ _ _ _ hab => angleBr_wLt_ne hab⟩

lemma witX_of_wK {M j τ a b : ℕ} (hj : j ≤ M + 2) {S : Finset ℕ} {v : ℕ → Fin 2 → ℂ}
    (h : lcond M j τ a b (wK M S v) ≠ 0) : WitX M (lcond M j τ a b) := by
  have hK := kinOK_wK M S v
  refine ⟨restrictK (M + 3) (wK M S v), fun x y hxy => hK.2 x y (by omega) (by omega) (fun e => hxy (Fin.ext e)), ?_⟩
  rw [lcond_congr hj τ a b (agree_kin_restrictK hK)]
  exact h

/-! ### Every local condition is somewhere nonzero -/

lemma lcond_wK_one {M j τ a b : ℕ} (h : lcond M j τ a b = 1) : lcond M j τ a b (wK M ∅ 0) ≠ 0 := by
  rw [h]; exact one_ne_zero

lemma exists_other {M j : ℕ} (hM : 1 ≤ M) : ∃ k, 2 ≤ k ∧ j ≠ k ∧ k ≤ M + 2 := by
  by_cases h : j = 2
  · exact ⟨3, by omega, by omega, by omega⟩
  · exact ⟨2, le_rfl, h, by omega⟩

/-- **Every local condition is nonzero at one generic free point.** -/
theorem witX_lcond {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ M + 2) (τ a b : ℕ) : WitX M (lcond M j τ a b) := by
  match τ with
  | 0 =>
    exact witX_of_wK hj (S := {2, 3}) (v := vC 2) (wit_sq_ref (m := M) le_rfl (by omega) (by omega) (by omega)
      (by omega)).1
  | 1 =>
    by_cases hc : 2 ≤ j
    · obtain ⟨k, hk, hjk, hkM⟩ := exists_other (j := j) hM
      refine witX_of_wK hj (S := {j, k}) (v := vC j) ?_
      simp only [lcond, ite_eq_left hc]
      exact (wit_sq_ref hc hk hjk hj hkM).2
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 2 => exact witX_of_wK hj (S := {2, 3}) (v := vC 2) (wit_sq_one_zero (m := M) le_rfl (by omega) (by omega)
      (by omega) (by omega))
  | 3 =>
    by_cases hc : 2 ≤ j
    · obtain ⟨k, hk, hjk, hkM⟩ := exists_other (j := j) hM
      refine witX_of_wK hj (S := {j, k}) (v := vC j) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_sq_one hc hk hjk hj hkM
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 4 => exact witX_of_wK hj (S := {2, 3}) (v := vC 2) (wit_sq_one (m := M) le_rfl (by omega) (by omega)
      (by omega) (by omega))
  | 5 =>
    by_cases hc : 2 ≤ a ∧ a ≤ M + 1
    · refine witX_of_wK hj (S := {2, M + 2}) (v := vA) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_one hc.1 hc.2
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 6 =>
    by_cases hc : ChanOK M a b
    · have hc' := hc
      unfold ChanOK at hc'
      rcases hc' with ⟨rfl, hb, hbM⟩ | ⟨ha1, hab, hbM, hn⟩
      · refine witX_of_wK hj (S := {2, M + 2}) (v := vA) ?_
        simp only [lcond, ite_eq_left hc]
        exact wit_P0 hb hbM
      · rcases Nat.lt_or_ge a 2 with ha | ha
        · have ha0 : a = 0 := by omega
          subst ha0
          refine witX_of_wK hj (S := {b + 1, M + 2}) (v := fun t => if t = b + 1 then e0 else e1) ?_
          simp only [lcond, ite_eq_left hc]
          exact wit_channel_zero (by omega) (by omega)
        · refine witX_of_wK hj (S := {a, b}) (v := fun t => if t = a then e0 else e1) ?_
          simp only [lcond, ite_eq_left hc]
          exact wit_channel ha hab (by omega)
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 7 =>
    by_cases hc : 2 ≤ a ∧ a < b ∧ b ≤ M + 1
    · refine witX_of_wK hj (S := {2, b, M + 2}) (v := vB b) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_inj hc.1 hc.2.1 hc.2.2
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 8 =>
    by_cases hc : 3 ≤ a ∧ a ≤ M + 1
    · refine witX_of_wK hj (S := {2, 3, M + 2}) (v := vD) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_pole_zero (by omega) hc.1 hc.2
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 9 =>
    by_cases hc : 3 ≤ a ∧ a ≤ M + 1 ∧ a < j
    · refine witX_of_wK hj (S := {2, 3, M + 2}) (v := vD) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_pole_hat (by omega) hc.1 hc.2.1
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 10 =>
    by_cases hc : 3 ≤ a ∧ a ≤ M + 1 ∧ 2 ≤ b ∧ b ≤ a ∧ (a < j ∨ b = j)
    · refine witX_of_wK hj (S := {2, 3, M + 2}) (v := vD) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_pole_leg (by omega) hc.1 hc.2.1 hc.2.2.1 (by omega)
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 11 =>
    by_cases hc : 2 ≤ j ∧ 3 ≤ a ∧ a ≤ M + 1 ∧ j ≤ a
    · obtain ⟨S, v, -, hv⟩ := wit_hat_leg (by omega) hc.2.1 hc.2.2.1 hc.1 hc.2.2.2
      refine witX_of_wK hj (S := S) (v := v) ?_
      simp only [lcond, ite_eq_left hc]
      exact hv
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 12 =>
    by_cases hc : 1 ≤ a ∧ a ≤ M
    · refine witX_of_wK hj (S := {a + 1, M + 2}) (v := fun t => if t = a + 1 then e0 else e1) ?_
      simp only [lcond, ite_eq_left hc]
      exact wit_channel_zero hc.1 hc.2
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | 13 =>
    by_cases hc : a ≤ M + 2
    · refine witX_of_wK hj (S := ∅) (v := 0) ?_
      simp only [lcond, ite_eq_left hc]
      show angleBr e1 (wLt a) ≠ 0
      rw [angleBr_e1_wLt]; exact neg_ne_zero.2 one_ne_zero
    · exact witX_of_wK hj (lcond_wK_one (by simp only [lcond, ite_eq_right hc]))
  | n + 14 => exact witX_of_wK hj (lcond_wK_one (by simp only [lcond]))

/-! ### Every condition is analytic along the chart -/

lemma anaV_const {N k : ℕ} (c : Fin k → ℂ) : AnaV (fun _ : Free N => c) := fun _ => anaS_const _

section
variable {N M : ℕ} {Φ : Free N → Kin} (h : AnaKin N M Φ)
include h

lemma AnaKin.anaV_P (a b : ℕ) : AnaV (fun x => momRange (fun t => nullMom ((Φ x).1 t) ((Φ x).2 t)) a b) :=
  anaV_momRange (fun t => anaV_nullMom (h.l t) (h.lt t)) a b

lemma AnaKin.anaV_chanP (d : ℕ) : AnaV (fun x => chanP (Φ x).1 (Φ x).2 d) := h.anaV_P 1 d

lemma AnaKin.anaV_rvec : AnaV (fun x => rvec (Φ x).1 (Φ x).2) := anaV_nullMom (h.l 1) (h.lt 0)

lemma AnaKin.anaS_cPr (d : ℕ) : AnaS (fun x => cPr d (Φ x)) := anaS_mdot (h.anaV_chanP d) h.anaV_rvec

lemma AnaKin.anaS_cChan (a b : ℕ) : AnaS (fun x => cChan a b (Φ x)) := anaS_mdot (h.anaV_P a b) (h.anaV_P a b)

lemma AnaKin.anaV_poleMomC (d : ℕ) : AnaV (fun x => poleMomC (Φ x).1 (Φ x).2 d) :=
  anaV_sub (anaV_smul (anaS_mul (anaS_const 2) (h.anaS_cPr d)) (h.anaV_chanP d))
    (anaV_smul (anaS_mdot (h.anaV_chanP d) (h.anaV_chanP d)) h.anaV_rvec)

lemma AnaKin.anaV_hatOneC (d : ℕ) : AnaV (fun x => hatOneC (Φ x).1 (Φ x).2 d) :=
  anaV_sub (anaV_smul (anaS_mul (anaS_const 2) (h.anaS_cPr d)) (h.lt 1))
    (anaV_smul (anaS_mdot (h.anaV_chanP d) (h.anaV_chanP d)) (h.lt 0))

end

lemma anaS_ite {N : ℕ} {c : Prop} [Decidable c] {f : Kin → ℂ} {Φ : Free N → Kin} (h : c → AnaS (fun x => f (Φ x))) :
    AnaS (fun x => (if c then f else 1) (Φ x)) := by
  by_cases hc : c
  · simp only [ite_eq_left hc]; exact h hc
  · simp only [ite_eq_right hc, Pi.one_apply]; exact anaS_const 1

/-- **Every local condition is analytic along the good analytic kinematic maps.** -/
theorem anaCond_lcond (M j τ a b : ℕ) : AnaCond M (lcond M j τ a b) := by
  intro N Φ h
  match τ with
  | 0 => exact anaS_squareBr (anaV_const e1) (h.l 1)
  | 1 => exact anaS_ite fun _ => anaS_squareBr (anaV_const e1) (h.l j)
  | 2 => exact anaS_squareBr (h.l 1) (h.l 0)
  | 3 => exact anaS_ite fun _ => anaS_squareBr (h.l 1) (h.l j)
  | 4 => exact anaS_squareBr (h.l 1) (h.l 2)
  | 5 => exact anaS_ite fun _ => h.anaS_cPr a
  | 6 => exact anaS_ite fun _ => h.anaS_cChan a b
  | 7 =>
    exact anaS_ite fun _ => anaS_sub (anaS_mul (h.anaS_cChan 1 a) (h.anaS_cPr b)) (anaS_mul (h.anaS_cChan 1 b) (h.anaS_cPr a))
  | 8 => exact anaS_ite fun _ => anaS_sandwich (h.lt 0) (h.l 1) (h.anaV_poleMomC a)
  | 9 => exact anaS_ite fun _ => anaS_sandwich (h.anaV_hatOneC a) (h.l 1) (h.anaV_poleMomC a)
  | 10 => exact anaS_ite fun _ => anaS_sandwich (h.lt b) (h.l 1) (h.anaV_poleMomC a)
  | 11 => exact anaS_ite fun _ => anaS_angleBr (h.lt j) (h.anaV_hatOneC a)
  | 12 => exact anaS_ite fun _ => h.anaS_cChan 0 a
  | 13 => exact anaS_ite fun _ => anaS_angleBr (anaV_const e1) (h.lt a)
  | n + 14 => simp only [lcond, Pi.one_apply]; exact anaS_const 1

lemma AnaCond.red {m : ℕ} {g : Kin → ℂ} (hg : AnaCond m g) : AnaCond (m + 1) (g ∘ red) :=
  fun _ _ h => hg _ _ h.red

lemma AnaCond.rot {m : ℕ} {g : Kin → ℂ} (hg : AnaCond m g) : AnaCond m (g ∘ rot m) :=
  fun _ _ h => hg _ _ h.rot

/-- **Every condition of the induction is analytic and somewhere nonzero.** -/
theorem Fset_good : ∀ m j, j ≤ m + 2 → ∀ g ∈ Fset m j, AnaCond m g ∧ WitX m g
  | 0, _, _, g, hg => by simp [Fset] at hg
  | m + 1, j, hj, g, hg => by
    have hL : ∀ j', j' ≤ m + 3 → ∀ g ∈ LocalF (m + 1) j', AnaCond (m + 1) g ∧ WitX (m + 1) g := by
      rintro j' hj' _ ⟨⟨τ, a, b⟩, rfl⟩
      exact ⟨anaCond_lcond _ _ τ a b, witX_lcond (by omega) hj' τ a b⟩
    unfold Fset at hg
    split_ifs at hg with h2
    · rcases hg with hg | ⟨g', hg', rfl⟩
      · exact hL j hj g hg
      · have := Fset_good m (j - 1) (by omega) g' hg'
        exact ⟨this.1.red, this.2.red⟩
    · rcases hg with hg | ⟨g', hg', rfl⟩
      · exact hL 1 (by omega) g hg
      · have hg'' : AnaCond (m + 1) g' ∧ WitX (m + 1) g' := by
          rcases hg' with hg' | ⟨g'', hg'', rfl⟩
          · exact hL (m + 3) le_rfl g' hg'
          · have := Fset_good m (m + 2) le_rfl g'' hg''
            exact ⟨this.1.red, this.2.red⟩
        exact ⟨hg''.1.rot, hg''.2.rot⟩

/-- **Density of the maximal closed class**: the free points whose kinematics lie in `Gmax m j` are dense in the
generic set. -/
theorem subset_closure_gmax {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m + 2) :
    Ugen (m + 3) ⊆ closure {x | x ∈ Ugen (m + 3) ∧ Gmax m j (kin m x).1 (kin m x).2} := by
  have hsub := subset_closure_countable (isOpen_Ugen (m + 3)) (isPreconnected_Ugen (m + 3))
    ((fun g => fun x => g (kin m x)) '' Fset m j) ((countable_Fset m j).image _)
    (by rintro _ ⟨g, hg, rfl⟩; exact (Fset_good m j hjm g hg).1 _ _ (anaKin_kin m))
    (by rintro _ ⟨g, hg, rfl⟩; exact (Fset_good m j hjm g hg).2)
  refine hsub.trans (closure_mono fun x hx => ⟨hx.1, ?_⟩)
  exact gmax_of_Fset m j hj hjm (kin m x) (kinOK_kin hx.1) fun g hg => hx.2 _ ⟨g, hg, rfl⟩

end Lightlike.SpinorHelicity
