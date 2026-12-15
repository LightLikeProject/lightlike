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
  ⟨momRange_wMom_total M S v, fun a b _ _ hab => angleBr_wLt_ne hab⟩

lemma witX_of_wK {M j τ a b : ℕ} (hj : j ≤ M + 2) {S : Finset ℕ} {v : ℕ → Fin 2 → ℂ}
    (h : lcond M j τ a b (wK M S v) ≠ 0) : WitX M (lcond M j τ a b) := by
  have hK := kinOK_wK M S v
  refine ⟨restrictK (M + 3) (wK M S v), fun x y hxy => hK.2 x y (by omega) (by omega) (fun e => hxy (Fin.ext e)), ?_⟩
  rw [lcond_congr hj τ a b (agree_kin_restrictK hK)]
  exact h

end Lightlike.SpinorHelicity
