import Lightlike.GR.MHVWitness
import Lightlike.GR.MHVDense

/-!
# Generic kinematics of the Parke-Taylor induction

The free data of `m + 3` gluons (`Free (m + 3)`: square and angle spinors indexed by `Fin (m + 3)`), the open set
`Ugen` where all angle brackets are nonzero, and the kinematics `kin m x` of the chart (`solveL`). Kinematic maps with
analytic components on `Ugen` (`AnaKin`) are closed under the reduction of the channel `[1, 2]` and the cyclic
relabelling; conditions whose composites with all such maps are analytic (`AnaCond`) and that are nonzero at one good
kinematics (`Wit`) are nonzero on a dense subset of `Ugen` (`subset_closure_countable`, by the Baire category theorem).
-/

open Finset Matrix Set Filter Topology

noncomputable section

namespace Lightlike.SpinorHelicity

/-- Spinor kinematics: square and angle spinors of the gluons. -/
abbrev Kin := (ℕ → Fin 2 → ℂ) × (ℕ → Fin 2 → ℂ)

/-- Momentum conservation of `m + 3` gluons and nonzero angle brackets of distinct gluons. -/
def KinOK (m : ℕ) (K : Kin) : Prop :=
  momRange (fun t => nullMom (K.1 t) (K.2 t)) 0 (m + 2) = 0 ∧
    ∀ a b, a ≤ m + 2 → b ≤ m + 2 → a ≠ b → angleBr (K.2 a) (K.2 b) ≠ 0

/-- The reduction of the channel `[1, 2]`. -/
def red (K : Kin) : Kin := (redL K.1 K.2, redLt K.2)

/-- The cyclic relabelling of `m + 3` gluons. -/
def rot (m : ℕ) (K : Kin) : Kin := (rotLabels K.1 (m + 2), rotLabels K.2 (m + 2))

/-- The inverse of the cyclic relabelling. -/
def unrotLabels {X : Type*} (f : ℕ → X) (N : ℕ) : ℕ → X :=
  fun t => if t = 0 then f N else if t ≤ N then f (t - 1) else f t

lemma rotLabels_unrotLabels {X : Type*} (f : ℕ → X) (N : ℕ) : rotLabels (unrotLabels f N) N = f := by
  funext t; unfold rotLabels unrotLabels
  by_cases h1 : t < N
  · simp [h1, show t + 1 ≤ N by omega]
  · by_cases h2 : t = N
    · subst h2; simp
    · simp [h1, h2, show ¬ t ≤ N by omega, show t ≠ 0 by omega]

/-- The inverse of `rot`. -/
def unrot (m : ℕ) (K : Kin) : Kin := (unrotLabels K.1 (m + 2), unrotLabels K.2 (m + 2))

lemma rot_unrot (m : ℕ) (K : Kin) : rot m (unrot m K) = K := by
  simp [rot, unrot, rotLabels_unrotLabels]

lemma KinOK.red {m : ℕ} {K : Kin} (h : KinOK (m + 1) K) : KinOK m (red K) := by
  refine ⟨momRange_red (h.2 0 2 (by omega) (by omega) (by omega)) h.1, fun a b ha hb hab => ?_⟩
  simp only [SpinorHelicity.red, redLt]
  split_ifs with h1 h2 h2
  · omega
  · exact h.2 _ _ (by omega) (by omega) (by omega)
  · exact h.2 _ _ (by omega) (by omega) (by omega)
  · exact h.2 _ _ (by omega) (by omega) (by omega)

lemma KinOK.rot {m : ℕ} {K : Kin} (h : KinOK m K) : KinOK m (rot m K) := by
  refine ⟨?_, fun a b ha hb hab => ?_⟩
  · have e : (fun t => nullMom ((SpinorHelicity.rot m K).1 t) ((SpinorHelicity.rot m K).2 t)) =
        rotLabels (fun t => nullMom (K.1 t) (K.2 t)) (m + 2) := by
      funext t; simp only [SpinorHelicity.rot]; unfold rotLabels; split_ifs <;> rfl
    rw [e, momRange_rotLabels_total, h.1]
  · simp only [SpinorHelicity.rot]; unfold rotLabels
    split_ifs <;> exact h.2 _ _ (by omega) (by omega) (by omega)

lemma KinOK.unrot {m : ℕ} {K : Kin} (h : KinOK m K) : KinOK m (unrot m K) := by
  refine ⟨?_, fun a b ha hb hab => ?_⟩
  · have e : (fun t => nullMom ((SpinorHelicity.unrot m K).1 t) ((SpinorHelicity.unrot m K).2 t)) =
        unrotLabels (fun t => nullMom (K.1 t) (K.2 t)) (m + 2) := by
      funext t; simp only [SpinorHelicity.unrot]; unfold unrotLabels; split_ifs <;> rfl
    rw [e, ← momRange_rotLabels_total, rotLabels_unrotLabels, h.1]
  · simp only [SpinorHelicity.unrot]; unfold unrotLabels
    split_ifs <;> exact h.2 _ _ (by omega) (by omega) (by omega)

/-- A spinor not proportional to finitely many nonzero spinors. -/
lemma exists_angleBr_ne (w : ℕ → Fin 2 → ℂ) (n : ℕ) (hw : ∀ a ≤ n, w a ≠ 0) :
    ∃ v : Fin 2 → ℂ, ∀ a ≤ n, angleBr v (w a) ≠ 0 := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((range (n + 1)).image fun a => w a 1 / w a 0)
  refine ⟨![1, c], fun a ha h => ?_⟩
  rw [angleBr_eq] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h
  by_cases h0 : w a 0 = 0
  · apply hw a ha; ext i; fin_cases i
    · exact h0
    · simpa [h0] using h
  · apply hc; rw [Finset.mem_image]
    exact ⟨a, by simp; omega, by field_simp; linear_combination h⟩

/-- Spinors vanishing beyond the gluon `m + 2`. -/
def ZB (m : ℕ) (K : Kin) : Prop := ∀ t, m + 2 < t → K.1 t = 0 ∧ K.2 t = 0

/-- **Lifting along the reduction**: every good kinematics of `m + 3` gluons is the reduction of a good kinematics of
`m + 4` gluons. -/
lemma exists_red_eq {m : ℕ} {K₀ : Kin} (h : KinOK m K₀) (hz : ZB m K₀) :
    ∃ K, KinOK (m + 1) K ∧ ZB (m + 1) K ∧ red K = K₀ := by
  have hne : ∀ a ≤ m + 2, K₀.2 a ≠ 0 := fun a ha h0 => by
    have := h.2 a (if a = 0 then 1 else 0) ha (by split_ifs <;> omega) (by split_ifs <;> omega)
    rw [h0] at this; simp [angleBr_eq] at this
  obtain ⟨v, hv⟩ := exists_angleBr_ne K₀.2 (m + 2) hne
  set Lt : ℕ → Fin 2 → ℂ := fun t => if t = 1 then v else K₀.2 (if t = 0 then 0 else t - 1) with hLt
  set l : ℕ → Fin 2 → ℂ := fun t => if t ≤ 2 then 0 else K₀.1 (t - 1) with hl
  have hbr : ∀ a b, a ≤ m + 3 → b ≤ m + 3 → a ≠ b → angleBr (Lt a) (Lt b) ≠ 0 := by
    intro a b ha hb hab
    by_cases ha1 : a = 1
    · have hb1 : b ≠ 1 := by omega
      simp only [hLt, ha1, hb1, ite_true, ite_false]
      exact hv _ (by split_ifs <;> omega)
    · by_cases hb1 : b = 1
      · simp only [hLt, ha1, hb1, ite_true, ite_false]
        rw [angleBr_swap]; exact neg_ne_zero.2 (hv _ (by split_ifs <;> omega))
      · simp only [hLt, ha1, hb1, ite_false]
        exact h.2 _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  have h01 : angleBr (Lt 0) (Lt 1) ≠ 0 := hbr 0 1 (by omega) (by omega) (by omega)
  have h02 : angleBr (Lt 0) (Lt 2) ≠ 0 := hbr 0 2 (by omega) (by omega) (by omega)
  refine ⟨(solveL (m + 1) l Lt, Lt), ⟨momRange_solveL (m + 1) l Lt h01, hbr⟩, fun t ht => ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · show solveL (m + 1) l Lt t = 0
      rw [solveL_of_two_le l Lt (show 2 ≤ t by omega)]
      simp only [hl, show ¬ t ≤ 2 by omega, ite_false]; exact (hz (t - 1) (by omega)).1
    · show Lt t = 0
      simp only [hLt, show t ≠ 1 by omega, show t ≠ 0 by omega, ite_false]; exact (hz (t - 1) (by omega)).2
  have hLt' : redLt Lt = K₀.2 := by
    funext t; by_cases ht : t = 0
    · simp [redLt, hLt, ht]
    · simp [redLt, hLt, ht, show t + 1 ≠ 1 by omega]
  simp only [SpinorHelicity.red]
  rw [redL_solveL m l Lt h01 h02, hLt']
  have hK := solveL_eq_of_cons (m := m) (h.2 0 1 (by omega) (by omega) (by omega)) h.1
  refine Prod.ext ?_ rfl
  funext t
  rw [← hK t]
  exact congrFun (solveL_congr _ fun u hu => by simp [hl, show ¬ (u + 1 ≤ 2) by omega]) t

/-! ### Free data and analyticity -/

/-- The free data of `N` gluons: square and angle spinors. -/
abbrev Free (N : ℕ) := (Fin N → Fin 2 → ℂ) × (Fin N → Fin 2 → ℂ)

/-- Extension by zero of spinors indexed by `Fin N`. -/
def extN {N : ℕ} (f : Fin N → Fin 2 → ℂ) : ℕ → Fin 2 → ℂ := fun t => if h : t < N then f ⟨t, h⟩ else 0

/-- The open set of free data with all angle brackets of distinct gluons nonzero. -/
def Ugen (N : ℕ) : Set (Free N) := {x | ∀ a b : Fin N, a ≠ b → angleBr (x.2 a) (x.2 b) ≠ 0}

/-- The kinematics of the chart. -/
def kin (m : ℕ) (x : Free (m + 3)) : Kin := (solveL m (extN x.1) (extN x.2), extN x.2)

/-- Analytic on `Ugen N`. -/
def AnaS {N : ℕ} (f : Free N → ℂ) : Prop := AnalyticOnNhd ℂ f (Ugen N)

lemma anaS_fst {N : ℕ} (a : Fin N) (i : Fin 2) : AnaS (fun x : Free N => x.1 a i) := fun x _ => by
  let L : Free N →L[ℂ] ℂ := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin 2 → ℂ) a)).comp (ContinuousLinearMap.fst ℂ _ _)
  change AnalyticAt ℂ ⇑L x
  exact L.analyticAt x

lemma anaS_snd {N : ℕ} (a : Fin N) (i : Fin 2) : AnaS (fun x : Free N => x.2 a i) := fun x _ => by
  let L : Free N →L[ℂ] ℂ := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin 2 → ℂ) a)).comp (ContinuousLinearMap.snd ℂ _ _)
  change AnalyticAt ℂ ⇑L x
  exact L.analyticAt x

lemma anaS_const {N : ℕ} (c : ℂ) : AnaS (fun _ : Free N => c) := analyticOnNhd_const

lemma anaS_add {N : ℕ} {f g : Free N → ℂ} (hf : AnaS f) (hg : AnaS g) : AnaS (fun x => f x + g x) := hf.add hg
lemma anaS_sub {N : ℕ} {f g : Free N → ℂ} (hf : AnaS f) (hg : AnaS g) : AnaS (fun x => f x - g x) := hf.sub hg
lemma anaS_neg {N : ℕ} {f : Free N → ℂ} (hf : AnaS f) : AnaS (fun x => -f x) := hf.neg
lemma anaS_mul {N : ℕ} {f g : Free N → ℂ} (hf : AnaS f) (hg : AnaS g) : AnaS (fun x => f x * g x) := hf.mul hg
lemma anaS_divc {N : ℕ} {f : Free N → ℂ} (hf : AnaS f) (c : ℂ) : AnaS (fun x => f x / c) := hf.div_const

/-- Closes analyticity goals for ring expressions in analytic functions. -/
macro "ana_tac" : tactic =>
  `(tactic| repeat' (first | assumption | apply anaS_add | apply anaS_sub | apply anaS_neg | apply anaS_mul | apply anaS_divc | apply anaS_const))

/-- Analytic spinor-valued functions. -/
def AnaV {N k : ℕ} (f : Free N → Fin k → ℂ) : Prop := ∀ i, AnaS (fun x => f x i)

lemma anaS_angleBr {N : ℕ} {u v : Free N → Fin 2 → ℂ} (hu : AnaV u) (hv : AnaV v) :
    AnaS (fun x => angleBr (u x) (v x)) := by
  simp only [angleBr_eq]
  have := hu 0; have := hu 1; have := hv 0; have := hv 1
  ana_tac

lemma anaS_squareBr {N : ℕ} {u v : Free N → Fin 2 → ℂ} (hu : AnaV u) (hv : AnaV v) :
    AnaS (fun x => squareBr (u x) (v x)) := by
  simp only [squareBr_eq]
  have := hu 0; have := hu 1; have := hv 0; have := hv 1
  ana_tac

lemma anaS_mdot {N : ℕ} {u v : Free N → Fin 4 → ℂ} (hu : AnaV u) (hv : AnaV v) :
    AnaS (fun x => mdot (u x) (v x)) := by
  simp only [mdot]
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  have := hv 0; have := hv 1; have := hv 2; have := hv 3
  ana_tac

lemma anaV_nullMom {N : ℕ} {u v : Free N → Fin 2 → ℂ} (hu : AnaV u) (hv : AnaV v) :
    AnaV (fun x => nullMom (u x) (v x)) := by
  have := hu 0; have := hu 1; have := hv 0; have := hv 1
  intro i
  fin_cases i <;> simp only [nullMom, momOf, Matrix.neg_apply, vecMulVec_apply] <;> simp <;> ana_tac

lemma anaV_add {N k : ℕ} {u v : Free N → Fin k → ℂ} (hu : AnaV u) (hv : AnaV v) :
    AnaV (fun x => u x + v x) := fun i => (hu i).add (hv i)

lemma anaV_sub {N k : ℕ} {u v : Free N → Fin k → ℂ} (hu : AnaV u) (hv : AnaV v) :
    AnaV (fun x => u x - v x) := fun i => (hu i).sub (hv i)

lemma anaV_smul {N k : ℕ} {c : Free N → ℂ} {u : Free N → Fin k → ℂ} (hc : AnaS c) (hu : AnaV u) :
    AnaV (fun x => c x • u x) := fun i => anaS_mul hc (hu i)

lemma anaV_sum {N k : ℕ} (s : Finset ℕ) {u : ℕ → Free N → Fin k → ℂ} (hu : ∀ t ∈ s, AnaV (u t)) :
    AnaV (fun x => ∑ t ∈ s, u t x) := fun i => by
  have e : (fun x => (∑ t ∈ s, u t x) i) = fun x => ∑ t ∈ s, u t x i := by
    funext x; simp [Finset.sum_apply]
  rw [e]
  have h := Finset.analyticOnNhd_sum s fun t ht => hu t ht i
  rw [Finset.sum_fn] at h; exact h

lemma anaV_momRange {N : ℕ} {p : ℕ → Free N → Fin 4 → ℂ} (hp : ∀ t, AnaV (p t)) (a b : ℕ) :
    AnaV (fun x => momRange (fun t => p t x) a b) := by
  unfold momRange; exact anaV_sum _ fun t _ => hp t

lemma anaS_sandwich {N : ℕ} {u ξ : Free N → Fin 2 → ℂ} {p : Free N → Fin 4 → ℂ} (hu : AnaV u) (hξ : AnaV ξ)
    (hp : AnaV p) : AnaS (fun x => sandwich (u x) (p x) (ξ x)) := by
  have := hu 0; have := hu 1; have := hξ 0; have := hξ 1
  have := hp 0; have := hp 1; have := hp 2; have := hp 3
  simp only [sandwich, momBispinor, Fin.sum_univ_two]
  simp
  ana_tac

lemma anaS_div {N : ℕ} {f g : Free N → ℂ} (hf : AnaS f) (hg : AnaS g) (h0 : ∀ x ∈ Ugen N, g x ≠ 0) :
    AnaS (fun x => f x / g x) := hf.div hg h0

/-! ### The open set `Ugen` -/

lemma continuous_angleBr_snd {N : ℕ} (a b : Fin N) : Continuous (fun x : Free N => angleBr (x.2 a) (x.2 b)) := by
  simp only [angleBr_eq]; fun_prop

lemma isOpen_Ugen (N : ℕ) : IsOpen (Ugen N) := by
  have : Ugen N = ⋂ a : Fin N, ⋂ b : Fin N, {x | a ≠ b → angleBr (x.2 a) (x.2 b) ≠ 0} := by
    ext x; simp [Ugen]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ne_eq, not_false_eq_true, forall_const]
    exact isOpen_compl_singleton.preimage (continuous_angleBr_snd a b)

lemma angleBr_line (u w u' w' : Fin 2 → ℂ) (z : ℂ) :
    angleBr (u + z • w) (u' + z • w') =
      angleBr u u' + (angleBr u w' + angleBr w u') * z + angleBr w w' * z ^ 2 := by
  simp only [angleBr_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma isPreconnected_Ugen (N : ℕ) : IsPreconnected (Ugen N) := by
  refine isPreconnected_of_countable_line fun u hu v _ => ?_
  set w := v - u with hw
  have hsub : {z : ℂ | u + z • (v - u) ∉ Ugen N} ⊆ ⋃ a : Fin N, ⋃ b : Fin N, {z : ℂ | a ≠ b ∧
      angleBr (u.2 a) (u.2 b) + (angleBr (u.2 a) (w.2 b) + angleBr (w.2 a) (u.2 b)) * z +
        angleBr (w.2 a) (w.2 b) * z ^ 2 = 0} := by
    intro z hz
    simp only [Ugen, mem_setOf_eq, not_forall, not_not] at hz
    obtain ⟨a, b, hab, h⟩ := hz
    simp only [mem_iUnion, mem_setOf_eq]
    refine ⟨a, b, hab, ?_⟩
    rw [← angleBr_line (u.2 a) (w.2 a) (u.2 b) (w.2 b) z]
    simpa [hw] using h
  refine (countable_iUnion fun a => countable_iUnion fun b => ?_).mono hsub
  by_cases hab : a = b
  · simp [hab]
  · exact (countable_quadratic_zeros _ _ _ (hu a b hab)).mono fun z hz => hz.2

/-! ### Analytic kinematic maps -/

/-- **A kinematic map with analytic components on `Ugen N` taking values in the good kinematics of `m + 3`
gluons.** -/
structure AnaKin (N m : ℕ) (Φ : Free N → Kin) : Prop where
  /-- The square spinors are analytic. -/
  l : ∀ t, AnaV (fun x => (Φ x).1 t)
  /-- The angle spinors are analytic. -/
  lt : ∀ t, AnaV (fun x => (Φ x).2 t)
  /-- The values are good kinematics. -/
  ok : ∀ x ∈ Ugen N, KinOK m (Φ x)

lemma AnaKin.angleBr {N m : ℕ} {Φ : Free N → Kin} (h : AnaKin N m Φ) (a b : ℕ) :
    AnaS (fun x => SpinorHelicity.angleBr ((Φ x).2 a) ((Φ x).2 b)) := anaS_angleBr (h.lt a) (h.lt b)

lemma AnaKin.red {N m : ℕ} {Φ : Free N → Kin} (h : AnaKin N (m + 1) Φ) :
    AnaKin N m (fun x => SpinorHelicity.red (Φ x)) := by
  have h02 : ∀ x ∈ Ugen N, SpinorHelicity.angleBr ((Φ x).2 0) ((Φ x).2 2) ≠ 0 :=
    fun x hx => (h.ok x hx).2 0 2 (by omega) (by omega) (by omega)
  refine ⟨fun t => ?_, fun t => ?_, fun x hx => (h.ok x hx).red⟩
  · simp only [SpinorHelicity.red, redL]
    by_cases h0 : t = 0
    · simp only [h0, ite_true]
      exact anaV_add (h.l 0) (anaV_smul (anaS_div (h.angleBr 1 2) (h.angleBr 0 2) h02) (h.l 1))
    · by_cases h1 : t = 1
      · simp only [h1, one_ne_zero, ite_false, ite_true]
        exact anaV_add (anaV_smul (anaS_div (h.angleBr 0 1) (h.angleBr 0 2) h02) (h.l 1)) (h.l 2)
      · simp only [h0, h1, ite_false]; exact h.l (t + 1)
  · simp only [SpinorHelicity.red, redLt]
    by_cases h0 : t = 0
    · simp only [h0, ite_true]; exact h.lt 0
    · simp only [h0, ite_false]; exact h.lt (t + 1)

lemma AnaKin.rot {N m : ℕ} {Φ : Free N → Kin} (h : AnaKin N m Φ) :
    AnaKin N m (fun x => SpinorHelicity.rot m (Φ x)) := by
  refine ⟨fun t => ?_, fun t => ?_, fun x hx => (h.ok x hx).rot⟩ <;>
  · simp only [SpinorHelicity.rot, rotLabels]
    split_ifs
    · first | exact h.l (t + 1) | exact h.lt (t + 1)
    · first | exact h.l 0 | exact h.lt 0
    · first | exact h.l t | exact h.lt t

lemma anaV_extN_snd {N : ℕ} (t : ℕ) : AnaV (fun x : Free N => extN x.2 t) := fun i => by
  unfold extN
  by_cases ht : t < N
  · simp only [ht, dite_true]; exact anaS_snd _ i
  · simp only [ht, dite_false, Pi.zero_apply]; exact anaS_const 0

lemma anaV_extN_fst {N : ℕ} (t : ℕ) : AnaV (fun x : Free N => extN x.1 t) := fun i => by
  unfold extN
  by_cases ht : t < N
  · simp only [ht, dite_true]; exact anaS_fst _ i
  · simp only [ht, dite_false, Pi.zero_apply]; exact anaS_const 0

lemma extN_snd_of_lt {N : ℕ} (x : Free N) {t : ℕ} (ht : t < N) : extN x.2 t = x.2 ⟨t, ht⟩ := by
  simp [extN, ht]

/-- **The chart is a good analytic kinematic map.** -/
theorem anaKin_kin (m : ℕ) : AnaKin (m + 3) m (kin m) := by
  have h01 : ∀ x ∈ Ugen (m + 3), angleBr (extN x.2 0) (extN x.2 1) ≠ 0 := fun x hx => by
    rw [extN_snd_of_lt x (by omega), extN_snd_of_lt x (by omega)]
    exact hx _ _ (by simp [Fin.ext_iff])
  have h10 : ∀ x ∈ Ugen (m + 3), angleBr (extN x.2 1) (extN x.2 0) ≠ 0 := fun x hx => by
    rw [angleBr_swap]; exact neg_ne_zero.2 (h01 x hx)
  refine ⟨fun t => ?_, fun t => anaV_extN_snd t, fun x hx => ⟨momRange_solveL m _ _ (h01 x hx), ?_⟩⟩
  · simp only [kin, solveL]
    by_cases h0 : t = 0
    · simp only [h0, ite_true]
      refine fun i => ((anaV_sum _ fun s _ => anaV_smul
        (anaS_div (anaS_angleBr (anaV_extN_snd s) (anaV_extN_snd 1))
          (anaS_angleBr (anaV_extN_snd 0) (anaV_extN_snd 1)) h01) (anaV_extN_fst s)) i).neg
    · by_cases h1 : t = 1
      · simp only [h1, one_ne_zero, ite_false, ite_true]
        refine fun i => ((anaV_sum _ fun s _ => anaV_smul
          (anaS_div (anaS_angleBr (anaV_extN_snd s) (anaV_extN_snd 0))
            (anaS_angleBr (anaV_extN_snd 1) (anaV_extN_snd 0)) h10) (anaV_extN_fst s)) i).neg
      · simp only [h0, h1, ite_false]; exact anaV_extN_fst t
  · intro a b ha hb hab
    simp only [kin]
    rw [extN_snd_of_lt x (by omega), extN_snd_of_lt x (by omega)]
    exact hx _ _ (by simp [Fin.ext_iff, hab])

/-! ### Density -/

/-- **Countably many analytic functions, each nonzero somewhere on a connected open subset of a complete space,
are simultaneously nonzero on a dense subset of it** (the Baire category theorem). -/
theorem subset_closure_countable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U) (S : Set (E → ℂ)) (hS : S.Countable)
    (hA : ∀ f ∈ S, AnalyticOnNhd ℂ f U) (hw : ∀ f ∈ S, ∃ x ∈ U, f x ≠ 0) :
    U ⊆ closure {x | x ∈ U ∧ ∀ f ∈ S, f x ≠ 0} := by
  set O : (E → ℂ) → Set E := fun f => {x | x ∈ U ∧ f x ≠ 0} ∪ (closure U)ᶜ with hO
  have hOo : ∀ f ∈ S, IsOpen (O f) := fun f hf =>
    (((hA f hf).continuousOn).isOpen_inter_preimage hU isOpen_compl_singleton).union
      isClosed_closure.isOpen_compl
  have hOd : ∀ f ∈ S, Dense (O f) := fun f hf => by
    obtain ⟨x₀, hx₀, hfx₀⟩ := hw f hf
    have h1 := subset_closure_ne_zero hU hUc (hA f hf) hx₀ hfx₀
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ closure U
    · have : closure U ⊆ closure (O f) := by
        rw [← closure_closure (s := O f)]
        exact closure_mono (h1.trans (closure_mono subset_union_left))
      exact this hy
    · exact subset_closure (Or.inr hy)
  have hD := dense_biInter_of_isOpen hOo hS hOd
  intro y hy
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨w, hwV, hw'⟩ := hD.inter_open_nonempty (interior V ∩ U) (isOpen_interior.inter hU)
    ⟨y, mem_interior_iff_mem_nhds.2 hV, hy⟩
  refine ⟨w, interior_subset hwV.1, hwV.2, fun f hf => ?_⟩
  have := mem_iInter₂.1 hw' f hf
  rcases this with h | h
  · exact h.2
  · exact absurd (subset_closure hwV.2) h

end Lightlike.SpinorHelicity
