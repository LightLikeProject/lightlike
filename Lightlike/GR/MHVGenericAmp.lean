import Lightlike.GR.MHVGenericDense

/-!
# The Parke-Taylor formula at generic kinematics

`trueAmp_eq_ptN_generic`: the Berends-Giele amplitude of `m + 3` gluons with negative gluons `0` and `j` equals the
Parke-Taylor amplitude at every momentum-conserving kinematics where the propagators of the amplitude, the cyclically
adjacent angle brackets and the reference brackets are nonzero. The proof: the identity holds on the maximal closed
class `Gmax` (`trueAmp_eq_ptN`), which is dense (`subset_closure_gmax`), and both sides are continuous there.
-/

open Finset Matrix Set Filter Topology

noncomputable section

namespace Lightlike.SpinorHelicity

/-! ### Locality of the amplitudes -/

lemma bgTable_congr_p {p p' : ℕ → Fin 4 → ℂ} (e : ℕ → Fin 4 → ℂ) {B : ℕ} (hp : ∀ t ≤ B, p t = p' t) :
    ∀ L a b, b ≤ B → bgTable p e L a b = bgTable p' e L a b
  | 0, _, _, _ => rfl
  | L + 1, a, b, hb => by
    simp only [bgTable]
    split_ifs with h
    · exact bgTable_congr_p e hp L a b hb
    · rw [momRange_congr (p' := p') (a := a) (b := b) fun t _ htb => hp t (by omega)]
      congr 1
      exact bgVertexSum_congr' (fun t _ htb => hp t (by omega))
        fun c d _ _ hdb _ => bgTable_congr_p e hp L c d (by omega)

lemma bgAmplitude_congr_p (m : ℕ) {p p' : ℕ → Fin 4 → ℂ} (e : ℕ → Fin 4 → ℂ) (hp : ∀ t ≤ m + 1, p t = p' t) :
    bgAmplitude m p e = bgAmplitude m p' e := by
  unfold bgAmplitude
  congr 1
  exact bgVertexSum_congr' (fun t _ htb => hp t htb) fun c d _ _ hdb _ => bgTable_congr_p e hp _ c d hdb

/-- The amplitude depends only on the spinors of the gluons `0, …, m + 2`. -/
lemma trueAmp_congr {m j : ℕ} {l l' lt lt' : ℕ → Fin 2 → ℂ} (qs qa : Fin 2 → ℂ) (h1 : ∀ t ≤ m + 2, l t = l' t)
    (h2 : ∀ t ≤ m + 2, lt t = lt' t) : trueAmp m j l lt qs qa = trueAmp m j l' lt' qs qa := by
  unfold trueAmp
  have hp : ∀ t ≤ m + 1, (fun t => nullMom (l t) (lt t)) t = (fun t => nullMom (l' t) (lt' t)) t :=
    fun t ht => by simp only [h1 t (by omega), h2 t (by omega)]
  rw [bgAmplitude_congr_p m _ hp]
  exact bgAmplitude_congr_le m _ fun t ht => by simp only [polRef, h1 t ht, h2 t ht]

lemma ptN_congr {m j : ℕ} {lt lt' : ℕ → Fin 2 → ℂ} (hj : j ≤ m + 2) (h2 : ∀ t ≤ m + 2, lt t = lt' t) :
    ptN m j lt = ptN m j lt' := by
  have : (fun i : Fin (m + 3) => lt i) = fun i : Fin (m + 3) => lt' i := funext fun i : Fin (m + 3) => h2 i (by have := i.isLt; omega)
  rw [ptN, ptN, this, h2 0 (by omega), h2 j hj]

/-! ### Continuity -/

section Cont

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

lemma continuousAt_coord {k : ℕ} {u : X → Fin k → ℂ} (hu : ContinuousAt u x₀) (i : Fin k) :
    ContinuousAt (fun x => u x i) x₀ := (continuous_apply i).continuousAt.comp hu

lemma continuousAt_angleBr {u v : X → Fin 2 → ℂ} (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x => angleBr (u x) (v x)) x₀ := by
  have h := continuousAt_coord hu
  have h' := continuousAt_coord hv
  simp only [angleBr_eq]
  exact ((h 0).mul (h' 1)).sub ((h 1).mul (h' 0))

lemma continuousAt_squareBr {u v : X → Fin 2 → ℂ} (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x => squareBr (u x) (v x)) x₀ := by
  have h := continuousAt_coord hu
  have h' := continuousAt_coord hv
  simp only [squareBr_eq]
  exact ((h 1).mul (h' 0)).sub ((h 0).mul (h' 1))

lemma continuous_momOf : Continuous momOf := by
  refine continuous_pi fun μ => ?_
  fin_cases μ <;> simp only [momOf] <;> fun_prop

lemma continuousAt_vecMulVec {u v : X → Fin 2 → ℂ} (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x => vecMulVec (u x) (v x)) x₀ :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => by
    simp only [vecMulVec_apply]; exact (continuousAt_coord hu i).mul (continuousAt_coord hv k)

lemma continuousAt_nullMom {u v : X → Fin 2 → ℂ} (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) :
    ContinuousAt (fun x => nullMom (u x) (v x)) x₀ :=
  continuous_momOf.continuousAt.comp (continuousAt_vecMulVec hu hv).neg

lemma continuousAt_epsPlus {u v : X → Fin 2 → ℂ} (q : Fin 2 → ℂ) (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀)
    (h : angleBr q (v x₀) ≠ 0) : ContinuousAt (fun x => epsPlus (u x) (v x) q) x₀ :=
  continuous_momOf.continuousAt.comp
    ((continuousAt_const.div (continuousAt_angleBr continuousAt_const hv) h).smul
      (continuousAt_vecMulVec hu continuousAt_const))

lemma continuousAt_epsMinus {u v : X → Fin 2 → ℂ} (q : Fin 2 → ℂ) (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀)
    (h : squareBr q (u x₀) ≠ 0) : ContinuousAt (fun x => epsMinus (u x) (v x) q) x₀ :=
  continuous_momOf.continuousAt.comp
    ((continuousAt_const.div (continuousAt_squareBr continuousAt_const hu) h).smul
      (continuousAt_vecMulVec continuousAt_const hv))

end Cont

/-! ### Continuity of the chart -/

lemma continuous_extN_fst {N : ℕ} (t : ℕ) : Continuous (fun x : Free N => extN x.1 t) := by
  unfold extN
  split_ifs with h
  · exact (continuous_apply _).comp continuous_fst
  · exact continuous_const

lemma continuous_extN_snd {N : ℕ} (t : ℕ) : Continuous (fun x : Free N => extN x.2 t) := by
  unfold extN
  split_ifs with h
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const

/-- **The chart is continuous wherever `⟨01⟩ ≠ 0`.** -/
lemma continuousAt_kin_fst {m : ℕ} {x₀ : Free (m + 3)} (h01 : angleBr (extN x₀.2 0) (extN x₀.2 1) ≠ 0) (t : ℕ) :
    ContinuousAt (fun x => (kin m x).1 t) x₀ := by
  have c := fun s => (continuous_extN_snd (N := m + 3) s).continuousAt (x := x₀)
  have c' := fun s => (continuous_extN_fst (N := m + 3) s).continuousAt (x := x₀)
  have h10 : angleBr (extN x₀.2 1) (extN x₀.2 0) ≠ 0 := by rw [angleBr_swap]; exact neg_ne_zero.2 h01
  simp only [kin, solveL]
  split_ifs with h0 h1
  · exact (continuousAt_sum_fun _ fun s _ =>
      ((continuousAt_angleBr (c s) (c 1)).div (continuousAt_angleBr (c 0) (c 1)) h01).smul (c' s)).neg
  · exact (continuousAt_sum_fun _ fun s _ =>
      ((continuousAt_angleBr (c s) (c 0)).div (continuousAt_angleBr (c 1) (c 0)) h10).smul (c' s)).neg
  · exact c' t

/-! ### Density of the generic set -/

lemma analyticAt_snd {N : ℕ} (a : Fin N) (i : Fin 2) (x : Free N) : AnalyticAt ℂ (fun x : Free N => x.2 a i) x := by
  let L : Free N →L[ℂ] ℂ := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin 2 → ℂ) a)).comp (ContinuousLinearMap.snd ℂ _ _)
  change AnalyticAt ℂ ⇑L x
  exact L.analyticAt x

/-- **The generic set is dense.** -/
theorem dense_Ugen (N : ℕ) : univ ⊆ closure (Ugen N) := by
  let f : Fin N × Fin N → Free N → ℂ := fun ab =>
    if ab.1 = ab.2 then fun _ => 1 else fun x => angleBr (x.2 ab.1) (x.2 ab.2)
  have h := subset_closure_countable isOpen_univ isPreconnected_univ (Set.range f) (Set.countable_range f)
    (by
      rintro _ ⟨ab, rfl⟩ x _
      simp only [f]
      split_ifs
      · exact analyticAt_const
      · simp only [angleBr_eq]
        exact ((analyticAt_snd _ 0 x).mul (analyticAt_snd _ 1 x)).sub
          ((analyticAt_snd _ 1 x).mul (analyticAt_snd _ 0 x)))
    (by
      rintro _ ⟨ab, rfl⟩
      refine ⟨(0, fun a => wLt a), mem_univ _, ?_⟩
      simp only [f]
      split_ifs with hab
      · exact one_ne_zero
      · exact angleBr_wLt_ne fun e => hab (Fin.ext e))
  refine h.trans (closure_mono fun x hx a b hab => ?_)
  have := hx.2 (f (a, b)) ⟨(a, b), rfl⟩
  simpa [f, hab] using this

/-- **Density with finitely many extra conditions.** -/
theorem subset_closure_gmax_ext {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m + 2) (E : Set (Free (m + 3) → ℂ))
    (hE : E.Countable) (hEa : ∀ f ∈ E, AnaS f) (hEw : ∀ f ∈ E, ∃ x ∈ Ugen (m + 3), f x ≠ 0) :
    Ugen (m + 3) ⊆ closure {x | x ∈ Ugen (m + 3) ∧ Gmax m j (kin m x).1 (kin m x).2 ∧ ∀ f ∈ E, f x ≠ 0} := by
  have hsub := subset_closure_countable (isOpen_Ugen (m + 3)) (isPreconnected_Ugen (m + 3))
    ((fun g => fun x => g (kin m x)) '' Fset m j ∪ E) (((countable_Fset m j).image _).union hE)
    (by
      rintro _ (⟨g, hg, rfl⟩ | hf)
      · exact (Fset_good m j hjm g hg).1 _ _ (anaKin_kin m)
      · exact hEa _ hf)
    (by
      rintro _ (⟨g, hg, rfl⟩ | hf)
      · exact (Fset_good m j hjm g hg).2
      · exact hEw _ hf)
  refine hsub.trans (closure_mono fun x hx => ⟨hx.1, ?_, fun f hf => hx.2 f (Or.inr hf)⟩)
  exact gmax_of_Fset m j hj hjm (kin m x) (kinOK_kin hx.1) fun g hg => hx.2 _ (Or.inl ⟨g, hg, rfl⟩)

lemma eq_zero_of_mem_closure {X : Type*} [TopologicalSpace X] {x₀ : X} {S : Set X} {F : X → ℂ}
    (hF : ContinuousAt F x₀) (hx : x₀ ∈ closure S) (h0 : ∀ x ∈ S, F x = 0) : F x₀ = 0 := by
  by_contra hne
  obtain ⟨x, hxS, hx'⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually (hF.eventually_ne hne)).exists
  exact hx' (h0 x hxS)

lemma exists_mem_ne_of_mem_closure {X : Type*} [TopologicalSpace X] {x₀ : X} {S : Set X} {F : X → ℂ}
    (hF : ContinuousAt F x₀) (hx : x₀ ∈ closure S) (hne : F x₀ ≠ 0) : ∃ x ∈ S, F x ≠ 0 :=
  ((mem_closure_iff_frequently.1 hx).and_eventually (hF.eventually_ne hne)).exists

/-! ### The Parke-Taylor formula at generic kinematics -/

/-- The cyclic successor of a gluon among `0, …, m + 2`. -/
def cycSucc (m t : ℕ) : ℕ := if t = m + 2 then 0 else t + 1

lemma cycDen_ne_zero {m : ℕ} {lt : ℕ → Fin 2 → ℂ} (hPT : ∀ t ≤ m + 2, angleBr (lt t) (lt (cycSucc m t)) ≠ 0) :
    cycDen (fun i : Fin (m + 3) => lt i) ≠ 0 := by
  unfold cycDen
  refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
  have hk := hPT k (by have := k.isLt; omega)
  have hc : ((finRotate (m + 3) k : Fin (m + 3)) : ℕ) = cycSucc m k := by
    have h := coe_finRotate (n := m + 2) k
    have e : k = Fin.last (m + 2) ↔ (k : ℕ) = m + 2 := ⟨fun e => by rw [e]; rfl, fun e => Fin.ext e⟩
    exact h.trans (if_congr e rfl rfl)
  dsimp only
  rw [hc]
  exact hk

/-- **The Parke-Taylor formula at generic kinematics.** At every momentum-conserving kinematics of `m + 3` gluons
with negative gluons `0` and `j` where the propagators of the amplitude, the cyclically adjacent angle brackets and the
reference brackets are nonzero, the Berends-Giele amplitude equals the Parke-Taylor amplitude. -/
theorem trueAmp_eq_ptN_generic (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) (l lt : ℕ → Fin 2 → ℂ) (qs qa : Fin 2 → ℂ)
    (hcons : momRange (fun t => nullMom (l t) (lt t)) 0 (m + 2) = 0)
    (hprop : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange (fun t => nullMom (l t) (lt t)) c d) (momRange (fun t => nullMom (l t) (lt t)) c d) ≠ 0)
    (hPT : ∀ t ≤ m + 2, angleBr (lt t) (lt (cycSucc m t)) ≠ 0)
    (hS : ∀ t ≤ m + 2, (t = 0 ∨ t = j) → squareBr qs (l t) ≠ 0)
    (hA : ∀ t ≤ m + 2, ¬ (t = 0 ∨ t = j) → angleBr qa (lt t) ≠ 0) :
    trueAmp m j l lt qs qa = ptN m j lt := by
  set x₀ : Free (m + 3) := restrictK (m + 3) (l, lt) with hx₀
  have h01 : angleBr (lt 0) (lt 1) ≠ 0 := by simpa [cycSucc] using hPT 0 (by omega)
  have hx1 : ∀ t ≤ m + 2, extN x₀.1 t = l t := fun t ht => by
    simp [hx₀, extN, restrictK, show t < m + 3 by omega]
  have hx2 : ∀ t ≤ m + 2, extN x₀.2 t = lt t := fun t ht => by
    simp [hx₀, extN, restrictK, show t < m + 3 by omega]
  have hag : ∀ t ≤ m + 2, (kin m x₀).1 t = l t ∧ (kin m x₀).2 t = lt t := fun t ht => by
    refine ⟨?_, hx2 t ht⟩
    simp only [kin]
    rw [solveL_congr_le (fun s _ hs => hx1 s hs) hx2 ht]
    exact solveL_eq_of_cons h01 hcons t
  rw [trueAmp_congr qs qa (fun t ht => (hag t ht).1.symm) (fun t ht => (hag t ht).2.symm),
    ptN_congr hjm (fun t ht => (hag t ht).2.symm), ← sub_eq_zero]
  -- continuity at `x₀`
  have h01' : angleBr (extN x₀.2 0) (extN x₀.2 1) ≠ 0 := by
    rw [hx2 0 (by omega), hx2 1 (by omega)]; exact h01
  have hk1 := continuousAt_kin_fst h01'
  have hk2 : ∀ t, ContinuousAt (fun x => (kin m x).2 t) x₀ := fun t => (continuous_extN_snd t).continuousAt
  let e : Free (m + 3) → ℕ → Fin 4 → ℂ := fun x t =>
    if t ≤ m + 2 then polRef (fun t => t = 0 ∨ t = j) (kin m x).1 (kin m x).2 (fun _ => qs) (fun _ => qa) t else 0
  have he : ∀ t, ContinuousAt (fun x => e x t) x₀ := fun t => by
    by_cases ht : t ≤ m + 2
    · simp only [e, ht, ite_true, polRef]
      by_cases hn : t = 0 ∨ t = j
      · simp only [hn, ite_true]
        refine continuousAt_epsMinus qs (hk1 t) (hk2 t) ?_
        rw [(hag t ht).1]; exact hS t ht hn
      · simp only [hn, ite_false]
        refine continuousAt_epsPlus qa (hk1 t) (hk2 t) ?_
        rw [(hag t ht).2]; exact hA t ht hn
    · simp only [e, ht, ite_false]; exact continuousAt_const
  have hamp : (fun x => trueAmp m j (kin m x).1 (kin m x).2 qs qa) =
      fun x => bgAmplitude m (fun t => nullMom ((kin m x).1 t) ((kin m x).2 t)) (e x) := funext fun x =>
    bgAmplitude_congr_le m _ fun t ht => by simp only [e, ht, ite_true]
  have hcA : ContinuousAt (fun x => trueAmp m j (kin m x).1 (kin m x).2 qs qa) x₀ := by
    rw [hamp]
    refine continuousAt_bgAmplitude m (fun t => continuousAt_nullMom (hk1 t) (hk2 t)) he fun c d hcd hd hn => ?_
    have hm : momRange (fun t => nullMom ((kin m x₀).1 t) ((kin m x₀).2 t)) c d =
        momRange (fun t => nullMom (l t) (lt t)) c d :=
      momRange_congr fun t _ htd => by rw [(hag t (by omega)).1, (hag t (by omega)).2]
    rw [hm]; exact hprop c d hcd hd hn
  have hden : cycDen (fun i : Fin (m + 3) => (kin m x₀).2 i) ≠ 0 := by
    have : (fun i : Fin (m + 3) => (kin m x₀).2 i) = fun i : Fin (m + 3) => lt i :=
      funext fun i => (hag i (by have := i.isLt; omega)).2
    rw [this]; exact cycDen_ne_zero hPT
  have hcP : ContinuousAt (fun x => ptN m j (kin m x).2) x₀ := by
    simp only [ptN, parkeTaylor]
    refine ((continuousAt_angleBr (hk2 0) (hk2 j)).pow 4).div ?_ hden
    unfold cycDen
    exact tendsto_finsetProd _ fun k _ => continuousAt_angleBr (hk2 k) (hk2 _)
  -- the conditions of the references
  let g : Fin (m + 3) → Free (m + 3) → ℂ := fun t x =>
    if (t : ℕ) = 0 ∨ (t : ℕ) = j then squareBr qs ((kin m x).1 t) else angleBr qa ((kin m x).2 t)
  have hg0 : ∀ t : Fin (m + 3), g t x₀ ≠ 0 := fun t => by
    have ht : (t : ℕ) ≤ m + 2 := by have := t.isLt; omega
    simp only [g]
    split_ifs with hn
    · rw [(hag t ht).1]; exact hS t ht hn
    · rw [(hag t ht).2]; exact hA t ht hn
  have hgc : ∀ t : Fin (m + 3), ContinuousAt (g t) x₀ := fun t => by
    simp only [g]
    split_ifs
    · exact continuousAt_squareBr continuousAt_const (hk1 t)
    · exact continuousAt_angleBr continuousAt_const (hk2 t)
  have hx₀U : x₀ ∈ closure (Ugen (m + 3)) := dense_Ugen _ (mem_univ _)
  have hdense := subset_closure_gmax_ext hj hjm (Set.range g) (Set.countable_range g)
    (by
      rintro _ ⟨t, rfl⟩
      simp only [g]
      split_ifs
      · exact anaS_squareBr (anaV_const qs) ((anaKin_kin m).l t)
      · exact anaS_angleBr (anaV_const qa) ((anaKin_kin m).lt t))
    (by rintro _ ⟨t, rfl⟩; exact exists_mem_ne_of_mem_closure (hgc t) hx₀U (hg0 t))
  have hx₀G := (closure_mono hdense) hx₀U
  rw [closure_closure] at hx₀G
  refine eq_zero_of_mem_closure (F := fun x => trueAmp m j (kin m x).1 (kin m x).2 qs qa - ptN m j (kin m x).2)
    (hcA.sub hcP) hx₀G fun x hx => ?_
  rw [sub_eq_zero]
  refine trueAmp_eq_ptN Gmax closedClass_Gmax m j _ _ qs qa hx.2.1 (fun t ht hn => ?_) (fun t ht hn => ?_)
  · have := hx.2.2 (g ⟨t, by omega⟩) ⟨_, rfl⟩
    simpa [g, hn] using this
  · have := hx.2.2 (g ⟨t, by omega⟩) ⟨_, rfl⟩
    simpa [g, hn] using this

/-! ### Non-vacuity, and a control with the wrong negative gluon -/

lemma witX_of_K {M : ℕ} {g : Kin → ℂ} (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ)
    (hloc : ∀ K K', Agree M K K' → g K = g K') (h : g (wK M S v) ≠ 0) : WitX M g := by
  have hK := kinOK_wK M S v
  refine ⟨restrictK (M + 3) (wK M S v), fun x y hxy => hK.2 x y (by omega) (by omega) (fun e => hxy (Fin.ext e)), ?_⟩
  rw [hloc _ _ (agree_kin_restrictK hK)]
  exact h

/-- **A good point for countably many analytic, somewhere nonzero conditions.** -/
theorem exists_good {m : ℕ} (G : Set (Kin → ℂ)) (hG : G.Countable) (hA : ∀ g ∈ G, AnaCond m g)
    (hW : ∀ g ∈ G, WitX m g) : ∃ x ∈ Ugen (m + 3), ∀ g ∈ G, g (kin m x) ≠ 0 := by
  have h := subset_closure_countable (isOpen_Ugen (m + 3)) (isPreconnected_Ugen (m + 3))
    ((fun g => fun x => g (kin m x)) '' G) (hG.image _)
    (by rintro _ ⟨g, hg, rfl⟩; exact hA g hg _ _ (anaKin_kin m))
    (by rintro _ ⟨g, hg, rfl⟩; exact hW g hg)
  have hx : ((0, fun a => wLt a) : Free (m + 3)) ∈ Ugen (m + 3) := fun a b hab =>
    angleBr_wLt_ne fun e => hab (Fin.ext e)
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, h hx⟩
  exact ⟨y, hy.1, fun g hg => hy.2 _ ⟨g, hg, rfl⟩⟩

lemma squareBr_e1_smul_e0 (c : ℂ) : squareBr e1 (c • e0) = c := by simp [squareBr_eq, e0, e1]

/-- **Non-vacuity.** For every `m` and `j`, the hypotheses of `trueAmp_eq_ptN_generic` hold (with the references
`|q] = ⟨q| = e₁`) at some kinematics, where moreover the Parke-Taylor amplitudes with the negative gluons `0, j` and
`0, j'` differ for any other `j' ≤ m + 2`. -/
theorem trueAmp_eq_ptN_generic_nonvacuous (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) (j' : ℕ) (hj' : j' ≤ m + 2) :
    ∃ l lt : ℕ → Fin 2 → ℂ,
      momRange (fun t => nullMom (l t) (lt t)) 0 (m + 2) = 0 ∧
      (∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
        mdot (momRange (fun t => nullMom (l t) (lt t)) c d) (momRange (fun t => nullMom (l t) (lt t)) c d) ≠ 0) ∧
      (∀ t ≤ m + 2, angleBr (lt t) (lt (cycSucc m t)) ≠ 0) ∧
      (∀ t ≤ m + 2, (t = 0 ∨ t = j) → squareBr e1 (l t) ≠ 0) ∧
      (∀ t ≤ m + 2, ¬ (t = 0 ∨ t = j) → angleBr e1 (lt t) ≠ 0) ∧
      (j' ≠ j → ptN m j lt ≠ ptN m j' lt) := by
  let s0 : Kin → ℂ := fun K => squareBr e1 (K.1 0)
  let sj : Kin → ℂ := fun K => squareBr e1 (K.1 j)
  let w : Kin → ℂ := fun K =>
    if j' = j then 1 else angleBr (K.2 0) (K.2 j) ^ 4 - angleBr (K.2 0) (K.2 j') ^ 4
  let G : Set (Kin → ℂ) := (Set.range fun q : ℕ × ℕ => lcond m j 6 q.1 q.2) ∪
    (Set.range fun t : ℕ => lcond m j 13 t 0) ∪ {s0, sj, w}
  have hS2 : ({2} : Finset ℕ) ⊆ Ico 2 (m + 3) := by intro s hs; simp at hs ⊢; omega
  obtain ⟨x, hx, hgood⟩ := exists_good (m := m) G
    (((Set.countable_range _).union (Set.countable_range _)).union (Set.toFinite _).countable)
    (by
      rintro g ((⟨q, rfl⟩ | ⟨t, rfl⟩) | hg)
      · exact anaCond_lcond _ _ _ _ _
      · exact anaCond_lcond _ _ _ _ _
      · rcases hg with rfl | rfl | rfl
        · exact fun N Φ h => anaS_squareBr (anaV_const e1) (h.l 0)
        · exact fun N Φ h => anaS_squareBr (anaV_const e1) (h.l j)
        · intro N Φ h
          by_cases hjj : j' = j
          · simp only [w, hjj, ite_true]; exact anaS_const 1
          · simp only [w, hjj, ite_false]
            exact anaS_sub (AnalyticOnNhd.pow (h.angleBr 0 j) 4) (AnalyticOnNhd.pow (h.angleBr 0 j') 4))
    (by
      rintro g ((⟨q, rfl⟩ | ⟨t, rfl⟩) | hg)
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · refine witX_of_wK hjm (lcond_wK_one ?_)
          simp only [lcond]
          rw [ite_eq_right (by unfold ChanOK; omega)]
        · exact witX_lcond hm hjm 6 q.1 q.2
      · refine witX_of_wK hjm (S := ∅) (v := 0) ?_
        by_cases ht : t ≤ m + 2
        · simp only [lcond, ite_eq_left ht]
          show angleBr e1 (wLt t) ≠ 0
          rw [angleBr_e1_wLt]; exact neg_ne_zero.2 one_ne_zero
        · simp only [lcond, ite_eq_right ht, Pi.one_apply]; exact one_ne_zero
      · rcases hg with rfl | rfl | rfl
        · refine witX_of_K {2} (fun _ => e0) (fun K K' h => by simp only [s0, (h 0 (by omega)).1]) ?_
          simp only [s0, wK, solveL_w m hS2, ite_true, Finset.sum_singleton, squareBr_e1_smul_e0]
          norm_num
        · rcases Nat.lt_or_ge j 2 with hj2 | hj2
          · have hj1 : j = 1 := by omega
            refine witX_of_K {2} (fun _ => e0) (fun K K' h => by simp only [sj, (h j hjm).1]) ?_
            simp only [sj, wK, hj1, solveL_w m hS2, one_ne_zero, ite_false, ite_true, Finset.sum_singleton,
              ← neg_smul, squareBr_e1_smul_e0]
            norm_num
          · have hSj : ({j} : Finset ℕ) ⊆ Ico 2 (m + 3) := by intro s hs; simp at hs ⊢; omega
            refine witX_of_K {j} (fun _ => e0) (fun K K' h => by simp only [sj, (h j hjm).1]) ?_
            simp only [sj, wK, solveL_w m hSj, show j ≠ 0 by omega, show j ≠ 1 by omega, ite_false, wL,
              Finset.mem_singleton, ite_true]
            rw [show e0 = (1 : ℂ) • e0 from (one_smul _ _).symm, squareBr_e1_smul_e0]; exact one_ne_zero
        · refine witX_of_K ∅ 0 (fun K K' h => by
            simp only [w]; rw [(h 0 (by omega)).2, (h j hjm).2, (h j' hj').2]) ?_
          by_cases hjj : j' = j
          · simp only [w, hjj, ite_true]; exact one_ne_zero
          · simp only [w, hjj, ite_false, wK]
            rw [angleBr_wLt, angleBr_wLt, sub_ne_zero]
            intro h
            apply hjj
            have h' : ((j : ℕ) : ℂ) ^ 4 = ((j' : ℕ) : ℂ) ^ 4 := by simpa using h
            exact_mod_cast (Nat.pow_left_injective (by norm_num : 4 ≠ 0) (by exact_mod_cast h')).symm)
  set K := kin m x
  have hK := kinOK_kin hx
  have h6 : ∀ c d, lcond m j 6 c d K ≠ 0 := fun c d => hgood _ (Or.inl (Or.inl ⟨(c, d), rfl⟩))
  have h13 : ∀ t, lcond m j 13 t 0 K ≠ 0 := fun t => hgood _ (Or.inl (Or.inr ⟨t, rfl⟩))
  have h0 : s0 K ≠ 0 := hgood _ (Or.inr (by simp))
  have hjj : sj K ≠ 0 := hgood _ (Or.inr (by simp))
  have hw : w K ≠ 0 := hgood _ (Or.inr (by simp))
  have hPT : ∀ t ≤ m + 2, angleBr (K.2 t) (K.2 (cycSucc m t)) ≠ 0 := fun t ht =>
    hK.2 t _ ht (by unfold cycSucc; split_ifs <;> omega) (by unfold cycSucc; split_ifs <;> omega)
  refine ⟨K.1, K.2, hK.1, fun c d hcd hd hn => ?_, hPT, fun t ht htj => ?_, fun t ht htj => ?_, fun hne => ?_⟩
  · exact ite_apply_ne (h6 c d) (by unfold ChanOK; omega)
  · rcases htj with rfl | rfl
    · exact h0
    · exact hjj
  · exact ite_apply_ne (h13 t) ht
  · simp only [w, hne, ite_false, sub_ne_zero] at hw
    simp only [ptN, parkeTaylor]
    intro h
    exact hw ((div_left_inj' (cycDen_ne_zero hPT)).1 h)

/-- **Control: the wrong negative gluon.** For `j' ≠ j`, the amplitude with the negative gluons `0, j` differs from
the Parke-Taylor amplitude with the negative gluons `0, j'` at a kinematics satisfying all the hypotheses of
`trueAmp_eq_ptN_generic`. -/
theorem trueAmp_ne_ptN_wrong_neg (m j j' : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) (hj' : j' ≤ m + 2) (hne : j' ≠ j) :
    ∃ l lt : ℕ → Fin 2 → ℂ,
      momRange (fun t => nullMom (l t) (lt t)) 0 (m + 2) = 0 ∧
      (∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
        mdot (momRange (fun t => nullMom (l t) (lt t)) c d) (momRange (fun t => nullMom (l t) (lt t)) c d) ≠ 0) ∧
      (∀ t ≤ m + 2, angleBr (lt t) (lt (cycSucc m t)) ≠ 0) ∧
      (∀ t ≤ m + 2, (t = 0 ∨ t = j) → squareBr e1 (l t) ≠ 0) ∧
      (∀ t ≤ m + 2, ¬ (t = 0 ∨ t = j) → angleBr e1 (lt t) ≠ 0) ∧
      trueAmp m j l lt e1 e1 ≠ ptN m j' lt := by
  obtain ⟨l, lt, hc, hp, hPT, hS, hA, hw⟩ := trueAmp_eq_ptN_generic_nonvacuous m j hj hjm j' hj'
  refine ⟨l, lt, hc, hp, hPT, hS, hA, ?_⟩
  rw [trueAmp_eq_ptN_generic m j hj hjm l lt e1 e1 hc hp hPT hS hA]
  exact hw hne

end Lightlike.SpinorHelicity
