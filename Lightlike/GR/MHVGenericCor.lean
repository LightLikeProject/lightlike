import Lightlike.GR.MHVGenericAmp

/-!
# The closed class of the Parke-Taylor induction contains generic kinematics

The induction `trueAmp_eq_ptN` proves the Parke-Taylor formula on any class `ClosedClass G` of kinematics that is
closed under the reduction of the BCFW channel `[1, 2]` (the far step `trueAmp_far`, with the data `FarData`) and
under the cyclic relabelling (the data `RotData`). The maximal such class `Gmax` (`closedClass_Gmax`) contains, for
every number `m + 3` of gluons and every position `j` of the second negative gluon, a dense set of the generic
momentum-conserving kinematics (`subset_closure_gmax`), in particular generic kinematics with all angle brackets of
distinct gluons nonzero (`exists_gmax_generic`).
-/

open Set Filter Topology

noncomputable section

namespace Lightlike.SpinorHelicity

/-- **The closed class contains generic kinematics, densely, for every number of gluons**: `Gmax` is a closed class,
and for every `m` and `1 ≤ j ≤ m + 2` the free data whose momentum-conserving kinematics lie in `Gmax m j` are dense
in the generic free data (all angle brackets of distinct gluons nonzero). -/
theorem closedClass_gmax_dense (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) :
    ClosedClass Gmax ∧ Ugen (m + 3) ⊆ closure {x | x ∈ Ugen (m + 3) ∧ Gmax m j (kin m x).1 (kin m x).2} :=
  ⟨closedClass_Gmax, subset_closure_gmax hj hjm⟩

/-- **Generic kinematics in the closed class**: for every `m` and `1 ≤ j ≤ m + 2` there is a momentum-conserving
kinematics of `m + 3` gluons with all angle brackets of distinct gluons nonzero in `Gmax m j`; on it the Berends-Giele
amplitude is the Parke-Taylor amplitude (`trueAmp_eq_ptN`). -/
theorem exists_gmax_generic (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) :
    ∃ l lt : ℕ → Fin 2 → ℂ, Gmax m j l lt ∧ momRange (fun t => nullMom (l t) (lt t)) 0 (m + 2) = 0 ∧
      ∀ a b, a ≤ m + 2 → b ≤ m + 2 → a ≠ b → angleBr (lt a) (lt b) ≠ 0 := by
  have hx : ((0, fun a => wLt a) : Free (m + 3)) ∈ Ugen (m + 3) := fun a b hab =>
    angleBr_wLt_ne fun e => hab (Fin.ext e)
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, subset_closure_gmax hj hjm hx⟩
  have hK := kinOK_kin hy.1
  exact ⟨_, _, hy.2, hK.1, hK.2⟩

/-! ### The amplitude extends continuously to the domain of the Parke-Taylor formula -/

/-- The momentum-conserving kinematics of `m + 3` gluons on which the Feynman rules of the amplitude with the negative
gluons `0, j` and the references `qs, qa` are defined: nonzero propagators of the proper channels and nonzero
reference brackets of the polarizations. -/
def AmpDom (m j : ℕ) (qs qa : Fin 2 → ℂ) : Set Kin :=
  {K | momRange (fun t => nullMom (K.1 t) (K.2 t)) 0 (m + 2) = 0 ∧
    (∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange (fun t => nullMom (K.1 t) (K.2 t)) c d) (momRange (fun t => nullMom (K.1 t) (K.2 t)) c d) ≠ 0) ∧
    (∀ t ≤ m + 2, (t = 0 ∨ t = j) → squareBr qs (K.1 t) ≠ 0) ∧
    (∀ t ≤ m + 2, ¬ (t = 0 ∨ t = j) → angleBr qa (K.2 t) ≠ 0)}

/-- The reference bracket of the polarization of the gluon `t` (the constant `1` beyond the gluons). -/
def refCond (m j : ℕ) (qs qa : Fin 2 → ℂ) (t : ℕ) : Kin → ℂ := fun K =>
  if t ≤ m + 2 then (if t = 0 ∨ t = j then squareBr qs (K.1 t) else angleBr qa (K.2 t)) else 1

lemma anaCond_refCond (m j : ℕ) (qs qa : Fin 2 → ℂ) (t : ℕ) : AnaCond m (refCond m j qs qa t) := by
  intro N Φ h
  simp only [refCond]
  split_ifs
  · exact anaS_squareBr (anaV_const qs) (h.l t)
  · exact anaS_angleBr (anaV_const qa) (h.lt t)
  · exact anaS_const 1

lemma refCond_congr {m j : ℕ} {qs qa : Fin 2 → ℂ} (t : ℕ) {K K' : Kin} (h : Agree m K K') :
    refCond m j qs qa t K = refCond m j qs qa t K' := by
  simp only [refCond]
  split_ifs with ht
  · rw [(h t ht).1]
  · rw [(h t ht).2]
  · rfl

lemma squareBr_smul_right' (q w : Fin 2 → ℂ) (c : ℂ) : squareBr q (c • w) = c * squareBr q w := by
  simp only [squareBr_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma exists_squareBr_ne {q : Fin 2 → ℂ} (hq : q ≠ 0) : ∃ w : Fin 2 → ℂ, squareBr q w ≠ 0 := by
  by_cases h1 : q 1 = 0
  · refine ⟨e1, ?_⟩
    have h0 : q 0 ≠ 0 := fun h0 => hq (funext fun i => by fin_cases i <;> simp [h0, h1])
    simpa [squareBr_eq, e1] using h0
  · exact ⟨e0, by simpa [squareBr_eq, e0] using h1⟩

/-- **Every reference condition is somewhere nonzero**, for nonzero references. -/
lemma witX_refCond {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m + 2) {qs qa : Fin 2 → ℂ} (hqs : qs ≠ 0) (hqa : qa ≠ 0)
    (t : ℕ) : WitX m (refCond m j qs qa t) := by
  have hloc : ∀ K K', Agree m K K' → refCond m j qs qa t K = refCond m j qs qa t K' := fun K K' h =>
    refCond_congr t h
  by_cases ht : t ≤ m + 2
  · by_cases hn : t = 0 ∨ t = j
    · obtain ⟨w, hw⟩ := exists_squareBr_ne hqs
      have hS2 : ({2} : Finset ℕ) ⊆ Finset.Ico 2 (m + 3) := by intro s hs; simp at hs ⊢; omega
      rcases hn with rfl | rfl
      · refine witX_of_K {2} (fun _ => w) hloc ?_
        simp only [refCond, ht, ite_true, true_or, wK, solveL_w m hS2, Finset.sum_singleton,
          squareBr_smul_right']
        norm_num; exact hw
      · rcases Nat.lt_or_ge t 2 with h2 | h2
        · have h1 : t = 1 := by omega
          subst h1
          refine witX_of_K {2} (fun _ => w) hloc ?_
          simp only [refCond, ht, ite_true, or_true, wK, solveL_w m hS2, one_ne_zero, ite_false,
            Finset.sum_singleton, ← neg_smul, squareBr_smul_right']
          norm_num; exact hw
        · have hSt : ({t} : Finset ℕ) ⊆ Finset.Ico 2 (m + 3) := by intro s hs; simp at hs ⊢; omega
          refine witX_of_K {t} (fun _ => w) hloc ?_
          simp only [refCond, ht, ite_true, or_true, wK, solveL_w m hSt, show t ≠ 0 by omega,
            show t ≠ 1 by omega, ite_false, wL, Finset.mem_singleton]
          exact hw
    · let c : ℂ := if qa 0 = 0 then 0 else qa 1 / qa 0 - t + 1
      let x : Free (m + 3) := (0, fun a => ![1, ((a : ℕ) : ℂ) + c])
      have hx : x ∈ Ugen (m + 3) := fun a b hab => by
        simp only [x, angleBr_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one]
        intro h
        apply hab
        apply Fin.ext
        have : ((b : ℕ) : ℂ) = ((a : ℕ) : ℂ) := by linear_combination h
        exact_mod_cast this.symm
      refine ⟨x, hx, ?_⟩
      have hk : (kin m x).2 t = ![1, (t : ℂ) + c] := by
        simp [kin, extN, x, show t < m + 3 by omega]
      simp only [refCond, ht, ite_true, hn, ite_false, hk, angleBr_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]
      by_cases h0 : qa 0 = 0
      · have h1 : qa 1 ≠ 0 := fun h1 => hqa (funext fun i => by fin_cases i <;> simp [h0, h1])
        simp only [c, h0, ite_true, zero_mul, zero_sub, neg_ne_zero]; exact h1
      · simp only [c, h0, ite_false]
        field_simp
        intro h
        apply h0
        linear_combination h
  · refine witX_of_K ∅ 0 hloc ?_
    simp only [refCond, ht, ite_false]; exact one_ne_zero

/-- **The amplitude extends continuously to the whole domain of the Parke-Taylor formula, with value the
Parke-Taylor amplitude.** For nonzero references and every momentum-conserving kinematics `K₀` of `m + 3` gluons with
the cyclically adjacent angle brackets nonzero (where `⟨0j⟩⁴/(⟨01⟩ ⋯ ⟨m+2,0⟩)` is defined), `K₀` is a limit of
kinematics on which the Feynman rules of the amplitude are defined (`AmpDom`), and along them the Berends-Giele
amplitude tends to the Parke-Taylor amplitude at `K₀`. No propagator or reference bracket is assumed nonzero at
`K₀`. -/
theorem trueAmp_tendsto_ptN (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 2) {qs qa : Fin 2 → ℂ} (hqs : qs ≠ 0)
    (hqa : qa ≠ 0) (K₀ : Kin) (hcons : momRange (fun t => nullMom (K₀.1 t) (K₀.2 t)) 0 (m + 2) = 0)
    (hPT : ∀ t ≤ m + 2, angleBr (K₀.2 t) (K₀.2 (cycSucc m t)) ≠ 0) :
    K₀ ∈ closure (AmpDom m j qs qa) ∧
      Tendsto (fun K : Kin => trueAmp m j K.1 K.2 qs qa) (𝓝[AmpDom m j qs qa] K₀) (𝓝 (ptN m j K₀.2)) := by
  have hc2 : ∀ t, ContinuousAt (fun K : Kin => K.2 t) K₀ := fun t =>
    ((continuous_apply t).comp continuous_snd).continuousAt
  constructor
  · -- the chart through `K₀`
    set x₀ : Free (m + 3) := restrictK (m + 3) K₀ with hx₀
    have h01 : angleBr (K₀.2 0) (K₀.2 1) ≠ 0 := by simpa [cycSucc] using hPT 0 (by omega)
    have hx1 : ∀ t ≤ m + 2, extN x₀.1 t = K₀.1 t := fun t ht => by
      simp [hx₀, extN, restrictK, show t < m + 3 by omega]
    have hx2 : ∀ t ≤ m + 2, extN x₀.2 t = K₀.2 t := fun t ht => by
      simp [hx₀, extN, restrictK, show t < m + 3 by omega]
    have hag : ∀ t ≤ m + 2, (kin m x₀).1 t = K₀.1 t ∧ (kin m x₀).2 t = K₀.2 t := fun t ht => by
      refine ⟨?_, hx2 t ht⟩
      simp only [kin]
      rw [solveL_congr_le (fun s _ hs => hx1 s hs) hx2 ht]
      exact solveL_eq_of_cons h01 hcons t
    have h01' : angleBr (extN x₀.2 0) (extN x₀.2 1) ≠ 0 := by
      rw [hx2 0 (by omega), hx2 1 (by omega)]; exact h01
    let P : Free (m + 3) → Kin := fun x =>
      (fun t => if t ≤ m + 2 then (kin m x).1 t else K₀.1 t, fun t => if t ≤ m + 2 then (kin m x).2 t else K₀.2 t)
    have hPx₀ : P x₀ = K₀ := by
      refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;> by_cases ht : t ≤ m + 2 <;>
        simp [P, ht, (hag t _).1, (hag t _).2]
    have hP : ContinuousAt P x₀ := by
      refine ContinuousAt.prodMk (continuousAt_pi.2 fun t => ?_) (continuousAt_pi.2 fun t => ?_)
      · by_cases ht : t ≤ m + 2
        · simp only [ht, ite_true]; exact continuousAt_kin_fst h01' t
        · simp only [ht, ite_false]; exact continuousAt_const
      · by_cases ht : t ≤ m + 2
        · simp only [ht, ite_true]; exact (continuous_extN_snd t).continuousAt
        · simp only [ht, ite_false]; exact continuousAt_const
    -- the good free data
    let G : Set (Kin → ℂ) := (Set.range fun q : ℕ × ℕ => lcond m j 6 q.1 q.2) ∪ Set.range (refCond m j qs qa)
    have hdense := subset_closure_countable (isOpen_Ugen (m + 3)) (isPreconnected_Ugen (m + 3))
      ((fun g => fun x => g (kin m x)) '' G) (((Set.countable_range _).union (Set.countable_range _)).image _)
      (by
        rintro _ ⟨g, (⟨q, rfl⟩ | ⟨t, rfl⟩), rfl⟩
        · exact anaCond_lcond _ _ _ _ _ _ _ (anaKin_kin m)
        · exact anaCond_refCond _ _ _ _ _ _ _ (anaKin_kin m))
      (by
        rintro _ ⟨g, (⟨q, rfl⟩ | ⟨t, rfl⟩), rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · refine witX_of_wK hjm (lcond_wK_one ?_)
            simp only [lcond]
            rw [ite_eq_right (by unfold ChanOK; omega)]
          · exact witX_lcond hm hjm 6 q.1 q.2
        · exact witX_refCond hj hjm hqs hqa t)
    have hgood : ∀ x ∈ {x | x ∈ Ugen (m + 3) ∧ ∀ f ∈ (fun g => fun x => g (kin m x)) '' G, f x ≠ 0},
        P x ∈ AmpDom m j qs qa := by
      rintro x ⟨hxU, hx⟩
      have hK := kinOK_kin hxU
      have hagP : ∀ t ≤ m + 2, (P x).1 t = (kin m x).1 t ∧ (P x).2 t = (kin m x).2 t := fun t ht => by
        simp [P, ht]
      have hm : ∀ c d, d ≤ m + 2 → momRange (fun t => nullMom ((P x).1 t) ((P x).2 t)) c d =
          momRange (fun t => nullMom ((kin m x).1 t) ((kin m x).2 t)) c d := fun c d hd =>
        momRange_congr fun t _ htd => by rw [(hagP t (by omega)).1, (hagP t (by omega)).2]
      refine ⟨by rw [hm 0 (m + 2) le_rfl]; exact hK.1, fun c d hcd hd hn => ?_, fun t ht htj => ?_,
        fun t ht htj => ?_⟩
      · have h6 := hx _ ⟨_, Or.inl ⟨(c, d), rfl⟩, rfl⟩
        rw [hm c d (by omega)]
        exact ite_apply_ne h6 (by unfold ChanOK; omega)
      · have hr := hx _ ⟨_, Or.inr ⟨t, rfl⟩, rfl⟩
        simp only [refCond, ht, ite_true, htj] at hr
        rw [(hagP t ht).1]; exact hr
      · have hr := hx _ ⟨_, Or.inr ⟨t, rfl⟩, rfl⟩
        simp only [refCond, ht, ite_true, htj, ite_false] at hr
        rw [(hagP t ht).2]; exact hr
    have hx₀G := closure_mono hdense (dense_Ugen _ (mem_univ x₀))
    rw [closure_closure] at hx₀G
    have := mem_closure_image hP hx₀G
    rw [hPx₀] at this
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hgood x hx) this
  · -- the limit
    have hev : ∀ᶠ K in 𝓝 K₀, ∀ t ∈ Finset.range (m + 3), angleBr (K.2 t) (K.2 (cycSucc m t)) ≠ 0 :=
      (eventually_all_finset _).2 fun t ht =>
        (continuousAt_angleBr (hc2 t) (hc2 _)).eventually_ne (hPT t (by simp at ht; omega))
    have hcP : ContinuousAt (fun K : Kin => ptN m j K.2) K₀ := by
      simp only [ptN, parkeTaylor]
      refine ((continuousAt_angleBr (hc2 0) (hc2 j)).pow 4).div ?_ (cycDen_ne_zero hPT)
      unfold cycDen
      exact tendsto_finsetProd _ fun k _ => continuousAt_angleBr (hc2 k) (hc2 _)
    refine (hcP.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_nhdsWithin_iff.2 (hev.mono fun K hK hKd =>
      (trueAmp_eq_ptN_generic m j hj hjm K.1 K.2 qs qa hKd.1 hKd.2.1
        (fun t ht => hK t (by simp; omega)) hKd.2.2.1 hKd.2.2.2).symm)

end Lightlike.SpinorHelicity
