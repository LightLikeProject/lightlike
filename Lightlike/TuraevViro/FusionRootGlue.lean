import Lightlike.TemperleyLieb.JunctionCyclic
import Lightlike.TemperleyLieb.WeightedTrace
import Lightlike.TuraevViro.FusionRootLimit

/-!
# The fusion identity at the root of unity

Continuity at `θ₀ = π / r` of the nested cups and caps, `Q`, the junction element, the eigenvalues `λ_i` and the
normalisations `κ_i` (`kapRec_ne_root`: `κ_i ≠ 0` within the level), the channel idempotents within the level
(`entryCont_Eop`) and the Dicke functionals (`continuousAt_dickeFun`), at `θ₀ = ± π / r` (`IsRootAngle`; the
scalars depend on `q` only through the loop value, which is even in `θ`).

Then the coefficients of `Q M Q` in the powers of the junction element converge at `θ₀` (`tendsto_coef_root`, through
the cyclic vector of `JunctionCyclic`), and the generic remainder `Σ_t c_t Σ_{i above the level} λ_i^t Δ_{a+b-2i}` tends
to `0` by the pairing of the channels above the level (`power_sum_above_root`). Hence the **fusion identity at the
root of unity** against the Temperley–Lieb algebra, `tr (Q M) = Σ_{i within the level} tr (E_i M)` (`mtr_Qab_root`),
and in a closed network, `⟨X Q Y⟩ = Σ_{i within the level} κ_i⁻¹ ⟨X V_i W_i Y⟩` (`closedVal_Qab_root`).
-/

open Filter Topology

namespace Lightlike.TV

open Lightlike.TemperleyLieb

lemma EntryCont.cast {n m m' : ℕ} {F : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont n m F θ₀)
    (h : m = m') : EntryCont n m' F θ₀ := h ▸ hF

lemma entryCont_nestCup {c l : ℕ} (hl : l ≤ c) (θ₀ : ℝ) :
    ∀ i, EntryCont c (c + 2 * i) (fun θ => (nestCup (qE θ) l i : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  intro i
  induction i with
  | zero => exact (EntryCont.one c θ₀).cast (by ring)
  | succ i ih =>
    have e : (fun θ => (nestCup (qE θ) l (i + 1) : Module.End ℂ (ModelSpace ℂ))) =
        fun θ => cupOp (qE θ) (l + i) * nestCup (qE θ) l i := rfl
    rw [e]
    exact ((entryCont_cupOp (n := c + 2 * i) (by omega) θ₀).mul ih).cast (by ring)

lemma entryCont_nestCap {l : ℕ} (θ₀ : ℝ) :
    ∀ i N, l + 2 * i ≤ N → EntryCont N (N - 2 * i) (fun θ => (nestCap (qE θ) l i : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  intro i
  induction i with
  | zero => intro N _; exact (EntryCont.one N θ₀).cast (by omega)
  | succ i ih =>
    intro N hN
    have e : (fun θ => (nestCap (qE θ) l (i + 1) : Module.End ℂ (ModelSpace ℂ))) =
        fun θ => nestCap (qE θ) l i * capOp (qE θ) (l + i) := rfl
    rw [e]
    have hc := entryCont_capOp (n := N - 2) (i := l + i) (by omega) θ₀
    rw [show N - 2 + 2 = N by omega] at hc
    exact ((ih (N - 2) (by omega)).mul hc).cast (by omega)

lemma entryCont_Qab {N a b : ℕ} (hN : a + b ≤ N) (θ₀ : ℝ) (hd : ∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont N N (fun θ => (Qab (qE θ) a b : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
  (entryCont_jwAt θ₀ a (by omega) fun j hj => hd j (by omega)).mul
    (entryCont_jwAt θ₀ b hN fun j hj => hd j (by omega))

lemma entryCont_junctionOp {N a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : a + b ≤ N) (θ₀ : ℝ)
    (hd : ∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont N N (fun θ => (junctionOp (qE θ) a b : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
  ((entryCont_Qab hN θ₀ hd).mul (entryCont_modelE (j := a - 1) (by omega) θ₀)).mul (entryCont_Qab hN θ₀ hd)

lemma continuousAt_sCoef (θ₀ : ℝ) {a : ℕ} (hd : chebD (loopVal (qE θ₀)) (a - 1) ≠ 0) :
    ContinuousAt (fun θ => sCoef (qE θ) a) θ₀ := by
  unfold sCoef
  split_ifs
  · exact ((continuous_chebD_qE _).continuousAt).div (continuous_chebD_qE _).continuousAt hd
  · exact continuousAt_const

/-- The eigenvalues of the junction element are continuous in `θ` where the quantum integers up to `max a b` do not
vanish. -/
lemma continuousAt_lamRec (θ₀ : ℝ) : ∀ i a b, (∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0) →
    ContinuousAt (fun θ => lamRec (qE θ) a b i) θ₀ := by
  intro i
  induction i with
  | zero => intro a b _; simp only [lamRec]; exact continuousAt_const
  | succ i ih =>
    intro a b hd
    simp only [lamRec]
    have ha := continuousAt_sCoef θ₀ (a := a) (hd _ (by omega))
    have hb := continuousAt_sCoef θ₀ (a := b) (hd _ (by omega))
    have hl := ih (a - 1) (b - 1) fun j hj => hd j (by omega)
    exact ((continuous_loopVal_qE.continuousAt.sub ha).sub hb).add ((ha.mul hb).mul hl)

lemma continuousAt_kapRec (θ₀ : ℝ) : ∀ i a b, (∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0) →
    ContinuousAt (fun θ => kapRec (qE θ) a b i) θ₀ := by
  intro i
  induction i with
  | zero => intro a b _; simp only [kapRec]; exact continuousAt_const
  | succ i ih =>
    intro a b hd
    simp only [kapRec]
    exact (continuousAt_lamRec θ₀ (i + 1) a b hd).mul (ih (a - 1) (b - 1) fun j hj => hd j (by omega))

/-- The loop value is even in `θ`. -/
lemma loopVal_qE_neg (θ : ℝ) : loopVal (qE (-θ)) = loopVal (qE θ) := by
  unfold loopVal
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, coe_qE, coe_qE, ← Complex.exp_neg, ← Complex.exp_neg]
  push_cast; ring_nf

lemma sCoef_qE_neg (θ : ℝ) (a : ℕ) : sCoef (qE (-θ)) a = sCoef (qE θ) a := by
  unfold sCoef; rw [loopVal_qE_neg]

lemma lamRec_qE_neg (θ : ℝ) : ∀ i a b, lamRec (qE (-θ)) a b i = lamRec (qE θ) a b i := by
  intro i
  induction i with
  | zero => intro a b; rfl
  | succ i ih => intro a b; simp only [lamRec, loopVal_qE_neg, sCoef_qE_neg, ih]

lemma kapRec_qE_neg (θ : ℝ) : ∀ i a b, kapRec (qE (-θ)) a b i = kapRec (qE θ) a b i := by
  intro i
  induction i with
  | zero => intro a b; rfl
  | succ i ih => intro a b; simp only [kapRec, lamRec_qE_neg, ih]

/-- The two primitive roots `θ₀ = ± π / r`. -/
def IsRootAngle (r : ℕ) (θ₀ : ℝ) : Prop := θ₀ = Real.pi / r ∨ θ₀ = -(Real.pi / r)

lemma IsRootAngle.chebD_ne {r : ℕ} {θ₀ : ℝ} (h : IsRootAngle r θ₀) (hr : 2 ≤ r) {n : ℕ} (hn : n ≤ r - 2) :
    chebD (loopVal (qE θ₀)) n ≠ 0 := by
  rcases h with rfl | rfl
  · exact chebD_root_ne hr hn
  · rw [loopVal_qE_neg]; exact chebD_root_ne hr hn

lemma IsRootAngle.sin_ne {r : ℕ} {θ₀ : ℝ} (h : IsRootAngle r θ₀) (hr : 2 ≤ r) {n : ℕ} (h0 : 0 < n) (hn : n < r) :
    Real.sin (n * θ₀) ≠ 0 := by
  rcases h with rfl | rfl
  · exact sin_root_ne hr h0 hn
  · rw [mul_neg, Real.sin_neg, neg_ne_zero]; exact sin_root_ne hr h0 hn

/-- **The channels within the level have a nonvanishing normalisation at the root of unity.** -/
lemma kapRec_ne_root {r : ℕ} (hr : 2 ≤ r) : ∀ i a b, i ≤ a → i ≤ b → a ≤ r - 2 → b ≤ r - 2 → a + b - i ≤ r - 2 →
    kapRec (qE (Real.pi / r)) a b i ≠ 0 := by
  intro i
  induction i with
  | zero => intro a b _ _ _ _ _; simp [kapRec]
  | succ i ih =>
    intro a b hia hib ha hb hlev
    simp only [kapRec]
    refine mul_ne_zero ?_ (ih (a - 1) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [lamRec_root hr hia hib ha hb]
    have p1 := qnum_pos hr (n := a + b - (i + 1) + 1) (by omega) (by omega)
    have p2 := qnum_pos hr (n := i + 1) (by omega) (by omega)
    have p3 := qnum_pos hr (n := a) (by omega) (by omega)
    have p4 := qnum_pos hr (n := b) (by omega) (by omega)
    exact_mod_cast (div_ne_zero (neg_ne_zero.mpr (mul_pos p1 p2).ne') (mul_pos p3 p4).ne')

/-- The channel idempotents within the level have continuous entries at the root of unity. -/
lemma entryCont_Eop {r N a b i : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hN : a + b ≤ N) (hia : i ≤ a)
    (hib : i ≤ b) (ha : a ≤ r - 2)
    (hb : b ≤ r - 2) (hlev : a + b - i ≤ r - 2) :
    EntryCont N N (fun θ => (Eop (qE θ) a b i : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hd : ∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hd' : ∀ j, j < a + b - 2 * i → chebD (loopVal (qE θ₀)) j ≠ 0 :=
    fun j hj => hθ₀.chebD_ne hr (by omega)
  have hQ := entryCont_Qab hN θ₀ hd
  have hcap := entryCont_nestCap (l := a - i) θ₀ i N (by omega)
  have hcup := (entryCont_nestCup (c := N - 2 * i) (l := a - i) (by omega) θ₀ i).cast
    (show N - 2 * i + 2 * i = N by omega)
  have hp := entryCont_jwAt (n := N - 2 * i) (s := 0) θ₀ (a + b - 2 * i) (by omega) hd'
  have hκne : kapRec (qE θ₀) a b i ≠ 0 := by
    rcases hθ₀ with rfl | rfl
    · exact kapRec_ne_root hr i a b hia hib ha hb hlev
    · rw [kapRec_qE_neg]; exact kapRec_ne_root hr i a b hia hib ha hb hlev
  have hκ := (continuousAt_kapRec θ₀ i a b hd).inv₀ hκne
  have e : (fun θ => (Eop (qE θ) a b i : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      (kapRec (qE θ) a b i)⁻¹ • ((((Qab (qE θ) a b * nestCup (qE θ) (a - i) i) * jwAt (qE θ) 0 (a + b - 2 * i)) *
        ((jwAt (qE θ) 0 (a + b - 2 * i) * nestCap (qE θ) (a - i) i) * Qab (qE θ) a b))) := by
    funext θ; unfold Eop Vop Wop; rfl
  rw [e]
  exact EntryCont.smul hκ (((hQ.mul hcup).mul hp).mul ((hp.mul hcap).mul hQ))

/-- The Dicke functionals are continuous along families with continuous coefficients on the window. -/
lemma continuousAt_dickeFun {n a s : ℕ} {θ₀ : ℝ} {w : ℝ → ModelSpace ℂ}
    (hw : ∀ σ ∈ tailZero n, ContinuousAt (fun θ => w θ σ) θ₀) :
    ContinuousAt (fun θ => dickeFun (qE θ) n a s (w θ)) θ₀ := by
  classical
  simp only [dickeFun_apply]
  refine tendsto_finset_sum _ fun σ hσ => ?_
  refine ContinuousAt.mul ?_ (hw σ (mem_winSet.mp hσ))
  split_ifs
  · exact (continuous_coe_qE.pow _).continuousAt
  · exact continuousAt_const

lemma EntryCont.pow {n : ℕ} {F : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont n n F θ₀) :
    ∀ t : ℕ, EntryCont n n (fun θ => F θ ^ t) θ₀ := by
  intro t
  induction t with
  | zero => simpa using EntryCont.one n θ₀
  | succ t ih =>
    have e : (fun θ => F θ ^ (t + 1)) = fun θ => F θ * F θ ^ t := funext fun θ => pow_succ' _ _
    rw [e]; exact hF.mul ih

/-- The Markov trace is continuous along families with continuous entries on the doubled window. -/
lemma continuousAt_mtr {m : ℕ} {Z : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hZ : EntryCont (2 * m) (2 * m) Z θ₀) :
    ContinuousAt (fun θ => mtr (qE θ) m (Z θ)) θ₀ := by
  have hcup := entryCont_nestCup (c := 0) (l := 0) le_rfl θ₀ m
  rw [zero_add] at hcup
  have hcap := entryCont_nestCap (l := 0) θ₀ m (2 * m) (by omega)
  rw [Nat.sub_self] at hcap
  exact ((hcap.mul hZ).mul hcup).continuousAt_closedVal

/-- **The coefficients of `Q M Q` in the powers of the junction element converge at the root of unity.** If
`Q M Q = Σ_t c_t(θ) Q J^t` near `θ₀` (away from `θ₀`), then every `c_t(θ)` has a limit: the Dicke functionals
against the cyclic vector `v = Q |0^a 1^m 0…⟩` give a triangular system with continuous coefficients whose diagonal
does not vanish at `θ₀`. Here `θ₀ = ± π / r`. -/
theorem tendsto_coef_root {r a b : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2)
    {M : ℝ → Module.End ℂ (ModelSpace ℂ)} (hMn : EntryCont (a + b) (a + b) M θ₀)
    (coef : ℝ → Fin (min a b + 1) → ℂ)
    (hcoef : ∀ᶠ θ in 𝓝[≠] θ₀, Qab (qE θ) a b * M θ * Qab (qE θ) a b =
      ∑ t, coef θ t • (Qab (qE θ) a b * junctionOp (qE θ) a b ^ (t : ℕ))) :
    ∀ t, ∃ L, Tendsto (fun θ => coef θ t) (𝓝[≠] θ₀) (𝓝 L) := by
  classical
  set n := a + b with hn
  have hd : ∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hq : ∀ i, 1 ≤ i → i < max a b → ((qE θ₀ : ℂˣ) : ℂ) ^ (2 * i) ≠ 1 :=
    fun i h1 h2 => qE_pow_ne_one (hθ₀.sin_ne hr (by omega) (by omega))
  set σ₀ := startSeq a (min a b) with hσ₀
  have hσ₀w : σ₀ ∈ tailZero n := startSeq_mem (by omega)
  set v : ℝ → ModelSpace ℂ := fun θ => Qab (qE θ) a b (Finsupp.single σ₀ 1) with hv
  let mN : ℝ → ℕ → ℂ := fun θ t => if h : t < (min a b) + 1 then coef θ ⟨t, h⟩ else 0
  let A : ℝ → ℕ → ℕ → ℂ := fun θ s t =>
    dickeFun (qE θ) n a s (Qab (qE θ) a b ((junctionOp (qE θ) a b ^ t) (v θ)))
  let B : ℝ → ℕ → ℂ := fun θ s => dickeFun (qE θ) n a s ((Qab (qE θ) a b * M θ * Qab (qE θ) a b) (v θ))
  have hQc := entryCont_Qab (N := n) le_rfl θ₀ hd
  have hJc := entryCont_junctionOp (N := n) ha hb le_rfl θ₀ hd
  -- the system
  have hsys : ∀ᶠ θ in 𝓝[≠] θ₀, ∀ s, s ≤ (min a b) → B θ s = ∑ t ∈ Finset.range ((min a b) + 1), A θ s t * mN θ t := by
    filter_upwards [hcoef] with θ hθ s _
    simp only [B, A, mN]
    rw [hθ, LinearMap.sum_apply, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, dif_pos t.2, mul_comm]
    rfl
  -- triangularity
  have hA0 : ∀ θ, SuppA a 0 (v θ) := by
    intro θ
    refine SuppA.of_Qab _ fun σ hσ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl; rw [onesIn_startSeq_left] at hσ; omega
  have htri : ∀ θ s t, t < s → A θ s t = 0 := by
    intro θ s t hts
    simp only [A]
    have := LinearMap.congr_fun (dickeFun_Qab (k := ℂ) (qE θ) (n := n) (a := a) (b := b) (s := s) le_rfl)
      ((junctionOp (qE θ) a b ^ t) (v θ))
    simp only [LinearMap.comp_apply] at this
    rw [this]
    exact dickeFun_eq_zero_of _ fun σ hσ => SuppA.of_junctionOp_pow (b := b) _ ha (hA0 θ) t σ (by omega)
  -- continuity
  have hAc : ∀ s t, Tendsto (fun θ => A θ s t) (𝓝[≠] θ₀) (𝓝 (A θ₀ s t)) := by
    intro s t
    have hE := (hQc.mul (hJc.pow t)).mul hQc
    refine (continuousAt_dickeFun (n := n) (a := a) (s := s) (w := fun θ =>
      (Qab (qE θ) a b * junctionOp (qE θ) a b ^ t * Qab (qE θ) a b) (Finsupp.single σ₀ 1)) fun σ _ =>
        hE.cont σ₀ hσ₀w σ).tendsto.mono_left nhdsWithin_le_nhds
  have hBc : ∀ s, Tendsto (fun θ => B θ s) (𝓝[≠] θ₀) (𝓝 (B θ₀ s)) := by
    intro s
    have hE := (((hQc.mul hMn).mul hQc)).mul hQc
    refine (continuousAt_dickeFun (n := n) (a := a) (s := s) (w := fun θ =>
      (Qab (qE θ) a b * M θ * Qab (qE θ) a b * Qab (qE θ) a b) (Finsupp.single σ₀ 1)) fun σ _ =>
        hE.cont σ₀ hσ₀w σ).tendsto.mono_left nhdsWithin_le_nhds
  -- the diagonal at the root
  have hdiag : ∀ s, s ≤ (min a b) → A θ₀ s s ≠ 0 := by
    intro s hs
    simp only [A]
    have := LinearMap.congr_fun (dickeFun_Qab (k := ℂ) (qE θ₀) (n := n) (a := a) (b := b) (s := s) le_rfl)
      ((junctionOp (qE θ₀) a b ^ s) (v θ₀))
    simp only [LinearMap.comp_apply] at this
    rw [this]
    exact dickeFun_junctionOp_pow_ne (qE θ₀) ha hb (m := min a b) (by omega) (by omega) hd hq s hs
  have hlim := tendsto_of_triangular A B mN (fun s t => A θ₀ s t) (fun s => B θ₀ s) hsys htri hAc hBc hdiag
  intro t
  obtain ⟨L, hL⟩ := hlim t (by have := t.2; omega)
  refine ⟨L, hL.congr fun θ => ?_⟩
  simp only [mN, dif_pos t.2]

/-- **The fusion identity at the root of unity, against the Temperley–Lieb algebra.** At `q = e^{±iπ/r}`, for
`1 ≤ a, b ≤ r - 2` and a family `M(θ)` in the Temperley–Lieb algebra with continuous entries,
`tr (Q(a,b) M) = Σ_{i within the level} tr (E_i M)`: only the channels with `a + b - i ≤ r - 2` remain. -/
theorem mtr_Qab_root {r a b : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2)
    {M : ℝ → Module.End ℂ (ModelSpace ℂ)} (hM : ∀ θ, M θ ∈ CSub (qE θ) (a + b - 1))
    (hMn : EntryCont (a + b) (a + b) M θ₀)
    (hM2 : EntryCont (2 * (a + b)) (2 * (a + b)) M θ₀) :
    mtr (qE θ₀) (a + b) (Qab (qE θ₀) a b * M θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        mtr (qE θ₀) (a + b) (Eop (qE θ₀) a b i * M θ₀) := by
  classical
  have hd : ∀ j, j ≤ max a b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  set In := (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2) with hIn
  set Out := (Finset.range (min a b + 1)).filter (fun i => ¬ (a + b - i ≤ r - 2)) with hOut
  let F : ℝ → ℂ := fun θ => mtr (qE θ) (a + b) (Qab (qE θ) a b * M θ) -
    ∑ i ∈ In, mtr (qE θ) (a + b) (Eop (qE θ) a b i * M θ)
  let g : ℝ → ℕ → ℂ := fun θ t =>
    ∑ i ∈ Out, lamRec (qE θ) a b i ^ t * chebD (loopVal (qE θ)) (a + b - 2 * i)
  -- continuity of `F`
  have hFc : ContinuousAt F θ₀ := by
    refine (continuousAt_mtr ((entryCont_Qab (N := 2 * (a + b)) (by omega) θ₀ hd).mul hM2)).sub ?_
    refine tendsto_finset_sum _ fun i hi => ?_
    have hi' := Finset.mem_filter.mp hi
    have := Finset.mem_range.mp hi'.1
    exact continuousAt_mtr ((entryCont_Eop (N := 2 * (a + b)) hθ₀ hr (by omega) (by omega) (by omega) ha' hb'
      hi'.2).mul hM2)
  -- the generic expansion
  have hgen := eventually_generic θ₀ (a + b)
  have hspan : ∀ θ, ((∀ t, t ≤ a + b → chebD (loopVal (qE θ)) t ≠ 0) ∧
      (∀ j, 1 ≤ j → j ≤ a + b + 1 → ((qE θ : ℂˣ) : ℂ) ^ (2 * j) ≠ 1) ∧ loopVal (qE θ) ≠ 0) →
      ∃ c : Fin (min a b + 1) → ℂ, ∑ t, c t • (Qab (qE θ) a b * junctionOp (qE θ) a b ^ (t : ℕ)) =
        Qab (qE θ) a b * M θ * Qab (qE θ) a b := fun θ hG =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (Qab_sandwich_mem_span (qE θ) hG.2.2 ha hb hG.1 hG.2.1 (hM θ))
  choose! coef hcoef using hspan
  have hexp : ∀ᶠ θ in 𝓝[≠] θ₀, F θ = ∑ t, coef θ t * g θ t := by
    filter_upwards [hgen] with θ hG
    exact mtr_Qab_sub_sum_Eop (qE θ) hG.2.2 ha hb hG.1 hG.2.1 (fun i => a + b - i ≤ r - 2) (hM θ) (coef θ)
      (hcoef θ hG).symm
  -- the limit of the coefficients and of the power sums
  have hlim := tendsto_coef_root hθ₀ hr ha hb ha' hb' hMn coef
    (by filter_upwards [hgen] with θ hG; exact (hcoef θ hG).symm)
  choose L hL using hlim
  have hg : ∀ t, Tendsto (fun θ => g θ t) (𝓝[≠] θ₀) (𝓝 0) := by
    intro t
    have h0 : g θ₀ t = 0 := by
      rcases hθ₀ with h | h
      · rw [h]; exact power_sum_above_root hr ha' hb' t
      · simp only [g, h, lamRec_qE_neg, loopVal_qE_neg]; exact power_sum_above_root hr ha' hb' t
    rw [← h0]
    refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    refine tendsto_finset_sum _ fun i hi => ?_
    exact ((continuousAt_lamRec θ₀ i a b hd).pow t).mul (continuous_chebD_qE _).continuousAt
  have hT : Tendsto F (𝓝[≠] θ₀) (𝓝 0) := by
    have : Tendsto (fun θ => ∑ t, coef θ t * g θ t) (𝓝[≠] θ₀) (𝓝 (∑ t : Fin (min a b + 1), L t * 0)) :=
      tendsto_finset_sum _ fun t _ => (hL t).mul (hg t)
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this.congr' (hexp.mono fun θ h => h.symm)
  have hF0 : F θ₀ = 0 := tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT
  exact sub_eq_zero.mp hF0

/-- **The fusion identity at the root of unity in a closed network.** At `q = e^{±iπ/r}`, `1 ≤ a, b ≤ r - 2`, for
families `X(θ)`, `Y(θ)` in the Temperley–Lieb algebra with continuous entries, the rainbow closure of `X Q(a,b) Y` is
the sum over the channels within the level of `κ_i⁻¹` times the closure of `X V_i W_i Y`. -/
theorem closedVal_Qab_root {r a b : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, X θ ∈ CSub (qE θ) (a + b - 1)) (hY : ∀ θ, Y θ ∈ CSub (qE θ) (a + b - 1))
    (hXn : EntryCont (a + b) (a + b) X θ₀) (hYn : EntryCont (a + b) (a + b) Y θ₀)
    (hX2 : EntryCont (2 * (a + b)) (2 * (a + b)) X θ₀) (hY2 : EntryCont (2 * (a + b)) (2 * (a + b)) Y θ₀) :
    closedVal (nestCap (qE θ₀) 0 (a + b) * X θ₀ * Qab (qE θ₀) a b * Y θ₀ * nestCup (qE θ₀) 0 (a + b)) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (nestCap (qE θ₀) 0 (a + b) * X θ₀ *
          (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * Y θ₀ * nestCup (qE θ₀) 0 (a + b)) := by
  set q₀ := qE θ₀
  have hn : 1 ≤ a + b := by omega
  have hδ : loopVal q₀ ≠ 0 := by simpa [chebD] using hθ₀.chebD_ne hr (n := 1) (by omega)
  have hQm := Qab_mem (k := ℂ) q₀ a b
  have hmtr : ∀ Z : Module.End ℂ (ModelSpace ℂ), closedVal (nestCap q₀ 0 (a + b) * X θ₀ * Z * Y θ₀ *
      nestCup q₀ 0 (a + b)) = mtr q₀ (a + b) (X θ₀ * (Z * Y θ₀)) := fun Z => by
    unfold mtr; simp only [mul_assoc]
  rw [hmtr, mtr_mul_comm q₀ hn (hX θ₀) (Subalgebra.mul_mem _ hQm (hY θ₀)), mul_assoc,
    mtr_Qab_root (M := fun θ => Y θ * X θ) hθ₀ hr ha hb ha' hb' (fun θ => Subalgebra.mul_mem _ (hY θ) (hX θ))
      (hYn.mul hXn) (hY2.mul hX2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_filter.mp hi
  have := Finset.mem_range.mp hi'.1
  have hE := Eop_mem (k := ℂ) q₀ hδ (a := a) (b := b) (i := i) (by omega) (by omega)
  rw [hmtr, ← mul_assoc, mtr_mul_comm q₀ hn (Subalgebra.mul_mem _ hE (hY θ₀)) (hX θ₀), ← mul_assoc]
  unfold Eop
  rw [mul_smul_comm, smul_mul_assoc, mtr_smul]
  simp only [mul_assoc]

end Lightlike.TV
