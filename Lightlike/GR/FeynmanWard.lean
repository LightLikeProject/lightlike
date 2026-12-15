import Lightlike.GR.FeynmanRecursion

/-!
# The Ward identity of the colour-ordered Feynman amplitudes for every number of gluons

The currents of `ColourOrderedFeynman.lean` (the colour-ordered Feynman rules of Elvang-Huang p. 22, Gervais-Neveu
gauge) are not conserved off shell. They satisfy instead, for null momenta and transverse polarizations,

  `P_{a,b} · J(a, …, b) = −(1/√2) Σ_c J(a, …, c) · J(c+1, …, b)`   (`mdot_momRange_bgCurrent`),

derived here by strong induction on the recursion (the source read for the currents, Dixon, hep-ph/9601359,
p. 22, (57), states current conservation `P_{1,n} · J(1, …, n) = 0` for the Feynman-gauge vertices (53); the
Gervais-Neveu identity above is not printed there). Multiplied by `P²` it is a polynomial identity
(`mdot_momRange_bgVertexSum`); at `P² = 0` it is the on-shell Ward identity at the last gluon for every `n`
(`ward_last`).

The planar sum does not depend on which gluon is last (`mdot_bgVertexSum_rotate`, `bgAmplitude_rotLabels`; the cyclic
property of Elvang-Huang p. 25): counting the vertices on the path from the first to the last gluon of every planar tree
by the line on their left and by the line on their right gives the two amplitudes plus the same sum over the path
propagators. Hence the Ward identity holds at every gluon (`ward_all`), and the factorization (3.5) and the recursion
(3.7) hold without the Ward hypotheses (`residue_factorization'`, `bgAmplitude_eq_sum_channels'`).

## References

* H. Elvang, Y. Huang, *Scattering Amplitudes*, arXiv:1308.1697, the Ward identity, p. 17; the Feynman rules, p. 22.
* L. Dixon, *Calculating scattering amplitudes efficiently*, hep-ph/9601359, §3.2: the current recursion (52)–(54),
  p. 21, and current conservation (57) in Feynman gauge, p. 22.
-/

open Matrix Complex

noncomputable section

namespace Lightlike.SpinorHelicity

section Ward

variable (p e : ℕ → Fin 4 → ℂ)

/-- The sum over the splittings `[a, c] [c+1, b]` of the products of the two currents. -/
def currentPairSum (a b : ℕ) : ℂ :=
  ∑ c ∈ Finset.Ico a b, mdot (bgCurrent p e a c) (bgCurrent p e (c + 1) b)

lemma mdot_vertex3_add (a pa b pb : Fin 4 → ℂ) :
    mdot (pa + pb) (vertex3 a pa b pb) =
      -((Real.sqrt 2 : ℝ) : ℂ) * (mdot a b * mdot (pa + pb) pa - mdot pa a * mdot b (pa + pb)) := by
  simp only [vertex3, mdot, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

lemma mdot_add_self_left (u v : Fin 4 → ℂ) :
    mdot (u + v) u = (mdot (u + v) (u + v) + mdot u u - mdot v v) / 2 := by
  simp only [mdot, Pi.add_apply]; ring

lemma momRange_split {a c b : ℕ} (h1 : a ≤ c) (h2 : c < b) :
    momRange p a b = momRange p a c + momRange p (c + 1) b := by
  unfold momRange
  rw [Finset.sum_Ico_consecutive _ (by omega : a ≤ c + 1) (by omega : c + 1 ≤ b + 1)]

/-- The recursion without the division: `P² J = (planar vertices)`, also for one gluon of null momentum. -/
lemma smul_bgCurrent {a b : ℕ} (hab : a ≤ b) (hnull : mdot (p a) (p a) = 0)
    (hprop : a < b → mdot (momRange p a b) (momRange p a b) ≠ 0) :
    mdot (momRange p a b) (momRange p a b) • bgCurrent p e a b = bgVertexSum (bgCurrent p e) p a b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · have hm : momRange p a a = p a := by simp [momRange]
    rw [hm, hnull, zero_smul]
    simp [bgVertexSum]
  · rw [bgCurrent_of_lt p e hlt, smul_smul, mul_one_div_cancel (hprop hlt), one_smul]

lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))

/-- The cancellation for a splitting `A | B | C` into three consecutive intervals, `P = P_A + P_B + P_C`. -/
lemma split3_cancel (x α y β z γ : Fin 4 → ℂ) :
    -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * mdot z (vertex3 x α y β) +
      (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * mdot x (vertex3 y β z γ) -
      mdot x y * mdot z (α + β + γ) + mdot x z * mdot (α + β + γ) y = 0 := by
  have hr := sqrt_two_ne_zero_complex
  simp only [vertex3, mdot_smul_right, mdot_add_right, mdot_neg_right]
  field_simp
  simp only [mdot, Pi.add_apply]
  ring

/-- The cancellation for a splitting `A | B | C | D` into four consecutive intervals. -/
lemma split4_cancel (w x y z : Fin 4 → ℂ) :
    -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * mdot z (vertex4 w x y) +
      (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * mdot w (vertex4 x y z) = 0 := by
  simp only [vertex4, mdot_smul_right]
  rw [mdot_comm z x, mdot_comm w y]
  ring

/-- The induction step of `mdot_momRange_bgCurrent`. -/
lemma mdot_momRange_bgVertexSum_step {a b : ℕ} (hab : a < b)
    (hD : ∀ c d, a ≤ c → c ≤ d → d ≤ b → d - c < b - a →
      mdot (momRange p c d) (bgCurrent p e c d) = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * currentPairSum p e c d)
    (hS : ∀ c d, a ≤ c → c ≤ d → d ≤ b → d - c < b - a →
      mdot (momRange p c d) (momRange p c d) • bgCurrent p e c d = bgVertexSum (bgCurrent p e) p c d) :
    mdot (momRange p a b) (bgVertexSum (bgCurrent p e) p a b) =
      -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * mdot (momRange p a b) (momRange p a b) * currentPairSum p e a b := by
  have hr := sqrt_two_ne_zero_complex
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq_complex
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hrdef
  set J := bgCurrent p e with hJ
  set P := momRange p with hP
  set VS := bgVertexSum J p with hVS
  -- the three-gluon vertices of the last step
  have h3 : ∀ c ∈ Finset.Ico a b, mdot (P a b) (vertex3 (J a c) (P a c) (J (c + 1) b) (P (c + 1) b)) =
      -(1 / r) * mdot (P a b) (P a b) * mdot (J a c) (J (c + 1) b) -
        (1 / r) * (mdot (J (c + 1) b) (VS a c) - mdot (J a c) (VS (c + 1) b)) -
          currentPairSum p e a c * mdot (J (c + 1) b) (P a b) := by
    intro c hc
    have hc := Finset.mem_Ico.1 hc
    have hsplit : P a b = P a c + P (c + 1) b := momRange_split p hc.1 hc.2
    rw [← hS a c le_rfl hc.1 (by omega) (by omega), ← hS (c + 1) b (by omega) (by omega) le_rfl (by omega),
      mdot_smul_right, mdot_smul_right, hsplit, mdot_vertex3_add, mdot_add_self_left,
      hD a c le_rfl hc.1 (by omega) (by omega)]
    rw [mdot_comm (J (c + 1) b) (J a c)]
    field_simp
    linear_combination (-(mdot (J a c) (J (c + 1) b)) *
      (mdot (P a c + P (c + 1) b) (P a c + P (c + 1) b) + mdot (P a c) (P a c) -
        mdot (P (c + 1) b) (P (c + 1) b))) * hr2
  -- the sums over the splittings into three and four consecutive intervals
  have hswap : ∀ F : ℕ → ℕ → ℂ, ∑ c ∈ Finset.Ico a b, ∑ u ∈ Finset.Ico a c, F u c =
      ∑ u ∈ Finset.Ico a b, ∑ c ∈ Finset.Ico (u + 1) b, F u c := by
    intro F
    exact Finset.sum_comm' fun c u => by simp only [Finset.mem_Ico]; omega
  have hswap' : ∀ (u : ℕ) (G : ℕ → ℕ → ℂ), ∑ c ∈ Finset.Ico (u + 1) b, ∑ w ∈ Finset.Ico (u + 1) c, G w c =
      ∑ w ∈ Finset.Ico (u + 1) b, ∑ c ∈ Finset.Ico (w + 1) b, G w c := by
    intro u G
    exact Finset.sum_comm' fun c w => by simp only [Finset.mem_Ico]; omega
  set A13 := ∑ u ∈ Finset.Ico a b, ∑ v ∈ Finset.Ico (u + 1) b,
    mdot (J (v + 1) b) (vertex3 (J a u) (P a u) (J (u + 1) v) (P (u + 1) v)) with hA13
  set A14 := ∑ u ∈ Finset.Ico a b, ∑ v ∈ Finset.Ico (u + 1) b, ∑ w ∈ Finset.Ico (v + 1) b,
    mdot (J (w + 1) b) (vertex4 (J a u) (J (u + 1) v) (J (v + 1) w)) with hA14
  set A23 := ∑ u ∈ Finset.Ico a b, ∑ v ∈ Finset.Ico (u + 1) b,
    mdot (J a u) (vertex3 (J (u + 1) v) (P (u + 1) v) (J (v + 1) b) (P (v + 1) b)) with hA23
  set A24 := ∑ u ∈ Finset.Ico a b, ∑ v ∈ Finset.Ico (u + 1) b, ∑ w ∈ Finset.Ico (v + 1) b,
    mdot (J a u) (vertex4 (J (u + 1) v) (J (v + 1) w) (J (w + 1) b)) with hA24
  set A33 := ∑ u ∈ Finset.Ico a b, ∑ v ∈ Finset.Ico (u + 1) b,
    mdot (J a u) (J (u + 1) v) * mdot (J (v + 1) b) (P a b) with hA33
  set A43 := ∑ u ∈ Finset.Ico a b, ∑ v ∈ Finset.Ico (u + 1) b,
    mdot (P a b) (vertex4 (J a u) (J (u + 1) v) (J (v + 1) b)) with hA43
  have hX1 : ∑ c ∈ Finset.Ico a b, mdot (J (c + 1) b) (VS a c) = A13 + A14 := by
    have : ∀ c, mdot (J (c + 1) b) (VS a c) =
        ∑ u ∈ Finset.Ico a c, mdot (J (c + 1) b) (vertex3 (J a u) (P a u) (J (u + 1) c) (P (u + 1) c)) +
          ∑ u ∈ Finset.Ico a c, ∑ w ∈ Finset.Ico (u + 1) c,
            mdot (J (c + 1) b) (vertex4 (J a u) (J (u + 1) w) (J (w + 1) c)) := by
      intro c
      simp only [hVS, bgVertexSum, mdot_add_right, mdot_sum_right]
      rfl
    simp only [this, Finset.sum_add_distrib]
    rw [hswap, hswap]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact hswap' u fun w c => mdot (J (c + 1) b) (vertex4 (J a u) (J (u + 1) w) (J (w + 1) c))
  have hX2 : ∑ c ∈ Finset.Ico a b, mdot (J a c) (VS (c + 1) b) = A23 + A24 := by
    simp only [hVS, bgVertexSum, mdot_add_right, mdot_sum_right, Finset.sum_add_distrib]
    rfl
  have hX3 : ∑ c ∈ Finset.Ico a b, currentPairSum p e a c * mdot (J (c + 1) b) (P a b) = A33 := by
    simp only [currentPairSum, Finset.sum_mul]
    exact hswap fun u c => mdot (J a u) (J (u + 1) c) * mdot (J (c + 1) b) (P a b)
  have hS3 : -(1 / r) * A13 + (1 / r) * A23 - A33 + A43 = 0 := by
    simp only [hA13, hA23, hA33, hA43, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    have hu := Finset.mem_Ico.1 hu
    have hv := Finset.mem_Ico.1 hv
    have hsplit : P a b = P a u + P (u + 1) v + P (v + 1) b := by
      have h1 := momRange_split p hu.1 hu.2
      have h2 := momRange_split p (by omega : u + 1 ≤ v) hv.2
      simp only [hP]
      rw [h1, h2, add_assoc]
    have h4 : mdot (P a b) (vertex4 (J a u) (J (u + 1) v) (J (v + 1) b)) =
        mdot (J a u) (J (v + 1) b) * mdot (P a b) (J (u + 1) v) := by
      simp only [vertex4, mdot_smul_right]
    rw [h4, hsplit]
    exact split3_cancel _ _ _ _ _ _
  have hS4 : -(1 / r) * A14 + (1 / r) * A24 = 0 := by
    simp only [hA14, hA24, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ =>
      split4_cancel _ _ _ _
  -- assemble
  have hVab : VS a b = (∑ c ∈ Finset.Ico a b, vertex3 (J a c) (P a c) (J (c + 1) b) (P (c + 1) b)) +
      ∑ c ∈ Finset.Ico a b, ∑ d ∈ Finset.Ico (c + 1) b, vertex4 (J a c) (J (c + 1) d) (J (d + 1) b) := rfl
  rw [hVab, mdot_add_right, mdot_sum_right, Finset.sum_congr rfl h3]
  have hX4 : mdot (P a b) (∑ c ∈ Finset.Ico a b, ∑ d ∈ Finset.Ico (c + 1) b,
      vertex4 (J a c) (J (c + 1) d) (J (d + 1) b)) = A43 := by
    simp only [hA43, mdot_sum_right]
  rw [hX4, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hX1, hX2, hX3,
    show currentPairSum p e a b = ∑ c ∈ Finset.Ico a b, mdot (J a c) (J (c + 1) b) from rfl]
  linear_combination hS3 + hS4

/-- **The off-shell identity of the Gervais-Neveu currents** (derived here; the source's Feynman-gauge analogue is
current conservation, Dixon hep-ph/9601359 (57), p. 22): for null momenta, transverse polarizations and nonvanishing
propagators, `P_{a,b} · J(a, …, b) = −(1/√2) Σ_c J(a, …, c) · J(c+1, …, b)`. -/
theorem mdot_momRange_bgCurrent :
    ∀ n a b, b - a = n → a ≤ b →
      (∀ t, a ≤ t → t ≤ b → mdot (p t) (p t) = 0) → (∀ t, a ≤ t → t ≤ b → mdot (e t) (p t) = 0) →
      (∀ c d, a ≤ c → c < d → d ≤ b → mdot (momRange p c d) (momRange p c d) ≠ 0) →
      mdot (momRange p a b) (bgCurrent p e a b) = -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * currentPairSum p e a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab hnull htr hprop
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · have hm : momRange p a a = p a := by simp [momRange]
      rw [hm, bgCurrent_self, mdot_comm, htr a le_rfl le_rfl]
      simp [currentPairSum]
    · have key := mdot_momRange_bgVertexSum_step p e hlt
        (fun c d h1 h2 h3 h4 => ih (d - c) (by omega) c d rfl h2
          (fun t ht1 ht2 => hnull t (by omega) (by omega)) (fun t ht1 ht2 => htr t (by omega) (by omega))
          (fun c' d' k1 k2 k3 => hprop c' d' (by omega) k2 (by omega)))
        (fun c d h1 h2 h3 h4 => smul_bgCurrent p e h2 (hnull c h1 (by omega))
          (fun h => hprop c d h1 h h3))
      have hs := hprop a b le_rfl hlt le_rfl
      rw [bgCurrent_of_lt p e hlt, mdot_smul_right, key]
      field_simp

/-- **The off-shell identity times `P²`**, a polynomial identity: it holds also where the propagator of `[a, b]` itself
vanishes. -/
theorem mdot_momRange_bgVertexSum {a b : ℕ} (hab : a < b)
    (hnull : ∀ t, a ≤ t → t ≤ b → mdot (p t) (p t) = 0) (htr : ∀ t, a ≤ t → t ≤ b → mdot (e t) (p t) = 0)
    (hprop : ∀ c d, a ≤ c → c < d → d ≤ b → ¬ (c = a ∧ d = b) →
      mdot (momRange p c d) (momRange p c d) ≠ 0) :
    mdot (momRange p a b) (bgVertexSum (bgCurrent p e) p a b) =
      -(1 / ((Real.sqrt 2 : ℝ) : ℂ)) * mdot (momRange p a b) (momRange p a b) * currentPairSum p e a b :=
  mdot_momRange_bgVertexSum_step p e hab
    (fun c d h1 h2 h3 h4 => mdot_momRange_bgCurrent p e (d - c) c d rfl h2
      (fun t ht1 ht2 => hnull t (by omega) (by omega)) (fun t ht1 ht2 => htr t (by omega) (by omega))
      (fun c' d' k1 k2 k3 => hprop c' d' (by omega) k2 (by omega) (by omega)))
    (fun c d h1 h2 h3 h4 => smul_bgCurrent p e h2 (hnull c h1 (by omega))
      (fun h => hprop c d h1 h h3 (by omega)))

end Ward

/-- **The Ward identity at the last gluon, for every number of gluons** (Elvang-Huang p. 17): from the off-shell identity,
`p_n · (amputated current) = (1/√2) P² Σ J·J = 0` on shell. -/
theorem ward_last (m : ℕ) : WardIdentity m (m + 2) := by
  intro p e hnull hcons hprop htr
  have hp : p (m + 2) = -momRange p 0 (m + 1) := by
    have : momRange p 0 (m + 2) = momRange p 0 (m + 1) + p (m + 2) := by
      rw [momRange, momRange, Finset.sum_Ico_succ_top (by omega)]
    rw [this] at hcons
    exact eq_neg_of_add_eq_zero_right hcons
  have hcur : ∀ c d, c ≤ d → d ≤ m + 1 →
      bgCurrent p (Function.update e (m + 2) (p (m + 2))) c d = bgCurrent p e c d :=
    fun c d h1 h2 => bgCurrent_congr (d - c) c d rfl h1 fun t _ ht =>
      ⟨rfl, Function.update_of_ne (by omega) _ _⟩
  rw [bgAmplitude, Function.update_self,
    bgVertexSum_congr' (p' := p) (T' := bgCurrent p e) (fun _ _ _ => rfl)
      fun c d _ h2 h3 _ => hcur c d h2 h3]
  have hnull' := hnull (m + 2) le_rfl
  rw [hp] at hnull' ⊢
  rw [mdot_neg_left, mdot_momRange_bgVertexSum p e (by omega)
    (fun t _ ht => hnull t (by omega)) (fun t _ ht => htr t (by omega) (by omega))
    (fun c d h1 h2 h3 h4 => hprop c d h2 h3 (by omega))]
  rw [mdot_neg_left, mdot_neg_right, neg_neg] at hnull'
  rw [hnull']
  ring


/-! ### Cyclic invariance of the planar sum (W2) -/

lemma mdot_vertex3_cyc (x px y py z : Fin 4 → ℂ) :
    mdot x (vertex3 y py z (-(px + py))) = mdot (vertex3 x px y py) z := by
  simp only [vertex3, mdot, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

lemma mdot_vertex4_cyc (x y z w : Fin 4 → ℂ) : mdot x (vertex4 y z w) = mdot (vertex4 x y z) w := by
  simp only [vertex4, mdot_smul_right, mdot_smul_left]
  rw [mdot_comm x z]
  ring

section Cyclic

variable (p e : ℕ → Fin 4 → ℂ)

/-- **The planar sum does not depend on the gluon chosen last**: for momenta with `p_0 + ⋯ + p_N = 0` and nonvanishing
channel propagators, `ε_N · V(0, …, N−1) = ε_0 · V(1, …, N)`. Both sides are the sum over the vertices on the path
from gluon `0` to gluon `N` of the planar trees, counted by the line on the left and by the line on the right. -/
theorem mdot_bgVertexSum_rotate (N : ℕ) (hN : 2 ≤ N) (hcons : momRange p 0 N = 0)
    (hprop : ∀ d, 1 ≤ d → d + 2 ≤ N → mdot (momRange p 0 d) (momRange p 0 d) ≠ 0) :
    mdot (e N) (bgVertexSum (bgCurrent p e) p 0 (N - 1)) = mdot (e 0) (bgVertexSum (bgCurrent p e) p 1 N) := by
  set J := bgCurrent p e with hJ
  set P := momRange p with hP
  set VS := bgVertexSum J p with hVS
  have hswap : ∀ F : ℕ → ℕ → ℂ, ∑ d ∈ Finset.Ico 0 N, ∑ c ∈ Finset.Ico 0 d, F c d =
      ∑ c ∈ Finset.Ico 0 N, ∑ d ∈ Finset.Ico (c + 1) N, F c d := by
    intro F
    exact Finset.sum_comm' fun d c => by simp only [Finset.mem_Ico]; omega
  have hswap' : ∀ (c : ℕ) (G : ℕ → ℕ → ℂ), ∑ d ∈ Finset.Ico (c + 1) N, ∑ e ∈ Finset.Ico (c + 1) d, G e d =
      ∑ e ∈ Finset.Ico (c + 1) N, ∑ d ∈ Finset.Ico (e + 1) N, G e d := by
    intro c G
    exact Finset.sum_comm' fun d e => by simp only [Finset.mem_Ico]; omega
  have hconsP : ∀ c f, c < f → f < N → P (f + 1) N = -(P 0 c + P (c + 1) f) := by
    intro c f hcf hfN
    have h1 := momRange_split p (a := 0) (c := c) (b := N) (Nat.zero_le c) (by omega)
    have h2 := momRange_split p (a := c + 1) (c := f) (b := N) (by omega) hfN
    have : P 0 N = P 0 c + P (c + 1) f + P (f + 1) N := by simp only [hP]; rw [h1, h2, add_assoc]
    rw [hcons] at this
    simp only [hP] at this ⊢
    linear_combination -this
  -- counting the path vertices by the line on the left and by the line on the right
  have hcount : ∑ c ∈ Finset.Ico 0 N, mdot (J 0 c) (VS (c + 1) N) =
      ∑ d ∈ Finset.Ico 0 N, mdot (VS 0 d) (J (d + 1) N) := by
    simp only [hVS, bgVertexSum, mdot_add_right, mdot_add_left, mdot_sum_right, mdot_sum_left,
      Finset.sum_add_distrib]
    rw [hswap, hswap]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun f hf => ?_
      have hf := Finset.mem_Ico.1 hf
      have hc := Finset.mem_Ico.1 hc
      show mdot (J 0 c) (vertex3 (J (c + 1) f) (P (c + 1) f) (J (f + 1) N) (P (f + 1) N)) =
        mdot (vertex3 (J 0 c) (P 0 c) (J (c + 1) f) (P (c + 1) f)) (J (f + 1) N)
      rw [hconsP c f (by omega) hf.2]
      exact mdot_vertex3_cyc _ _ _ _ _
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [hswap' c fun e d => mdot (vertex4 (J 0 c) (J (c + 1) e) (J (e + 1) d)) (J (d + 1) N)]
      refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => ?_
      exact mdot_vertex4_cyc _ _ _ _
  -- the terms of the two counts
  have hsym : ∀ c, 1 ≤ c → c + 2 ≤ N →
      mdot (P (c + 1) N) (P (c + 1) N) = mdot (P 0 c) (P 0 c) := by
    intro c h1 h2
    have h := momRange_split p (a := 0) (c := c) (b := N) (Nat.zero_le c) (by omega)
    have : P (c + 1) N = -P 0 c := by
      have hc' : momRange p 0 N = 0 := hcons
      simp only [hP]; rw [h] at hc'; exact eq_neg_of_add_eq_zero_right hc'
    rw [this, mdot_neg_left, mdot_neg_right, neg_neg]
  have hS : ∀ c d, c < d → mdot (P c d) (P c d) ≠ 0 → mdot (P c d) (P c d) • J c d = VS c d := by
    intro c d hcd hs
    show mdot (momRange p c d) (momRange p c d) • bgCurrent p e c d = bgVertexSum (bgCurrent p e) p c d
    rw [bgCurrent_of_lt p e hcd, smul_smul, mul_one_div_cancel hs, one_smul]
  have hJ00 : J 0 0 = e 0 := bgCurrent_self p e 0
  have hJNN : J N N = e N := bgCurrent_self p e N
  have hVNN : VS N N = 0 := by simp [hVS, bgVertexSum]
  have hV00 : VS 0 0 = 0 := by simp [hVS, bgVertexSum]
  have htop : ∀ F : ℕ → ℂ, ∑ c ∈ Finset.Ico 1 N, F c = ∑ c ∈ Finset.Ico 1 (N - 1), F c + F (N - 1) := by
    intro F
    have h := Finset.sum_Ico_succ_top (a := 1) (b := N - 1) (by omega) F
    rwa [show N - 1 + 1 = N by omega] at h
  have htop0 : ∀ F : ℕ → ℂ, ∑ c ∈ Finset.Ico 0 N, F c = ∑ c ∈ Finset.Ico 0 (N - 1), F c + F (N - 1) := by
    intro F
    have h := Finset.sum_Ico_succ_top (a := 0) (b := N - 1) (by omega) F
    rwa [show N - 1 + 1 = N by omega] at h
  have hleft : ∑ c ∈ Finset.Ico 0 N, mdot (J 0 c) (VS (c + 1) N) =
      mdot (e 0) (VS 1 N) + ∑ c ∈ Finset.Ico 1 (N - 1), mdot (P 0 c) (P 0 c) * mdot (J 0 c) (J (c + 1) N) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N), htop, show N - 1 + 1 = N by omega, hVNN,
      mdot_zero_right, add_zero, hJ00]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_Ico.1 hc
    rw [← hS (c + 1) N (by omega) (by rw [hsym c hc.1 (by omega)]; exact hprop c hc.1 (by omega)),
      mdot_smul_right, hsym c hc.1 (by omega)]
  have hright : ∑ d ∈ Finset.Ico 0 N, mdot (VS 0 d) (J (d + 1) N) =
      mdot (e N) (VS 0 (N - 1)) + ∑ c ∈ Finset.Ico 1 (N - 1), mdot (P 0 c) (P 0 c) * mdot (J 0 c) (J (c + 1) N) := by
    rw [htop0, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N - 1), show N - 1 + 1 = N by omega, hV00,
      mdot_zero_left, zero_add, hJNN, mdot_comm (VS 0 (N - 1)) (e N), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_Ico.1 hc
    rw [← hS 0 c (by omega) (hprop c hc.1 (by omega)), mdot_smul_left]
  have := hcount
  rw [hleft, hright] at this
  linear_combination -this

end Cyclic

/-- The labels rotated by one: gluon `t + 1` becomes `t`, and gluon `0` becomes the last gluon `N` (labels beyond `N`
are kept). -/
def rotLabels {X : Type*} (f : ℕ → X) (N : ℕ) : ℕ → X :=
  fun t => if t < N then f (t + 1) else if t = N then f 0 else f t

lemma momRange_rotLabels (p : ℕ → Fin 4 → ℂ) {N c d : ℕ} (hd : d < N) :
    momRange (rotLabels p N) c d = momRange p (c + 1) (d + 1) := by
  rw [← momRange_shift]
  exact momRange_congr fun t _ ht => by simp [rotLabels, show t < N by omega]

lemma momRange_rotLabels_total (p : ℕ → Fin 4 → ℂ) (N : ℕ) :
    momRange (rotLabels p N) 0 N = momRange p 0 N := by
  unfold momRange
  rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
  have h1 : ∑ t ∈ Finset.Ico 0 N, rotLabels p N t = ∑ t ∈ Finset.Ico (0 + 1) (N + 1), p t := by
    rw [← Finset.sum_Ico_add' (fun t => p t) 0 N 1]
    exact Finset.sum_congr rfl fun t ht => by simp [rotLabels, (Finset.mem_Ico.1 ht).2]
  rw [h1]
  simp [rotLabels]
  abel

/-- **Cyclic invariance of the colour-ordered Feynman amplitude** (Elvang-Huang p. 25, property 1): for conserved
momenta and nonvanishing channel propagators, rotating the labels by one does not change the planar sum. -/
theorem bgAmplitude_rotLabels (m : ℕ) (p e : ℕ → Fin 4 → ℂ) (hcons : momRange p 0 (m + 2) = 0)
    (hprop : ∀ d, 1 ≤ d → d ≤ m → mdot (momRange p 0 d) (momRange p 0 d) ≠ 0) :
    bgAmplitude m (rotLabels p (m + 2)) (rotLabels e (m + 2)) = bgAmplitude m p e := by
  have key := mdot_bgVertexSum_rotate p e (m + 2) (by omega) hcons fun d h1 h2 => hprop d h1 (by omega)
  rw [show m + 2 - 1 = m + 1 by omega] at key
  have he0 : rotLabels e (m + 2) (m + 2) = e 0 := by simp [rotLabels]
  rw [bgAmplitude, bgAmplitude, key, he0]
  congr 1
  rw [show (1 : ℕ) = 0 + 1 from rfl, show m + 2 = m + 1 + 1 from rfl, ← bgVertexSum_shift]
  refine bgVertexSum_congr' (fun t _ ht => by simp [rotLabels, show t < m + 2 by omega])
    fun c d _ h2 h3 _ => ?_
  rw [← bgCurrent_shift p e 1 (d - c) c d rfl]
  exact bgCurrent_congr (d - c) c d rfl h2 fun t _ ht =>
    ⟨by simp [rotLabels, show t < m + 2 by omega], by simp [rotLabels, show t < m + 2 by omega]⟩

/-- The rotated position of the gluon `j`. -/
def rotPos (N j : ℕ) : ℕ := if j = 0 then N else j - 1

lemma rotLabels_update {X : Type*} (f : ℕ → X) {N j : ℕ} (hj : j ≤ N) (v : X) :
    rotLabels (Function.update f j v) N = Function.update (rotLabels f N) (rotPos N j) v := by
  funext t
  simp only [rotLabels, rotPos, Function.update_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A Ward identity at the rotated position gives the Ward identity at the gluon. -/
theorem wardIdentity_of_rotPos (m : ℕ) {j : ℕ} (hj : j ≤ m + 2) (h : WardIdentity m (rotPos (m + 2) j)) :
    WardIdentity m j := by
  intro p e hnull hcons hprop htr
  have hprop0 : ∀ d, 1 ≤ d → d ≤ m → mdot (momRange p 0 d) (momRange p 0 d) ≠ 0 :=
    fun d h1 h2 => hprop 0 d (by omega) (by omega) (by omega)
  rw [← bgAmplitude_rotLabels m p _ hcons hprop0, rotLabels_update _ hj]
  have hpj : p j = rotLabels p (m + 2) (rotPos (m + 2) j) := by
    unfold rotLabels rotPos
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte, show j - 1 < m + 2 by omega]
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)]
  rw [hpj]
  refine h _ _ ?_ ?_ ?_ ?_
  · intro t ht
    unfold rotLabels
    split_ifs with h1 h2
    · exact hnull _ (by omega)
    · exact hnull 0 (by omega)
    · exact hnull t ht
  · rw [momRange_rotLabels_total]; exact hcons
  · intro c d h1 h2 h3
    rw [momRange_rotLabels p (by omega : d < m + 2)]
    rcases Nat.lt_or_ge d (m + 1) with hd | hd
    · exact hprop _ _ (by omega) (by omega) (by omega)
    · have hc : 1 ≤ c := by omega
      have hsplit := momRange_split p (a := 0) (c := c) (b := m + 2) (Nat.zero_le c) (by omega)
      have hneg : momRange p (c + 1) (d + 1) = -momRange p 0 c := by
        rw [show d + 1 = m + 2 by omega]
        rw [hsplit] at hcons
        exact eq_neg_of_add_eq_zero_right hcons
      rw [hneg, mdot_neg_left, mdot_neg_right, neg_neg]
      exact hprop 0 c hc (by omega) (by omega)
  · intro t ht htj
    unfold rotLabels
    split_ifs with h1 h2
    · refine htr _ (by omega) fun hje => htj ?_
      unfold rotPos
      split_ifs with hj0 <;> omega
    · refine htr 0 (by omega) fun hje => htj ?_
      unfold rotPos
      simp only [← hje, ↓reduceIte]
      omega
    · exact absurd ht (by omega)

/-- **The Ward identity at every gluon, for every number of gluons** (Elvang-Huang p. 17): from the Ward identity at
the last gluon (`ward_last`) and cyclic invariance (`bgAmplitude_rotLabels`). -/
theorem ward_all (m : ℕ) : ∀ j ≤ m + 2, WardIdentity m j := by
  have h0 : WardIdentity m 0 := wardIdentity_of_rotPos m (by omega) (by simpa [rotPos] using ward_last m)
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    exact wardIdentity_of_rotPos m hj (by simpa [rotPos] using ih (by omega))


/-! ### The factorization and the recursion without the Ward hypotheses -/

/-- **Elvang-Huang (3.5) on the pole, with the Ward identities proved** (`ward_all`): the merged amplitude with the
amputated current of the channel is `Σ_h A_L(…, −P^{−h}) A_R(P^h, …)`. -/
theorem residue_factorization' (m : ℕ) (p e : ℕ → Fin 4 → ℂ) {i j : ℕ} (hij : i < j) (hj : j ≤ m + 1)
    (hk : j - i ≤ m) (lP ltP lq ltq : Fin 2 → ℂ) (hP : momRange p i j = nullMom lP ltP)
    (hq1 : angleBr ltq ltP ≠ 0) (hq2 : squareBr lq lP ≠ 0)
    (hnull : ∀ t ≤ m + 2, mdot (p t) (p t) = 0) (hcons : momRange p 0 (m + 2) = 0)
    (htr : ∀ t ≤ m + 2, mdot (e t) (p t) = 0)
    (hother : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) → ¬ (c = i ∧ d = j) →
      mdot (momRange p c d) (momRange p c d) ≠ 0) :
    bgAmplitude (m - (j - i)) (collapse p i j (momRange p i j))
        (collapse e i j (bgVertexSum (bgCurrent p e) p i j)) =
      bgAmplitude (j - i - 1) (leftMom p i j (-momRange p i j)) (leftPol e i j (epsMinus lP (-ltP) lq)) *
          bgAmplitude (m - (j - i)) (collapse p i j (momRange p i j)) (collapse e i j (epsPlus lP ltP ltq)) +
        bgAmplitude (j - i - 1) (leftMom p i j (-momRange p i j)) (leftPol e i j (epsPlus lP (-ltP) ltq)) *
          bgAmplitude (m - (j - i)) (collapse p i j (momRange p i j)) (collapse e i j (epsMinus lP ltP lq)) :=
  residue_factorization m p e hij hj hk lP ltP lq ltq hP hq1 hq2 hnull hcons htr hother
    (ward_all _ _ (by omega)) (ward_all _ _ (by omega))

/-- **The on-shell recursion (3.7) for the colour-ordered Feynman amplitudes, with the Ward identities proved**
(`ward_all`); the large-`z` falloff (3.6) remains the input under which Elvang-Huang state it (p. 36). -/
theorem bgAmplitude_eq_sum_channels' (m : ℕ) (p e : ℂ → ℕ → Fin 4 → ℂ)
    (hp : ∀ t, Differentiable ℂ fun z => p z t) (he : ∀ t, Differentiable ℂ fun z => e z t)
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < x.2 ∧ x.2 ≤ m + 1 ∧ ¬ (x.1 = 0 ∧ x.2 = m + 1))
    (s zI : ℕ × ℕ → ℂ) (hs : ∀ x ∈ C, s x ≠ 0)
    (hlin : ∀ x ∈ C, ∀ z, mdot (momRange (p z) x.1 x.2) (momRange (p z) x.1 x.2) =
      mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2) + z * s x)
    (hP0 : ∀ x ∈ C, mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2) ≠ 0)
    (hzI : ∀ x ∈ C, mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2) + zI x * s x = 0)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, zI x = zI y → x = y)
    (hfix : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) → (c, d) ∉ C → ∀ z,
      mdot (momRange (p z) c d) (momRange (p z) c d) ≠ 0)
    (hinf : LargeZFalloff m p e)
    (lP ltP lq ltq : ℕ × ℕ → Fin 2 → ℂ)
    (hP : ∀ x ∈ C, momRange (p (zI x)) x.1 x.2 = nullMom (lP x) (ltP x))
    (hq1 : ∀ x ∈ C, angleBr (ltq x) (ltP x) ≠ 0) (hq2 : ∀ x ∈ C, squareBr (lq x) (lP x) ≠ 0)
    (hnull : ∀ x ∈ C, ∀ t ≤ m + 2, mdot (p (zI x) t) (p (zI x) t) = 0)
    (hcons : ∀ x ∈ C, momRange (p (zI x)) 0 (m + 2) = 0)
    (htr : ∀ x ∈ C, ∀ t ≤ m + 2, mdot (e (zI x) t) (p (zI x) t) = 0) :
    bgAmplitude m (p 0) (e 0) = ∑ x ∈ C,
      (1 / mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2)) *
        channelTerm m (p (zI x)) (e (zI x)) x.1 x.2 (lP x) (ltP x) (lq x) (ltq x) :=
  bgAmplitude_eq_sum_channels m p e hp he C hC s zI hs hlin hP0 hzI hinj hfix hinf lP ltP lq ltq hP hq1 hq2
    hnull hcons htr fun m' _ j hj => ward_all m' j hj

/-! ### Multilinearity of the amplitude in one polarization -/

/-- Auxiliary statement `bgCurrent_update_out` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma bgCurrent_update_out (p e : ℕ → Fin 4 → ℂ) (j : ℕ) (w : Fin 4 → ℂ) :
    ∀ n a b, b - a ≤ n → a ≤ b → (j < a ∨ b < j) →
      bgCurrent p (Function.update e j w) a b = bgCurrent p e a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab hj
    rcases Nat.lt_or_ge a b with hlt | hge
    · rw [bgCurrent_of_lt p _ hlt, bgCurrent_of_lt p e hlt]
      congr 1
      unfold bgVertexSum
      congr 1
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hc := Finset.mem_Ico.1 hc
        rw [ih (c - a) (by omega) a c le_rfl (by omega) (by omega),
          ih (b - (c + 1)) (by omega) (c + 1) b le_rfl (by omega) (by omega)]
      · refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
        have hc := Finset.mem_Ico.1 hc
        have hd := Finset.mem_Ico.1 hd
        rw [ih (c - a) (by omega) a c le_rfl (by omega) (by omega),
          ih (d - (c + 1)) (by omega) (c + 1) d le_rfl (by omega) (by omega),
          ih (b - (d + 1)) (by omega) (d + 1) b le_rfl (by omega) (by omega)]
    · have : a = b := le_antisymm hab hge
      subst this
      rw [bgCurrent_self, bgCurrent_self, Function.update_of_ne (by omega)]

/-- A map `Fin 4 → ℂ → Fin 4 → ℂ` is additive and homogeneous. -/
def LinMap (f : (Fin 4 → ℂ) → (Fin 4 → ℂ)) : Prop :=
  (∀ u v, f (u + v) = f u + f v) ∧ ∀ (c : ℂ) u, f (c • u) = c • f u

/-- Auxiliary statement `LinMap.add` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.add {f g : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (hg : LinMap g) : LinMap (fun w => f w + g w) :=
  ⟨fun u v => by beta_reduce; rw [hf.1, hg.1]; abel, fun c u => by beta_reduce; rw [hf.2, hg.2, smul_add]⟩

/-- Auxiliary statement `LinMap.sum` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : ∀ i ∈ s, LinMap (f i)) :
    LinMap (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun u v => by simp, fun c u => by simp⟩
  | insert a s ha ih =>
    have := (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

/-- Auxiliary statement `LinMap.smul_const` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.smul_const {f : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (c : ℂ) : LinMap (fun w => c • f w) :=
  ⟨fun u v => by beta_reduce; rw [hf.1, smul_add], fun d u => by beta_reduce; rw [hf.2, smul_comm]⟩

/-- Auxiliary statement `LinMap.const_zero` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.const_zero : LinMap (fun _ => (0 : Fin 4 → ℂ)) := ⟨fun u v => by simp, fun c u => by simp⟩

/-- Auxiliary statement `LinMap.id` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.id : LinMap (fun w : Fin 4 → ℂ => w) := ⟨fun u v => rfl, fun c u => rfl⟩

/-- Auxiliary statement `LinMap.vertex3_left` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.vertex3_left {f : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (pa pb b : Fin 4 → ℂ) :
    LinMap (fun w => SpinorHelicity.vertex3 (f w) pa b pb) := by
  unfold SpinorHelicity.vertex3
  refine ⟨fun u v => ?_, fun c u => ?_⟩ <;> beta_reduce
  · simp only [hf.1, mdot_add_left, add_smul, smul_add]; abel
  · simp only [hf.2, mdot_smul_left, smul_smul, smul_add]; module

/-- Auxiliary statement `LinMap.vertex3_right` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.vertex3_right {f : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (pa pb a : Fin 4 → ℂ) :
    LinMap (fun w => SpinorHelicity.vertex3 a pa (f w) pb) := by
  unfold SpinorHelicity.vertex3
  refine ⟨fun u v => ?_, fun c u => ?_⟩ <;> beta_reduce
  · simp only [hf.1, mdot_add_right, mdot_add_left, add_smul, smul_add]; abel
  · simp only [hf.2, mdot_smul_right, mdot_smul_left, smul_smul, smul_add]; module

/-- Auxiliary statement `LinMap.vertex4_first` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.vertex4_first {f : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (b c : Fin 4 → ℂ) :
    LinMap (fun w => SpinorHelicity.vertex4 (f w) b c) := by
  unfold SpinorHelicity.vertex4
  refine ⟨fun u v => ?_, fun d u => ?_⟩ <;> beta_reduce
  · simp only [hf.1, mdot_add_left, add_smul]
  · simp only [hf.2, mdot_smul_left, smul_smul]

/-- Auxiliary statement `LinMap.vertex4_second` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.vertex4_second {f : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (a c : Fin 4 → ℂ) :
    LinMap (fun w => SpinorHelicity.vertex4 a (f w) c) := by
  unfold SpinorHelicity.vertex4
  refine ⟨fun u v => ?_, fun d u => ?_⟩ <;> beta_reduce
  · simp only [hf.1, smul_add]
  · simp only [hf.2]; rw [smul_comm]

/-- Auxiliary statement `LinMap.vertex4_third` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma LinMap.vertex4_third {f : (Fin 4 → ℂ) → (Fin 4 → ℂ)} (hf : LinMap f) (a b : Fin 4 → ℂ) :
    LinMap (fun w => SpinorHelicity.vertex4 a b (f w)) := by
  unfold SpinorHelicity.vertex4
  refine ⟨fun u v => ?_, fun d u => ?_⟩ <;> beta_reduce
  · simp only [hf.1, mdot_add_right, add_smul]
  · simp only [hf.2, mdot_smul_right, smul_smul]

/-- Auxiliary statement `bgVertexSum_update_lin` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma bgVertexSum_update_lin (p e : ℕ → Fin 4 → ℂ) (j a b : ℕ)
    (hsub : ∀ c d, a ≤ c → c ≤ d → d ≤ b → d - c < b - a → c ≤ j → j ≤ d →
      LinMap (fun w => bgCurrent p (Function.update e j w) c d))
    (hab : a < b) (haj : a ≤ j) (hjb : j ≤ b) :
    LinMap (fun w => bgVertexSum (bgCurrent p (Function.update e j w)) p a b) := by
  unfold bgVertexSum
  refine LinMap.add (LinMap.sum _ fun c hc => ?_) (LinMap.sum _ fun c hc => LinMap.sum _ fun d hd => ?_)
  · have hc := Finset.mem_Ico.1 hc
    by_cases hjc : j ≤ c
    · have h2 : ∀ w, bgCurrent p (Function.update e j w) (c + 1) b = bgCurrent p e (c + 1) b := fun w =>
        bgCurrent_update_out p e j w (b - (c + 1)) (c + 1) b le_rfl (by omega) (Or.inl (by omega))
      have := (hsub a c le_rfl (by omega) (by omega) (by omega) haj hjc).vertex3_left (momRange p a c) (momRange p (c + 1) b)
        (bgCurrent p e (c + 1) b)
      simpa only [h2] using this
    · have h1 : ∀ w, bgCurrent p (Function.update e j w) a c = bgCurrent p e a c := fun w =>
        bgCurrent_update_out p e j w (c - a) a c le_rfl (by omega) (Or.inr (by omega))
      have := (hsub (c + 1) b (by omega) (by omega) le_rfl (by omega) (by omega) hjb).vertex3_right (momRange p a c)
        (momRange p (c + 1) b) (bgCurrent p e a c)
      simpa only [h1] using this
  · have hc := Finset.mem_Ico.1 hc
    have hd := Finset.mem_Ico.1 hd
    by_cases hjc : j ≤ c
    · have h2 : ∀ w, bgCurrent p (Function.update e j w) (c + 1) d = bgCurrent p e (c + 1) d := fun w =>
        bgCurrent_update_out p e j w (d - (c + 1)) (c + 1) d le_rfl (by omega) (Or.inl (by omega))
      have h3 : ∀ w, bgCurrent p (Function.update e j w) (d + 1) b = bgCurrent p e (d + 1) b := fun w =>
        bgCurrent_update_out p e j w (b - (d + 1)) (d + 1) b le_rfl (by omega) (Or.inl (by omega))
      have := (hsub a c le_rfl (by omega) (by omega) (by omega) haj hjc).vertex4_first (bgCurrent p e (c + 1) d) (bgCurrent p e (d + 1) b)
      simpa only [h2, h3] using this
    · by_cases hjd : j ≤ d
      · have h1 : ∀ w, bgCurrent p (Function.update e j w) a c = bgCurrent p e a c := fun w =>
          bgCurrent_update_out p e j w (c - a) a c le_rfl (by omega) (Or.inr (by omega))
        have h3 : ∀ w, bgCurrent p (Function.update e j w) (d + 1) b = bgCurrent p e (d + 1) b := fun w =>
          bgCurrent_update_out p e j w (b - (d + 1)) (d + 1) b le_rfl (by omega) (Or.inl (by omega))
        have := (hsub (c + 1) d (by omega) (by omega) (by omega) (by omega) (by omega) hjd).vertex4_second (bgCurrent p e a c)
          (bgCurrent p e (d + 1) b)
        simpa only [h1, h3] using this
      · have h1 : ∀ w, bgCurrent p (Function.update e j w) a c = bgCurrent p e a c := fun w =>
          bgCurrent_update_out p e j w (c - a) a c le_rfl (by omega) (Or.inr (by omega))
        have h2 : ∀ w, bgCurrent p (Function.update e j w) (c + 1) d = bgCurrent p e (c + 1) d := fun w =>
          bgCurrent_update_out p e j w (d - (c + 1)) (c + 1) d le_rfl (by omega) (Or.inr (by omega))
        have := (hsub (d + 1) b (by omega) (by omega) le_rfl (by omega) (by omega) hjb).vertex4_third (bgCurrent p e a c)
          (bgCurrent p e (c + 1) d)
        simpa only [h1, h2] using this

/-- Auxiliary statement `bgCurrent_update_lin` for the vanishing of tree amplitudes with at most one negative gluon. -/
lemma bgCurrent_update_lin (p e : ℕ → Fin 4 → ℂ) (j : ℕ) :
    ∀ n a b, b - a ≤ n → a ≤ j → j ≤ b →
      LinMap (fun w => bgCurrent p (Function.update e j w) a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn haj hjb
    rcases Nat.lt_or_ge a b with hlt | hge
    · have hrec : (fun w => bgCurrent p (Function.update e j w) a b) = fun w =>
          (1 / mdot (momRange p a b) (momRange p a b)) • bgVertexSum (bgCurrent p (Function.update e j w)) p a b :=
        funext fun w => bgCurrent_of_lt p _ hlt
      rw [hrec]
      refine LinMap.smul_const ?_ _
      unfold bgVertexSum
      refine LinMap.add (LinMap.sum _ fun c hc => ?_) (LinMap.sum _ fun c hc => LinMap.sum _ fun d hd => ?_)
      · have hc := Finset.mem_Ico.1 hc
        by_cases hjc : j ≤ c
        · have h2 : ∀ w, bgCurrent p (Function.update e j w) (c + 1) b = bgCurrent p e (c + 1) b := fun w =>
            bgCurrent_update_out p e j w (b - (c + 1)) (c + 1) b le_rfl (by omega) (Or.inl (by omega))
          have := (ih (c - a) (by omega) a c le_rfl haj hjc).vertex3_left (momRange p a c) (momRange p (c + 1) b)
            (bgCurrent p e (c + 1) b)
          simpa only [h2] using this
        · have h1 : ∀ w, bgCurrent p (Function.update e j w) a c = bgCurrent p e a c := fun w =>
            bgCurrent_update_out p e j w (c - a) a c le_rfl (by omega) (Or.inr (by omega))
          have := (ih (b - (c + 1)) (by omega) (c + 1) b le_rfl (by omega) hjb).vertex3_right (momRange p a c)
            (momRange p (c + 1) b) (bgCurrent p e a c)
          simpa only [h1] using this
      · have hc := Finset.mem_Ico.1 hc
        have hd := Finset.mem_Ico.1 hd
        by_cases hjc : j ≤ c
        · have h2 : ∀ w, bgCurrent p (Function.update e j w) (c + 1) d = bgCurrent p e (c + 1) d := fun w =>
            bgCurrent_update_out p e j w (d - (c + 1)) (c + 1) d le_rfl (by omega) (Or.inl (by omega))
          have h3 : ∀ w, bgCurrent p (Function.update e j w) (d + 1) b = bgCurrent p e (d + 1) b := fun w =>
            bgCurrent_update_out p e j w (b - (d + 1)) (d + 1) b le_rfl (by omega) (Or.inl (by omega))
          have := (ih (c - a) (by omega) a c le_rfl haj hjc).vertex4_first (bgCurrent p e (c + 1) d) (bgCurrent p e (d + 1) b)
          simpa only [h2, h3] using this
        · by_cases hjd : j ≤ d
          · have h1 : ∀ w, bgCurrent p (Function.update e j w) a c = bgCurrent p e a c := fun w =>
              bgCurrent_update_out p e j w (c - a) a c le_rfl (by omega) (Or.inr (by omega))
            have h3 : ∀ w, bgCurrent p (Function.update e j w) (d + 1) b = bgCurrent p e (d + 1) b := fun w =>
              bgCurrent_update_out p e j w (b - (d + 1)) (d + 1) b le_rfl (by omega) (Or.inl (by omega))
            have := (ih (d - (c + 1)) (by omega) (c + 1) d le_rfl (by omega) hjd).vertex4_second (bgCurrent p e a c)
              (bgCurrent p e (d + 1) b)
            simpa only [h1, h3] using this
          · have h1 : ∀ w, bgCurrent p (Function.update e j w) a c = bgCurrent p e a c := fun w =>
              bgCurrent_update_out p e j w (c - a) a c le_rfl (by omega) (Or.inr (by omega))
            have h2 : ∀ w, bgCurrent p (Function.update e j w) (c + 1) d = bgCurrent p e (c + 1) d := fun w =>
              bgCurrent_update_out p e j w (d - (c + 1)) (c + 1) d le_rfl (by omega) (Or.inr (by omega))
            have := (ih (b - (d + 1)) (by omega) (d + 1) b le_rfl (by omega) hjb).vertex4_third (bgCurrent p e a c)
              (bgCurrent p e (c + 1) d)
            simpa only [h1, h2] using this
    · have : a = b := le_antisymm (by omega) hge
      subst this
      have : j = a := by omega
      subst this
      have h : (fun w => bgCurrent p (Function.update e j w) j j) = fun w => w :=
        funext fun w => by rw [bgCurrent_self, Function.update_self]
      rw [h]; exact LinMap.id

/-- The amplitude is additive and homogeneous in the polarization of any one leg. -/
lemma bgAmplitude_update_lin (m : ℕ) (p e : ℕ → Fin 4 → ℂ) {j : ℕ} (hj : j ≤ m + 2) :
    (∀ u v, bgAmplitude m p (Function.update e j (u + v)) =
        bgAmplitude m p (Function.update e j u) + bgAmplitude m p (Function.update e j v)) ∧
    ∀ (c : ℂ) u, bgAmplitude m p (Function.update e j (c • u)) = c * bgAmplitude m p (Function.update e j u) := by
  by_cases hjl : j = m + 2
  · subst hjl
    have hV : ∀ w, bgVertexSum (bgCurrent p (Function.update e (m + 2) w)) p 0 (m + 1) =
        bgVertexSum (bgCurrent p e) p 0 (m + 1) := fun w => by
      refine bgVertexSum_congr p 0 (m + 1) fun c d _ hcd hdb _ => ?_
      exact bgCurrent_update_out p e (m + 2) w (d - c) c d le_rfl hcd (Or.inr (by omega))
    refine ⟨fun u v => ?_, fun c u => ?_⟩
    · simp only [bgAmplitude, hV, Function.update_self, mdot_add_left]
    · simp only [bgAmplitude, hV, Function.update_self, mdot_smul_left]
  · have hjm : j ≤ m + 1 := by omega
    have hlin : LinMap (fun w => bgVertexSum (bgCurrent p (Function.update e j w)) p 0 (m + 1)) :=
      bgVertexSum_update_lin p e j 0 (m + 1)
        (fun c d _ hcd hdb _ hcj hjd => bgCurrent_update_lin p e j (d - c) c d le_rfl hcj hjd)
        (by omega) (by omega) hjm
    refine ⟨fun u v => ?_, fun c u => ?_⟩
    · simp only [bgAmplitude, Function.update_of_ne (Ne.symm hjl) , hlin.1, mdot_add_right]
    · simp only [bgAmplitude, Function.update_of_ne (Ne.symm hjl), hlin.2, mdot_smul_right]

/-- **Gauge invariance**: adding a multiple of the momentum to the polarization of a leg does not change the amplitude
(from the Ward identity). -/
theorem bgAmplitude_update_add_mom (m : ℕ) (p e : ℕ → Fin 4 → ℂ) {j : ℕ} (hj : j ≤ m + 2)
    (hnull : ∀ t ≤ m + 2, mdot (p t) (p t) = 0) (hcons : momRange p 0 (m + 2) = 0)
    (hprop : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange p c d) (momRange p c d) ≠ 0)
    (htr : ∀ t ≤ m + 2, t ≠ j → mdot (e t) (p t) = 0) (c : ℂ) :
    bgAmplitude m p (Function.update e j (e j + c • p j)) = bgAmplitude m p e := by
  have h := bgAmplitude_update_lin m p e hj
  have hw : bgAmplitude m p (Function.update e j (p j)) = 0 := ward_all m j hj p e hnull hcons hprop htr
  have : bgAmplitude m p (Function.update e j (e j)) = bgAmplitude m p e := by
    rw [Function.update_eq_self]
  rw [h.1, h.2, hw, this]; ring

/-! ### The recursion with generic reference spinors

Elvang-Huang state the recursion (3.7) for the polarizations `ε_±(p̂_t(z); q_t)` of the shifted momenta with fixed,
generic reference spinors. With them the shifted polarizations have poles in `z` (from `[q î]` and `⟨q ĵ⟩`), so the
entire families of `bgAmplitude_eq_sum_channels'` do not cover them. The amplitude does not see the references off
finitely many `z` (the Ward identity), so it agrees there with the amplitude in the gauge `|q_i] = |j]`,
`⟨q_j| = ⟨i|`, which is entire; the residues at the poles agree, and the recursion holds with the channel terms in the
original references (`bgAmplitude_eq_sum_channels_refs`). -/

section Refs

open Filter Topology

/-- **Gauge-equivalent polarizations give the same amplitude**: if each polarization differs from a transverse one by a
multiple of its momentum, and the two agree beyond the last gluon, the amplitudes agree, for conserved null momenta
and nonvanishing channel propagators (`bgAmplitude_update_add_mom`, one gluon at a time). -/
theorem bgAmplitude_eq_of_gauge (m : ℕ) (p e e' : ℕ → Fin 4 → ℂ)
    (hnull : ∀ t ≤ m + 2, mdot (p t) (p t) = 0) (hcons : momRange p 0 (m + 2) = 0)
    (hprop : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange p c d) (momRange p c d) ≠ 0)
    (htr' : ∀ t ≤ m + 2, mdot (e' t) (p t) = 0)
    (hg : ∀ t, ∃ c : ℂ, e t = e' t + c • p t) (hout : ∀ t, m + 2 < t → e t = e' t) :
    bgAmplitude m p e = bgAmplitude m p e' := by
  classical
  choose c hc using hg
  have htr : ∀ t ≤ m + 2, mdot (e t) (p t) = 0 := fun t ht => by
    rw [hc t, mdot_add_left, htr' t ht, mdot_smul_left, hnull t ht]; ring
  set E : ℕ → ℕ → Fin 4 → ℂ := fun k t => if t < k then e t else e' t with hE
  have hstep : ∀ k ≤ m + 2, bgAmplitude m p (E (k + 1)) = bgAmplitude m p (E k) := by
    intro k hk
    have hupd : E (k + 1) = Function.update (E k) k (E k k + c k • p k) := by
      funext t
      by_cases htk : t = k
      · subst htk
        simp only [hE, Function.update_self, lt_add_one, if_true, lt_irrefl, if_false]
        exact hc t
      · rw [Function.update_of_ne htk]
        simp only [hE]
        by_cases hlt : t < k
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
    have key := bgAmplitude_update_add_mom m p (E k) hk hnull hcons hprop (fun t ht _ => by
      simp only [hE]
      split_ifs
      · exact htr t ht
      · exact htr' t ht) (c k)
    rw [hupd, key]
  have hall : ∀ k ≤ m + 3, bgAmplitude m p (E k) = bgAmplitude m p e' := by
    intro k
    induction k with
    | zero =>
      intro _
      congr 1
    | succ k ih => intro hk; rw [hstep k (by omega), ih (by omega)]
  have hEe : E (m + 3) = e := by
    funext t
    simp only [hE]
    split_ifs with h
    · rfl
    · exact (hout t (by omega)).symm
  rw [← hEe]
  exact hall (m + 3) le_rfl

/-- **The recursion for polarizations that agree with an entire family off finitely many points**: if the amplitude of
`e` agrees with the amplitude of an entire family `e'` at `z = 0` and for all but finitely many `z`, and `e` is
continuous at the poles, then `e` satisfies the recursion (3.7) with its own channel terms. The residues of the two
amplitudes at each pole are the same limit, and each is the channel term of its family (`residue_factorization'`). -/
theorem bgAmplitude_eq_sum_channels_of_eventuallyEq (m : ℕ) (p e e' : ℂ → ℕ → Fin 4 → ℂ)
    (hp : ∀ t, Differentiable ℂ fun z => p z t) (he' : ∀ t, Differentiable ℂ fun z => e' z t)
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < x.2 ∧ x.2 ≤ m + 1 ∧ ¬ (x.1 = 0 ∧ x.2 = m + 1))
    (s zI : ℕ × ℕ → ℂ) (hs : ∀ x ∈ C, s x ≠ 0)
    (hlin : ∀ x ∈ C, ∀ z, mdot (momRange (p z) x.1 x.2) (momRange (p z) x.1 x.2) =
      mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2) + z * s x)
    (hP0 : ∀ x ∈ C, mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2) ≠ 0)
    (hzI : ∀ x ∈ C, mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2) + zI x * s x = 0)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, zI x = zI y → x = y)
    (hfix : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) → (c, d) ∉ C → ∀ z,
      mdot (momRange (p z) c d) (momRange (p z) c d) ≠ 0)
    (hinf : LargeZFalloff m p e)
    (lP ltP lq ltq : ℕ × ℕ → Fin 2 → ℂ)
    (hP : ∀ x ∈ C, momRange (p (zI x)) x.1 x.2 = nullMom (lP x) (ltP x))
    (hq1 : ∀ x ∈ C, angleBr (ltq x) (ltP x) ≠ 0) (hq2 : ∀ x ∈ C, squareBr (lq x) (lP x) ≠ 0)
    (hnull : ∀ x ∈ C, ∀ t ≤ m + 2, mdot (p (zI x) t) (p (zI x) t) = 0)
    (hcons : ∀ x ∈ C, momRange (p (zI x)) 0 (m + 2) = 0)
    (htr : ∀ x ∈ C, ∀ t ≤ m + 2, mdot (e (zI x) t) (p (zI x) t) = 0)
    (htr' : ∀ x ∈ C, ∀ t ≤ m + 2, mdot (e' (zI x) t) (p (zI x) t) = 0)
    (hec : ∀ x ∈ C, ∀ t, ContinuousAt (fun z => e z t) (zI x))
    (heq : ∀ᶠ z in cofinite, bgAmplitude m (p z) (e z) = bgAmplitude m (p z) (e' z))
    (heq0 : bgAmplitude m (p 0) (e 0) = bgAmplitude m (p 0) (e' 0)) :
    bgAmplitude m (p 0) (e 0) = ∑ x ∈ C,
      (1 / mdot (momRange (p 0) x.1 x.2) (momRange (p 0) x.1 x.2)) *
        channelTerm m (p (zI x)) (e (zI x)) x.1 x.2 (lP x) (ltP x) (lq x) (ltq x) := by
  have hinf' : LargeZFalloff m p e' := by
    unfold LargeZFalloff at hinf ⊢
    exact hinf.congr' (heq.filter_mono cocompact_le_cofinite)
  rw [heq0, bgAmplitude_eq_sum_channels' m p e' hp he' C hC s zI hs hlin hP0 hzI hinj hfix hinf' lP ltP lq ltq
    hP hq1 hq2 hnull hcons htr']
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  obtain ⟨h1, h2, h3⟩ := hC x hx
  have hpole : ∀ z, mdot (momRange (p z) x.1 x.2) (momRange (p z) x.1 x.2) = s x * (z - zI x) := by
    intro z
    rw [hlin x hx z]
    linear_combination hzI x hx
  have hother : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) → ¬ (c = x.1 ∧ d = x.2) →
      mdot (momRange (p (zI x)) c d) (momRange (p (zI x)) c d) ≠ 0 := by
    intro c d k1 k2 k3 k4
    by_cases hcd : (c, d) ∈ C
    · have hl := hlin (c, d) hcd (zI x)
      have h0 := hzI (c, d) hcd
      dsimp only at hl h0
      have hne : zI (c, d) ≠ zI x := fun h => k4 (by
        obtain rfl := hinj _ hcd x hx h
        exact ⟨rfl, rfl⟩)
      rw [hl, show mdot (momRange (p 0) c d) (momRange (p 0) c d) + zI x * s (c, d) =
          s (c, d) * (zI x - zI (c, d)) by linear_combination h0]
      exact mul_ne_zero (hs _ hcd) (sub_ne_zero.2 (Ne.symm hne))
    · exact hfix c d k1 k2 k3 hcd (zI x)
  have hev : ∀ᶠ z in 𝓝[≠] (zI x), bgAmplitude m (p z) (e z) = bgAmplitude m (p z) (e' z) := by
    have hfin : {z | ¬ bgAmplitude m (p z) (e z) = bgAmplitude m (p z) (e' z)}.Finite :=
      Filter.eventually_cofinite.1 heq
    have hcl : ({z | ¬ bgAmplitude m (p z) (e z) = bgAmplitude m (p z) (e' z)} \ {zI x})ᶜ ∈ 𝓝 (zI x) :=
      (hfin.subset fun z hz => hz.1).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hcl, self_mem_nhdsWithin] with z hz hz'
    by_contra hne
    exact hz (Set.mem_diff_of_mem hne hz')
  have hT := tendsto_residue_channel m p e h1 h2 (by omega) (hs x hx)
    (fun t => (hp t).continuous.continuousAt) (hec x hx) hpole hother
  have hT' := tendsto_residue_channel m p e' h1 h2 (by omega) (hs x hx)
    (fun t => (hp t).continuous.continuousAt) (fun t => (he' t).continuous.continuousAt) hpole hother
  have hT2 := hT.congr' (f₂ := fun z => (z - zI x) * bgAmplitude m (p z) (e' z))
    (hev.mono fun z hz => by simp only [hz])
  have huniq := tendsto_nhds_unique hT2 hT'
  rw [div_left_inj' (hs x hx)] at huniq
  have hfac := residue_factorization' m (p (zI x)) (e (zI x)) h1 h2 (by omega) (lP x) (ltP x) (lq x) (ltq x)
    (hP x hx) (hq1 x hx) (hq2 x hx) (hnull x hx) (hcons x hx) (htr x hx) hother
  have hfac' := residue_factorization' m (p (zI x)) (e' (zI x)) h1 h2 (by omega) (lP x) (ltP x) (lq x) (ltq x)
    (hP x hx) (hq1 x hx) (hq2 x hx) (hnull x hx) (hcons x hx) (htr' x hx) hother
  unfold channelTerm
  rw [← hfac, ← hfac', huniq]

/-- The square spinors under the BCFW `[i, j⟩` shift (Elvang-Huang (3.8)): `|î] = |i] + z|j]`, the others fixed. -/
def bcfwL (l : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) : ℕ → Fin 2 → ℂ := fun t =>
  if t = i then l i + z • l j else l t

/-- The angle spinors under the BCFW `[i, j⟩` shift (Elvang-Huang (3.8)): `|ĵ⟩ = |j⟩ − z|i⟩`, the others fixed. -/
def bcfwLt (lt : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) : ℕ → Fin 2 → ℂ := fun t =>
  if t = j then lt j - z • lt i else lt t

/-- The shifted momenta `p̂_t(z) = |t̂]⟨t̂|` of the BCFW `[i, j⟩` shift. -/
def bcfwMom (l lt : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) : ℕ → Fin 4 → ℂ := fun t =>
  nullMom (bcfwL l i j z t) (bcfwLt lt i j z t)

/-- The polarizations `ε_±(p̂_t(z); q_t)` of the shifted momenta with fixed reference spinors: `ε₋` with `|q_t]`
(`qS t`) for the negative gluons (`neg t`), `ε₊` with `⟨q_t|` (`qA t`) for the positive ones. -/
def bcfwPol (neg : ℕ → Prop) [DecidablePred neg] (l lt qS qA : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) :
    ℕ → Fin 4 → ℂ := fun t =>
  if neg t then epsMinus (bcfwL l i j z t) (bcfwLt lt i j z t) (qS t)
  else epsPlus (bcfwL l i j z t) (bcfwLt lt i j z t) (qA t)

/-- The shifted square spinors are affine in `z`. -/
lemma bcfwL_eq (l : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) (t : ℕ) :
    bcfwL l i j z t = l t + z • (if t = i then l j else 0) := by
  simp only [bcfwL]
  split_ifs with h
  · subst h; rfl
  · simp

/-- The shifted angle spinors are affine in `z`. -/
lemma bcfwLt_eq (lt : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) (t : ℕ) :
    bcfwLt lt i j z t = lt t - z • (if t = j then lt i else 0) := by
  simp only [bcfwLt]
  split_ifs with h
  · subst h; rfl
  · simp

/-- `|a + z b]⟨c| = |a]⟨c| + z |b]⟨c|`. -/
lemma nullMom_add_smul_fst (a b c : Fin 2 → ℂ) (z : ℂ) :
    nullMom (a + z • b) c = nullMom a c + z • nullMom b c := by
  funext μ
  fin_cases μ <;> simp [nullMom, momOf, vecMulVec_apply] <;> ring

/-- `|a]⟨c − z d| = |a]⟨c| − z |a]⟨d|`. -/
lemma nullMom_sub_smul_snd (a c d : Fin 2 → ℂ) (z : ℂ) :
    nullMom a (c - z • d) = nullMom a c - z • nullMom a d := by
  funext μ
  fin_cases μ <;> simp [nullMom, momOf, vecMulVec_apply] <;> ring

/-- The shifted momenta: `p̂_i = p_i + z |j]⟨i|`, `p̂_j = p_j − z |j]⟨i|`, the others fixed. -/
lemma bcfwMom_eq (l lt : ℕ → Fin 2 → ℂ) {i j : ℕ} (hij : i ≠ j) (z : ℂ) (t : ℕ) :
    bcfwMom l lt i j z t = nullMom (l t) (lt t) +
      z • ((if t = i then nullMom (l j) (lt i) else 0) - (if t = j then nullMom (l j) (lt i) else 0)) := by
  simp only [bcfwMom, bcfwL_eq, bcfwLt_eq]
  by_cases h1 : t = i
  · subst h1
    simp only [eq_self_iff_true, if_true, if_neg hij, sub_zero, smul_zero, nullMom_add_smul_fst]
  · by_cases h2 : t = j
    · subst h2
      simp only [eq_self_iff_true, if_true, if_neg h1, smul_zero, add_zero, nullMom_sub_smul_snd]
      simp only [zero_sub, smul_neg, sub_eq_add_neg, zero_add]
    · simp only [if_neg h1, if_neg h2, smul_zero, add_zero, sub_zero, sub_self]

/-- **The shift preserves momentum conservation**: the total momentum of the shifted gluons `0, …, N` is unchanged. -/
lemma momRange_bcfwMom (l lt : ℕ → Fin 2 → ℂ) {i j N : ℕ} (hij : i ≠ j) (hi : i ≤ N) (hj : j ≤ N) (z : ℂ) :
    momRange (bcfwMom l lt i j z) 0 N = momRange (fun t => nullMom (l t) (lt t)) 0 N := by
  simp only [momRange, bcfwMom_eq l lt hij z, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_Ico]
  simp [Nat.lt_add_one_iff.2 hi, Nat.lt_add_one_iff.2 hj]

/-- `[q, a + z b] = [q a] + z [q b]`. -/
lemma squareBr_add_smul (q a b : Fin 2 → ℂ) (z : ℂ) :
    squareBr q (a + z • b) = squareBr q a + z * squareBr q b := by
  simp only [squareBr_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `⟨q, c − z d⟩ = ⟨q c⟩ + z (−⟨q d⟩)`. -/
lemma angleBr_sub_smul (q c d : Fin 2 → ℂ) (z : ℂ) :
    angleBr q (c - z • d) = angleBr q c + z * -angleBr q d := by
  simp only [angleBr_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `ε₋` on affine spinors: a scalar `√2/(α + zβ)` times an affine vector. -/
lemma epsMinus_affine (a b c d q : Fin 2 → ℂ) (z : ℂ) :
    epsMinus (a + z • b) (c - z • d) q =
      (((Real.sqrt 2 : ℝ) : ℂ) / (squareBr q a + z * squareBr q b)) •
        (momOf (vecMulVec q c) + z • -momOf (vecMulVec q d)) := by
  rw [epsMinus, momOf_smul, squareBr_add_smul]
  congr 1
  funext μ
  fin_cases μ <;> simp [momOf, vecMulVec_apply] <;> ring

/-- `ε₊` on affine spinors: a scalar `√2/(α + zβ)` times an affine vector. -/
lemma epsPlus_affine (a b c d q : Fin 2 → ℂ) (z : ℂ) :
    epsPlus (a + z • b) (c - z • d) q =
      (((Real.sqrt 2 : ℝ) : ℂ) / (angleBr q c + z * -angleBr q d)) •
        (momOf (vecMulVec a q) + z • momOf (vecMulVec b q)) := by
  rw [epsPlus, momOf_smul, angleBr_sub_smul]
  congr 1
  funext μ
  fin_cases μ <;> simp [momOf, vecMulVec_apply] <;> ring

/-- The shifted polarizations in the form `(√2/(α + zβ)) • (A + z B)`. -/
lemma bcfwPol_eq (neg : ℕ → Prop) [DecidablePred neg] (l lt qS qA : ℕ → Fin 2 → ℂ) (i j : ℕ) (z : ℂ) (t : ℕ) :
    bcfwPol neg l lt qS qA i j z t =
      if neg t then
        (((Real.sqrt 2 : ℝ) : ℂ) / (squareBr (qS t) (l t) + z * squareBr (qS t) (if t = i then l j else 0))) •
          (momOf (vecMulVec (qS t) (lt t)) + z • -momOf (vecMulVec (qS t) (if t = j then lt i else 0)))
      else
        (((Real.sqrt 2 : ℝ) : ℂ) / (angleBr (qA t) (lt t) + z * -angleBr (qA t) (if t = j then lt i else 0))) •
          (momOf (vecMulVec (l t) (qA t)) + z • momOf (vecMulVec (if t = i then l j else 0) (qA t))) := by
  simp only [bcfwPol, bcfwL_eq, bcfwLt_eq, epsMinus_affine, epsPlus_affine]

/-- `z ↦ (k/(α + zβ)) • (A + z B)` is differentiable where `α + zβ ≠ 0`. -/
lemma differentiableAt_div_affine_smul (k α β : ℂ) (A B : Fin 4 → ℂ) {z₀ : ℂ} (h : α + z₀ * β ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => (k / (α + z * β)) • (A + z • B)) z₀ := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => k / (α + z * β)) z₀ := by
    refine (differentiableAt_const k).div ?_ h
    fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => A + z • B) z₀ := by fun_prop
  exact h1.smul h2

/-- `z ↦ (k/(α + z·0)) • (A + z B)` is entire. -/
lemma differentiable_div_const_smul (k α : ℂ) (A B : Fin 4 → ℂ) :
    Differentiable ℂ (fun z : ℂ => (k / (α + z * 0)) • (A + z • B)) := by
  simp only [mul_zero, add_zero]
  fun_prop

/-- **The on-shell recursion (3.7) with generic reference spinors** (Elvang-Huang (3.6)–(3.8)): under the BCFW
`[i, j⟩` shift `|î] = |i] + z|j]`, `|ĵ⟩ = |j⟩ − z|i⟩` (3.8) of conserved spinor kinematics, for any helicities `neg`
and polarizations `ε_±(p̂_t(z); q_t)` with fixed reference spinors that have no pole at `z = 0` or at the poles `z_I`,
with simple distinct poles (3.2)–(3.3) and the large-`z` falloff (3.6), the amplitude is
`A_n = Σ_I (1/P_I²) Σ_h Â_L(z_I) Â_R(z_I)`. `hgen` (`[j i] ≠ 0` for a negative `i`, `⟨i j⟩ ≠ 0` for a positive `j`) is
the genericity of the momenta used for the gauge `|q_i] = |j]`, `⟨q_j| = ⟨i|`, in which the polarizations are
entire. -/
theorem bgAmplitude_eq_sum_channels_refs (m : ℕ) (neg : ℕ → Prop) [DecidablePred neg]
    (l lt qS qA : ℕ → Fin 2 → ℂ) {i j : ℕ} (hij : i ≠ j) (hi : i ≤ m + 2) (hj : j ≤ m + 2)
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < x.2 ∧ x.2 ≤ m + 1 ∧ ¬ (x.1 = 0 ∧ x.2 = m + 1))
    (s zI : ℕ × ℕ → ℂ) (hs : ∀ x ∈ C, s x ≠ 0)
    (hlin : ∀ x ∈ C, ∀ z, mdot (momRange (bcfwMom l lt i j z) x.1 x.2) (momRange (bcfwMom l lt i j z) x.1 x.2) =
      mdot (momRange (bcfwMom l lt i j 0) x.1 x.2) (momRange (bcfwMom l lt i j 0) x.1 x.2) + z * s x)
    (hP0 : ∀ x ∈ C, mdot (momRange (bcfwMom l lt i j 0) x.1 x.2) (momRange (bcfwMom l lt i j 0) x.1 x.2) ≠ 0)
    (hzI : ∀ x ∈ C,
      mdot (momRange (bcfwMom l lt i j 0) x.1 x.2) (momRange (bcfwMom l lt i j 0) x.1 x.2) + zI x * s x = 0)
    (hinj : ∀ x ∈ C, ∀ y ∈ C, zI x = zI y → x = y)
    (hfix : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) → (c, d) ∉ C → ∀ z,
      mdot (momRange (bcfwMom l lt i j z) c d) (momRange (bcfwMom l lt i j z) c d) ≠ 0)
    (hinf : LargeZFalloff m (bcfwMom l lt i j) (bcfwPol neg l lt qS qA i j))
    (lP ltP lq ltq : ℕ × ℕ → Fin 2 → ℂ)
    (hP : ∀ x ∈ C, momRange (bcfwMom l lt i j (zI x)) x.1 x.2 = nullMom (lP x) (ltP x))
    (hq1 : ∀ x ∈ C, angleBr (ltq x) (ltP x) ≠ 0) (hq2 : ∀ x ∈ C, squareBr (lq x) (lP x) ≠ 0)
    (hcons : momRange (bcfwMom l lt i j 0) 0 (m + 2) = 0)
    (hS : ∀ t ≤ m + 2, neg t → squareBr (qS t) (l t) ≠ 0 ∧ ∀ x ∈ C, squareBr (qS t) (bcfwL l i j (zI x) t) ≠ 0)
    (hA : ∀ t ≤ m + 2, ¬ neg t → angleBr (qA t) (lt t) ≠ 0 ∧ ∀ x ∈ C, angleBr (qA t) (bcfwLt lt i j (zI x) t) ≠ 0)
    (hgen : (neg i → squareBr (l j) (l i) ≠ 0) ∧ (¬ neg j → angleBr (lt i) (lt j) ≠ 0)) :
    bgAmplitude m (bcfwMom l lt i j 0) (bcfwPol neg l lt qS qA i j 0) = ∑ x ∈ C,
      (1 / mdot (momRange (bcfwMom l lt i j 0) x.1 x.2) (momRange (bcfwMom l lt i j 0) x.1 x.2)) *
        channelTerm m (bcfwMom l lt i j (zI x)) (bcfwPol neg l lt qS qA i j (zI x)) x.1 x.2
          (lP x) (ltP x) (lq x) (ltq x) := by
  classical
  set qS' : ℕ → Fin 2 → ℂ := fun t => if t = i then l j else qS t with hqS'
  set qA' : ℕ → Fin 2 → ℂ := fun t => if t = j then lt i else qA t with hqA'
  -- the shifted kinematics
  have hp : ∀ t, Differentiable ℂ fun z => bcfwMom l lt i j z t := by
    intro t
    simp only [bcfwMom_eq l lt hij]
    fun_prop
  have hnullP : ∀ z t, mdot (bcfwMom l lt i j z t) (bcfwMom l lt i j z t) = 0 := fun z t =>
    mdot_nullMom_self _ _
  have hconsP : ∀ z, momRange (bcfwMom l lt i j z) 0 (m + 2) = 0 := fun z => by
    rw [momRange_bcfwMom l lt hij hi hj z, ← momRange_bcfwMom l lt hij hi hj 0]
    exact hcons
  have htrP : ∀ (q q' : ℕ → Fin 2 → ℂ) z t, mdot (bcfwPol neg l lt q q' i j z t) (bcfwMom l lt i j z t) = 0 := by
    intro q q' z t
    simp only [bcfwPol, bcfwMom]
    split_ifs
    · rw [mdot_comm]; exact mdot_epsMinus _ _ _
    · rw [mdot_comm]; exact mdot_epsPlus _ _ _
  have hbr : ∀ z, squareBr (qS i) (bcfwL l i j z i) = squareBr (qS i) (l i) + z * squareBr (qS i) (l j) := by
    intro z; simp only [bcfwL, eq_self_iff_true, if_true, squareBr_add_smul]
  have hbrj : ∀ z, angleBr (qA j) (bcfwLt lt i j z j) = angleBr (qA j) (lt j) + z * -angleBr (qA j) (lt i) := by
    intro z; simp only [bcfwLt, eq_self_iff_true, if_true, angleBr_sub_smul]
  -- the gauge `|q_i] = |j]`, `⟨q_j| = ⟨i|` is entire
  have he' : ∀ t, Differentiable ℂ fun z => bcfwPol neg l lt qS' qA' i j z t := by
    intro t
    by_cases hn : neg t
    · have hβ : squareBr (qS' t) (if t = i then l j else 0) = 0 := by
        by_cases h : t = i
        · simp only [hqS', h, eq_self_iff_true, if_true]; rw [squareBr_eq]; ring
        · simp only [h, if_false]; rw [squareBr_eq]; simp
      simp only [bcfwPol_eq, hn, if_true, hβ]
      exact differentiable_div_const_smul _ _ _ _
    · have hβ : -angleBr (qA' t) (if t = j then lt i else 0) = 0 := by
        by_cases h : t = j
        · simp only [hqA', h, eq_self_iff_true, if_true]; rw [angleBr_eq]; ring
        · simp only [h, if_false]; rw [angleBr_eq]; simp
      simp only [bcfwPol_eq, hn, if_false, hβ]
      exact differentiable_div_const_smul _ _ _ _
  -- the original references are continuous at the poles
  have hec : ∀ x ∈ C, ∀ t, ContinuousAt (fun z => bcfwPol neg l lt qS qA i j z t) (zI x) := by
    intro x hx t
    by_cases ht : t ≤ m + 2
    · refine DifferentiableAt.continuousAt (𝕜 := ℂ) ?_
      by_cases hn : neg t
      · simp only [bcfwPol_eq, hn, if_true]
        apply differentiableAt_div_affine_smul
        have h := (hS t ht hn).2 x hx
        rwa [bcfwL_eq, squareBr_add_smul] at h
      · simp only [bcfwPol_eq, hn, if_false]
        apply differentiableAt_div_affine_smul
        have h := (hA t ht hn).2 x hx
        rwa [bcfwLt_eq, angleBr_sub_smul] at h
    · have hti : t ≠ i := by omega
      have htj : t ≠ j := by omega
      have hc : (fun z => bcfwPol neg l lt qS qA i j z t) = fun _ => bcfwPol neg l lt qS qA i j 0 t := by
        funext z
        simp [bcfwPol, bcfwL, bcfwLt, hti, htj]
      rw [hc]
      exact continuousAt_const
  -- off the poles and the zeros of `[q_i î]`, `⟨q_j ĵ⟩`, the two gauges give the same amplitude
  have hprop_z : ∀ z, z ∉ C.image zI → ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange (bcfwMom l lt i j z) c d) (momRange (bcfwMom l lt i j z) c d) ≠ 0 := by
    intro z hz c d k1 k2 k3
    by_cases hcd : (c, d) ∈ C
    · have hl := hlin (c, d) hcd z
      have h0 := hzI (c, d) hcd
      dsimp only at hl h0
      have hne : z ≠ zI (c, d) := fun h => hz (by rw [h]; exact Finset.mem_image_of_mem zI hcd)
      rw [hl, show mdot (momRange (bcfwMom l lt i j 0) c d) (momRange (bcfwMom l lt i j 0) c d) + z * s (c, d) =
          s (c, d) * (z - zI (c, d)) by linear_combination h0]
      exact mul_ne_zero (hs _ hcd) (sub_ne_zero.2 hne)
    · exact hfix c d k1 k2 k3 hcd z
  have hpt : ∀ z, z ∉ C.image zI → (neg i → squareBr (qS i) (bcfwL l i j z i) ≠ 0) →
      (¬ neg j → angleBr (qA j) (bcfwLt lt i j z j) ≠ 0) →
      bgAmplitude m (bcfwMom l lt i j z) (bcfwPol neg l lt qS qA i j z) =
        bgAmplitude m (bcfwMom l lt i j z) (bcfwPol neg l lt qS' qA' i j z) := by
    intro z hz hbi hbj
    refine bgAmplitude_eq_of_gauge m _ _ _ (fun t _ => hnullP z t) (hconsP z) (hprop_z z hz)
      (fun t _ => htrP _ _ z t) (fun t => ?_) (fun t ht => ?_)
    · by_cases hti : t = i
      · rw [hti]
        by_cases hn : neg i
        · have h1 : squareBr (l j) (bcfwL l i j z i) ≠ 0 := by
            simp only [bcfwL, eq_self_iff_true, if_true, squareBr_add_smul]
            rw [show squareBr (l j) (l j) = 0 by rw [squareBr_eq]; ring, mul_zero, add_zero]
            exact hgen.1 hn
          have hc := epsMinus_sub_epsMinus (bcfwL l i j z i) (bcfwLt lt i j z i) (l j) (qS i) h1 (hbi hn)
          refine ⟨-((Real.sqrt 2 : ℝ) : ℂ) * squareBr (l j) (qS i) /
            (squareBr (l j) (bcfwL l i j z i) * squareBr (qS i) (bcfwL l i j z i)), ?_⟩
          simp only [bcfwPol, bcfwMom, hn, if_true, hqS', eq_self_iff_true]
          exact sub_eq_iff_eq_add'.1 hc
        · refine ⟨0, ?_⟩
          simp [bcfwPol, hn, hqA', hij]
      · by_cases htj : t = j
        · rw [htj]
          by_cases hn : neg j
          · refine ⟨0, ?_⟩
            simp [bcfwPol, hn, hqS', Ne.symm hij]
          · have h1 : angleBr (lt i) (bcfwLt lt i j z j) ≠ 0 := by
              simp only [bcfwLt, eq_self_iff_true, if_true, angleBr_sub_smul]
              rw [show angleBr (lt i) (lt i) = 0 by rw [angleBr_eq]; ring, neg_zero, mul_zero, add_zero]
              exact hgen.2 hn
            have hc := epsPlus_sub_epsPlus (bcfwL l i j z j) (bcfwLt lt i j z j) (lt i) (qA j) h1 (hbj hn)
            refine ⟨-((Real.sqrt 2 : ℝ) : ℂ) * angleBr (lt i) (qA j) /
              (angleBr (lt i) (bcfwLt lt i j z j) * angleBr (qA j) (bcfwLt lt i j z j)), ?_⟩
            simp only [bcfwPol, bcfwMom, hn, if_false, hqA', eq_self_iff_true, if_true]
            exact sub_eq_iff_eq_add'.1 hc
        · refine ⟨0, ?_⟩
          simp [bcfwPol, hqS', hqA', hti, htj]
    · have hti : t ≠ i := by omega
      have htj : t ≠ j := by omega
      simp [bcfwPol, hqS', hqA', hti, htj]
  have h0 : (0 : ℂ) ∉ C.image zI := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
    have := hzI x hx
    rw [hx0, zero_mul, add_zero] at this
    exact hP0 x hx this
  have heq0 := hpt 0 h0 (fun hn => by rw [hbr, zero_mul, add_zero]; exact (hS i hi hn).1)
    (fun hn => by rw [hbrj, zero_mul, add_zero]; exact (hA j hj hn).1)
  have hZi : {z : ℂ | neg i ∧ squareBr (qS i) (bcfwL l i j z i) = 0}.Finite := by
    by_cases hn : neg i
    · have hα := (hS i hi hn).1
      refine Set.Subsingleton.finite fun z1 h1 z2 h2 => ?_
      have e1 : squareBr (qS i) (bcfwL l i j z1 i) = 0 := (show neg i ∧ _ from h1).2
      have e2 : squareBr (qS i) (bcfwL l i j z2 i) = 0 := (show neg i ∧ _ from h2).2
      rw [hbr] at e1 e2
      have hβ : squareBr (qS i) (l j) ≠ 0 := fun hb => hα (by rw [hb, mul_zero, add_zero] at e1; exact e1)
      exact mul_right_cancel₀ hβ (by linear_combination e1 - e2)
    · exact Set.finite_empty.subset fun z hz => hn (show neg i ∧ _ from hz).1
  have hZj : {z : ℂ | ¬ neg j ∧ angleBr (qA j) (bcfwLt lt i j z j) = 0}.Finite := by
    by_cases hn : neg j
    · exact Set.finite_empty.subset fun z hz => (show ¬ neg j ∧ _ from hz).1 hn
    · have hα := (hA j hj hn).1
      refine Set.Subsingleton.finite fun z1 h1 z2 h2 => ?_
      have e1 : angleBr (qA j) (bcfwLt lt i j z1 j) = 0 := (show ¬ neg j ∧ _ from h1).2
      have e2 : angleBr (qA j) (bcfwLt lt i j z2 j) = 0 := (show ¬ neg j ∧ _ from h2).2
      rw [hbrj] at e1 e2
      have hβ : -angleBr (qA j) (lt i) ≠ 0 := fun hb => hα (by rw [hb, mul_zero, add_zero] at e1; exact e1)
      exact mul_right_cancel₀ hβ (by linear_combination e1 - e2)
  have heq : ∀ᶠ z in cofinite, bgAmplitude m (bcfwMom l lt i j z) (bcfwPol neg l lt qS qA i j z) =
      bgAmplitude m (bcfwMom l lt i j z) (bcfwPol neg l lt qS' qA' i j z) := by
    refine Filter.eventually_cofinite.2 ((((C.image zI).finite_toSet.union hZi).union hZj).subset ?_)
    intro z hzB
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    exact hzB (hpt z hcon.1.1 (fun hn h0 => hcon.1.2 (show neg i ∧ _ from ⟨hn, h0⟩))
      (fun hn h0 => hcon.2 (show ¬ neg j ∧ _ from ⟨hn, h0⟩)))
  exact bgAmplitude_eq_sum_channels_of_eventuallyEq m (bcfwMom l lt i j) (bcfwPol neg l lt qS qA i j)
    (bcfwPol neg l lt qS' qA' i j) hp he' C hC s zI hs hlin hP0 hzI hinj hfix hinf lP ltP lq ltq hP hq1 hq2
    (fun x _ t _ => hnullP _ t) (fun x _ => hconsP _) (fun x _ t _ => htrP _ _ _ t) (fun x _ t _ => htrP _ _ _ t)
    hec heq heq0

end Refs

end Lightlike.SpinorHelicity
