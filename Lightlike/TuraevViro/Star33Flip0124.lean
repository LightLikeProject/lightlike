import Lightlike.TuraevViro.Star33Twist0124
import Lightlike.TuraevViro.GlobalJoinSpherical
import Lightlike.TuraevViro.HorizontalReflection
import Lightlike.TemperleyLieb.MirrorTree

/-!
# The flipped band operator: legs reversed with no twist

Gluing two 4-simplices across slots whose leg pairs are in opposite orders can be done in two ways: cross the legs
(`bundleX`, as in `closedVal_net15jCut4_glue_root_midX3`), which multiplies each channel by two twist eigenvalues, or
flip the guest left to right (`reflectOp`: the index reversal with the crossing type kept, a rotation by `π` in
space), which reverses the leg order with no twist and no change of value. This file does the second.

* `IsTLWord.reflect`: the flip `R_m X R_n` of a word from `n` to `m` strands is a word.
* `mtr_reflect_conj`: the Markov trace of `R_e Z R_e` is the trace of `Z` for a Temperley–Lieb element `Z`
  (the sphericality of `GlobalJoinSpherical.lean`).
* `mtr_flip_root`: at a root of unity, the trace of `W(d, c) · R X R · V(b, a)` is the trace of `W(c, d) · X · V(a, b)`
  (the flip exchanges the legs of the vertices, `reflect_sh_Vop`, `reflect_sh_Wop`; transferred from generic `q` by
  continuity).
* `closedVal_net15jCut4_glue_root_flip`: the 4-simplex `01234` glued into the slot `4̂` of `01245` through the flipped
  band operator of its cut at `3̂`: the channel sum with the 15j network of `01234` over the quantum dimension and no
  twist eigenvalues.
-/

open Filter Topology Lightlike.TemperleyLieb

namespace Lightlike.TV

section generic

variable {k : Type*} [Field k]

/-- **The flip of a word is a word.** -/
theorem _root_.Lightlike.TemperleyLieb.IsTLWord.reflect {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) :
    IsTLWord q n m (reflectOp k m * X * reflectOp k n) := by
  induction hX with
  | one => rw [mul_one, reflectOp_mul_self]; exact IsTLWord.one n
  | @csub m X Z _ hZ ih =>
    have e : reflectOp k m * (Z * X) * reflectOp k n =
        (reflectOp k m * Z * reflectOp k m) * (reflectOp k m * X * reflectOp k n) := by
      simp only [mul_assoc]; rw [← mul_assoc (reflectOp k m) (reflectOp k m), reflectOp_mul_self, one_mul]
    rw [e]; exact ih.csub (reflect_mem_and_sh q hZ).1
  | @cup m X j _ hj ih =>
    have h1 := reflect_nestCup (k := k) q (l := j) (n := m) hj 1
    simp only [nestCup, add_zero, mul_one] at h1
    have e : reflectOp k (m + 2) * (cupOp q j * X) * reflectOp k n =
        cupOp q (m - j) * (reflectOp k m * X * reflectOp k n) := by
      rw [← mul_assoc, ← mul_assoc, h1]; simp only [mul_assoc]
    rw [e]; exact ih.cup (m - j) (by omega)
  | @cap m X j _ hj ih =>
    have h1 := reflect_nestCap (k := k) q (l := j) (n := m) hj 1
    simp only [nestCap, add_zero, one_mul, mul_one] at h1
    have e : reflectOp k m * (capOp q j * X) * reflectOp k n =
        capOp q (m - j) * (reflectOp k (m + 2) * X * reflectOp k n) := by
      rw [← mul_assoc, ← mul_assoc, h1]; simp only [mul_assoc]
    rw [e]; exact ih.cap (m - j) (by omega)

/-- **The trace is invariant under the flip of a Temperley–Lieb element.** -/
theorem mtr_reflect_conj (q : kˣ) {e : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (e - 1)) :
    mtr q e (reflectOp k e * Z * reflectOp k e) = mtr q e Z := by
  rcases Nat.eq_zero_or_pos e with h0 | he
  · subst h0; simp [reflectOp_zero]
  · rw [← closedVal_left_eq_mtr_reflect q hZ, closedVal_left_eq_mtr_of_mem q he hZ]

end generic

/-- The flip is a constant family, continuous entrywise. -/
theorem entryCont_reflectOp (N w : ℕ) (θ₀ : ℝ) :
    EntryCont (N + w) (N + w) (fun _ => reflectOp ℂ N) θ₀ where
  win θ σ hσ := by
    rw [reflectOp_single]
    refine Finsupp.single_mem_supported ℂ _ fun j hj => ?_
    have hσj := hσ j hj
    simp only [reflect, show ¬ j < N by omega, ↓reduceIte]
    exact hσj
  cont σ hσ τ := continuousAt_const

/-- **The flipped trace at a root of unity**: for a continuous family of words `X` from the legs `(a, b)` to `(c, d)`,
the trace of `W(d, c; j) · R X R · V(b, a; i)` in the channel `a + b - 2i = c + d - 2j` is the trace of
`W(c, d; j) · X · V(a, b; i)`. No twist. -/
theorem mtr_flip_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c d i j : ℕ}
    (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2) (hd : d ≤ r - 2) (hia : i ≤ a) (hib : i ≤ b) (hjc : j ≤ c)
    (hjd : j ≤ d) (hch : c + d - 2 * j = a + b - 2 * i) (he : a + b - 2 * i ≤ r - 2)
    {X : ℝ → Module.End ℂ (ModelSpace ℂ)} (hX : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (X θ))
    (hXc : ∀ w, EntryCont (a + b + w) (c + d + w) X θ₀) :
    mtr (qE θ₀) (a + b - 2 * i) (Wop (qE θ₀) d c j * (reflectOp ℂ (d + c) * X θ₀ * reflectOp ℂ (b + a)) *
        Vop (qE θ₀) b a i) =
      mtr (qE θ₀) (a + b - 2 * i) (Wop (qE θ₀) c d j * X θ₀ * Vop (qE θ₀) a b i) := by
  set e := a + b - 2 * i with he_def
  have hd0 : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have cV : EntryCont (2 * e) (2 * e + 2 * i) (fun θ => (Vop (qE θ) a b i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hia hib (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cV' : EntryCont (2 * e) (2 * e + 2 * i) (fun θ => (Vop (qE θ) b a i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hib hia (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cW : EntryCont (2 * e + 2 * j) (2 * e) (fun θ => (Wop (qE θ) c d j : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hjc hjd (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cW' : EntryCont (2 * e + 2 * j) (2 * e) (fun θ => (Wop (qE θ) d c j : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hjd hjc (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cX : EntryCont (2 * e + 2 * i) (2 * e + 2 * j) X θ₀ := (hXc e).cast_counts (by omega) (by omega)
  have cRl : EntryCont (2 * e + 2 * i) (2 * e + 2 * i) (fun _ => reflectOp ℂ (b + a)) θ₀ :=
    (entryCont_reflectOp (b + a) e θ₀).cast_counts (by omega) (by omega)
  have cRu : EntryCont (2 * e + 2 * j) (2 * e + 2 * j) (fun _ => reflectOp ℂ (d + c)) θ₀ :=
    (entryCont_reflectOp (d + c) e θ₀).cast_counts (by omega) (by omega)
  have hL := continuousAt_mtr (m := e) ((cW'.mul ((cRu.mul cX).mul cRl)).mul cV')
  have hR := continuousAt_mtr (m := e) ((cW.mul cX).mul cV)
  have hgen : ∀ᶠ θ in 𝓝[≠] θ₀,
      mtr (qE θ) e (Wop (qE θ) d c j * (reflectOp ℂ (d + c) * X θ * reflectOp ℂ (b + a)) * Vop (qE θ) b a i) =
      mtr (qE θ) e (Wop (qE θ) c d j * X θ * Vop (qE θ) a b i) := by
    filter_upwards [eventually_generic θ₀ (a + b + c + d + 2)] with θ hG
    have hdg : ∀ t, t < a + b + c + d + 2 → chebD (loopVal (qE θ)) t ≠ 0 := fun t ht => hG.1 t ht.le
    have hW := reflect_sh_Wop (k := ℂ) (qE θ) (n := e) (s := 0) hjc hjd (by omega)
      (fun t ht => hdg t (by omega))
    have hV := reflect_sh_Vop (k := ℂ) (qE θ) (m := e) (s := 0) hib hia (by omega)
      (fun t ht => hdg t (by omega))
    rw [sh_zero_left, show e + 2 * j - 0 - (c + d) = 0 by omega, sh_zero_left, show e + 2 * j = d + c by omega]
      at hW
    rw [sh_zero_left, show e - 0 - (b + a - 2 * i) = 0 by omega, sh_zero_left, show e + 2 * i = b + a by omega]
      at hV
    have eq : Wop (qE θ) d c j * (reflectOp ℂ (d + c) * X θ * reflectOp ℂ (b + a)) * Vop (qE θ) b a i =
        reflectOp ℂ e * (Wop (qE θ) c d j * X θ * Vop (qE θ) a b i) * reflectOp ℂ e := by
      calc Wop (qE θ) d c j * (reflectOp ℂ (d + c) * X θ * reflectOp ℂ (b + a)) * Vop (qE θ) b a i
          = (Wop (qE θ) d c j * reflectOp ℂ (d + c)) * X θ * (reflectOp ℂ (b + a) * Vop (qE θ) b a i) := by
            simp only [mul_assoc]
        _ = _ := by rw [← hW, hV]; simp only [mul_assoc]
    have hZW : IsTLWord (qE θ) (c + d) e (Wop (qE θ) c d j : Module.End ℂ (ModelSpace ℂ)) := by
      have := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := c) (y := d) (f := j) (m := e) hjc hjd (by omega)
      rw [sh_zero_left] at this
      exact this.cast_counts (by omega) rfl
    have hZV : IsTLWord (qE θ) e (a + b) (Vop (qE θ) a b i : Module.End ℂ (ModelSpace ℂ)) := by
      have := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := a) (y := b) (f := i) (m := e) hia hib (by omega)
      rw [sh_zero_left] at this
      exact this.cast_counts rfl (by omega)
    rw [eq, mtr_reflect_conj (qE θ) (((hZW.mul (hX θ)).mul hZV).mem_CSub)]
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hgen.mono fun _ h => h.symm))

/-- **Gluing the 4-simplex `01234` into the slot `4̂` of the host `01245`, face to face, through the flipped band
operator, at a root of unity.** The host `net15jCut4` is in the labels `J, I` of `01245` (slot `4̂`: lower legs
`(013, 123)`, upper `(012, 023)`, local), the inserted network in the labels `J', I'` of `01234`, cut at its `3̂`
(`midX3`, lower legs `(124, 014)`, upper `(024, 012)`), with the shared faces identified (`e₁`–`e₄`). The band operator
is flipped (`reflectOp` on both sides), which puts its legs in the order of the slot with no twist. The closed glued
network is the channel sum of the host closed with `V_j W_i`, weighted by `κ_j⁻¹ κ_i⁻¹` and the 15j network of `01234`
with the channel on the shared tetrahedron, over its quantum dimension. -/
theorem closedVal_net15jCut4_glue_root_flip {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I') (e₁ : J' {0, 1, 4} = J {0, 1, 3})
    (e₂ : J' {1, 2, 4} = J {1, 2, 3}) (e₃ : J' {0, 1, 2} = J {0, 1, 2}) (e₄ : J' {0, 2, 4} = J {0, 2, 3}) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) *
      (reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ₀) J' I' *
        reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) *
      Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ *
            (closedVal (net15j (aHalf θ₀) J' (Function.update I' 3 (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) :
                Module.End ℂ (ModelSpace ℂ)) /
              chebD (loopVal (qE θ₀)) (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hXc0 : ∀ w, EntryCont (J {1, 2, 3} + J {0, 1, 3} + w) (J {0, 2, 3} + J {0, 1, 2} + w)
      (fun θ => (midX3 (aHalf θ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX3 J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hM : ∀ θ, IsTLWord (qE θ) (J {1, 2, 3} + J {0, 1, 3}) (J {0, 2, 3} + J {0, 1, 2})
      (midX3 (aHalf θ) J' I' : Module.End ℂ (ModelSpace ℂ)) := by
    intro θ
    have h := isTLWord_midX3 (k := ℂ) (aHalf θ) J' I' hT'
    rwa [e₁, e₂, e₃, e₄, aHalf_sq] at h
  have hX : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3})
      (reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ) J' I' *
        reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) := fun θ =>
    ((hM θ).cast_counts (n' := J {0, 1, 3} + J {1, 2, 3}) (m' := J {0, 1, 2} + J {0, 2, 3}) (by ring) (by ring)).reflect
  have hXc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w)
      (fun θ => reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ) J' I' *
        reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) θ₀ := fun w =>
    ((entryCont_reflectOp _ w θ₀).mul ((hXc0 w).cast_counts (n' := J {0, 1, 3} + J {1, 2, 3} + w)
      (m' := J {0, 1, 2} + J {0, 2, 3} + w) (by ring) (by ring))).mul (entryCont_reflectOp _ w θ₀)
  rw [closedVal_net15jCut4_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd' (X := fun θ =>
    reflectOp ℂ (J {0, 1, 2} + J {0, 2, 3}) * midX3 (aHalf θ) J' I' *
      reflectOp ℂ (J {0, 1, 3} + J {1, 2, 3})) hX hXc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · congr 2
    have hj' : (J {0, 1, 2} + J {0, 2, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j := by omega
    have hJa := hJ {0, 1, 3}; have hJb := hJ {1, 2, 3}; have hJc := hJ {0, 1, 2}; have hJd := hJ {0, 2, 3}
    unfold schurCoef
    have hf := mtr_flip_root hθ₀ hr (a := J {1, 2, 3}) (b := J {0, 1, 3}) (c := J {0, 2, 3}) (d := J {0, 1, 2})
      (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hM hXc0
    rw [show J {1, 2, 3} + J {0, 1, 3} - 2 * i = J {0, 1, 3} + J {1, 2, 3} - 2 * i by ring_nf] at hf
    rw [hj', hf, ← aHalf_sq θ₀]
    have hm := mtr_midX3 (k := ℂ) (aHalf θ₀) J' I' hT' (J {0, 1, 3} + J {1, 2, 3} - 2 * i)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by omega) (by omega)
    rw [e₁, e₂, e₃, e₄,
      show (J {0, 2, 3} + J {0, 1, 2} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j by omega,
      show (J {1, 2, 3} + J {0, 1, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = i by omega] at hm
    rw [hm]
  · rfl

/-- **A colouring where the flipped gluing applies**: level `r = 5`, `θ₀ = π/5`, every face and tetrahedron colour `2`
on both 4-simplices (all hypotheses hold, so the statement is not vacuous). -/
example : True :=
  (fun _ => trivial) <|
  closedVal_net15jCut4_glue_root_flip (r := 5) (Or.inl rfl) (by norm_num) (fun _ => 2) (fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (by unfold Net15jAdmissible IsTriad; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => 2) (fun _ => 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (by unfold Net15jAdmissible IsTriad; norm_num) (θ₀ := Real.pi / (5 : ℕ)) rfl rfl rfl rfl

end Lightlike.TV
