import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TuraevViro.Star33MidX3Cont
import Lightlike.TuraevViro.CraneYetterNet15jTwistRoot
import Lightlike.TuraevViro.Star33Cut4Root

/-!
# The band operator of the cut of `3̂` with its legs crossed

Gluing two 4-simplices face to face across different slots reverses both leg pairs of the cut: the band operator
`midX3` goes from the lower legs `(124, 014)` to the upper legs `(024, 012)`, while the slot `4̂` of the host `01245`
has lower legs `(014, 124)` and upper legs `(012, 024)`. Crossing the two legs on each side (`bundleX`) and pushing the
crossings into the vertices of the Schur coefficient (`twist_Vop'`, `twist_Wop'`) multiplies the coefficient by the
two twist eigenvalues (`schurCoef_crossed`). With the Schur coefficient of `midX3` (`schurCoef_midX3`) this gives the
coefficient of the crossed operator as the 15j network with `I 3` the channel, over the quantum dimension, times the
two twist eigenvalues (`schurCoef_midX3_crossed`).
-/

open Filter Topology Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The Schur coefficient of an operator with crossed legs**: crossing the lower legs `(m, b)` and the upper legs
`(c, d)` multiplies the Schur coefficient in the channel `i` by `λ(c, d; j) λ(m, b; i)`, `j` the upper channel. -/
theorem schurCoef_crossed (a : kˣ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) {m b c d i : ℕ}
    (him : i ≤ m) (hib : i ≤ b) (hjc : (c + d - (m + b - 2 * i)) / 2 ≤ c) (hjd : (c + d - (m + b - 2 * i)) / 2 ≤ d)
    (hN : m + b + 2 ≤ N) (hN' : c + d + 2 ≤ N) (X : Module.End k (ModelSpace k)) :
    schurCoef (a ^ 2) m b c d (bundleX (a : k) (eA a) 0 d c * X * bundleX (a : k) (eA a) 0 m b) i =
      twistEig a c d ((c + d - (m + b - 2 * i)) / 2) * twistEig a m b i * schurCoef (a ^ 2) b m d c X i := by
  set j := (c + d - (m + b - 2 * i)) / 2 with hj
  have hW := twist_Wop' a hjc hjd hd hN'
  have hV := twist_Vop' a him hib hd hN
  unfold schurCoef
  have e : Wop (a ^ 2) c d j * (bundleX (a : k) (eA a) 0 d c * X * bundleX (a : k) (eA a) 0 m b) *
      Vop (a ^ 2) m b i = (Wop (a ^ 2) c d j * bundleX (a : k) (eA a) 0 d c) * X *
        (bundleX (a : k) (eA a) 0 m b * Vop (a ^ 2) m b i) := by
    simp only [mul_assoc]
  rw [← hj, e, hW, hV]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mtr_smul]
  rw [show b + m = m + b from add_comm b m, show d + c = c + d from add_comm d c, ← hj]
  ring

/-- **The crossed band operator of the cut of `3̂`**, in the leg order of the slot `4̂` of the host `01245`: its Schur
coefficient in the channel `i` is `λ(012, 024; j) λ(014, 124; i)` times the 15j network with `I 3 = 124 + 014 - 2i`
over the quantum dimension. -/
theorem schurCoef_midX3_crossed (a : kˣ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) {i : ℕ}
    (he : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (he' : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (J {1, 2, 4} + J {0, 1, 4} - 2 * i))
    (hn : 1 ≤ J {0, 2, 4} + J {0, 1, 2}) (hm : 1 ≤ J {1, 2, 4} + J {0, 1, 4})
    (hi : i ≤ J {1, 2, 4}) (hi' : i ≤ J {0, 1, 4})
    (hN : J {0, 1, 4} + J {1, 2, 4} + 2 ≤ N) (hN' : J {0, 1, 2} + J {0, 2, 4} + 2 ≤ N) :
    schurCoef (a ^ 2) (J {0, 1, 4}) (J {1, 2, 4}) (J {0, 1, 2}) (J {0, 2, 4})
        (bundleX (a : k) (eA a) 0 (J {0, 2, 4}) (J {0, 1, 2}) * midX3 a J I *
          bundleX (a : k) (eA a) 0 (J {0, 1, 4}) (J {1, 2, 4})) i =
      twistEig a (J {0, 1, 2}) (J {0, 2, 4})
          ((J {0, 1, 2} + J {0, 2, 4} - (J {0, 1, 4} + J {1, 2, 4} - 2 * i)) / 2) *
        twistEig a (J {0, 1, 4}) (J {1, 2, 4}) i *
        (closedVal (net15j a J (Function.update I 3 (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) :
            Module.End k (ModelSpace k)) /
          chebD (loopVal (a ^ 2)) (J {1, 2, 4} + J {0, 1, 4} - 2 * i)) := by
  obtain ⟨u1, u2, u3⟩ := he.arms
  rw [schurCoef_crossed a hd hi' hi (by omega) (by omega) hN hN',
    schurCoef_midX3 a J I hT he he' hn hm (by omega)]

/-- **The crossed trace at a root of unity**: for a continuous family `X` from the lower legs `(b, m)` to the upper legs
`(d, c)`, the trace of `W(c, d; j) X(0; d, c) X X(0; m, b) V(m, b; i)` in the channel `m + b - 2i = c + d - 2j` is
`λ(c, d; j) λ(m, b; i)` times the trace of `W(d, c; j) X V(b, m; i)`, at a root angle with all colours within the level.
At generic `q` this is `twist_Vop'` and `twist_Wop'`; both sides are continuous in the angle. -/
theorem mtr_crossed_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {m b c d i j : ℕ}
    (hm : m ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2) (hd : d ≤ r - 2) (him : i ≤ m) (hib : i ≤ b) (hjc : j ≤ c)
    (hjd : j ≤ d) (hch : c + d - 2 * j = m + b - 2 * i) (he : m + b - 2 * i ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hXc : ∀ w, EntryCont (b + m + w) (d + c + w) X θ₀) :
    mtr (qE θ₀) (m + b - 2 * i) (Wop (qE θ₀) c d j *
        (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 d c * X θ₀ * bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 m b) *
        Vop (qE θ₀) m b i) =
      twistEig (aHalf θ₀) c d j * twistEig (aHalf θ₀) m b i *
        mtr (qE θ₀) (m + b - 2 * i) (Wop (qE θ₀) d c j * X θ₀ * Vop (qE θ₀) b m i) := by
  set e := m + b - 2 * i with he_def
  have hd0 : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have cV : EntryCont (2 * e) (2 * e + 2 * i) (fun θ => (Vop (qE θ) m b i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := r - 1) (p := 0) (m := 2 * e) θ₀ him hib (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cV' : EntryCont (2 * e) (2 * e + 2 * i) (fun θ => (Vop (qE θ) b m i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Vop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hib him (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cW : EntryCont (2 * e + 2 * j) (2 * e) (fun θ => (Wop (qE θ) c d j : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hjc hjd (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cW' : EntryCont (2 * e + 2 * j) (2 * e) (fun θ => (Wop (qE θ) d c j : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_sh_Wop (N := r - 1) (p := 0) (m := 2 * e) θ₀ hjd hjc (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => sh_zero_left _
  have cX : EntryCont (2 * e + 2 * i) (2 * e + 2 * j) X θ₀ := (hXc e).cast_counts (by omega) (by omega)
  have cB : EntryCont (2 * e + 2 * i) (2 * e + 2 * i)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b) θ₀ := entryCont_bundleX θ₀ 0 m b (by omega)
  have cB' : EntryCont (2 * e + 2 * j) (2 * e + 2 * j)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 d c) θ₀ := entryCont_bundleX θ₀ 0 d c (by omega)
  have hL := continuousAt_mtr (m := e) ((cW.mul ((cB'.mul cX).mul cB)).mul cV)
  have hR := (((continuous_twistEig_aHalf c d j).mul (continuous_twistEig_aHalf m b i)).continuousAt
    (x := θ₀)).mul (continuousAt_mtr (m := e) ((cW'.mul cX).mul cV'))
  have hgen : ∀ᶠ θ in 𝓝[≠] θ₀,
      mtr (qE θ) e (Wop (qE θ) c d j *
        (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 d c * X θ * bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b) *
        Vop (qE θ) m b i) =
      twistEig (aHalf θ) c d j * twistEig (aHalf θ) m b i *
        mtr (qE θ) e (Wop (qE θ) d c j * X θ * Vop (qE θ) b m i) := by
    filter_upwards [eventually_generic θ₀ (m + b + c + d + 2)] with θ hG
    have hdg : ∀ t, t < m + b + c + d + 2 → chebD (loopVal (aHalf θ ^ 2)) t ≠ 0 :=
      fun t ht => by rw [aHalf_sq]; exact hG.1 t ht.le
    have hW := twist_Wop' (aHalf θ) hjc hjd hdg (by omega)
    have hV := twist_Vop' (aHalf θ) him hib hdg (by omega)
    rw [aHalf_sq] at hW hV
    have e' : Wop (qE θ) c d j * (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 d c * X θ *
        bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b) * Vop (qE θ) m b i =
        (Wop (qE θ) c d j * bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 d c) * X θ *
          (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b * Vop (qE θ) m b i) := by
      simp only [mul_assoc]
    rw [e', hW, hV]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mtr_smul]
    ring
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hgen.mono fun _ h => h.symm))

theorem isTLWord_midX3 {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) (midX3 a J I : Module.End k (ModelSpace k)) :=
  midBandOpRect_word a (isTLWord_host3BotRefl a J) (isTLWord_host3TopRefl a J I hT)

/-- **Gluing the 4-simplex `01234` into the slot `4̂` of the host `01245`, face to face, at a root of unity.** The host
`net15jCut4` is in the labels `J, I` of `01245` (slot `4̂`: lower legs `(013, 123)`, upper legs `(012, 023)`, local), the
inserted network in the labels `J', I'` of `01234`, cut at its `3̂` (`midX3`, lower legs `(124, 014)`, upper legs
`(024, 012)`), with the shared faces identified (`e₁`–`e₄`). The legs are crossed on both sides. The closed glued network
is the channel sum of the host closed with `V_j W_i`, each weighted by `κ_j⁻¹ κ_i⁻¹`, the two twist eigenvalues and the
15j network of `01234` with the colour of the channel on the shared tetrahedron, over its quantum dimension. -/
theorem closedVal_net15jCut4_glue_root_midX3 {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (hT : Net15jAdmissible J I) (ha : 1 ≤ J {0, 1, 3}) (hb : 1 ≤ J {1, 2, 3}) (hc : 1 ≤ J {0, 1, 2})
    (hd' : 1 ≤ J {0, 2, 3}) (J' : Finset (Fin 5) → ℕ) (I' : Fin 5 → ℕ) (hJ' : ∀ s, J' s ≤ r - 2)
    (hI' : ∀ m, I' m ≤ r - 2) (hT' : Net15jAdmissible J' I') (e₁ : J' {0, 1, 4} = J {0, 1, 3})
    (e₂ : J' {1, 2, 4} = J {1, 2, 3}) (e₃ : J' {0, 1, 2} = J {0, 1, 2}) (e₄ : J' {0, 2, 4} = J {0, 2, 3}) :
    closedVal (net15jCut4 (aHalf θ₀) J I (Qab (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) *
      (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 (J {0, 2, 3}) (J {0, 1, 2}) * midX3 (aHalf θ₀) J' I' *
        bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) 0 (J {0, 1, 3}) (J {1, 2, 3})) *
      Qab (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}))) =
      ∑ i ∈ (Finset.range (min (J {0, 1, 3}) (J {1, 2, 3}) + 1)).filter
          (fun i => J {0, 1, 3} + J {1, 2, 3} - i ≤ r - 2),
        ∑ j ∈ (Finset.range (min (J {0, 1, 2}) (J {0, 2, 3}) + 1)).filter
          (fun j => J {0, 1, 2} + J {0, 2, 3} - j ≤ r - 2),
        if J {0, 1, 3} + J {1, 2, 3} - 2 * i = J {0, 1, 2} + J {0, 2, 3} - 2 * j then
          (kapRec (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j)⁻¹ * (kapRec (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)⁻¹ *
            (twistEig (aHalf θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j * twistEig (aHalf θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i *
              (closedVal (net15j (aHalf θ₀) J' (Function.update I' 3 (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) :
                  Module.End ℂ (ModelSpace ℂ)) /
                chebD (loopVal (qE θ₀)) (J {0, 1, 3} + J {1, 2, 3} - 2 * i))) *
            closedVal (net15jCut4 (aHalf θ₀) J I (Vop (qE θ₀) (J {0, 1, 2}) (J {0, 2, 3}) j *
              Wop (qE θ₀) (J {0, 1, 3}) (J {1, 2, 3}) i)) else 0 := by
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hJr : ∀ s, J' s ≤ r - 1 := fun s => (hJ' s).trans (by omega)
  have hIr : ∀ m, I' m ≤ r - 1 := fun m => (hI' m).trans (by omega)
  have hXc0 : ∀ w, EntryCont (J {1, 2, 3} + J {0, 1, 3} + w) (J {0, 2, 3} + J {0, 1, 2} + w)
      (fun θ => (midX3 (aHalf θ) J' I' : Module.End ℂ (ModelSpace ℂ))) θ₀ := fun w =>
    (entryCont_midX3 J' I' hT' hJr hIr hd w).cast_counts (by rw [e₂, e₁]) (by rw [e₄, e₃])
  have hX : ∀ θ, IsTLWord (qE θ) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3})
      (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 (J {0, 2, 3}) (J {0, 1, 2}) * midX3 (aHalf θ) J' I' *
        bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 (J {0, 1, 3}) (J {1, 2, 3})) := by
    intro θ
    have hM := isTLWord_midX3 (k := ℂ) (aHalf θ) J' I' hT'
    rw [e₁, e₂, e₃, e₄, aHalf_sq] at hM
    have hB := isTLWord_bundleX (k := ℂ) (aHalf θ) (s := 0) (m' := J {0, 1, 3}) (n' := J {1, 2, 3})
      (m := J {0, 1, 3} + J {1, 2, 3}) (by omega)
    have hB' := isTLWord_bundleX (k := ℂ) (aHalf θ) (s := 0) (m' := J {0, 2, 3}) (n' := J {0, 1, 2})
      (m := J {0, 1, 2} + J {0, 2, 3}) (by omega)
    rw [aHalf_sq] at hB hB'
    exact (hB'.mul ((hM.cast_counts (by ring) (by ring)).mul hB))
  have hXc : ∀ w, EntryCont (J {0, 1, 3} + J {1, 2, 3} + w) (J {0, 1, 2} + J {0, 2, 3} + w)
      (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 (J {0, 2, 3}) (J {0, 1, 2}) * midX3 (aHalf θ) J' I' *
        bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 (J {0, 1, 3}) (J {1, 2, 3})) θ₀ := fun w =>
    ((entryCont_bundleX θ₀ 0 _ _ (by omega)).mul (((hXc0 w).cast_counts (by ring) (by ring)))).mul
      (entryCont_bundleX θ₀ 0 _ _ (by omega))
  rw [closedVal_net15jCut4_glue_root_schur hθ₀ hr J I hJ hI hT ha hb hc hd' (X := fun θ =>
    bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 (J {0, 2, 3}) (J {0, 1, 2}) * midX3 (aHalf θ) J' I' *
      bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 (J {0, 1, 3}) (J {1, 2, 3})) hX hXc]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  split_ifs with hch
  · congr 2
    have hj' : (J {0, 1, 2} + J {0, 2, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j := by omega
    have hJa := hJ {0, 1, 3}; have hJb := hJ {1, 2, 3}; have hJc := hJ {0, 1, 2}; have hJd := hJ {0, 2, 3}
    unfold schurCoef
    rw [hj', mtr_crossed_root hθ₀ hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hXc0, ← aHalf_sq θ₀]
    have hm := mtr_midX3 (k := ℂ) (aHalf θ₀) J' I' hT' (J {0, 1, 3} + J {1, 2, 3} - 2 * i)
      (by unfold IsTriad; omega) (by unfold IsTriad; omega) (by omega) (by omega)
    rw [e₁, e₂, e₃, e₄,
      show (J {0, 2, 3} + J {0, 1, 2} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = j by omega,
      show (J {1, 2, 3} + J {0, 1, 3} - (J {0, 1, 3} + J {1, 2, 3} - 2 * i)) / 2 = i by omega] at hm
    rw [hm]
    ring
  · rfl

end Lightlike.TV
