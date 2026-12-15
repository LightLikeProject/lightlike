import Lightlike.Diagram.LongCompleteness
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TuraevViro.CraneYetterNet15jTwistRoot
import Lightlike.TuraevViro.CraneYetterPrefactorTwist
import Lightlike.TuraevViro.CraneYetterCrossRemove

/-!
# Long completeness with the legs met in reversed order

`BWord.closedVal_longCompleteness_core` joins a channel sum into the projector pair when the walk brings the two
legs to the stop in the order the dual vertex reads them (`V p x y` above `W p e₀`, the bands below delivering `x`,
`y`). On the computed edge-star walks the legs arrive reversed: the bands below deliver `y`, `x`. This file proves
the twisted form: with the weight `κ⁻¹ λ_i` per channel, `λ_i = twistEig (aHalf θ₀) (ν x) (ν y) i` the twist
eigenvalue, the channel sum of the stop word is the projector pair after the direct crossing `X p true` of the two
bands.

The proof applies the plain stop completeness to the bands after the crossing, and turns each channel through the
crossing with `twist_Wop'` (`W(x, y; i) X(y, x) = λ_i W(y, x; i)`). That identity needs generic quantum integers, so it
is used at angles near `θ₀` (`eventually_generic`) and carried to the root of unity by continuity in the angle
(`closedVal_twist_channel_root`).

## Main results

- `Lightlike.TV.closedVal_twist_channel_root`: one fusion channel through a crossing, inside a closed network, at a root
  of unity.
- `Lightlike.TemperleyLieb.BWord.closedVal_longCompleteness_core_twisted`: long completeness at a reversed stop. As in
  the plain core, the value condition along the walk (`hwalk`) and the stop form (`hMMtw`) are named hypotheses.
- `Lightlike.TemperleyLieb.BWord.closedVal_longCompleteness_core_twisted_inv`: the same with the inverse crossing
  `X p false` and the weight `κ_i⁻¹ λ_i⁻¹` (through `Lightlike.TV.closedVal_twist_channel_root_inv`).
-/

open Filter Topology

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- **A value at the angle `θ₀` from values in a punctured neighbourhood**: two functions continuous at `θ₀` that
agree near `θ₀` (off `θ₀`) agree at `θ₀`. -/
lemma eq_of_continuousAt_of_eventually_ne {f g : ℝ → ℂ} {θ₀ : ℝ} (hf : ContinuousAt f θ₀)
    (hg : ContinuousAt g θ₀) (h : ∀ᶠ θ in 𝓝[≠] θ₀, f θ = g θ) : f θ₀ = g θ₀ :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ h => h.symm))

/-- **The twist of a fusion channel inside a closed network, at a root of unity**: for continuous families `T`, `B`
of a costate and a state on `s + (m + b) + t` strands, the channel `i` of the fusion `V(m, b; i) W(m, b; i)` placed
after the direct crossing of the bundles `b`, `m` is `λ(m, b; i)` times the channel with the dual vertex reading the
bundles as `b`, `m`:
`⟨T · sh_s(V_i(m, b) W_i(m, b)) X_s(b, m) · B⟩ = λ_i ⟨T · sh_s(V_i(m, b) W_i(b, m)) · B⟩`.
Proved at generic angles from `twist_Wop'` and carried to `θ₀` by continuity in the angle. -/
theorem closedVal_twist_channel_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    {s m b i t : ℕ} (him : i ≤ m) (hib : i ≤ b) (hm : m ≤ r - 2) (hb : b ≤ r - 2)
    (hc : m + b - 2 * i ≤ r - 2)
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)} (hTc : EntryCont (s + (m + b) + t) 0 T θ₀)
    (hBc : EntryCont 0 (s + (m + b) + t) B θ₀) :
    closedVal (T θ₀ * (sh s (Vop (qE θ₀) m b i * Wop (qE θ₀) m b i) *
        bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) s b m) * B θ₀) =
      twistEig (aHalf θ₀) m b i *
        closedVal (T θ₀ * sh s (Vop (qE θ₀) m b i * Wop (qE θ₀) b m i) * B θ₀) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  set m' := s + (m + b - 2 * i) + t with hm'
  have hS : s + (m + b) + t = m' + 2 * i := by omega
  have hV := entryCont_sh_Vop (p := s) (x := m) (y := b) (f := i) (m := m') (N := r - 1) θ₀ him hib (by omega)
    (by omega) (by omega) (by omega) hd
  have hW := entryCont_sh_Wop (p := s) (x := m) (y := b) (f := i) (m := m') (N := r - 1) θ₀ him hib (by omega)
    (by omega) (by omega) (by omega) hd
  have hW' := entryCont_sh_Wop (p := s) (x := b) (y := m) (f := i) (m := m') (N := r - 1) θ₀ hib him (by omega)
    (by omega) (by omega) (by omega) hd
  have hX := entryCont_bundleX (N := m' + 2 * i) θ₀ s b m (by omega)
  have hT := hTc.cast_counts hS rfl
  have hB := hBc.cast_counts rfl hS
  have hL : EntryCont 0 0 (fun θ => T θ * (sh s (Vop (qE θ) m b i * Wop (qE θ) m b i) *
      bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s b m) * B θ) θ₀ :=
    ((hT.mul (((hV.mul hW).mul hX).congr fun θ => by rw [sh_mul])).mul hB)
  have hR : EntryCont 0 0 (fun θ => T θ * sh s (Vop (qE θ) m b i * Wop (qE θ) b m i) * B θ) θ₀ :=
    ((hT.mul ((hV.mul hW').congr fun θ => by rw [sh_mul])).mul hB)
  refine eq_of_continuousAt_of_eventually_ne (f := fun θ => closedVal (T θ * (sh s (Vop (qE θ) m b i *
      Wop (qE θ) m b i) * bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s b m) * B θ))
    (g := fun θ => twistEig (aHalf θ) m b i * closedVal (T θ * sh s (Vop (qE θ) m b i * Wop (qE θ) b m i) * B θ))
    hL.continuousAt_closedVal
    ((continuous_twistEig_aHalf m b i).continuousAt.mul hR.continuousAt_closedVal) ?_
  filter_upwards [eventually_generic θ₀ (m + b + 2)] with θ hθ
  have hdθ : ∀ j, j < m + b + 2 → chebD (loopVal (aHalf θ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hθ.1 j hj.le
  have key := twist_Wop' (aHalf θ) him hib hdθ le_rfl
  rw [aHalf_sq] at key
  rw [← sh_bundleX, ← sh_mul, mul_assoc (Vop _ _ _ _), key, mul_smul_comm, sh_smul,
    mul_smul_comm, smul_mul_assoc, closedVal_smul]

/-- The twist eigenvalue is symmetric in the two legs: `λ(m, b; i) = λ(b, m; i)`. -/
theorem twistEig_comm {k : Type*} [Field k] (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) :
    twistEig a m b i = twistEig a b m i := by
  rw [twistEig_eq_zpow a him hib, twistEig_eq_zpow a hib him]
  congr 2
  ring

/-- The twist eigenvalue does not vanish. -/
theorem twistEig_ne_zero' {k : Type*} [Field k] (a : kˣ) (m b i : ℕ) : twistEig a m b i ≠ 0 := by
  have ha : (a : k)⁻¹ ≠ 0 := inv_ne_zero a.ne_zero
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ ha)))
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ ha)))

/-- **The inverse twist of a fusion channel inside a closed network, at a root of unity**: as
`closedVal_twist_channel_root`, with the inverse crossing of the bundles `b`, `m`:
`⟨T · sh_s(V_i(m, b) W_i(m, b)) X⁻_s(b, m) · B⟩ = λ_i⁻¹ ⟨T · sh_s(V_i(m, b) W_i(b, m)) · B⟩`. -/
theorem closedVal_twist_channel_root_inv {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    {s m b i t : ℕ} (him : i ≤ m) (hib : i ≤ b) (hm : m ≤ r - 2) (hb : b ≤ r - 2)
    (hc : m + b - 2 * i ≤ r - 2)
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)} (hTc : EntryCont (s + (m + b) + t) 0 T θ₀)
    (hBc : EntryCont 0 (s + (m + b) + t) B θ₀) :
    closedVal (T θ₀ * (sh s (Vop (qE θ₀) m b i * Wop (qE θ₀) m b i) *
        bundleX ((aHalf θ₀ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ₀)) s b m) * B θ₀) =
      (twistEig (aHalf θ₀) m b i)⁻¹ *
        closedVal (T θ₀ * sh s (Vop (qE θ₀) m b i * Wop (qE θ₀) b m i) * B θ₀) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  set m' := s + (m + b - 2 * i) + t with hm'
  have hS : s + (m + b) + t = m' + 2 * i := by omega
  have hV := entryCont_sh_Vop (p := s) (x := m) (y := b) (f := i) (m := m') (N := r - 1) θ₀ him hib (by omega)
    (by omega) (by omega) (by omega) hd
  have hW := entryCont_sh_Wop (p := s) (x := m) (y := b) (f := i) (m := m') (N := r - 1) θ₀ him hib (by omega)
    (by omega) (by omega) (by omega) hd
  have hW' := entryCont_sh_Wop (p := s) (x := b) (y := m) (f := i) (m := m') (N := r - 1) θ₀ hib him (by omega)
    (by omega) (by omega) (by omega) hd
  have hX := entryCont_bundleX_eA_inv (N := m' + 2 * i) θ₀ s b m (by omega)
  have hT := hTc.cast_counts hS rfl
  have hB := hBc.cast_counts rfl hS
  have hL : EntryCont 0 0 (fun θ => T θ * (sh s (Vop (qE θ) m b i * Wop (qE θ) m b i) *
      bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s b m) * B θ) θ₀ :=
    ((hT.mul (((hV.mul hW).mul hX).congr fun θ => by rw [sh_mul])).mul hB)
  have hR : EntryCont 0 0 (fun θ => T θ * sh s (Vop (qE θ) m b i * Wop (qE θ) b m i) * B θ) θ₀ :=
    ((hT.mul ((hV.mul hW').congr fun θ => by rw [sh_mul])).mul hB)
  refine eq_of_continuousAt_of_eventually_ne (f := fun θ => closedVal (T θ * (sh s (Vop (qE θ) m b i *
      Wop (qE θ) m b i) * bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s b m) * B θ))
    (g := fun θ => (twistEig (aHalf θ) m b i)⁻¹ *
      closedVal (T θ * sh s (Vop (qE θ) m b i * Wop (qE θ) b m i) * B θ))
    hL.continuousAt_closedVal
    (((continuous_twistEig_aHalf m b i).continuousAt.inv₀ (twistEig_ne_zero' _ _ _ _)).mul
      hR.continuousAt_closedVal) ?_
  filter_upwards [eventually_generic θ₀ (m + b + 2)] with θ hθ
  have hdθ : ∀ j, j < b + m + 2 → chebD (loopVal (aHalf θ ^ 2)) j ≠ 0 := fun j hj => by
    rw [aHalf_sq]; exact hθ.1 j (by omega)
  have key := twist_Wop' (aHalf θ) hib him hdθ le_rfl
  rw [aHalf_sq, ← twistEig_comm _ him hib] at key
  have hinv := bundleX_mul_inv (k := ℂ) (aHalf θ) 0 m b
  have hne := twistEig_ne_zero' (aHalf θ) m b i
  -- `W(m, b) = λ⁻¹ • W(b, m) X(0; m, b)`, then the inverse crossing cancels
  have key' : Wop (qE θ) m b i = (twistEig (aHalf θ) m b i)⁻¹ •
      (Wop (qE θ) b m i * bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b) := by
    rw [key, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [← sh_bundleX_gen, ← sh_mul, mul_assoc (Vop _ _ _ _), key', smul_mul_assoc, mul_assoc (Wop _ _ _ _), hinv,
    mul_one, mul_smul_comm, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]

end Lightlike.TV

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {L : Type*} [Inhabited L] [DecidableEq L]

/-- **Long completeness at a reversed stop**: if the walk takes the word `w` to the stop word
`w' = T ++ [V p x y, W p e₀] ++ B`, where the bands `B` deliver `y`, `x` at `p`, `p + 1` (the legs met in reversed
order), then the channel sum of `w` with the weights `κ_i⁻¹ λ_i` is the joined word with the direct crossing:
`T ++ [jw p, jw (p + 1), X p true] ++ B`. Here `λ_i = twistEig (aHalf θ₀) (ν x) (ν y) i` is the twist eigenvalue
of the channel `i` (the braiding eigenvalue `R^{x y}_{x + y - 2i}` at `θ₀ = π / r`, `twistEig_root`).

It differs from `BWord.closedVal_longCompleteness_core` in four places: `B` delivers the legs reversed (`hpy`, `hpx`),
the joined word carries `X p true`, each channel carries `λ_i`, and the conditions on `T` are stated on the bands after
the crossing, `x`, `y` at `p`, `p + 1`. `hwalk` and `hMMtw` stay named hypotheses, as in the plain core. -/
theorem BWord.closedVal_longCompleteness_core_twisted {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r)    (ν : L → ℕ) {e₀ x y : L} {p : ℕ} (w w' T B : BWord L) (hfresh : BWord.FreshRun e₀ T B)
    (hx : 1 ≤ ν x) (hy : 1 ≤ ν y) (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L}
    (hB : BWord.bands B = some bs) (hpy : bs.getD p default = y) (hpx : bs.getD (p + 1) default = x)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1), .X p true] ++ B) = some [])
    (hadmT : BWord.AdmFrom ν (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T) (hadmB : BWord.AdmFrom ν [] B)
    (hbndT : BWord.BoundFrom ν (r - 2) (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T)
    (hbndB : BWord.BoundFrom ν (r - 2) [] B)
    (hwalk : ∀ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
      closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
        closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w'))
    (hMMtw : w' = T ++ [.V p x y, .W p e₀] ++ B) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ * twistEig (aHalf θ₀) (ν x) (ν y) i *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1), .X p true] ++ B)) := by
  classical
  subst hMMtw
  set bs' := bs.take p ++ [x, y] ++ bs.drop (p + 2) with hbs'
  have hB0 : BWord.bandsFrom [] B = some bs := by rw [← BWord.bands_eq_bandsFrom]; exact hB
  have hp1 : p + 1 < bs.length := by
    by_contra hn
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append] at hclosed
    simp [BWord.bandsFrom, BGenB.bands, hn] at hclosed
  have hp0 : p < bs.length := by omega
  have hl : (bs.take p).length = p := List.length_take_of_le (by omega)
  have hsplit := eq_take_pair_drop hp1
  rw [hpy, hpx] at hsplit
  have e1 : bs.getD (p + 1) (bs.getD p default) = x := by
    rw [List.getD_eq_getElem _ _ hp1, ← List.getD_eq_getElem _ default hp1]; exact hpx
  have hXb : (BGenB.X p true : BGenB L).bands bs = some bs' := by
    simp only [BGenB.bands, hp1, ↓reduceIte]
    rw [e1, hpy]
  have hB' : BWord.bands (.X p true :: B) = some bs' := by
    simp only [BWord.bands, hB, Option.bind_some, hXb]
  have hbs'eq : bs' = bs.take p ++ (x :: y :: bs.drop (p + 2)) := by simp [hbs']
  have hlen' : p + 1 < bs'.length := by simp [hbs', hl]
  have hpx' : bs'.getD p default = x := by
    rw [hbs'eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have hpy' : bs'.getD (p + 1) default = y := by
    rw [hbs'eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have hsub : ∀ ℓ ∈ bs', ℓ ∈ bs := by
    intro ℓ hℓ
    rw [hsplit]
    rw [hbs'eq] at hℓ
    simp only [List.mem_append, List.mem_cons] at hℓ ⊢
    tauto
  have he₀ : e₀ ∉ bs := hfresh.2.2 bs hB
  have he₀' : e₀ ∉ bs' := fun h => he₀ (hsub _ h)
  have hfresh' : BWord.FreshRun e₀ T (.X p true :: B) := by
    refine ⟨hfresh.1, fun g hg => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · simp [BGenB.labels]
      · exact hfresh.2.1 g hg
    · rw [hB'] at hc
      cases hc
      exact he₀'
  have hclosed' : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ (.X p true :: B)) = some [] := by
    simpa using hclosed
  have hadmB' : BWord.AdmFrom ν [] (.X p true :: B) := ⟨hadmB, fun _ _ => by simp [BGenB.Adm]⟩
  have hbsB : ∀ ℓ ∈ bs, ν ℓ ≤ r - 2 := by
    cases B with
    | nil =>
      simp only [BWord.bandsFrom, Option.some.injEq] at hB0
      subst hB0; simp
    | cons g B₀ =>
      simp only [BWord.bandsFrom] at hB0
      obtain ⟨b₀, h1, h2⟩ := Option.bind_eq_some_iff.mp hB0
      exact hbndB.2 b₀ bs h1 h2
  have hbndB' : BWord.BoundFrom ν (r - 2) [] (.X p true :: B) := by
    refine ⟨hbndB, fun b₁ b₂ h1 h2 ℓ hℓ => ?_⟩
    rw [hB0] at h1
    cases h1
    rw [hXb] at h2
    cases h2
    exact hbsB ℓ (hsub ℓ hℓ)
  have hplain := BWord.closedVal_stop_completeness hθ₀ hr ν T (.X p true :: B) hfresh' hx hy hx' hy' hB' hpx'
    hpy' hclosed' hadmT hadmB' hbndT hbndB'
  have hRHS : T ++ [.jw p, .jw (p + 1), .X p true] ++ B = T ++ [.jw p, .jw (p + 1)] ++ (.X p true :: B) := by
    simp
  rw [hRHS, ← hplain]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hwalk i hi, mul_assoc]
  congr 1
  -- one channel
  have hi' : i ≤ min (ν x) (ν y) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hic : ν x + ν y - i ≤ r - 2 := (Finset.mem_filter.mp hi).2
  obtain ⟨hix, hiy⟩ := le_min_iff.mp hi'
  clear hi hi'
  set s := strandsBelow ν bs p with hs
  set t := ((bs.drop (p + 2)).map ν).sum with ht
  have hxm : x ∈ bs := by rw [hsplit]; simp
  have hym : y ∈ bs := by rw [hsplit]; simp
  have hxe : x ≠ e₀ := fun h => he₀ (h ▸ hxm)
  have hye : y ≠ e₀ := fun h => he₀ (h ▸ hym)
  have hss : strandsBelow ν bs' p = s := by
    rw [hs]; unfold strandsBelow; rw [hbs'eq, List.take_left' hl]
  -- the stop pair on bands carrying `u`, `v` at `p`, `p + 1`
  have hstopG : ∀ (cs : List L) (u v : L), p + 1 < cs.length → cs.getD p default = u →
      cs.getD (p + 1) default = v → e₀ ∉ cs → u ≠ e₀ → v ≠ e₀ → ν u + ν v = ν x + ν y →
      BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) cs [.V p x y, .W p e₀] =
        sh (strandsBelow ν cs p) (Vop (qE θ₀) (ν x) (ν y) i * Wop (qE θ₀) (ν u) (ν v) i) := by
    intro cs u v hc1 hcu hcv hce hue hve huv
    obtain ⟨-, htk, -, hget⟩ := fuse_bands_facts hc1 e₀
    have hsb0 : strandsBelow (Function.update ν e₀ (ν x + ν y - 2 * i)) cs p = strandsBelow ν cs p :=
      strandsBelow_update_fresh ν _ hce p
    have hsbW :
        strandsBelow (Function.update ν e₀ (ν x + ν y - 2 * i)) (cs.take p ++ [e₀] ++ cs.drop (p + 2)) p =
        strandsBelow ν cs p := by
      rw [← hsb0]; unfold strandsBelow; rw [htk]
    have hch : (ν x + ν y - (ν x + ν y - 2 * i)) / 2 = i := by omega
    have hch' : (ν u + ν v - (ν x + ν y - 2 * i)) / 2 = i := by omega
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hc1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hsb0, hsbW, hget, hcu, hcv, Function.update_of_ne hxe,
      Function.update_of_ne hye, Function.update_of_ne hue, Function.update_of_ne hve, Function.update_self,
      aHalf_sq, hch, hch', sh_mul]
  have hm1 := hstopG bs y x hp1 hpy hpx he₀ hye hxe (by omega)
  have hm2 := hstopG bs' x y hlen' hpx' hpy' he₀' hxe hye rfl
  rw [hss] at hm2
  have hVW : BWord.bandsFrom bs [.V p x y, .W p e₀] = some bs' := by
    obtain ⟨hlen, htk, hdr, -⟩ := fuse_bands_facts hp1 e₀
    simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, hlen, htk, hdr, hbs']
  have hPj : BWord.bandsFrom bs' [.jw p, .jw (p + 1)] = some bs' := by
    simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hlen', show p < bs'.length by omega, ↓reduceIte]
  have hVW' : BWord.bandsFrom bs' [.V p x y, .W p e₀] = some bs' :=
    (BWord.bandsFrom_stop_eq_jw hlen' hpx' hpy').trans hPj
  -- the words above and below do not see the channel colour
  have hT0 : BWord.bandsFrom bs' T = some [] := by
    have hB'0 : BWord.bandsFrom [] (.X p true :: B) = some bs' := by rw [← BWord.bands_eq_bandsFrom]; exact hB'
    have h := hclosed'
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB'0, Option.bind_some, BWord.bandsFrom_append, hPj,
      Option.bind_some] at h
    exact h
  have hTf : BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) bs' T =
      BWord.evalFrom (aHalf θ₀) ν bs' T :=
    (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ bs' he₀' T hT0 hfresh.1).2
  have hBf : BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) B =
      BWord.eval (aHalf θ₀) ν B := by
    rw [BWord.eval_eq_evalFrom, BWord.eval_eq_evalFrom]
    exact (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ [] List.not_mem_nil B hB0 hfresh.2.1).2
  have hXop : BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) (.X p true :: B) =
      bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) s (ν y) (ν x) *
        BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) B := by
    simp only [BWord.eval, hB, Option.map_some, Option.getD_some, BGenB.op, ↓reduceIte, hpy, hpx]
    rw [strandsBelow_update_fresh ν _ he₀ p, Function.update_of_ne hxe, Function.update_of_ne hye]
  rw [BWord.eval_append _ _ _ hB, BWord.evalFrom_append _ _ _ hVW, hm1,
    BWord.eval_append _ _ _ hB', BWord.evalFrom_append _ _ _ hVW', hm2, hXop, hTf, hBf]
  -- continuity of `T` and `B` in the angle
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hwin' : bandStrands ν bs' = s + (ν x + ν y) + t := by
    unfold bandStrands; rw [hbs'eq]; simp [List.map_append, List.sum_append, hs, ht, strandsBelow]; ring
  have hwin : bandStrands ν bs = s + (ν x + ν y) + t := by
    unfold bandStrands; conv_lhs => rw [hsplit]
    simp [List.map_append, List.sum_append, hs, ht, strandsBelow]; ring
  have hTc : EntryCont (s + (ν x + ν y) + t) 0 (fun θ => BWord.evalFrom (aHalf θ) ν bs' T) θ₀ :=
    (BWord.entryCont_evalFrom θ₀ hd ν bs' 0 T hT0 hadmT (hbndT.mono (by omega))).cast_counts
    (by rw [hwin', add_zero]) (by simp [bandStrands])
  have hBc : EntryCont 0 (s + (ν x + ν y) + t) (fun θ => BWord.eval (aHalf θ) ν B) θ₀ :=
    ((BWord.entryCont_evalFrom θ₀ hd ν [] 0 B hB0 hadmB (hbndB.mono (by omega))).congr
    fun θ => (BWord.eval_eq_evalFrom (aHalf θ) ν B).symm).cast_counts (by simp [bandStrands])
    (by rw [hwin, add_zero])
  have key := closedVal_twist_channel_root hθ₀ hr (s := s) (t := t) hix hiy hx' hy' (by omega) hTc hBc
  simp only [mul_assoc] at key ⊢
  exact key.symm


/-- **Long completeness at a reversed stop, inverse sense**: as `BWord.closedVal_longCompleteness_core_twisted`,
with the inverse crossing `X p false` in the joined word `T ++ [jw p, jw (p + 1), X p false] ++ B` and the weight
`κ_i⁻¹ λ_i⁻¹`, `λ_i = twistEig (aHalf θ₀) (ν x) (ν y) i` (the twist eigenvalue is symmetric in the legs,
`twistEig_comm`). The hypotheses are those of the direct sense; `hwalk` and `hMMtw` stay named. -/
theorem BWord.closedVal_longCompleteness_core_twisted_inv {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r)    (ν : L → ℕ) {e₀ x y : L} {p : ℕ} (w w' T B : BWord L) (hfresh : BWord.FreshRun e₀ T B)
    (hx : 1 ≤ ν x) (hy : 1 ≤ ν y) (hx' : ν x ≤ r - 2) (hy' : ν y ≤ r - 2) {bs : List L}
    (hB : BWord.bands B = some bs) (hpy : bs.getD p default = y) (hpx : bs.getD (p + 1) default = x)
    (hclosed : BWord.bands (T ++ [.jw p, .jw (p + 1), .X p false] ++ B) = some [])
    (hadmT : BWord.AdmFrom ν (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T) (hadmB : BWord.AdmFrom ν [] B)
    (hbndT : BWord.BoundFrom ν (r - 2) (bs.take p ++ [x, y] ++ bs.drop (p + 2)) T)
    (hbndB : BWord.BoundFrom ν (r - 2) [] B)
    (hwalk : ∀ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
      closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
        closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w'))
    (hMMtw : w' = T ++ [.V p x y, .W p e₀] ++ B) :
    ∑ i ∈ (Finset.range (min (ν x) (ν y) + 1)).filter (fun i => ν x + ν y - i ≤ r - 2),
        (kapRec (qE θ₀) (ν x) (ν y) i)⁻¹ * (twistEig (aHalf θ₀) (ν x) (ν y) i)⁻¹ *
          closedVal (BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) w) =
      closedVal (BWord.eval (aHalf θ₀) ν (T ++ [.jw p, .jw (p + 1), .X p false] ++ B)) := by
  classical
  subst hMMtw
  set bs' := bs.take p ++ [x, y] ++ bs.drop (p + 2) with hbs'
  have hB0 : BWord.bandsFrom [] B = some bs := by rw [← BWord.bands_eq_bandsFrom]; exact hB
  have hp1 : p + 1 < bs.length := by
    by_contra hn
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB0, Option.bind_some, BWord.bandsFrom_append] at hclosed
    simp [BWord.bandsFrom, BGenB.bands, hn] at hclosed
  have hp0 : p < bs.length := by omega
  have hl : (bs.take p).length = p := List.length_take_of_le (by omega)
  have hsplit := eq_take_pair_drop hp1
  rw [hpy, hpx] at hsplit
  have e1 : bs.getD (p + 1) (bs.getD p default) = x := by
    rw [List.getD_eq_getElem _ _ hp1, ← List.getD_eq_getElem _ default hp1]; exact hpx
  have hXb : (BGenB.X p false : BGenB L).bands bs = some bs' := by
    simp only [BGenB.bands, hp1, ↓reduceIte]
    rw [e1, hpy]
  have hB' : BWord.bands (.X p false :: B) = some bs' := by
    simp only [BWord.bands, hB, Option.bind_some, hXb]
  have hbs'eq : bs' = bs.take p ++ (x :: y :: bs.drop (p + 2)) := by simp [hbs']
  have hlen' : p + 1 < bs'.length := by simp [hbs', hl]
  have hpx' : bs'.getD p default = x := by
    rw [hbs'eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have hpy' : bs'.getD (p + 1) default = y := by
    rw [hbs'eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]; simp
  have hsub : ∀ ℓ ∈ bs', ℓ ∈ bs := by
    intro ℓ hℓ
    rw [hsplit]
    rw [hbs'eq] at hℓ
    simp only [List.mem_append, List.mem_cons] at hℓ ⊢
    tauto
  have he₀ : e₀ ∉ bs := hfresh.2.2 bs hB
  have he₀' : e₀ ∉ bs' := fun h => he₀ (hsub _ h)
  have hfresh' : BWord.FreshRun e₀ T (.X p false :: B) := by
    refine ⟨hfresh.1, fun g hg => ?_, fun c hc => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · simp [BGenB.labels]
      · exact hfresh.2.1 g hg
    · rw [hB'] at hc
      cases hc
      exact he₀'
  have hclosed' : BWord.bands (T ++ [.jw p, .jw (p + 1)] ++ (.X p false :: B)) = some [] := by
    simpa using hclosed
  have hadmB' : BWord.AdmFrom ν [] (.X p false :: B) := ⟨hadmB, fun _ _ => by simp [BGenB.Adm]⟩
  have hbsB : ∀ ℓ ∈ bs, ν ℓ ≤ r - 2 := by
    cases B with
    | nil =>
      simp only [BWord.bandsFrom, Option.some.injEq] at hB0
      subst hB0; simp
    | cons g B₀ =>
      simp only [BWord.bandsFrom] at hB0
      obtain ⟨b₀, h1, h2⟩ := Option.bind_eq_some_iff.mp hB0
      exact hbndB.2 b₀ bs h1 h2
  have hbndB' : BWord.BoundFrom ν (r - 2) [] (.X p false :: B) := by
    refine ⟨hbndB, fun b₁ b₂ h1 h2 ℓ hℓ => ?_⟩
    rw [hB0] at h1
    cases h1
    rw [hXb] at h2
    cases h2
    exact hbsB ℓ (hsub ℓ hℓ)
  have hplain := BWord.closedVal_stop_completeness hθ₀ hr ν T (.X p false :: B) hfresh' hx hy hx' hy' hB' hpx'
    hpy' hclosed' hadmT hadmB' hbndT hbndB'
  have hRHS : T ++ [.jw p, .jw (p + 1), .X p false] ++ B = T ++ [.jw p, .jw (p + 1)] ++ (.X p false :: B) := by
    simp
  rw [hRHS, ← hplain]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hwalk i hi, mul_assoc]
  congr 1
  -- one channel
  have hi' : i ≤ min (ν x) (ν y) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have hic : ν x + ν y - i ≤ r - 2 := (Finset.mem_filter.mp hi).2
  obtain ⟨hix, hiy⟩ := le_min_iff.mp hi'
  clear hi hi'
  set s := strandsBelow ν bs p with hs
  set t := ((bs.drop (p + 2)).map ν).sum with ht
  have hxm : x ∈ bs := by rw [hsplit]; simp
  have hym : y ∈ bs := by rw [hsplit]; simp
  have hxe : x ≠ e₀ := fun h => he₀ (h ▸ hxm)
  have hye : y ≠ e₀ := fun h => he₀ (h ▸ hym)
  have hss : strandsBelow ν bs' p = s := by
    rw [hs]; unfold strandsBelow; rw [hbs'eq, List.take_left' hl]
  -- the stop pair on bands carrying `u`, `v` at `p`, `p + 1`
  have hstopG : ∀ (cs : List L) (u v : L), p + 1 < cs.length → cs.getD p default = u →
      cs.getD (p + 1) default = v → e₀ ∉ cs → u ≠ e₀ → v ≠ e₀ → ν u + ν v = ν x + ν y →
      BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) cs [.V p x y, .W p e₀] =
        sh (strandsBelow ν cs p) (Vop (qE θ₀) (ν x) (ν y) i * Wop (qE θ₀) (ν u) (ν v) i) := by
    intro cs u v hc1 hcu hcv hce hue hve huv
    obtain ⟨-, htk, -, hget⟩ := fuse_bands_facts hc1 e₀
    have hsb0 : strandsBelow (Function.update ν e₀ (ν x + ν y - 2 * i)) cs p = strandsBelow ν cs p :=
      strandsBelow_update_fresh ν _ hce p
    have hsbW :
        strandsBelow (Function.update ν e₀ (ν x + ν y - 2 * i)) (cs.take p ++ [e₀] ++ cs.drop (p + 2)) p =
        strandsBelow ν cs p := by
      rw [← hsb0]; unfold strandsBelow; rw [htk]
    have hch : (ν x + ν y - (ν x + ν y - 2 * i)) / 2 = i := by omega
    have hch' : (ν u + ν v - (ν x + ν y - 2 * i)) / 2 = i := by omega
    simp only [BWord.evalFrom, BWord.bandsFrom, BGenB.bands, Option.bind_some, hc1, ↓reduceIte, Option.map_some,
      Option.getD_some, mul_one, BGenB.op, hsb0, hsbW, hget, hcu, hcv, Function.update_of_ne hxe,
      Function.update_of_ne hye, Function.update_of_ne hue, Function.update_of_ne hve, Function.update_self,
      aHalf_sq, hch, hch', sh_mul]
  have hm1 := hstopG bs y x hp1 hpy hpx he₀ hye hxe (by omega)
  have hm2 := hstopG bs' x y hlen' hpx' hpy' he₀' hxe hye rfl
  rw [hss] at hm2
  have hVW : BWord.bandsFrom bs [.V p x y, .W p e₀] = some bs' := by
    obtain ⟨hlen, htk, hdr, -⟩ := fuse_bands_facts hp1 e₀
    simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hp1, ↓reduceIte, hlen, htk, hdr, hbs']
  have hPj : BWord.bandsFrom bs' [.jw p, .jw (p + 1)] = some bs' := by
    simp only [BWord.bandsFrom, BGenB.bands, Option.bind_some, hlen', show p < bs'.length by omega, ↓reduceIte]
  have hVW' : BWord.bandsFrom bs' [.V p x y, .W p e₀] = some bs' :=
    (BWord.bandsFrom_stop_eq_jw hlen' hpx' hpy').trans hPj
  -- the words above and below do not see the channel colour
  have hT0 : BWord.bandsFrom bs' T = some [] := by
    have hB'0 : BWord.bandsFrom [] (.X p false :: B) = some bs' := by rw [← BWord.bands_eq_bandsFrom]; exact hB'
    have h := hclosed'
    rw [BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, hB'0, Option.bind_some, BWord.bandsFrom_append, hPj,
      Option.bind_some] at h
    exact h
  have hTf : BWord.evalFrom (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) bs' T =
      BWord.evalFrom (aHalf θ₀) ν bs' T :=
    (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ bs' he₀' T hT0 hfresh.1).2
  have hBf : BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) B =
      BWord.eval (aHalf θ₀) ν B := by
    rw [BWord.eval_eq_evalFrom, BWord.eval_eq_evalFrom]
    exact (BWord.evalFrom_update_fresh (aHalf θ₀) ν _ [] List.not_mem_nil B hB0 hfresh.2.1).2
  have hXop : BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) (.X p false :: B) =
      bundleX ((aHalf θ₀ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ₀)) s (ν y) (ν x) *
        BWord.eval (aHalf θ₀) (Function.update ν e₀ (ν x + ν y - 2 * i)) B := by
    simp only [BWord.eval, hB, Option.map_some, Option.getD_some, BGenB.op, Bool.false_eq_true, ↓reduceIte, hpy, hpx]
    rw [strandsBelow_update_fresh ν _ he₀ p, Function.update_of_ne hxe, Function.update_of_ne hye]
  rw [BWord.eval_append _ _ _ hB, BWord.evalFrom_append _ _ _ hVW, hm1,
    BWord.eval_append _ _ _ hB', BWord.evalFrom_append _ _ _ hVW', hm2, hXop, hTf, hBf]
  -- continuity of `T` and `B` in the angle
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hwin' : bandStrands ν bs' = s + (ν x + ν y) + t := by
    unfold bandStrands; rw [hbs'eq]; simp [List.map_append, List.sum_append, hs, ht, strandsBelow]; ring
  have hwin : bandStrands ν bs = s + (ν x + ν y) + t := by
    unfold bandStrands; conv_lhs => rw [hsplit]
    simp [List.map_append, List.sum_append, hs, ht, strandsBelow]; ring
  have hTc : EntryCont (s + (ν x + ν y) + t) 0 (fun θ => BWord.evalFrom (aHalf θ) ν bs' T) θ₀ :=
    (BWord.entryCont_evalFrom θ₀ hd ν bs' 0 T hT0 hadmT (hbndT.mono (by omega))).cast_counts
    (by rw [hwin', add_zero]) (by simp [bandStrands])
  have hBc : EntryCont 0 (s + (ν x + ν y) + t) (fun θ => BWord.eval (aHalf θ) ν B) θ₀ :=
    ((BWord.entryCont_evalFrom θ₀ hd ν [] 0 B hB0 hadmB (hbndB.mono (by omega))).congr
    fun θ => (BWord.eval_eq_evalFrom (aHalf θ) ν B).symm).cast_counts (by simp [bandStrands])
    (by rw [hwin, add_zero])
  have key := closedVal_twist_channel_root_inv hθ₀ hr (s := s) (t := t) hix hiy hx' hy' (by omega) hTc hBc
  simp only [mul_assoc] at key ⊢
  exact key.symm


/-- The hypotheses of the reversed stop on a concrete instance: legs of colour `1`, `1` (labels `1`, `4`) delivered
reversed by a cup, a fusion into the colour `2` and a split; `T` a cap; the fresh label `5`. -/
theorem nonVacuity_twistedStop_hyps : let ν : ℕ → ℕ := fun ℓ => ℓ % 3
    let T : BWord ℕ := [.cap 0]
    let B : BWord ℕ := [.V 0 4 1, .W 0 2, .cup 0 1]
    BWord.FreshRun 5 T B ∧ BWord.bands B = some [4, 1] ∧
    BWord.bands (T ++ [.jw 0, .jw (0 + 1), .X 0 true] ++ B) = some [] ∧
    BWord.AdmFrom ν (([4, 1] : List ℕ).take 0 ++ [1, 4] ++ ([4, 1] : List ℕ).drop (0 + 2)) T ∧
    BWord.AdmFrom ν [] B ∧
    BWord.BoundFrom ν (4 - 2) (([4, 1] : List ℕ).take 0 ++ [1, 4] ++ ([4, 1] : List ℕ).drop (0 + 2)) T ∧
    BWord.BoundFrom ν (4 - 2) [] B := by
  intro ν T B
  refine ⟨⟨?_, ?_, ?_⟩, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro g hg; simp [T] at hg; subst hg; simp [BGenB.labels]
  · intro g hg; simp [B] at hg; rcases hg with rfl | rfl | rfl <;> simp [BGenB.labels]
  · intro bs h
    have hb : BWord.bands B = some [4, 1] := by decide
    rw [hb] at h; cases h; decide
  · simp [T, BWord.AdmFrom, BWord.bandsFrom, BGenB.Adm, ν]
  · simp only [B, BWord.AdmFrom, BWord.bandsFrom, BGenB.bands]
    refine ⟨⟨⟨trivial, fun _ _ => by simp [BGenB.Adm]⟩, fun bs h => ?_⟩, fun bs h => ?_⟩
    · have e : (some ([] : List ℕ)).bind (BGenB.cup 0 1 : BGenB ℕ).bands = some [1, 1] := by decide
      rw [e] at h; cases h; exact ⟨0, by simp [ν]⟩
    · have e : ((some ([] : List ℕ)).bind (BGenB.cup 0 1 : BGenB ℕ).bands).bind (BGenB.W 0 2).bands =
          some [2] := by
        decide
      rw [e] at h; cases h; exact ⟨0, by simp [ν]⟩
  · simp [T, BWord.BoundFrom, BWord.bandsFrom, BGenB.bands, ν]
  · simp [B, BWord.BoundFrom, BWord.bandsFrom, BGenB.bands, ν]

/-- Non-vacuity of `BWord.closedVal_longCompleteness_core_twisted`: the theorem applied to the instance of
`nonVacuity_twistedStop_hyps` at `r = 4`, `θ₀ = π / 4`, with the walk taken as the stop word itself, every
hypothesis discharged. Both channels `i = 0, 1` of the legs `(1, 1)` pass the filter `ν x + ν y - i ≤ r - 2`. -/
example :=
  have h := nonVacuity_twistedStop_hyps
  BWord.closedVal_longCompleteness_core_twisted (r := 4) (θ₀ := Real.pi / 4) (ν := fun ℓ : ℕ => ℓ % 3)
    (e₀ := 5) (x := 1) (y := 4) (p := 0) (bs := [4, 1]) (Or.inl (by norm_num)) (by norm_num)
    ([.cap 0] ++ [.V 0 1 4, .W 0 5] ++ [.V 0 4 1, .W 0 2, .cup 0 1])
    ([.cap 0] ++ [.V 0 1 4, .W 0 5] ++ [.V 0 4 1, .W 0 2, .cup 0 1]) [.cap 0] [.V 0 4 1, .W 0 2, .cup 0 1] h.1
    (by decide) (by decide) (by decide) (by decide) h.2.1 rfl rfl h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2 (fun _ _ => rfl) rfl

/-- Non-vacuity of `BWord.closedVal_longCompleteness_core_twisted_inv`: the instance of `nonVacuity_twistedStop_hyps`
with the inverse crossing in the joined word, at `r = 4`, `θ₀ = π / 4`, every hypothesis discharged. -/
example :=
  have h := nonVacuity_twistedStop_hyps
  BWord.closedVal_longCompleteness_core_twisted_inv (r := 4) (θ₀ := Real.pi / 4) (ν := fun ℓ : ℕ => ℓ % 3)
    (e₀ := 5) (x := 1) (y := 4) (p := 0) (bs := [4, 1]) (Or.inl (by norm_num)) (by norm_num)
    ([.cap 0] ++ [.V 0 1 4, .W 0 5] ++ [.V 0 4 1, .W 0 2, .cup 0 1])
    ([.cap 0] ++ [.V 0 1 4, .W 0 5] ++ [.V 0 4 1, .W 0 2, .cup 0 1]) [.cap 0] [.V 0 4 1, .W 0 2, .cup 0 1] h.1
    (by decide) (by decide) (by decide) (by decide) h.2.1 rfl rfl (by decide) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2 (fun _ _ => rfl) rfl

end Lightlike.TemperleyLieb
