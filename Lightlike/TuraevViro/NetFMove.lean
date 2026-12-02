import Lightlike.TemperleyLieb.MirrorTree
import Lightlike.TemperleyLieb.RecouplingKL
import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.FusionRootLimit
import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TuraevViro.KLContinuityRoot
import Lightlike.TuraevViro.LadderCoefTL
import Lightlike.TuraevViro.HexagonRoot

/-!
# The F-move in a slot of a closed word

At a root of unity `q = e^{±iπ/r}`, inside a closed word `T · sh s X · B`, the first-bracketing tree vector
`UL(a, b, c; e, d)` of three blocks (inner colour `E = a + b - 2e`, total `D = E + c - 2d`) is replaced by the sum,
over the colours `F` of the blocks `b, c` with `(b, c, F)` and `(a, F, D)` within the level, of the F-move coefficient
`Fcoef = Δ_F · Tet[b c E; D a F] / (θ(b, c, F) θ(a, F, D))` times the second-bracketing tree vector
(`closedVal_slot_fmove`).

* At generic `q`: the expansion of `UL` in the second-bracketing basis (`UL_expand_UR`), from the mirrored expansion
  (`expansion`, `reflect_UL`), and the channel identity on the blocks `b, c` (`sh_VW_mul_UL`).
* At the root: completeness on the blocks `b, c` in the slot (`closedVal_UL_complete_root`, from
  `closedVal_mid_band_Qab_root`); each in-level channel by continuity from generic angles
  (`closedVal_VW_UL_root`, `closedVal_slot_root_of_eventually`); a channel with `(a, F, D)` out of the level vanishes
  (`closedVal_VW_UL_root_out`: completeness on the blocks `a, F` and channel selection), where the recoupling
  coefficient itself has no limit; the recoupling coefficient at the root is `Fcoef` (`klCoef_root_Fcoef`).

The blocks `b, c` are nonempty (`1 ≤ b`, `1 ≤ c`). The dual move (on `W_d W_e`) is not stated here.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The first bracketing in the second-bracketing basis** at generic `q`. -/
theorem UL_expand_UR [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d : ℕ} (hcb : 1 ≤ c + b)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) :
    UL q a b c e d = ∑ g : Fin (min c b + 1), ∑ h : Fin (min (c + b - 2 * g) a + 1),
      Fc q c b a g h e d • UR q a b c g h := by
  have hd' : ∀ j, j ≤ c + b + a → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hq2' : ∀ j, 1 ≤ j → j ≤ c + b + a + 1 → (q : k) ^ (2 * j) ≠ 1 := fun j h1 h2 => hq2 j h1 (by omega)
  -- the expansion of the mirrored second bracketing, with the coefficients `Fc`
  have hexp := expansion q hδ c b a e d hcb hd' hq2' heb hea hdc (by omega)
  have hexp' : UR q c b a e d = ∑ g : Fin (min c b + 1), ∑ h : Fin (min (c + b - 2 * g) a + 1),
      Fc q c b a g h e d • UL q c b a g h := by
    rw [hexp]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    unfold Fc
    rw [ite_eq_left ⟨Nat.lt_succ_iff.mp g.2, Nat.lt_succ_iff.mp h.2⟩]
  set N := a + b + c
  set D := a + b - 2 * e + c - 2 * d
  have hρL := reflect_UL q a b c e d heb hea hdc hdA (fun j hj => hd j (by omega))
  have hρN := reflectOp_mul_self (k := k) N
  have hρD := reflectOp_mul_self (k := k) D
  -- UL = ρ_N (UR(c,b,a) ρ_D)
  have h1 : UL q a b c e d = reflectOp k N * (UR q c b a e d * reflectOp k D) := by
    rw [← hρL, ← mul_assoc, hρN, one_mul]
  rw [h1, hexp', sum_mul, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have hg := Nat.lt_succ_iff.mp g.2
  have hh := Nat.lt_succ_iff.mp h.2
  have hgc : (g : ℕ) ≤ c := hg.trans (min_le_left _ _)
  have hgb : (g : ℕ) ≤ b := hg.trans (min_le_right _ _)
  have hhC : (h : ℕ) ≤ c + b - 2 * g := hh.trans (min_le_left _ _)
  have hha : (h : ℕ) ≤ a := hh.trans (min_le_right _ _)
  by_cases hF : Fc q c b a g h e d = 0
  · rw [hF, zero_smul, zero_smul, zero_mul, mul_zero]
  · have htot := Fc_total q hδ c b a g h e d (by omega) hd' heb hea hdc (by omega) hF
    -- reflect the mirrored first bracketing back
    have hρ' := reflect_UL q c b a g h hgb hgc hha hhC (fun j hj => hd j (by omega))
    rw [show c + b + a = N by omega, show c + b - 2 * g + a - 2 * h = D by omega] at hρ'
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, hρ', mul_assoc, hρD, mul_one]

/-- The projector of the second block is absorbed by a vertex. -/
lemma sh_jwAt_mul_Vop (q : kˣ) {a F h : ℕ} (hd : ∀ j, j < F → chebD (loopVal q) j ≠ 0) :
    sh a (jwAt q 0 F) * Vop q a F h = Vop q a F h := by
  have hid : (jwAt q a F : Module.End k (ModelSpace k)) * jwAt q a F = jwAt q a F := by
    have := congrArg (sh a) (jwAt_idem (k := k) q (le_refl F) hd)
    rwa [sh_mul, sh_jwAt, zero_add] at this
  have hc := jwAt_comm_jwAt (k := k) q (le_refl a) F
  unfold Vop Qab
  rw [sh_jwAt, zero_add]
  simp only [← mul_assoc]
  rw [← hc, mul_assoc (jwAt q 0 a), hid]

/-- **The generic Schur identity**: the second-bracketing vertex of channel `f` on the blocks `b, c` applied to the
first-bracketing tree vector is a multiple of the vertex `V(a, b + c - 2f)` of the matching total. -/
theorem shW_mul_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d f : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c) :
    sh a (Wop q b c f) * UL q a b c e d = ∑ h : Fin (min (c + b - 2 * f) a + 1),
      (Fc q c b a f h e d * kapRec q b c f) • Vop q a (b + c - 2 * f) h := by
  rw [UL_expand_UR q hδ (by omega) hd hq2 hea heb hdc hdA, mul_sum]
  have hfm : f < min c b + 1 := Nat.lt_succ_of_le (le_min hfc hfb)
  rw [sum_eq_single ⟨f, hfm⟩]
  · rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    unfold UR
    rw [mul_smul_comm, ← mul_assoc, ← sh_mul,
      Wop_mul_Vop q b c f hfb hfc (fun j hj => hd j (by omega)), sh_smul, smul_mul_assoc,
      sh_jwAt_mul_Vop q (fun j hj => hd j (by omega)), smul_smul]
  · intro g _ hg
    rw [mul_sum]
    refine sum_eq_zero fun h _ => ?_
    have hgc : (g : ℕ) ≤ c := (Nat.lt_succ_iff.mp g.2).trans (min_le_left _ _)
    have hgb : (g : ℕ) ≤ b := (Nat.lt_succ_iff.mp g.2).trans (min_le_right _ _)
    have hne : (g : ℕ) ≠ f := fun h' => hg (Fin.ext h')
    unfold UR
    rw [mul_smul_comm, ← mul_assoc, ← sh_mul,
      channel_orth q b c f g hb hc hfb hfc hgb hgc (fun t ht => hd t (by omega))
        (lamRec_ne q b c f g hfb hfc hgb hgc (Ne.symm hne) (fun j h1 h2 => hq2 j h1 (by omega))),
      sh_zero, zero_mul, smul_zero]
  · intro h; exact absurd (mem_univ _) h

/-! ### Continuity at the root -/

/-- **Equal near a point, continuous at it**: equal at it. -/
lemma eq_of_eventually_ne {f g : ℝ → ℂ} {θ₀ : ℝ} (hf : ContinuousAt f θ₀) (hg : ContinuousAt g θ₀)
    (h : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ, f θ = g θ) : f θ₀ = g θ₀ :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ hθ => hθ.symm))

/-- **The first-bracketing tree vector** has continuous entries, from the window `m` of the total to `m + 2(e + d)`. -/
lemma entryCont_UL {a b c e d m N : ℕ} (θ₀ : ℝ) (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e)
    (hm : a + b - 2 * e + c - 2 * d ≤ m) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hE : a + b - 2 * e ≤ N)
    (hD : a + b - 2 * e + c - 2 * d ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont m (m + 2 * d + 2 * e) (fun θ => (UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have h2 := entryCont_sh_Vop (p := 0) (x := a + b - 2 * e) (y := c) (f := d) (m := m) θ₀ hdA hdc (by omega) hE hc hD hd
  have h1 := entryCont_sh_Vop (p := 0) (x := a) (y := b) (f := e) (m := m + 2 * d) θ₀ hea heb (by omega) ha hb hE hd
  refine (h1.mul h2).congr fun θ => ?_
  simp only [sh_zero_left, UL]

/-- **The second-bracketing tree vector** has continuous entries, from the window `m` of the total to `m + 2(h + f)`. -/
lemma entryCont_UR {a b c f h m N : ℕ} (θ₀ : ℝ) (hfb : f ≤ b) (hfc : f ≤ c) (hha : h ≤ a)
    (hhF : h ≤ b + c - 2 * f) (hm : a + (b + c - 2 * f) - 2 * h ≤ m) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (hF : b + c - 2 * f ≤ N) (hD : a + (b + c - 2 * f) - 2 * h ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont m (m + 2 * h + 2 * f) (fun θ => (UR (qE θ) a b c f h : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have h2 := entryCont_sh_Vop (p := 0) (x := a) (y := b + c - 2 * f) (f := h) (m := m) θ₀ hha hhF (by omega) ha hF hD hd
  have h1 := entryCont_sh_Vop (p := a) (x := b) (y := c) (f := f) (m := m + 2 * h) θ₀ hfb hfc (by omega) hb hc hF hd
  refine (h1.mul h2).congr fun θ => ?_
  simp only [sh_zero_left, UR]

/-- **The projector on the blocks `b, c` is absorbed** by the first-bracketing tree vector, at generic `q`. -/
theorem sh_Qab_mul_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d : ℕ} (hcb : 1 ≤ c + b)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) :
    sh a (Qab q b c) * UL q a b c e d = UL q a b c e d := by
  rw [UL_expand_UR q hδ hcb hd hq2 hea heb hdc hdA, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  unfold UR
  rw [mul_smul_comm, ← mul_assoc, ← sh_mul, Qab_mul_Vop q b c (fun j hj => hd j (by omega))]

/-- **The channel `f` on the blocks `b, c`** applied to the first-bracketing tree vector, at generic `q`. -/
theorem sh_VW_mul_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d f : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c) :
    sh a (Vop q b c f * Wop q b c f) * UL q a b c e d = ∑ h : Fin (min (c + b - 2 * f) a + 1),
      (Fc q c b a f h e d * kapRec q b c f) • UR q a b c f h := by
  rw [sh_mul, mul_assoc, shW_mul_UL q hδ hb hc hd hq2 hea heb hdc hdA hfb hfc, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_smul_comm]
  rfl

/-- A slotted closed word with continuous entries has a continuous value. -/
lemma continuousAt_closedVal_slot {s t nT nB : ℕ} {θ₀ : ℝ} {T B X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hTc : EntryCont (s + nT + t) 0 T θ₀) (hBc : EntryCont 0 (s + nB + t) B θ₀)
    (hX : EntryCont (nB + t) (nT + t) X θ₀) :
    ContinuousAt (fun θ => closedVal (T θ * sh s (X θ) * B θ)) θ₀ := by
  have hXs := (hX.sh s).cast (show s + (nT + t) = s + nT + t by omega)
  have hBc' := hBc.cast (show s + nB + t = s + (nB + t) by omega)
  exact ((hTc.mul hXs).mul hBc').continuousAt_closedVal

/-- **From generic to the root**: a slotted identity `X = c · Y` near `θ₀`, with continuous entries and a continuous
coefficient, holds for the closed values at `θ₀`. -/
lemma closedVal_slot_root_of_eventually {s t nT nB : ℕ} {θ₀ : ℝ} {T B X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    {c : ℝ → ℂ} (hTc : EntryCont (s + nT + t) 0 T θ₀) (hBc : EntryCont 0 (s + nB + t) B θ₀)
    (hX : EntryCont (nB + t) (nT + t) X θ₀) (hY : EntryCont (nB + t) (nT + t) Y θ₀) (hc : ContinuousAt c θ₀)
    (h : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ, X θ = c θ • Y θ) :
    closedVal (T θ₀ * sh s (X θ₀) * B θ₀) = c θ₀ * closedVal (T θ₀ * sh s (Y θ₀) * B θ₀) := by
  refine eq_of_eventually_ne (f := fun θ => closedVal (T θ * sh s (X θ) * B θ))
    (g := fun θ => c θ * closedVal (T θ * sh s (Y θ) * B θ)) (continuousAt_closedVal_slot hTc hBc hX)
    (hc.mul (continuousAt_closedVal_slot hTc hBc hY)) ?_
  filter_upwards [h] with θ hθ
  rw [hθ, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]

/-- The channel of the swapped coefficient that survives (`Fc_total`), as a number. -/
lemma fmove_channel_eq {a b c e d f h' : ℕ} (hea : e ≤ a) (heb : e ≤ b) (hfb : f ≤ b) (hfc : f ≤ c) (hdc : d ≤ c)
    (hdA : d ≤ a + b - 2 * e) (hha : h' ≤ a) (hhF : h' ≤ c + b - 2 * f)
    (h : c + b - 2 * f + a - 2 * h' = c + (b + a - 2 * e) - 2 * d) :
    h' = (a + (b + c - 2 * f) - (a + b - 2 * e + c - 2 * d)) / 2 := by
  omega

/-- **One channel at the root** (the triad `(a, F, D)` within the level): the channel `f` on the blocks `b, c` applied
to the first-bracketing tree vector, closed in a slot, is `κ_f · klCoef` times the second-bracketing tree vector of the
matching total. -/
theorem closedVal_VW_UL_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c e d f : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (he : e ≤ min a b) (hdm : d ≤ min (a + b - 2 * e) c) (hf : f ≤ min b c)
    (hab : qAdm r a b (a + b - 2 * e)) (hEc : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (hbcF : qAdm r b c (b + c - 2 * f)) (haFD : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d))
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hTc : EntryCont (s + (a + b + c) + t) 0 T θ₀) (hBc : EntryCont 0 (s + (a + b - 2 * e + c - 2 * d) + t) B θ₀) :
    closedVal (T θ₀ * sh s (sh a (Vop (qE θ₀) b c f * Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d) * B θ₀) =
      (klCoef (qE θ₀) c b a f ((a + (b + c - 2 * f) - (a + b - 2 * e + c - 2 * d)) / 2) e d *
        kapRec (qE θ₀) b c f) *
        closedVal (T θ₀ * sh s (UR (qE θ₀) a b c f ((a + (b + c - 2 * f) - (a + b - 2 * e + c - 2 * d)) / 2)) *
          B θ₀) := by
  obtain ⟨hab1, hab2⟩ := hab
  obtain ⟨hEc1, hEc2⟩ := hEc
  obtain ⟨hbc1, hbc2⟩ := hbcF
  obtain ⟨haF1, haF2⟩ := haFD
  unfold Lightlike.Pentagon.Tri at hab1 hEc1 hbc1 haF1
  set E := a + b - 2 * e with hE
  set D := E + c - 2 * d with hD
  set F := b + c - 2 * f with hF
  set h := (a + F - D) / 2 with hh
  clear_value h F D E
  have hea : e ≤ a := he.trans (min_le_left _ _)
  have heb : e ≤ b := he.trans (min_le_right _ _)
  have hdc : d ≤ c := hdm.trans (min_le_right _ _)
  have hdA : d ≤ a + b - 2 * e := by have := hdm.trans (min_le_left _ _); omega
  have hfb : f ≤ b := hf.trans (min_le_left _ _)
  have hfc : f ≤ c := hf.trans (min_le_right _ _)
  have hha : h ≤ a := by omega
  have hhF : h ≤ b + c - 2 * f := by omega
  have hDh : a + F - 2 * h = D := by omega
  have hL : r - 2 + 1 ≤ r - 1 := by omega
  have hd0 : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  -- continuity of the two sides and of the coefficient
  have hUL := (entryCont_UL (m := D + t) (N := r - 1) θ₀ hea heb hdc hdA (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hd0).cast (show D + t + 2 * d + 2 * e = a + b + c + t by omega)
  have hW := entryCont_sh_Wop (p := a) (x := b) (y := c) (f := f) (m := a + b + c + t - 2 * f) (N := r - 1) θ₀ hfb hfc
    (by omega) (by omega) (by omega) (by omega) hd0
  have hV := entryCont_sh_Vop (p := a) (x := b) (y := c) (f := f) (m := a + b + c + t - 2 * f) (N := r - 1) θ₀ hfb hfc
    (by omega) (by omega) (by omega) (by omega) hd0
  have hW' := hW.cast (show a + b + c + t - 2 * f = a + b + c + t - 2 * f from rfl)
  have hVW : EntryCont (a + b + c + t) (a + b + c + t)
      (fun θ => sh a (Vop (qE θ) b c f * Wop (qE θ) b c f : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
    have e1 : a + b + c + t - 2 * f + 2 * f = a + b + c + t := by omega
    have := (hV.cast e1).mul (by rw [e1] at hW; exact hW)
    exact this.congr fun θ => by rw [sh_mul]
  have hX : EntryCont (D + t) (a + b + c + t) (fun θ => sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) *
      UL (qE θ) a b c e d) θ₀ := hVW.mul hUL
  have hY := (entryCont_UR (m := D + t) (N := r - 1) θ₀ hfb hfc hha hhF (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hd0).cast (show D + t + 2 * h + 2 * f = a + b + c + t by omega)
  have hFc : c + b - 2 * f = F := by omega
  have hDc : F + a - 2 * h = D := by omega
  have hEb : b + a - 2 * e = E := by omega
  have h1 : qAdm r c b (c + b - 2 * f) := by rw [hFc]; exact qAdm_swap12 ⟨hbc1, hbc2⟩
  have h2 : qAdm r (c + b - 2 * f) a (c + b - 2 * f + a - 2 * h) := by
    rw [hFc, hDc]; exact qAdm_swap12 ⟨haF1, haF2⟩
  have h3 : qAdm r b a (b + a - 2 * e) := by rw [hEb]; exact qAdm_swap12 ⟨hab1, hab2⟩
  have h4 : qAdm r c (b + a - 2 * e) (c + b - 2 * f + a - 2 * h) := by
    rw [hFc, hDc, hEb]; exact qAdm_swap12 ⟨hEc1, hEc2⟩
  have hcont : ContinuousAt (fun θ => klCoef (qE θ) c b a f h e d * kapRec (qE θ) b c f) θ₀ :=
    (continuousAt_klCoef_root hθ₀ hr h1 h2 h3 h4).mul (continuousAt_kapRec θ₀ f b c (fun j hj => hd0 j (by omega)))
  have hev : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ,
      (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) =
        (klCoef (qE θ) c b a f h e d * kapRec (qE θ) b c f) • UR (qE θ) a b c f h := by
    clear hab1 hab2 hEc1 hEc2 hbc1 hbc2 haF1 haF2 h1 h2 h3 h4 hdm he hf hFc hDc hEb hcont hX hY hUL hVW hV hW hW' hTc hBc
    filter_upwards [eventually_generic θ₀ (2 * (a + b + c) + 8)] with θ hθ
    obtain ⟨hdg, hq2g, hδg⟩ := hθ
    rw [sh_VW_mul_UL (qE θ) hδg hb hc (fun j hj => hdg j (by omega)) (fun j h1 h2 => hq2g j h1 (by omega))
      hea heb hdc hdA hfb hfc]
    have hhm : h < min (c + b - 2 * f) a + 1 := Nat.lt_succ_of_le (le_min (by omega) hha)
    rw [sum_eq_single ⟨h, hhm⟩]
    · rw [Fc_eq_klCoef_of Fc_eq_klCoef (qE θ) hδg (by omega) (fun j hj => hdg j (by omega))
        (fun n h1 h2 => hq2g n h1 (by omega)) hfc hfb heb hea hha (by omega) hdc (by omega)]
    · intro h' _ hne
      by_cases hF0 : Fc (qE θ) c b a f h' e d = 0
      · rw [hF0, zero_mul, zero_smul]
      · exfalso
        have := Fc_total (qE θ) hδg c b a f h' e d (by omega) (fun j hj => hdg j (by omega)) heb hea hdc (by omega) hF0
        have hlt := h'.isLt
        refine hne (Fin.ext ?_)
        show h'.val = h
        rw [hh, hF, hD, hE]
        exact fmove_channel_eq hea heb hfb hfc hdc hdA (by have := min_le_right (c + b - 2 * f) a; omega)
          (by have := min_le_left (c + b - 2 * f) a; omega) this
    · intro hn; exact absurd (mem_univ _) hn
  exact closedVal_slot_root_of_eventually (nT := a + b + c) (nB := D)
    (X := fun θ => (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)))
    (Y := fun θ => (UR (qE θ) a b c f h : Module.End ℂ (ModelSpace ℂ)))
    (c := fun θ => klCoef (qE θ) c b a f h e d * kapRec (qE θ) b c f) hTc hBc hX hY hcont hev

omit [Field k] in
/-- The first-bracketing tree vector is a Temperley–Lieb word, from the window `m` of the total to `m + 2(d + e)`. -/
lemma isTLWord_UL {k : Type*} [Field k] (q : kˣ) {a b c e d m : ℕ} (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c)
    (hdA : d ≤ a + b - 2 * e) (hm : a + b - 2 * e + c - 2 * d ≤ m) :
    IsTLWord q m (m + 2 * d + 2 * e) (UL q a b c e d : Module.End k (ModelSpace k)) := by
  have h2 := isTLWord_sh_Vop q (p := 0) (x := a + b - 2 * e) (y := c) (f := d) (m := m) hdA hdc (by omega)
  have h1 := isTLWord_sh_Vop q (p := 0) (x := a) (y := b) (f := e) (m := m + 2 * d) hea heb (by omega)
  rw [sh_zero_left] at h1 h2
  exact h1.mul h2

/-- **Completeness on the blocks `b, c` at the root**: the first-bracketing tree vector closed in a slot is the sum of
its in-level channels on the blocks `b, c`. -/
theorem closedVal_UL_complete_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c e d : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (he : e ≤ min a b) (hdm : d ≤ min (a + b - 2 * e) c)
    (hab : qAdm r a b (a + b - 2 * e)) (hEc : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b + c) + t) 0 (T θ))
    (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b - 2 * e + c - 2 * d) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b + c) + t + w) w T θ₀)
    (hBc : ∀ w, EntryCont w (s + (a + b - 2 * e + c - 2 * d) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (UL (qE θ₀) a b c e d) * B θ₀) =
      ∑ f ∈ (Finset.range (min b c + 1)).filter (fun f => b + c - f ≤ r - 2),
        (kapRec (qE θ₀) b c f)⁻¹ *
          closedVal (T θ₀ * sh s (sh a (Vop (qE θ₀) b c f * Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d) * B θ₀) := by
  obtain ⟨hab1, hab2⟩ := hab
  obtain ⟨hEc1, hEc2⟩ := hEc
  unfold Lightlike.Pentagon.Tri at hab1 hEc1
  have hea : e ≤ a := he.trans (min_le_left _ _)
  have heb : e ≤ b := he.trans (min_le_right _ _)
  have hdc : d ≤ c := hdm.trans (min_le_right _ _)
  have hdA : d ≤ a + b - 2 * e := hdm.trans (min_le_left _ _)
  have hbr : b ≤ r - 2 := by omega
  have hcr : c ≤ r - 2 := by omega
  have hd0 : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  set D := a + b - 2 * e + c - 2 * d with hD
  -- step 1: insert the projector on the blocks `b, c`
  have hUL := fun w => (entryCont_UL (m := D + t + w) (N := r - 1) θ₀ hea heb hdc hdA (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hd0)
  have hQ : EntryCont (a + b + c + t) (a + b + c + t)
      (fun θ => sh a (Qab (qE θ) b c : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
    have := (entryCont_Qab (N := b + c + t) (a := b) (b := c) (by omega) θ₀
      (fun j hj => hd0 j (by have := max_le hbr hcr; omega))).sh a
    rw [show a + (b + c + t) = a + b + c + t by ring] at this
    exact this
  have hX : EntryCont (D + t) (a + b + c + t)
      (fun θ => sh a (Qab (qE θ) b c : Module.End ℂ (ModelSpace ℂ)) * UL (qE θ) a b c e d) θ₀ :=
    hQ.mul ((hUL 0).cast (by omega))
  have hev : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ,
      (sh a (Qab (qE θ) b c) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) =
        (1 : ℂ) • UL (qE θ) a b c e d := by
    clear hab1 hab2 hEc1 hEc2 hX hQ hUL hTc hBc hT hB
    filter_upwards [eventually_generic θ₀ (2 * (a + b + c) + 8)] with θ hθ
    obtain ⟨hdg, hq2g, hδg⟩ := hθ
    rw [one_smul]
    exact sh_Qab_mul_UL (qE θ) hδg (by omega) (fun j hj => hdg j (by omega)) (fun j h1 h2 => hq2g j h1 (by omega))
      hea heb hdc hdA
  have h1 := closedVal_slot_root_of_eventually (nT := a + b + c) (nB := D)
    (X := fun θ => (sh a (Qab (qE θ) b c) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)))
    (Y := fun θ => (UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ))) (c := fun _ => (1 : ℂ))
    (hTc 0) (hBc 0) hX ((hUL 0).cast (by omega)) continuousAt_const hev
  rw [one_mul] at h1
  rw [← h1]
  -- step 2: the projector sits in the band `s + a`, under the remaining word `sh s UL · B`
  have e1 : ∀ X : Module.End ℂ (ModelSpace ℂ), T θ₀ * sh s (sh a X * UL (qE θ₀) a b c e d) * B θ₀ =
      T θ₀ * sh (s + a) X * (sh s (UL (qE θ₀) a b c e d) * B θ₀) := by
    intro X; rw [sh_mul, sh_sh]; simp only [mul_assoc]
  have hw : s + a + (b + c) + t = s + (a + b + c) + t := by ring
  have hT' : ∀ θ, IsTLWord (qE θ) (s + a + (b + c) + t) 0 (T θ) := fun θ => by rw [hw]; exact hT θ
  have hTc' : ∀ w, EntryCont (s + a + (b + c) + t + w) w T θ₀ := fun w => by rw [hw]; exact hTc w
  have hB' : ∀ θ, IsTLWord (qE θ) 0 (s + a + (b + c) + t)
      (sh s (UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) * B θ) := by
    intro θ
    have h2 := (isTLWord_UL (k := ℂ) (qE θ) (m := D + t) hea heb hdc hdA (by omega)).sh s
    rw [show D + t + s = s + D + t by ring, show D + t + 2 * d + 2 * e + s = s + a + (b + c) + t by omega] at h2
    exact h2.mul (hB θ)
  have hBc' : ∀ w, EntryCont w (s + a + (b + c) + t + w)
      (fun θ => sh s (UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) * B θ) θ₀ := by
    intro w
    have h2 := (hUL w).sh s
    rw [show s + (D + t + w) = s + D + t + w by ring,
      show s + (D + t + w + 2 * d + 2 * e) = s + a + (b + c) + t + w by omega] at h2
    exact h2.mul (hBc w)
  have hm := closedVal_mid_band_Qab_root hθ₀ hr (s := s + a) (t := t) hb hc hbr hcr hT' hB' hTc' hBc'
  rw [e1, hm]
  refine sum_congr rfl fun f _ => ?_
  rw [e1]

/-- **The projector on the blocks `a, F` is absorbed** by the channel `f` of the first-bracketing tree vector, at
generic `q`. -/
theorem Qab_mul_shW_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d f : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c) :
    Qab q a (b + c - 2 * f) * (sh a (Wop q b c f) * UL q a b c e d) = sh a (Wop q b c f) * UL q a b c e d := by
  rw [shW_mul_UL q hδ hb hc hd hq2 hea heb hdc hdA hfb hfc, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_smul_comm, Qab_mul_Vop q a (b + c - 2 * f) (fun j hj => hd j (by omega))]

/-- **Only the channel of the total survives** on the blocks `a, F`: a dual vertex of another channel kills the
channel `f` of the first-bracketing tree vector, at generic `q`. -/
theorem Wop_mul_shW_UL [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c e d f g : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hF : 1 ≤ b + c - 2 * f)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c) (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c)
    (hga : g ≤ a) (hgF : g ≤ b + c - 2 * f) (hne : a + (b + c - 2 * f) - 2 * g ≠ a + b - 2 * e + c - 2 * d) :
    Wop q a (b + c - 2 * f) g * (sh a (Wop q b c f) * UL q a b c e d) = 0 := by
  rw [shW_mul_UL q hδ hb hc hd hq2 hea heb hdc hdA hfb hfc, mul_sum]
  refine sum_eq_zero fun h _ => ?_
  rw [mul_smul_comm]
  have hlt := h.isLt
  by_cases hhg : (h : ℕ) = g
  · have h0 : Fc q c b a f h e d = 0 := by
      by_contra hF0
      have := Fc_total q hδ c b a f h e d (by omega) (fun j hj => hd j (by omega)) heb hea hdc (by omega) hF0
      exact hne (by omega)
    rw [h0, zero_mul, zero_smul]
  · rw [channel_orth q a (b + c - 2 * f) g h ha hF hga hgF (by omega) (by omega) (fun t ht => hd t (by omega))
      (lamRec_ne q a _ g h hga hgF (by omega) (by omega) (Ne.symm hhg) fun m h1 h2 => hq2 m h1 (by omega)),
      smul_zero]

/-- The channel `f` of the first-bracketing tree vector has continuous entries, from the window `D + t` to `a + F + t`. -/
lemma entryCont_shW_UL {a b c e d f t N : ℕ} (θ₀ : ℝ) (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c)
    (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (hE : a + b - 2 * e ≤ N) (hD : a + b - 2 * e + c - 2 * d ≤ N) (hF : b + c - 2 * f ≤ N)
    (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont (a + b - 2 * e + c - 2 * d + t) (a + (b + c - 2 * f) + t)
      (fun θ => (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hU := (entryCont_UL (m := a + b - 2 * e + c - 2 * d + t) θ₀ hea heb hdc hdA (by omega) ha hb hc hE hD
    hd).cast (show a + b - 2 * e + c - 2 * d + t + 2 * d + 2 * e = a + (b + c - 2 * f) + t + 2 * f by omega)
  exact (entryCont_sh_Wop (p := a) (m := a + (b + c - 2 * f) + t) θ₀ hfb hfc (by omega) hb hc hF hd).mul hU

omit [Field k] in
/-- The channel `f` of the first-bracketing tree vector is a Temperley–Lieb word, from the window `D + t` to
`a + F + t`. -/
lemma isTLWord_shW_UL {k : Type*} [Field k] (q : kˣ) {a b c e d f t : ℕ} (hea : e ≤ a) (heb : e ≤ b) (hdc : d ≤ c)
    (hdA : d ≤ a + b - 2 * e) (hfb : f ≤ b) (hfc : f ≤ c) :
    IsTLWord q (a + b - 2 * e + c - 2 * d + t) (a + (b + c - 2 * f) + t)
      (sh a (Wop q b c f) * UL q a b c e d : Module.End k (ModelSpace k)) := by
  have hU := isTLWord_UL (k := k) q (m := a + b - 2 * e + c - 2 * d + t) hea heb hdc hdA (by omega)
  rw [show a + b - 2 * e + c - 2 * d + t + 2 * d + 2 * e = a + (b + c - 2 * f) + t + 2 * f by omega] at hU
  exact (isTLWord_sh_Wop q (p := a) (m := a + (b + c - 2 * f) + t) hfb hfc (by omega)).mul hU

/-- **An out-of-level channel vanishes at the root**: if the triad `(a, F, D)` of the swapped bracketing is not within
the level, the channel `f` of the first-bracketing tree vector, closed in a slot, is zero. -/
theorem closedVal_VW_UL_root_out {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c e d f : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (he : e ≤ min a b) (hdm : d ≤ min (a + b - 2 * e) c) (hf : f ≤ min b c)
    (hab : qAdm r a b (a + b - 2 * e)) (hEc : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (hbcF : qAdm r b c (b + c - 2 * f)) (hout : ¬ qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d))
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b + c) + t) 0 (T θ))
    (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b - 2 * e + c - 2 * d) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b + c) + t + w) w T θ₀)
    (hBc : ∀ w, EntryCont w (s + (a + b - 2 * e + c - 2 * d) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (sh a (Vop (qE θ₀) b c f * Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d) * B θ₀) = 0 := by
  obtain ⟨hab1, hab2⟩ := hab
  obtain ⟨hEc1, hEc2⟩ := hEc
  obtain ⟨hbc1, hbc2⟩ := hbcF
  unfold Lightlike.Pentagon.Tri at hab1 hEc1 hbc1
  have hea : e ≤ a := he.trans (min_le_left _ _)
  have heb : e ≤ b := he.trans (min_le_right _ _)
  have hdc : d ≤ c := hdm.trans (min_le_right _ _)
  have hdA : d ≤ a + b - 2 * e := hdm.trans (min_le_left _ _)
  have hfb : f ≤ b := hf.trans (min_le_left _ _)
  have hfc : f ≤ c := hf.trans (min_le_right _ _)
  have hd0 : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  -- the channel as a family, with continuous entries
  have hZ := entryCont_shW_UL (t := t) (N := r - 1) θ₀ hea heb hdc hdA hfb hfc (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hd0
  have hVf := (entryCont_sh_Vop (p := a) (x := b) (y := c) (f := f) (m := a + (b + c - 2 * f) + t) (N := r - 1) θ₀
    hfb hfc (by omega) (by omega) (by omega) (by omega) hd0).cast
    (show a + (b + c - 2 * f) + t + 2 * f = a + b + c + t by omega)
  have eX : ∀ θ, (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) =
      sh a (Vop (qE θ) b c f) * (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d) := fun θ => by
    rw [sh_mul, mul_assoc]
  have hX : EntryCont (a + b - 2 * e + c - 2 * d + t) (a + b + c + t)
      (fun θ => (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)))
      θ₀ := (hVf.mul hZ).congr fun θ => (eX θ).symm
  by_cases hTri : Lightlike.Pentagon.Tri a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)
  · have hlev : 2 * (r - 2) < a + (b + c - 2 * f) + (a + b - 2 * e + c - 2 * d) := by
      by_contra hc'; exact hout ⟨hTri, by omega⟩
    have hTri' := hTri
    unfold Lightlike.Pentagon.Tri at hTri'
    have ha1 : 1 ≤ a := by omega
    have hF1 : 1 ≤ b + c - 2 * f := by omega
    have har : a ≤ r - 2 := by omega
    have hFr : b + c - 2 * f ≤ r - 2 := by omega
    -- step 1: insert the projector on the blocks `a, F`
    have hQ := entryCont_Qab (N := a + (b + c - 2 * f) + t) (a := a) (b := b + c - 2 * f) (by omega) θ₀
      (fun j hj => hd0 j (by have := max_le har hFr; omega))
    have hX' : EntryCont (a + b - 2 * e + c - 2 * d + t) (a + b + c + t)
        (fun θ => (sh a (Vop (qE θ) b c f) * (Qab (qE θ) a (b + c - 2 * f) *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d)) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
      hVf.mul (hQ.mul hZ)
    have hev1 : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ,
        (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) =
          (1 : ℂ) • (sh a (Vop (qE θ) b c f) * (Qab (qE θ) a (b + c - 2 * f) *
            (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d))) := by
      clear hab1 hab2 hEc1 hEc2 hbc1 hbc2 hX hZ hVf hTc hBc hT hB hout hX' hQ hlev hTri hTri'
      filter_upwards [eventually_generic θ₀ (2 * (a + b + c) + 8)] with θ hθ
      obtain ⟨hdg, hq2g, hδg⟩ := hθ
      rw [one_smul, Qab_mul_shW_UL (qE θ) hδg hb hc (fun j hj => hdg j (by omega))
        (fun j h1 h2 => hq2g j h1 (by omega)) hea heb hdc hdA hfb hfc, eX θ]
    have h1 := closedVal_slot_root_of_eventually (nT := a + b + c) (nB := a + b - 2 * e + c - 2 * d)
      (X := fun θ => (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d :
        Module.End ℂ (ModelSpace ℂ)))
      (Y := fun θ => (sh a (Vop (qE θ) b c f) * (Qab (qE θ) a (b + c - 2 * f) *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d)) : Module.End ℂ (ModelSpace ℂ)))
      (c := fun _ => (1 : ℂ)) (hTc 0) (hBc 0) hX hX' continuousAt_const hev1
    rw [h1, one_mul]
    -- step 2: completeness on the blocks `a, F` in the slot `s`
    have e2 : ∀ X : Module.End ℂ (ModelSpace ℂ), T θ₀ * sh s (sh a (Vop (qE θ₀) b c f) * (X *
        (sh a (Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d))) * B θ₀ =
        T θ₀ * sh s (sh a (Vop (qE θ₀) b c f)) * sh s X *
          (sh s (sh a (Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d) * B θ₀) := by
      intro X; rw [sh_mul, sh_mul]; simp only [mul_assoc]
    have hT'' : ∀ θ, IsTLWord (qE θ) (s + (a + (b + c - 2 * f)) + t) 0
        (T θ * sh s (sh a (Vop (qE θ) b c f : Module.End ℂ (ModelSpace ℂ)))) := by
      intro θ
      have hv := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := s + a) (x := b) (y := c) (f := f)
        (m := s + (a + (b + c - 2 * f)) + t) hfb hfc (by omega)
      rw [← sh_sh, show s + (a + (b + c - 2 * f)) + t + 2 * f = s + (a + b + c) + t by omega] at hv
      exact (hT θ).mul hv
    have hB'' : ∀ θ, IsTLWord (qE θ) 0 (s + (a + (b + c - 2 * f)) + t)
        (sh s (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) * B θ) := by
      intro θ
      have hz := (isTLWord_shW_UL (k := ℂ) (qE θ) (t := t) hea heb hdc hdA hfb hfc).sh s
      rw [show a + b - 2 * e + c - 2 * d + t + s = s + (a + b - 2 * e + c - 2 * d) + t by ring,
        show a + (b + c - 2 * f) + t + s = s + (a + (b + c - 2 * f)) + t by ring] at hz
      exact hz.mul (hB θ)
    have hTc'' : ∀ w, EntryCont (s + (a + (b + c - 2 * f)) + t + w) w
        (fun θ => T θ * sh s (sh a (Vop (qE θ) b c f : Module.End ℂ (ModelSpace ℂ)))) θ₀ := by
      intro w
      have hv := (entryCont_sh_Vop (p := s + a) (x := b) (y := c) (f := f) (m := s + (a + (b + c - 2 * f)) + t + w)
        (N := r - 1) θ₀ hfb hfc (by omega) (by omega) (by omega) (by omega) hd0).cast
        (show s + (a + (b + c - 2 * f)) + t + w + 2 * f = s + (a + b + c) + t + w by omega)
      exact ((hTc w).mul hv).congr fun θ => by rw [sh_sh]
    have hBc'' : ∀ w, EntryCont w (s + (a + (b + c - 2 * f)) + t + w)
        (fun θ => sh s (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) * B θ) θ₀ := by
      intro w
      have hz := (entryCont_shW_UL (t := t + w) (N := r - 1) θ₀ hea heb hdc hdA hfb hfc (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hd0).sh s
      rw [show s + (a + b - 2 * e + c - 2 * d + (t + w)) = s + (a + b - 2 * e + c - 2 * d) + t + w by ring,
        show s + (a + (b + c - 2 * f) + (t + w)) = s + (a + (b + c - 2 * f)) + t + w by ring] at hz
      exact hz.mul (hBc w)
    have hm := closedVal_mid_band_Qab_root hθ₀ hr (s := s) (t := t) ha1 hF1 har hFr hT'' hB'' hTc'' hBc''
    rw [e2, hm]
    refine sum_eq_zero fun g hg => ?_
    rw [mem_filter, mem_range] at hg
    obtain ⟨hg1, hg2⟩ := hg
    have hga : g ≤ a := by have := min_le_left a (b + c - 2 * f); omega
    have hgF : g ≤ b + c - 2 * f := by have := min_le_right a (b + c - 2 * f); omega
    have hne : a + (b + c - 2 * f) - 2 * g ≠ a + b - 2 * e + c - 2 * d := by omega
    -- step 3: each in-level channel `g` meets the channel of the total only, which is out of level
    have hVg := ((entryCont_sh_Vop (p := 0) (x := a) (y := b + c - 2 * f) (f := g)
      (m := a + (b + c - 2 * f) - 2 * g + t) (N := r - 1) θ₀ hga hgF (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => by rw [sh_zero_left]).cast
      (show a + (b + c - 2 * f) - 2 * g + t + 2 * g = a + (b + c - 2 * f) + t by omega)
    have hWg := (entryCont_sh_Wop (p := 0) (x := a) (y := b + c - 2 * f) (f := g)
      (m := a + (b + c - 2 * f) - 2 * g + t) (N := r - 1) θ₀ hga hgF (by omega) (by omega) (by omega) (by omega)
      hd0).congr fun θ => by rw [sh_zero_left]
    have hZg := hZ.cast (show a + (b + c - 2 * f) + t = a + (b + c - 2 * f) - 2 * g + t + 2 * g by omega)
    have hXg : EntryCont (a + b - 2 * e + c - 2 * d + t) (a + b + c + t)
        (fun θ => (sh a (Vop (qE θ) b c f) * (Vop (qE θ) a (b + c - 2 * f) g * (Wop (qE θ) a (b + c - 2 * f) g *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d))) : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
      hVf.mul (hVg.mul (hWg.mul hZg))
    have hevg : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ,
        (sh a (Vop (qE θ) b c f) * (Vop (qE θ) a (b + c - 2 * f) g * (Wop (qE θ) a (b + c - 2 * f) g *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d))) : Module.End ℂ (ModelSpace ℂ)) =
        (0 : ℂ) • (sh a (Vop (qE θ) b c f) * (Vop (qE θ) a (b + c - 2 * f) g * (Wop (qE θ) a (b + c - 2 * f) g *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d)))) := by
      clear hab1 hab2 hEc1 hEc2 hbc1 hbc2 hX hZ hVf hTc hBc hT hB hout hX' hQ hlev hTri hTri' hT'' hB'' hTc'' hBc''
        hm hVg hWg hZg hXg h1 hev1
      filter_upwards [eventually_generic θ₀ (2 * (a + b + c) + 8)] with θ hθ
      obtain ⟨hdg, hq2g, hδg⟩ := hθ
      rw [zero_smul, Wop_mul_shW_UL (qE θ) hδg ha1 hb hc hF1 (fun j hj => hdg j (by omega))
        (fun j h1 h2 => hq2g j h1 (by omega)) hea heb hdc hdA hfb hfc hga hgF hne, mul_zero, mul_zero]
    have h3 := closedVal_slot_root_of_eventually (nT := a + b + c) (nB := a + b - 2 * e + c - 2 * d)
      (X := fun θ => (sh a (Vop (qE θ) b c f) * (Vop (qE θ) a (b + c - 2 * f) g * (Wop (qE θ) a (b + c - 2 * f) g *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d))) : Module.End ℂ (ModelSpace ℂ)))
      (Y := fun θ => (sh a (Vop (qE θ) b c f) * (Vop (qE θ) a (b + c - 2 * f) g * (Wop (qE θ) a (b + c - 2 * f) g *
          (sh a (Wop (qE θ) b c f) * UL (qE θ) a b c e d))) : Module.End ℂ (ModelSpace ℂ)))
      (c := fun _ => (0 : ℂ)) (hTc 0) (hBc 0) hXg hXg continuousAt_const hevg
    rw [zero_mul] at h3
    have e3 : T θ₀ * sh s (sh a (Vop (qE θ₀) b c f)) *
        sh s (Vop (qE θ₀) a (b + c - 2 * f) g * Wop (qE θ₀) a (b + c - 2 * f) g) *
          (sh s (sh a (Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d) * B θ₀) =
        T θ₀ * sh s (sh a (Vop (qE θ₀) b c f) * (Vop (qE θ₀) a (b + c - 2 * f) g *
          (Wop (qE θ₀) a (b + c - 2 * f) g * (sh a (Wop (qE θ₀) b c f) * UL (qE θ₀) a b c e d)))) * B θ₀ := by
      simp only [sh_mul, mul_assoc]
    rw [e3, h3, mul_zero]
  · -- no channel of the total: the family vanishes near the root
    have hev : ∀ᶠ θ in nhdsWithin θ₀ {θ₀}ᶜ,
        (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d : Module.End ℂ (ModelSpace ℂ)) =
          (0 : ℂ) • (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d) := by
      clear hab1 hab2 hEc1 hEc2 hbc1 hbc2 hX hZ hVf hTc hBc hT hB hout
      filter_upwards [eventually_generic θ₀ (2 * (a + b + c) + 8)] with θ hθ
      obtain ⟨hdg, hq2g, hδg⟩ := hθ
      rw [zero_smul, sh_VW_mul_UL (qE θ) hδg hb hc (fun j hj => hdg j (by omega))
        (fun j h1 h2 => hq2g j h1 (by omega)) hea heb hdc hdA hfb hfc]
      refine sum_eq_zero fun h _ => ?_
      have hlt := h.isLt
      by_cases hF0 : Fc (qE θ) c b a f h e d = 0
      · rw [hF0, zero_mul, zero_smul]
      · exfalso
        have := Fc_total (qE θ) hδg c b a f h e d (by omega) (fun j hj => hdg j (by omega)) heb hea hdc (by omega) hF0
        have h1 := min_le_left (c + b - 2 * f) a
        have h2 := min_le_right (c + b - 2 * f) a
        apply hTri
        unfold Lightlike.Pentagon.Tri
        omega
    have := closedVal_slot_root_of_eventually (nT := a + b + c) (nB := a + b - 2 * e + c - 2 * d)
      (X := fun θ => (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d :
        Module.End ℂ (ModelSpace ℂ)))
      (Y := fun θ => (sh a (Vop (qE θ) b c f * Wop (qE θ) b c f) * UL (qE θ) a b c e d :
        Module.End ℂ (ModelSpace ℂ)))
      (c := fun _ => (0 : ℂ)) (hTc 0) (hBc 0) hX hX continuousAt_const hev
    rw [this, zero_mul]

/-- **The F-move coefficient** at the level `r`: `Δ_F · Tet[b c E; D a F] / (θ(b, c, F) θ(a, F, D))`. -/
noncomputable def Fcoef (r a b c E D F : ℕ) : ℝ :=
  tlDelta r F * tlTet r b c E D a F / (tlTheta r b c F * tlTheta r a F D)

/-- **The recoupling coefficient at the root is the F-move coefficient**, on four triads within the level. -/
theorem klCoef_root_Fcoef {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c e d f : ℕ}
    (he : e ≤ min a b) (hdm : d ≤ min (a + b - 2 * e) c) (hf : f ≤ min b c)
    (hab : qAdm r a b (a + b - 2 * e)) (hEc : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    (hbcF : qAdm r b c (b + c - 2 * f)) (haFD : qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d)) :
    klCoef (qE θ₀) c b a f ((a + (b + c - 2 * f) - (a + b - 2 * e + c - 2 * d)) / 2) e d =
      (Fcoef r a b c (a + b - 2 * e) (a + b - 2 * e + c - 2 * d) (b + c - 2 * f) : ℂ) := by
  have hTa := haFD.1
  have hTb := hEc.1
  have hTc := hbcF.1
  have hTd := hab.1
  unfold Lightlike.Pentagon.Tri at hTa hTb hTc hTd
  have hea : e ≤ a := he.trans (min_le_left _ _)
  have heb : e ≤ b := he.trans (min_le_right _ _)
  have hdc : d ≤ c := hdm.trans (min_le_right _ _)
  have hdA : d ≤ a + b - 2 * e := hdm.trans (min_le_left _ _)
  have hfb : f ≤ b := hf.trans (min_le_left _ _)
  have hfc : f ≤ c := hf.trans (min_le_right _ _)
  generalize hE : a + b - 2 * e = E at *
  generalize hD : E + c - 2 * d = D at *
  generalize hF : b + c - 2 * f = F at *
  have hadm : KLAdm c b a f ((a + F - D) / 2) e d := by
    unfold KLAdm; refine ⟨le_min hfc hfb, le_min (by omega) (by omega), le_min heb hea, le_min hdc (by omega), ?_⟩
    omega
  have key : klCoef (qE (-(Real.pi / r))) c b a f ((a + F - D) / 2) e d = (Fcoef r a b c E D F : ℂ) := by
    unfold klCoef
    simp only [hadm, ite_true]
    have e1 : c + b - 2 * f = F := by omega
    have e2 : F + a - 2 * ((a + F - D) / 2) = D := by omega
    have e3 : b + a - 2 * e = E := by omega
    rw [e1, e2, e3]
    rw [tetKL_root_tl (qAdm_swap12 hbcF) (qAdm_swap12 haFD) (qAdm_swap12 hab) (qAdm_swap12 hEc),
      deltaKL_root_tl, thetaKL_root_tl (qAdm_swap12 hbcF), thetaKL_root_tl (qAdm_swap12 haFD),
      tlTet_perm_beadfc hr, tlTet_perm_cedafb hr, tlTheta_swap12, tlTheta_swap12 r a F D, Fcoef]
    push_cast
    ring
  rcases hθ₀ with rfl | rfl
  · rw [← klCoef_qE_neg]; exact key
  · exact key

/-- `κ` of an in-level channel does not vanish at either root. -/
lemma kapRec_ne_rootAngle {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {i a b : ℕ} (hia : i ≤ a)
    (hib : i ≤ b) (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hl : a + b - i ≤ r - 2) : kapRec (qE θ₀) a b i ≠ 0 := by
  rcases hθ₀ with rfl | rfl
  · exact kapRec_ne_root hr i a b hia hib ha hb hl
  · rw [kapRec_qE_neg]; exact kapRec_ne_root hr i a b hia hib ha hb hl

/-- **The F-move in a slot at a root of unity.** Inside a closed word, the first-bracketing tree vector of the blocks
`a, b, c` (inner colour `E = a + b - 2e`, total `D = E + c - 2d`) is the sum, over the colours `F` of the blocks `b, c`
with both new triads within the level, of the F-move coefficient times the second-bracketing tree vector. -/
theorem closedVal_slot_fmove {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c e d : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (he : e ≤ min a b) (hdm : d ≤ min (a + b - 2 * e) c)
    (hab : qAdm r a b (a + b - 2 * e)) (hEc : qAdm r (a + b - 2 * e) c (a + b - 2 * e + c - 2 * d))
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b + c) + t) 0 (T θ))
    (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b - 2 * e + c - 2 * d) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b + c) + t + w) w T θ₀)
    (hBc : ∀ w, EntryCont w (s + (a + b - 2 * e + c - 2 * d) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (UL (qE θ₀) a b c e d) * B θ₀) =
      ∑ F ∈ (Finset.range (r - 1)).filter (fun F => qAdm r b c F ∧ qAdm r a F (a + b - 2 * e + c - 2 * d)),
        (Fcoef r a b c (a + b - 2 * e) (a + b - 2 * e + c - 2 * d) F : ℂ) *
          closedVal (T θ₀ * sh s (UR (qE θ₀) a b c ((b + c - F) / 2) ((a + F - (a + b - 2 * e + c - 2 * d)) / 2)) *
            B θ₀) := by
  have hTab := hab.1
  have hTEc := hEc.1
  unfold Lightlike.Pentagon.Tri at hTab hTEc
  have hab2 := hab.2
  have hEc2 := hEc.2
  rw [closedVal_UL_complete_root hθ₀ hr hb hc he hdm hab hEc hT hB hTc hBc]
  -- each channel: the F-move coefficient on the in-level ones, zero on the others
  rw [sum_congr rfl (g := fun f => if qAdm r a (b + c - 2 * f) (a + b - 2 * e + c - 2 * d) then
      (Fcoef r a b c (a + b - 2 * e) (a + b - 2 * e + c - 2 * d) (b + c - 2 * f) : ℂ) *
        closedVal (T θ₀ * sh s (UR (qE θ₀) a b c f ((a + (b + c - 2 * f) - (a + b - 2 * e + c - 2 * d)) / 2)) *
          B θ₀) else 0) ?_]
  · rw [← sum_filter]
    refine sum_nbij' (fun f => b + c - 2 * f) (fun F => (b + c - F) / 2) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_range] at hf ⊢
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
      have := min_le_left b c
      have := min_le_right b c
      refine ⟨by omega, ⟨by unfold Lightlike.Pentagon.Tri; omega, by omega⟩, hf3⟩
    · intro F hF
      simp only [mem_filter, mem_range] at hF ⊢
      obtain ⟨hF1, ⟨hF2, hF3⟩, hF4⟩ := hF
      unfold Lightlike.Pentagon.Tri at hF2
      refine ⟨⟨Nat.lt_succ_of_le (le_min (by omega) (by omega)), by omega⟩, ?_⟩
      rw [show b + c - 2 * ((b + c - F) / 2) = F by omega]; exact hF4
    · intro f hf
      simp only [mem_filter, mem_range] at hf
      have := min_le_left b c
      omega
    · intro F hF
      simp only [mem_filter, mem_range] at hF
      have := hF.2.1.1
      unfold Lightlike.Pentagon.Tri at this
      omega
    · intro f hf
      simp only [mem_filter, mem_range] at hf
      have := min_le_left b c
      have := min_le_right b c
      rw [show (b + c - (b + c - 2 * f)) / 2 = f by omega]
  · intro f hf
    rw [mem_filter, mem_range] at hf
    obtain ⟨hf1, hf2⟩ := hf
    have hfm : f ≤ min b c := Nat.lt_succ_iff.1 hf1
    have hbcF : qAdm r b c (b + c - 2 * f) := by
      have := min_le_left b c
      have := min_le_right b c
      exact ⟨by unfold Lightlike.Pentagon.Tri; omega, by omega⟩
    split_ifs with haFD
    · rw [closedVal_VW_UL_root hθ₀ hr hb hc he hdm hfm hab hEc hbcF haFD (hTc 0) (hBc 0),
        klCoef_root_Fcoef hθ₀ hr he hdm hfm hab hEc hbcF haFD]
      have hk := kapRec_ne_rootAngle hθ₀ hr (i := f) (a := b) (b := c) (hfm.trans (min_le_left _ _))
        (hfm.trans (min_le_right _ _)) (by omega) (by omega) hf2
      field_simp
    · rw [closedVal_VW_UL_root_out hθ₀ hr hb hc he hdm hfm hab hEc hbcF haFD hT hB hTc hBc, mul_zero]

end Lightlike.TV
