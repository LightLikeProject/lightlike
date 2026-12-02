import Mathlib
import Lightlike.TemperleyLieb.RungRecouplingMirror
import Lightlike.TemperleyLieb.TopEntry
import Lightlike.TemperleyLieb.Recoupling

/-!
# Rungs with an empty rung or an empty rail

`rung_UL`, `rung_UL_single` and `rung_UR_single` ask that both colours met by the dual vertex be at least `1`. These
hypotheses enter only through `channel_orth`, in the branch of two different channels `e ≠ g`; when one of the two
colours is `0`, both channels are `0` and that branch is empty. The variants `_of_add` keep only the hypothesis of the
tree expansion (`UL_eq_sum_UR`, `expansion_range`): the two colours are not both `0`. When both are `0` every vertex is
a projector and the coefficient is `1` (`Fc_zero_zero`), so `rung_UL_single'` and `rung_UR_single'` hold for all
colours.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A rung on a fused pair of rails**, `rung_UL` with an empty rung or rail allowed. -/
theorem rung_UL_of_add [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g : ℕ} (hbc : 1 ≤ b + c)
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ a' + c - 2 * f) (hgc : g ≤ c) (hgb : g ≤ b) :
    sh a' (Wop q c b g) * UL q a' c b f i = ∑ d ∈ Finset.range (a' + 1),
      (Fc q b c a' g d f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d : Module.End k (ModelSpace k)) := by
  rw [UL_eq_sum_UR q hδ (by omega) hd hq2 hfa hfc hib hia, Finset.mul_sum]
  have hbub : ∀ e d, e ≤ c → e ≤ b → sh a' (Wop q c b g) * UR q a' c b e d =
      if e = g then kapRec q c b g • (Vop q a' (c + b - 2 * g) d : Module.End k (ModelSpace k)) else 0 := by
    intro e d hec heb
    unfold UR
    rw [← mul_assoc, ← sh_mul]
    split_ifs with heg
    · subst heg
      rw [Wop_mul_Vop q c b e hec heb (fun j hj => hd j (by omega)), sh_smul, sh_jwAt, zero_add, smul_mul_assoc,
        jwAt_second_mul_Vop q (fun j hj => hd j (by omega))]
    · by_cases hb0 : b = 0
      · omega
      by_cases hc0 : c = 0
      · omega
      rw [channel_orth q c b g e (by omega) (by omega) hgc hgb hec heb (fun t ht => hd t (by omega))
        (lamRec_ne q c b g e hgc hgb hec heb (Ne.symm heg) (fun m h1 h2 => hq2 m h1 (by omega))), sh_zero, zero_mul]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_range.2 (Nat.lt_succ_of_le hgb))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [hbub g d hgc hgb]
    simp only [↓reduceIte, smul_smul]
  · intro e _ heg
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hF : Fc (k := k) q b c a' e d f i = 0
    · rw [hF, zero_smul]
    obtain ⟨he, _⟩ := Fc_guard hF
    rw [hbub e d (he.trans (min_le_right _ _)) (he.trans (min_le_left _ _))]
    simp only [heg, ↓reduceIte, smul_zero]

/-- **A rung on a fused pair of rails, one channel**, `rung_UL_single` with an empty rung or rail allowed. -/
theorem rung_UL_single_of_add [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g d₀ : ℕ} (hbc : 1 ≤ b + c)
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ a' + c - 2 * f) (hgc : g ≤ c) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ a') (htot : b + c - 2 * g + a' - 2 * d₀ = b + (c + a' - 2 * f) - 2 * i) :
    sh a' (Wop q c b g) * UL q a' c b f i =
      (Fc q b c a' g d₀ f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d₀ : Module.End k (ModelSpace k)) := by
  rw [rung_UL_of_add q hδ hbc hd hq2 hfa hfc hib hia hgc hgb,
    Finset.sum_eq_single_of_mem d₀ (Finset.mem_range.2 (Nat.lt_succ_of_le hd₀))]
  intro d _ hdd
  by_cases hF : Fc (k := k) q b c a' g d f i = 0
  · rw [hF, zero_mul, zero_smul]
  have := Fc_total (k := k) q hδ b c a' g d f i (by omega) (fun j hj => hd j (by omega)) hfc hfa hib (by omega) hF
  obtain ⟨_, hdg⟩ := Fc_guard hF
  have h1 := hdg.trans (min_le_left _ _)
  have h2 := hdg.trans (min_le_right _ _)
  exact absurd (by omega : d = d₀) hdd

/-- **A mirrored rung, one channel**, `rung_UR_single` with an empty rail allowed. -/
theorem rung_UR_single_of_add [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c f d' g d₀ : ℕ} (hab : 1 ≤ a + b)
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfb : f ≤ b) (hfc : f ≤ c) (hda : d' ≤ a) (hdf : d' ≤ b + c - 2 * f) (hga : g ≤ a) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ c) (htot : a + b - 2 * g + c - 2 * d₀ = a + (b + c - 2 * f) - 2 * d') :
    Wop q a b g * UR q a b c f d' =
      (Fc q a b c g d₀ f d' * kapRec q a b g) • (Vop q (a + b - 2 * g) c d₀ : Module.End k (ModelSpace k)) := by
  rw [expansion_range q hδ a b c f d' hab (fun j hj => hd j (by omega)) hq2 hfb hfc hda hdf, Finset.mul_sum]
  have hbub : ∀ e d, e ≤ a → e ≤ b → Wop q a b g * UL q a b c e d =
      if e = g then kapRec q a b g • (Vop q (a + b - 2 * g) c d : Module.End k (ModelSpace k)) else 0 := by
    intro e d hea heb
    unfold UL
    rw [← mul_assoc]
    split_ifs with heg
    · subst heg
      have hp := jwAt_mul_Qab' (k := k) q (a + b - 2 * e) c (fun j hj => hd j (by omega))
      have habs : (jwAt q 0 (a + b - 2 * e) : Module.End k (ModelSpace k)) * Vop q (a + b - 2 * e) c d =
          Vop q (a + b - 2 * e) c d := by
        unfold Vop; rw [← mul_assoc, ← mul_assoc, hp]
      rw [Wop_mul_Vop q a b e hea heb (fun j hj => hd j (by omega)), smul_mul_assoc, habs]
    · by_cases ha0 : a = 0
      · omega
      by_cases hb0 : b = 0
      · omega
      rw [channel_orth q a b g e (by omega) (by omega) hga hgb hea heb (fun t ht => hd t (by omega))
        (lamRec_ne q a b g e hga hgb hea heb (Ne.symm heg) (fun m h1 h2 => hq2 m h1 (by omega))), zero_mul]
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_range.2 (Nat.lt_succ_of_le hga))]
  · rw [Finset.sum_eq_single_of_mem d₀ (Finset.mem_range.2 (Nat.lt_succ_of_le hd₀))]
    · rw [hbub g d₀ hga hgb]
      simp only [↓reduceIte, smul_smul]
    · intro d _ hdd
      by_cases hF : Fc (k := k) q a b c g d f d' = 0
      · rw [hF, zero_smul]
      have := Fc_total (k := k) q hδ a b c g d f d' (by omega) (fun j hj => hd j (by omega)) hfb hfc hda hdf hF
      obtain ⟨_, hdg⟩ := Fc_guard hF
      have h1 := hdg.trans (min_le_left _ _)
      have h2 := hdg.trans (min_le_right _ _)
      exact absurd (by omega : d = d₀) hdd
  · intro e _ heg
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hF : Fc (k := k) q a b c e d f d' = 0
    · rw [hF, zero_smul]
    obtain ⟨he, _⟩ := Fc_guard hF
    rw [hbub e d (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _))]
    simp only [heg, ↓reduceIte, smul_zero]

/-- The projector on no strands is the identity. -/
theorem jwAt_zero_len (q : kˣ) (s : ℕ) : (jwAt q s 0 : Module.End k (ModelSpace k)) = 1 := by
  unfold jwAt; exact jw_zero

/-- A vertex with an empty second leg and no arc is the projector on its first leg. -/
theorem Vop_zero_right (q : kˣ) (a : ℕ) (hd : ∀ j, j < a → chebD (loopVal q) j ≠ 0) :
    (Vop q a 0 0 : Module.End k (ModelSpace k)) = jwAt q 0 a := by
  have h := Qab_mul_full_eq (k := k) q a 0 (fun j hj => hd j (by omega))
  unfold Vop
  simpa only [nestCup, mul_one, Nat.mul_zero, Nat.sub_zero, Nat.add_zero] using h

/-- The dual vertex on two empty legs is the identity. -/
theorem Wop_zero_zero (q : kˣ) : (Wop q 0 0 0 : Module.End k (ModelSpace k)) = 1 := by
  unfold Wop Qab
  simp only [nestCap, jwAt_zero_len, mul_one, Nat.mul_zero, Nat.sub_zero, Nat.add_zero]

/-- **The recoupling coefficient with two empty blocks** is `1`: `Fc q 0 0 a 0 0 0 0 = 1`. -/
theorem Fc_zero_zero (q : kˣ) (hδ : loopVal q ≠ 0) (a : ℕ) (hd : ∀ j, j ≤ a → chebD (loopVal q) j ≠ 0) :
    Fc q 0 0 a 0 0 0 0 = 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hV : (Vop q 0 0 0 : Module.End k (ModelSpace k)) = 1 := by
      rw [Vop_zero_right q 0 (fun j hj => absurd hj (Nat.not_lt_zero _)), jwAt_zero_len]
    have hX : (ULd q 0 0 0 0 0 * UR q 0 0 0 0 0 : Module.End k (ModelSpace k)) = 1 := by
      simp only [ULd, UR, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Wop_zero_zero, hV, sh_one, mul_one]
    have hex : ∃ g : k, (ULd q 0 0 0 0 0 * UR q 0 0 0 0 0 : Module.End k (ModelSpace k)) =
        g • jwAt q 0 (0 + 0 - 2 * 0 + 0 - 2 * 0) := ⟨1, by rw [hX, one_smul]; exact (jwAt_zero_len q 0).symm⟩
    unfold Fc
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
    unfold gramCoef
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hs := (of_eq_true (eq_true hex)).choose_spec
    generalize (of_eq_true (eq_true hex)).choose = c at hs ⊢
    rw [hX, show 0 + 0 - 2 * 0 + 0 - 2 * 0 = 0 from rfl, jwAt_zero_len] at hs
    have h1 : (1 : Module.End k (ModelSpace k)) ≠ 0 := by
      have := jwAt_ne_zero (k := k) q 0; rwa [jwAt_zero_len] at this
    have : Nontrivial (Module.End k (ModelSpace k)) := ⟨⟨1, 0, h1⟩⟩
    have hc1 : c = 1 := (algebraMap k (Module.End k (ModelSpace k))).injective (by
      rw [map_one, Algebra.algebraMap_eq_smul_one]; exact hs.symm)
    simp only [kapRec, inv_one, one_mul, hc1]
  · rw [Fc_top q hδ 0 0 a 0 le_rfl le_rfl (by omega) (fun j hj => hd j (by omega))]
    simp [kapRec]

/-- **A rung on a fused pair of rails, one channel, for all colours**: `rung_UL_single` without `1 ≤ b`, `1 ≤ c`. -/
theorem rung_UL_single' [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a' b c f i g d₀ : ℕ}
    (hd : ∀ j, j ≤ a' + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a' + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfa : f ≤ a') (hfc : f ≤ c) (hib : i ≤ b) (hia : i ≤ a' + c - 2 * f) (hgc : g ≤ c) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ a') (htot : b + c - 2 * g + a' - 2 * d₀ = b + (c + a' - 2 * f) - 2 * i) :
    sh a' (Wop q c b g) * UL q a' c b f i =
      (Fc q b c a' g d₀ f i * kapRec q c b g) • (Vop q a' (c + b - 2 * g) d₀ : Module.End k (ModelSpace k)) := by
  by_cases hbc : 1 ≤ b + c
  · exact rung_UL_single_of_add q hδ hbc hd hq2 hfa hfc hib hia hgc hgb hd₀ htot
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ : f = 0 ∧ i = 0 ∧ g = 0 ∧ d₀ = 0 := by omega
  have hV := Vop_zero_right q a' (fun j hj => hd j (by omega))
  unfold UL
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Wop_zero_zero, sh_one, one_mul, hV]
  rw [jwAt_idem q le_rfl (fun j hj => hd j (by omega)), Fc_zero_zero q hδ a' (fun j hj => hd j (by omega))]
  simp [kapRec]

/-- A vertex with no arc is the projector on its two legs. -/
theorem Vop_zero_arc (q : kˣ) (b c : ℕ) (hd : ∀ j, j < b + c → chebD (loopVal q) j ≠ 0) :
    (Vop q b c 0 : Module.End k (ModelSpace k)) = jwAt q 0 (b + c) := by
  unfold Vop
  simp only [nestCup, mul_one, Nat.mul_zero, Nat.sub_zero]
  exact Qab_mul_full_eq q b c hd

/-- **A mirrored rung, one channel, for all colours**: `rung_UR_single` without `1 ≤ a`, `1 ≤ b`. -/
theorem rung_UR_single' [CharZero k] (q : kˣ) (hδ : loopVal q ≠ 0) {a b c f d' g d₀ : ℕ}
    (hd : ∀ j, j ≤ a + b + c + 1 → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1)
    (hfb : f ≤ b) (hfc : f ≤ c) (hda : d' ≤ a) (hdf : d' ≤ b + c - 2 * f) (hga : g ≤ a) (hgb : g ≤ b)
    (hd₀ : d₀ ≤ c) (htot : a + b - 2 * g + c - 2 * d₀ = a + (b + c - 2 * f) - 2 * d') :
    Wop q a b g * UR q a b c f d' =
      (Fc q a b c g d₀ f d' * kapRec q a b g) • (Vop q (a + b - 2 * g) c d₀ : Module.End k (ModelSpace k)) := by
  by_cases hab : 1 ≤ a + b
  · exact rung_UR_single_of_add q hδ hab hd hq2 hfb hfc hda hdf hga hgb hd₀ htot
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ : f = 0 ∧ d' = 0 ∧ g = 0 ∧ d₀ = 0 := by omega
  have hV := Vop_zero_arc q 0 c (fun j hj => hd j (by omega))
  unfold UR
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add, Wop_zero_zero, one_mul] at hV ⊢
  rw [hV, sh_jwAt, Nat.add_zero, jwAt_idem q le_rfl (fun j hj => hd j (by omega)),
    Fc_zero_zero q hδ c (fun j hj => hd j (by omega))]
  simp [kapRec]

end Lightlike.TemperleyLieb
