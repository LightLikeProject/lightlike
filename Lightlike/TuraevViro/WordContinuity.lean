import Lightlike.TuraevViro.ModelContinuity
import Lightlike.TuraevViro.FusionRootGlue
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.CraneYetterNet15j
import Lightlike.TemperleyLieb.RainbowCross

/-!
# Continuity in the angle of the words of the model

At `q = e^{iθ}`, the nests of caps in the window form `m + 2i → m` (`entryCont_nestCap'`) and the translated vertices
`V`, `W` (`entryCont_sh_Vop`, `entryCont_sh_Wop`) have continuous entries and keep the windows they fit in, when the
quantum integers `Δ_j(θ₀)` of the projectors involved do not vanish; a translated family has `w` more strands in front
(`EntryCont.sh`). With the nests of cups (`entryCont_nestCup`), the bundle crossings at `a = e^{iθ/2}`
(`entryCont_bundleX`, `aHalf`) and `EntryCont.mul` this gives the continuity of a word, strand count by strand
count, as for `IsTLWord`.
-/

open Complex Finsupp Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- A family with its windows rewritten. -/
lemma EntryCont.cast_counts {n m n' m' : ℕ} {F : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (h : EntryCont n m F θ₀)
    (hn : n = n') (hm : m = m') : EntryCont n' m' F θ₀ := by
  subst hn hm; exact h

/-- Nests of caps, from the window `m + 2i` to the window `m` (`entryCont_nestCap` in the other form). -/
lemma entryCont_nestCap' {l m : ℕ} (hl : l ≤ m) (θ₀ : ℝ) (i : ℕ) :
    EntryCont (m + 2 * i) m (fun θ => (nestCap (qE θ) l i : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
  (entryCont_nestCap θ₀ i (m + 2 * i) (by omega)).cast (by omega)

/-- **A translated vertex** `sh p V(x, y; f)`, from the window `m` to the window `m + 2f`. -/
lemma entryCont_sh_Vop {p x y f m N : ℕ} (θ₀ : ℝ) (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ m)
    (hx : x ≤ N) (hy : y ≤ N) (hc : x + y - 2 * f ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont m (m + 2 * f) (fun θ => sh p (Vop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => sh p (Vop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      jwAt (qE θ) (0 + p) x * jwAt (qE θ) (x + p) y * nestCup (qE θ) (x - f + p) f *
        jwAt (qE θ) (0 + p) (x + y - 2 * f) := by
    funext θ; unfold Vop Qab; rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_jwAt, sh_nestCup, sh_jwAt]
  rw [e]
  have j1 := entryCont_jwAt (n := m + 2 * f) (s := 0 + p) θ₀ x (by omega) (fun j hj => hd j (by omega))
  have j2 := entryCont_jwAt (n := m + 2 * f) (s := x + p) θ₀ y (by omega) (fun j hj => hd j (by omega))
  have c := entryCont_nestCup (l := x - f + p) (c := m) (by omega) θ₀ f
  have j3 := entryCont_jwAt (n := m) (s := 0 + p) θ₀ (x + y - 2 * f) (by omega) (fun j hj => hd j (by omega))
  exact ((j1.mul j2).mul c).mul j3

/-- **A translated dual vertex** `sh p W(x, y; f)`, from the window `m + 2f` to the window `m`. -/
lemma entryCont_sh_Wop {p x y f m N : ℕ} (θ₀ : ℝ) (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ m + 2 * f)
    (hx : x ≤ N) (hy : y ≤ N) (hc : x + y - 2 * f ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont (m + 2 * f) m (fun θ => sh p (Wop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => sh p (Wop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      jwAt (qE θ) (0 + p) (x + y - 2 * f) * nestCap (qE θ) (x - f + p) f *
        (jwAt (qE θ) (0 + p) x * jwAt (qE θ) (x + p) y) := by
    funext θ; unfold Wop Qab; rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  rw [e]
  have j1 := entryCont_jwAt (n := m) (s := 0 + p) θ₀ (x + y - 2 * f) (by omega) (fun j hj => hd j (by omega))
  have c := entryCont_nestCap' (l := x - f + p) (m := m) (by omega) θ₀ f
  have j2 := entryCont_jwAt (n := m + 2 * f) (s := 0 + p) θ₀ x (by omega) (fun j hj => hd j (by omega))
  have j3 := entryCont_jwAt (n := m + 2 * f) (s := x + p) θ₀ y (by omega) (fun j hj => hd j (by omega))
  exact (j1.mul c).mul (j2.mul j3)

/-- A family equal pointwise. -/
lemma EntryCont.congr {n m : ℕ} {F G : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont n m F θ₀)
    (h : ∀ θ, F θ = G θ) : EntryCont n m G θ₀ := by
  have : F = G := funext h
  subst this; exact hF

lemma pre_injective (w : ℕ) (σ : ℕ → Bool) : Function.Injective (pre w σ) := by
  intro ρ ρ' h
  funext j
  have := congrFun h (j + w)
  simpa [pre] using this

/-- **The translate of a family**: `w` strands in front. -/
lemma EntryCont.sh {n m : ℕ} {F : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont n m F θ₀) (w : ℕ) :
    EntryCont (w + n) (w + m) (fun θ => Lightlike.TemperleyLieb.sh w (F θ)) θ₀ where
  win θ σ hσ := by
    rw [sh_single, one_smul]
    have htl : tl w σ ∈ tailZero n := fun j hj => hσ (j + w) (by omega)
    have hv := hF.win θ (tl w σ) htl
    rw [Finsupp.lmapDomain_apply]
    classical
    refine (Finsupp.mem_supported _ _).2 fun τ hτ => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hτ))
    have hρ' : ρ ∈ tailZero m := (Finsupp.mem_supported _ _).1 hv hρ
    intro j hj
    simp only [pre]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    exact hρ' (j - w) (by omega)
  cont σ hσ τ := by
    classical
    have key : ∀ θ, (Lightlike.TemperleyLieb.sh w (F θ)) (single σ 1) τ =
        if pre w σ (tl w τ) = τ then F θ (single (tl w σ) 1) (tl w τ) else 0 := by
      intro θ
      rw [sh_single, one_smul, Finsupp.lmapDomain_apply]
      split_ifs with h
      · conv_lhs => rw [← h]
        exact Finsupp.mapDomain_apply_of_injective (pre_injective w σ) _ _
      · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨ρ, hρ⟩
        apply h
        have : ρ = tl w τ := by
          funext j; have := congrFun hρ (j + w); simpa [pre, tl] using this
        rw [← this]; exact hρ
    simp only [key]
    split_ifs
    · exact hF.cont (tl w σ) (fun j hj => hσ (j + w) (by omega)) (tl w τ)
    · exact continuousAt_const

end Lightlike.TV
