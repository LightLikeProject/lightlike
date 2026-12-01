import Lightlike.TuraevViro.ModelMap
import Lightlike.TuraevViro.CraneYetterNet15jMove

/-!
# The bit flip of the model: `q ↦ q⁻¹`

`winFlip N` flips the first `N` bits of the basis sequences. It turns the generators at `q` into the generators at
`q⁻¹`, moving the window by the number of strands each one adds: `e_i` is kept on its window (`flip_modelE`), a cup
gains the factor `-q` (`flip_cupOp`) and a cap the factor `(-q)⁻¹` (`flip_capOp`). `Flip q d T T' N M` records
`winFlip M ∘ T = (-q)^d • T' ∘ winFlip N`; it is closed under products, sums and scalars and passes through the
translations (`flip_sh`), the Jones–Wenzl projectors (`loopVal` is symmetric), the vertices and the bundle crossings
with a fixed crossing coefficient. A closed word goes from the empty window back to the empty window with as many caps
as cups, so its closed value is unchanged (`closedVal_eq_of_flip`). `FlipZ` reads the windows as integers so that the
window conditions of a word are linear; the tactic `flip_word` splits a word into its generators.

For the 15j network with the Temperley–Lieb parameter `q` and the crossing coefficient `a` apart (`net15jQ`), the closed
value at `q` and at `q⁻¹` agree (`closedVal_net15jQ_inv`). With complex conjugation on the unit circle
(`conj_closedVal_net15j`) this gives the mirror image: the conjugate of the network is the network with every crossing
inverted (`conj_closedVal_net15j_eq_mirror`).
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-- Flip the first `N` bits. -/
def winFlipSeq (N : ℕ) (σ : ℕ → Bool) : ℕ → Bool := fun j => if j < N then !σ j else σ j

/-- The bit flip on the first `N` positions, as an operator. -/
noncomputable def winFlip (N : ℕ) : Module.End k (ModelSpace k) := Finsupp.lmapDomain k k (winFlipSeq N)

lemma winFlip_single (N : ℕ) (σ : ℕ → Bool) (c : k) : winFlip N (single σ c) = single (winFlipSeq N σ) c := by
  simp [winFlip]

lemma winFlipSeq_zero (σ : ℕ → Bool) : winFlipSeq 0 σ = σ := by funext j; simp [winFlipSeq]

/-- `T'` is the flip of `T` from the window `N` to the window `M`, up to `(-q)^d`. -/
def Flip (q : kˣ) (d : ℤ) (T T' : Module.End k (ModelSpace k)) (N M : ℕ) : Prop :=
  ∀ w, winFlip M (T w) = ((-(q : k)) ^ d) • T' (winFlip N w)

variable {q : kˣ}

lemma Flip.of_single {d : ℤ} {T T' : Module.End k (ModelSpace k)} {N M : ℕ}
    (h : ∀ σ, winFlip M (T (single σ 1)) = ((-(q : k)) ^ d) • T' (single (winFlipSeq N σ) 1)) : Flip q d T T' N M := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single σ c =>
    have e1 : single σ c = c • single σ (1 : k) := by rw [smul_single, smul_eq_mul, mul_one]
    rw [e1, map_smul, map_smul, h, map_smul, map_smul, winFlip_single, smul_comm]

lemma neg_units_ne_zero : (-(q : k)) ≠ 0 := neg_ne_zero.mpr q.ne_zero

lemma Flip.mul {d d' : ℤ} {X X' Y Y' : Module.End k (ModelSpace k)} {N M P : ℕ}
    (hX : Flip q d X X' N M) (hY : Flip q d' Y Y' M P) : Flip q (d + d') (Y * X) (Y' * X') N P := by
  intro w
  rw [Module.End.mul_apply, hY, hX, map_smul, smul_smul, zpow_add₀ neg_units_ne_zero, mul_comm]; rfl

lemma Flip.congr {d d' : ℤ} {T T' : Module.End k (ModelSpace k)} {N M : ℕ} (h : Flip q d T T' N M) (e : d = d') :
    Flip q d' T T' N M := e ▸ h

lemma Flip.one (N : ℕ) : Flip q 0 1 1 N N := fun w => by simp

lemma Flip.add {d : ℤ} {T T' U U' : Module.End k (ModelSpace k)} {N M : ℕ} (hT : Flip q d T T' N M)
    (hU : Flip q d U U' N M) : Flip q d (T + U) (T' + U') N M := fun w => by
  simp only [LinearMap.add_apply, map_add, hT w, hU w, smul_add]

lemma Flip.sub {d : ℤ} {T T' U U' : Module.End k (ModelSpace k)} {N M : ℕ} (hT : Flip q d T T' N M)
    (hU : Flip q d U U' N M) : Flip q d (T - U) (T' - U') N M := fun w => by
  simp only [LinearMap.sub_apply, map_sub, hT w, hU w, smul_sub]

lemma Flip.smul {d : ℤ} {T T' : Module.End k (ModelSpace k)} {N M : ℕ} (hT : Flip q d T T' N M) (c : k) :
    Flip q d (c • T) (c • T') N M := fun w => by
  simp only [LinearMap.smul_apply, map_smul, hT w, smul_comm c]

lemma winFlipSeq_set2 {N i : ℕ} (h : i + 2 ≤ N) (σ : ℕ → Bool) (x y : Bool) :
    winFlipSeq N (set2 σ i x y) = set2 (winFlipSeq N σ) i (!x) (!y) := by
  funext j; simp only [winFlipSeq, set2, Function.update_apply]
  split_ifs <;> first | rfl | omega

lemma flip_modelE {i N : ℕ} (h : i + 2 ≤ N) : Flip q 0 (modelE q i) (modelE q⁻¹ i) N N := by
  refine Flip.of_single fun σ => ?_
  have h0 : winFlipSeq N σ i = !σ i := by simp [winFlipSeq]; omega
  have h1 : winFlipSeq N σ (i + 1) = !σ (i + 1) := by simp [winFlipSeq]; omega
  simp only [modelE_single, one_smul, zpow_zero, eBasis, h0, h1]
  rcases hi : σ i <;> rcases hi1 : σ (i + 1) <;>
    simp [map_sub, map_smul, winFlip_single, winFlipSeq_set2 h]

lemma Flip.congrW {d : ℤ} {T T' : Module.End k (ModelSpace k)} {N M M' : ℕ} (h : Flip q d T T' N M) (e : M = M') :
    Flip q d T T' N M' := e ▸ h

lemma winFlipSeq_insertTwo {N i : ℕ} (h : i ≤ N) (σ : ℕ → Bool) (x y : Bool) :
    winFlipSeq (N + 2) (insertTwo σ i x y) = insertTwo (winFlipSeq N σ) i (!x) (!y) := by
  funext j; simp only [winFlipSeq, insertTwo]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma winFlipSeq_removeTwo {N i : ℕ} (h : i + 2 ≤ N) (σ : ℕ → Bool) :
    winFlipSeq (N - 2) (removeTwo σ i) = removeTwo (winFlipSeq N σ) i := by
  funext j; simp only [winFlipSeq, removeTwo]
  split_ifs <;> first | rfl | omega

lemma coe_inv_units : ((q⁻¹ : kˣ) : k) = (q : k)⁻¹ := Units.val_inv_eq_inv_val q

lemma flip_cupOp {i N : ℕ} (h : i ≤ N) : Flip q 1 (cupOp q i) (cupOp q⁻¹ i) N (N + 2) := by
  refine Flip.of_single fun σ => ?_
  simp only [cupOp_single, one_smul, cupBasis, map_sub, map_smul, winFlip_single, winFlipSeq_insertTwo h,
    zpow_one, Bool.not_false, Bool.not_true, smul_sub, smul_smul, coe_inv_units]
  rw [one_mul, one_mul, neg_mul, mul_inv_cancel₀ q.ne_zero, neg_smul, neg_smul, one_smul]
  abel

lemma flip_capOp {i N : ℕ} (h : i + 2 ≤ N) : Flip q (-1) (capOp q i) (capOp q⁻¹ i) N (N - 2) := by
  refine Flip.of_single fun σ => ?_
  have h0 : winFlipSeq N σ i = !σ i := by simp [winFlipSeq]; omega
  have h1 : winFlipSeq N σ (i + 1) = !σ (i + 1) := by simp [winFlipSeq]; omega
  simp only [capOp_single, one_smul, capBasis, winFlip_single, winFlipSeq_removeTwo h, h0, h1, smul_single,
    smul_eq_mul, zpow_neg_one]
  congr 1
  rcases σ i <;> rcases σ (i + 1) <;> simp [capWeight, coe_inv_units, q.ne_zero]

lemma winFlipSeq_pre {N M p : ℕ} (h : p ≤ N) (σ : ℕ → Bool) :
    winFlipSeq (M + p) ∘ pre p σ = pre p (winFlipSeq N σ) ∘ winFlipSeq M := by
  funext ρ j; simp only [Function.comp, winFlipSeq, pre]
  split_ifs <;> first | rfl | omega | (congr 1)

lemma tl_winFlipSeq {N p : ℕ} (h : p ≤ N) (σ : ℕ → Bool) : tl p (winFlipSeq N σ) = winFlipSeq (N - p) (tl p σ) := by
  funext j; simp only [tl, winFlipSeq]
  split_ifs <;> first | rfl | omega

lemma flip_sh {d : ℤ} {T T' : Module.End k (ModelSpace k)} {N M : ℕ} (p : ℕ) (hT : Flip q d T T' (N - p) M)
    (h : p ≤ N) : Flip q d (sh p T) (sh p T') N (M + p) := by
  refine Flip.of_single fun σ => ?_
  have key : ∀ v : ModelSpace k, winFlip (M + p) (Finsupp.mapDomain (pre p σ) v) =
      Finsupp.mapDomain (pre p (winFlipSeq N σ)) (winFlip M v) := fun v => by
    simp only [winFlip, lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp, winFlipSeq_pre h, Finsupp.mapDomain_comp]
  rw [sh_single, sh_single, one_smul, one_smul, lmapDomain_apply, lmapDomain_apply, key, hT, winFlip_single,
    tl_winFlipSeq h, Finsupp.mapDomain_smul]

lemma Flip.mul0 {X X' Y Y' : Module.End k (ModelSpace k)} {N M P : ℕ}
    (hX : Flip q 0 X X' N M) (hY : Flip q 0 Y Y' M P) : Flip q 0 (Y * X) (Y' * X') N P :=
  (hX.mul hY).congr (by simp)

lemma flip_jw (δ : k) {e e' : ℕ → Module.End k (ModelSpace k)} {N : ℕ} :
    ∀ n, (∀ j, j + 2 ≤ n → Flip q 0 (e j) (e' j) N N) → Flip q 0 (jw δ e n) (jw δ e' n) N N
  | 0, _ => Flip.one N
  | 1, _ => Flip.one N
  | n + 2, he => by
    have h1 := flip_jw δ (n + 1) fun j hj => he j (by omega)
    rw [jw_succ_succ, jw_succ_succ]
    exact h1.sub ((h1.mul0 ((he n (by omega)).mul0 h1)).smul _)

lemma loopVal_inv : loopVal q⁻¹ = loopVal q := by
  simp only [loopVal, inv_inv]; ring

lemma flip_jwAt {s n N : ℕ} (h : s + n ≤ N) : Flip q 0 (jwAt q s n) (jwAt q⁻¹ s n) N N := by
  unfold jwAt; rw [loopVal_inv]
  exact flip_jw _ n fun j hj => flip_modelE (by omega)

lemma flip_nestCup (l : ℕ) {N : ℕ} (h : l ≤ N) :
    ∀ i : ℕ, Flip q (i : ℤ) (nestCup q l i) (nestCup q⁻¹ l i) N (N + 2 * i)
  | 0 => Flip.one N
  | i + 1 => ((flip_nestCup l h i).mul (flip_cupOp (i := l + i) (by omega))).congr (by push_cast; ring) |>.congrW
      (by ring)

lemma flip_nestCap (l : ℕ) : ∀ (i : ℕ) {N : ℕ}, l + 2 * i ≤ N →
    Flip q (-(i : ℤ)) (nestCap q l i) (nestCap q⁻¹ l i) N (N - 2 * i)
  | 0, N, _ => Flip.one N
  | i + 1, N, h => ((flip_capOp (i := l + i) (N := N) (by omega)).mul (flip_nestCap l i (N := N - 2) (by omega))).congr
      (by push_cast; ring) |>.congrW (by omega)

lemma flip_Qab {a b N : ℕ} (h : a + b ≤ N) : Flip q 0 (Qab q a b) (Qab q⁻¹ a b) N N :=
  (flip_jwAt (s := a) (n := b) (by omega)).mul0 (flip_jwAt (s := 0) (n := a) (by omega))

lemma flip_Vop {a b i N : ℕ} (h1 : a - i ≤ N) (h2 : a + b ≤ N + 2 * i) :
    Flip q (i : ℤ) (Vop q a b i) (Vop q⁻¹ a b i) N (N + 2 * i) := by
  unfold Vop
  exact ((flip_jwAt (s := 0) (n := a + b - 2 * i) (by omega)).mul ((flip_nestCup (a - i) h1 i).mul
    (flip_Qab h2))).congr (by ring)

lemma flip_Wop {a b i N : ℕ} (h1 : a + b ≤ N) (h2 : a - i + 2 * i ≤ N) :
    Flip q (-(i : ℤ)) (Wop q a b i) (Wop q⁻¹ a b i) N (N - 2 * i) := by
  have h3 := flip_Qab (q := q) h1
  have h4 := flip_nestCap (q := q) (a - i) i h2
  have h5 := flip_jwAt (q := q) (s := 0) (n := a + b - 2 * i) (N := N - 2 * i) (by omega)
  exact (h3.mul (h4.mul h5)).congr (by ring)

lemma flip_cross (a : k) {i N : ℕ} (h : i + 2 ≤ N) :
    Flip q 0 (cross a (modelE q) i) (cross a (modelE q⁻¹) i) N N := by
  unfold cross
  exact ((Flip.one N).smul a).add ((flip_modelE h).smul a⁻¹)

lemma flip_strandT (a : k) (s : ℕ) {N : ℕ} : ∀ n, s + n + 1 ≤ N →
    Flip q 0 (strandT a (modelE q) s n) (strandT a (modelE q⁻¹) s n) N N
  | 0, _ => Flip.one N
  | n + 1, h => (flip_cross a (i := s + n) (by omega)).mul0 (flip_strandT a s n (by omega))

lemma flip_bundleX (a : k) (s m : ℕ) {N : ℕ} : ∀ n, s + m + n ≤ N →
    Flip q 0 (bundleX a (modelE q) s m n) (bundleX a (modelE q⁻¹) s m n) N N
  | 0, _ => Flip.one N
  | n + 1, h => (flip_bundleX a s m n (by omega)).mul0 (flip_strandT a (s + n) m (by omega))

lemma winFlip_zero (v : ModelSpace k) : winFlip 0 v = v := by
  simp only [winFlip, lmapDomain_apply]
  rw [show winFlipSeq 0 = id from funext winFlipSeq_zero, Finsupp.mapDomain_id]

/-- A flip from the empty window to the empty window, with no scalar, keeps the closed value. -/
theorem closedVal_eq_of_flip {d : ℤ} {T T' : Module.End k (ModelSpace k)} {M : ℕ} (h : Flip q d T T' 0 M)
    (hM : M = 0) (hd : d = 0) : closedVal T = closedVal T' := by
  subst hM hd
  have := h (vac k)
  rw [winFlip_zero, winFlip_zero, zpow_zero, one_smul] at this
  unfold closedVal; rw [this]

/-- `Flip` with integer windows (read through `toNat`): the window conditions of a word are then linear. -/
def FlipZ (q : kˣ) (d : ℤ) (T T' : Module.End k (ModelSpace k)) (N M : ℤ) : Prop := Flip q d T T' N.toNat M.toNat

lemma FlipZ.mul {d d' : ℤ} {X X' Y Y' : Module.End k (ModelSpace k)} {N M P : ℤ}
    (hX : FlipZ q d X X' N M) (hY : FlipZ q d' Y Y' M P) : FlipZ q (d + d') (Y * X) (Y' * X') N P :=
  Flip.mul hX hY

lemma flipZ_nestCap {N : ℤ} (l i : ℕ) (h : (l : ℤ) + 2 * i ≤ N) :
    FlipZ q (-(i : ℤ)) (nestCap q l i) (nestCap q⁻¹ l i) N (N - 2 * i) :=
  (flip_nestCap l i (N := N.toNat) (by omega)).congrW (by omega)

lemma flipZ_nestCup {N : ℤ} (l i : ℕ) (h0 : 0 ≤ N) (h : (l : ℤ) ≤ N) :
    FlipZ q (i : ℤ) (nestCup q l i) (nestCup q⁻¹ l i) N (N + 2 * i) :=
  (flip_nestCup l (N := N.toNat) (by omega) i).congrW (by omega)

lemma flipZ_sh_Vop {N : ℤ} (p a b i : ℕ) (h0 : (p : ℤ) ≤ N) (h1 : (a : ℤ) ≤ N - p + i) (h2 : i ≤ a)
    (h3 : (a : ℤ) + b ≤ N - p + 2 * i) :
    FlipZ q (i : ℤ) (sh p (Vop q a b i)) (sh p (Vop q⁻¹ a b i)) N (N + 2 * i) :=
  (flip_sh p (flip_Vop (N := N.toNat - p) (by omega) (by omega)) (by omega)).congrW (by omega)

lemma flipZ_sh_Wop {N : ℤ} (p a b i : ℕ) (h0 : (p : ℤ) ≤ N) (h1 : (a : ℤ) + b ≤ N - p) (h2 : i ≤ a)
    (h3 : (a : ℤ) + i ≤ N - p) :
    FlipZ q (-(i : ℤ)) (sh p (Wop q a b i)) (sh p (Wop q⁻¹ a b i)) N (N - 2 * i) :=
  (flip_sh p (flip_Wop (N := N.toNat - p) (by omega) (by omega)) (by omega)).congrW (by omega)

lemma flipZ_bundleX {N : ℤ} (a : k) (s m n : ℕ) (h : (s : ℤ) + m + n ≤ N) :
    FlipZ q 0 (bundleX a (modelE q) s m n) (bundleX a (modelE q⁻¹) s m n) N N :=
  flip_bundleX a s m n (by omega)

/-- A flip with integer windows from the empty window to the empty window keeps the closed value. -/
theorem closedVal_eq_of_flipZ {d : ℤ} {T T' : Module.End k (ModelSpace k)} {M : ℤ} (h : FlipZ q d T T' 0 M)
    (hM : M = 0) (hd : d = 0) : closedVal T = closedVal T' := by
  subst hM; exact closedVal_eq_of_flip h rfl hd

/-- Splits a word into its generators and applies the flip lemmas; the window conditions go to `linarith`. -/
macro "flip_word" : tactic => `(tactic| repeat (first
  | with_reducible apply flipZ_nestCap
  | with_reducible apply flipZ_nestCup
  | with_reducible apply flipZ_sh_Vop
  | with_reducible apply flipZ_sh_Wop
  | with_reducible apply flipZ_bundleX
  | with_reducible apply FlipZ.mul
  | (push_cast; linarith)
  | exact le_refl _))

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **The 15j network with the Temperley–Lieb parameter and the crossing coefficient apart**: the word of `net15j`
with the generators at `q` and every elementary crossing `a + a⁻¹ e`. At `q = a²` it is `net15j a`
(`net15j_eq_net15jQ`). -/
noncomputable def net15jQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  -- the arms of a vertex: `Wop q x y i` fuses `x, y` into `x + y - 2i`
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  -- caps, from the last to the first
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  -- the top vertices of `4̂` and `2̂`
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  -- the bottom vertices of `4̂` and `2̂`
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  -- the cup of `013`
  nestCup q (f012 + f014 + f134 + f034) f013 *
  -- the bands `034` and `134` cross the band `123`
  bundleX a (modelE q) (f012 + f014 + f134) f123 f034 *
  bundleX a (modelE q) (f012 + f014) f123 f134 *
  -- the cap of `024`
  nestCap q 0 f024 *
  -- the top vertices of `1̂`, `0̂`, `3̂`
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  -- the bottom vertices of `1̂`, `0̂`, `3̂`
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  -- the cups of `014`, `234`, `124`, `024`
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024


lemma arms_spec {x y c : ℕ} (h : IsTriad x y c) :
    x + y = c + 2 * ((x + y - c) / 2) ∧ (x + y - c) / 2 ≤ x ∧ (x + y - c) / 2 ≤ y := by
  unfold IsTriad at h; omega

lemma net15j_eq_net15jQ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jQ (a ^ 2) (a : k) J I := rfl

set_option maxHeartbeats 1000000 in
/-- **The bit flip `q ↦ q⁻¹`**: the closed value of the 15j network does not change when the Temperley–Lieb
parameter is inverted and the crossing coefficient kept, for admissible colours at the ten vertices. -/
theorem closedVal_net15jQ_inv (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    closedVal (net15jQ q a J I) = closedVal (net15jQ q⁻¹ a J I) := by
  have v4t := arms_spec h4t
  have v2t := arms_spec h2t
  have v4b := arms_spec h4b
  have v2b := arms_spec h2b
  have v1t := arms_spec h1t
  have v0t := arms_spec h0t
  have v3t := arms_spec h3t
  have v1b := arms_spec h1b
  have v0b := arms_spec h0b
  have v3b := arms_spec h3b
  clear h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
  dsimp only [net15jQ]
  generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = i4t at v4t ⊢
  generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = i2t at v2t ⊢
  generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = i4b at v4b ⊢
  generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = i2b at v2b ⊢
  generalize (J {0, 3, 4} + J {0, 2, 3} - I 1) / 2 = i1t at v1t ⊢
  generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = i0t at v0t ⊢
  generalize (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = i3t at v3t ⊢
  generalize (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2 = i1b at v1b ⊢
  generalize (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = i0b at v0b ⊢
  generalize (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2 = i3b at v3b ⊢
  obtain ⟨e4t, l4t, r4t⟩ := v4t
  obtain ⟨e2t, l2t, r2t⟩ := v2t
  obtain ⟨e4b, l4b, r4b⟩ := v4b
  obtain ⟨e2b, l2b, r2b⟩ := v2b
  obtain ⟨e1t, l1t, r1t⟩ := v1t
  obtain ⟨e0t, l0t, r0t⟩ := v0t
  obtain ⟨e3t, l3t, r3t⟩ := v3t
  obtain ⟨e1b, l1b, r1b⟩ := v1b
  obtain ⟨e0b, l0b, r0b⟩ := v0b
  obtain ⟨e3b, l3b, r3b⟩ := v3b
  apply closedVal_eq_of_flipZ (q := q)
  · flip_word
  · omega
  · omega

/-- **Mirror = conjugate.** On the unit circle the complex conjugate of the 15j network is the network with every
crossing inverted (`a⁻¹ + a e`, the crossing coefficient `a⁻¹` at the same `q = a²`). -/
theorem conj_closedVal_net15j_eq_mirror {a : ℂˣ} (ha : Complex.normSq (a : ℂ) = 1) (J : Finset (Fin 5) → ℕ)
    (I : Fin 5 → ℕ)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    starRingEnd ℂ (closedVal (net15j a J I)) = closedVal (net15jQ (a ^ 2) ((a : ℂ)⁻¹) J I) := by
  rw [conj_closedVal_net15j ha, net15j_eq_net15jQ,
    closedVal_net15jQ_inv _ _ J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t, inv_pow, inv_inv,
    Units.val_inv_eq_inv_val]

end Lightlike.TV
