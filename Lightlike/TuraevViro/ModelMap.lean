import Lightlike.TuraevViro.Star33Cut

/-!
# The model under a field homomorphism

A field homomorphism `φ : k →+* k'` acts on the model coefficientwise (`mapM`). An operator `T'` is the image of `T`
(`Intertw φ T T'`) if `φ ∘ T = T' ∘ φ`; this is closed under products, sums and scalars, and holds for every
generator at the image of its parameter: `modelE`, `cupOp`, `capOp`, the Jones–Wenzl projectors (their coefficients
are ratios of quantum integers, which `φ` maps to the quantum integers of `φ q`: `map_chebD`), the translations `sh`,
the nested cups and caps, `Qab`, the vertices `Vop`, `Wop`, the crossings and the bundle crossings. Closed values commute
with `φ` (`map_closedVal`). The tactic `intertw_word` splits a word into its generators.

For the 15j network and its cut words this gives `φ ⟨W(a)⟩ = ⟨W(φ a)⟩` (`map_closedVal_net15j`), and with complex
conjugation on the unit circle `conj ⟨W(a)⟩ = ⟨W(a⁻¹)⟩` (`conj_closedVal_net15j`): all generators move to `q⁻¹`,
the crossings to `a⁻¹`.
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k k' : Type*} [Field k] [Field k'] (φ : k →+* k')

/-- A field homomorphism on the model space, coefficientwise. -/
noncomputable def mapM : ModelSpace k →+ ModelSpace k' := Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

@[simp] lemma mapM_apply (w : ModelSpace k) (σ : ℕ → Bool) : mapM φ w σ = φ (w σ) := rfl

@[simp] lemma mapM_single (σ : ℕ → Bool) (c : k) : mapM φ (single σ c) = single σ (φ c) := by
  simp [mapM]

lemma mapM_smul (c : k) (w : ModelSpace k) : mapM φ (c • w) = φ c • mapM φ w := by
  ext σ; simp

/-- `T'` is the image of `T` under `φ`: `φ ∘ T = T' ∘ φ` on the model space. -/
def Intertw (T : Module.End k (ModelSpace k)) (T' : Module.End k' (ModelSpace k')) : Prop :=
  ∀ w, mapM φ (T w) = T' (mapM φ w)

variable {φ}

lemma Intertw.of_single {T : Module.End k (ModelSpace k)} {T' : Module.End k' (ModelSpace k')}
    (h : ∀ σ, mapM φ (T (single σ 1)) = T' (single σ 1)) : Intertw φ T T' := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | single σ c =>
    have e1 : (single σ c : ModelSpace k) = c • single σ 1 := by simp
    simp only [e1, map_smul, mapM_smul, h, mapM_single, map_one]

lemma Intertw.mul {S T : Module.End k (ModelSpace k)} {S' T' : Module.End k' (ModelSpace k')}
    (hS : Intertw φ S S') (hT : Intertw φ T T') : Intertw φ (S * T) (S' * T') := fun w => by
  rw [Module.End.mul_apply, hS, hT, Module.End.mul_apply]

lemma Intertw.add {S T : Module.End k (ModelSpace k)} {S' T' : Module.End k' (ModelSpace k')}
    (hS : Intertw φ S S') (hT : Intertw φ T T') : Intertw φ (S + T) (S' + T') := fun w => by
  rw [LinearMap.add_apply, map_add, hS, hT, LinearMap.add_apply]

lemma Intertw.sub {S T : Module.End k (ModelSpace k)} {S' T' : Module.End k' (ModelSpace k')}
    (hS : Intertw φ S S') (hT : Intertw φ T T') : Intertw φ (S - T) (S' - T') := fun w => by
  rw [LinearMap.sub_apply, map_sub, hS, hT, LinearMap.sub_apply]

lemma Intertw.smul (c : k) {T : Module.End k (ModelSpace k)} {T' : Module.End k' (ModelSpace k')}
    (hT : Intertw φ T T') : Intertw φ (c • T) (φ c • T') := fun w => by
  rw [LinearMap.smul_apply, mapM_smul, hT, LinearMap.smul_apply]

lemma Intertw.one : Intertw φ (1 : Module.End k (ModelSpace k)) 1 := fun w => rfl

lemma Intertw.pow {T : Module.End k (ModelSpace k)} {T' : Module.End k' (ModelSpace k')} (hT : Intertw φ T T') :
    ∀ n : ℕ, Intertw φ (T ^ n) (T' ^ n)
  | 0 => by simpa using Intertw.one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (Intertw.pow hT n).mul hT

lemma coe_units_map (q : kˣ) : ((Units.map (φ : k →* k') q : k'ˣ) : k') = φ q := rfl

lemma coe_units_map_inv (q : kˣ) : (((Units.map (φ : k →* k') q)⁻¹ : k'ˣ) : k') = φ ((q⁻¹ : kˣ) : k) := by
  rw [Units.coe_map_inv]; rfl

lemma intertw_modelE (q : kˣ) (i : ℕ) : Intertw φ (modelE q i) (modelE (Units.map (φ : k →* k') q) i) := by
  refine Intertw.of_single fun σ => ?_
  rw [modelE_single, modelE_single, one_smul, one_smul]
  unfold eBasis
  split <;> simp [map_sub, mapM_smul, coe_units_map, coe_units_map_inv]

lemma intertw_cupOp (q : kˣ) (i : ℕ) : Intertw φ (cupOp q i) (cupOp (Units.map (φ : k →* k') q) i) := by
  refine Intertw.of_single fun σ => ?_
  rw [cupOp_single, cupOp_single, one_smul, one_smul]
  simp [cupBasis, map_sub, mapM_smul, coe_units_map]

lemma intertw_capOp (q : kˣ) (i : ℕ) : Intertw φ (capOp q i) (capOp (Units.map (φ : k →* k') q) i) := by
  refine Intertw.of_single fun σ => ?_
  rw [capOp_single, capOp_single, one_smul, one_smul]
  simp only [capBasis, mapM_single]
  congr 1
  rcases σ i <;> rcases σ (i + 1) <;> simp [capWeight, coe_units_map_inv]

lemma map_chebD (δ : k) : ∀ n, φ (chebD δ n) = chebD (φ δ) n
  | 0 => by simp [chebD]
  | 1 => by simp [chebD]
  | n + 2 => by simp only [chebD, map_sub, map_mul, map_chebD δ (n + 1), map_chebD δ n]

lemma map_loopVal (q : kˣ) : φ (loopVal q) = loopVal (Units.map (φ : k →* k') q) := by
  simp only [loopVal, map_sub, map_neg, coe_units_map, coe_units_map_inv]

lemma intertw_jw (δ : k) {e : ℕ → Module.End k (ModelSpace k)} {e' : ℕ → Module.End k' (ModelSpace k')}
    (he : ∀ j, Intertw φ (e j) (e' j)) : ∀ n, Intertw φ (jw δ e n) (jw (φ δ) e' n)
  | 0 => by simpa [jw] using Intertw.one
  | 1 => by simpa [jw] using Intertw.one
  | n + 2 => by
    simp only [jw]
    have h1 := intertw_jw δ he (n + 1)
    have := ((h1.mul (he n)).mul h1).smul (chebD δ n / chebD δ (n + 1))
    rw [map_div₀, map_chebD, map_chebD] at this
    exact h1.sub this

lemma intertw_jwAt (q : kˣ) (s n : ℕ) : Intertw φ (jwAt q s n) (jwAt (Units.map (φ : k →* k') q) s n) := by
  unfold jwAt
  rw [← map_loopVal]
  exact intertw_jw _ (fun j => intertw_modelE q (j + s)) n

lemma mapM_mapDomain (f : (ℕ → Bool) → (ℕ → Bool)) (w : ModelSpace k) :
    mapM φ (Finsupp.mapDomain f w) = Finsupp.mapDomain f (mapM φ w) := by
  simp only [mapM, Finsupp.mapRange.addMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  exact (Finsupp.mapDomain_mapRange f w φ (map_zero φ) (map_add φ)).symm

lemma intertw_sh (s : ℕ) {T : Module.End k (ModelSpace k)} {T' : Module.End k' (ModelSpace k')}
    (hT : Intertw φ T T') : Intertw φ (sh s T) (sh s T') := by
  refine Intertw.of_single fun σ => ?_
  rw [sh_single, sh_single, one_smul, one_smul, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, mapM_mapDomain,
    hT, mapM_single, map_one]

lemma intertw_nestCup (q : kˣ) (l : ℕ) : ∀ i,
    Intertw φ (nestCup q l i) (nestCup (Units.map (φ : k →* k') q) l i)
  | 0 => Intertw.one
  | i + 1 => (intertw_cupOp q (l + i)).mul (intertw_nestCup q l i)

lemma intertw_nestCap (q : kˣ) (l : ℕ) : ∀ i,
    Intertw φ (nestCap q l i) (nestCap (Units.map (φ : k →* k') q) l i)
  | 0 => Intertw.one
  | i + 1 => (intertw_nestCap q l i).mul (intertw_capOp q (l + i))

lemma intertw_Qab (q : kˣ) (a b : ℕ) : Intertw φ (Qab q a b) (Qab (Units.map (φ : k →* k') q) a b) :=
  (intertw_jwAt q 0 a).mul (intertw_jwAt q a b)

lemma intertw_Vop (q : kˣ) (a b i : ℕ) : Intertw φ (Vop q a b i) (Vop (Units.map (φ : k →* k') q) a b i) :=
  ((intertw_Qab q a b).mul (intertw_nestCup q _ i)).mul (intertw_jwAt q 0 _)

lemma intertw_Wop (q : kˣ) (a b i : ℕ) : Intertw φ (Wop q a b i) (Wop (Units.map (φ : k →* k') q) a b i) :=
  ((intertw_jwAt q 0 _).mul (intertw_nestCap q _ i)).mul (intertw_Qab q a b)

lemma intertw_eA (a : kˣ) (j : ℕ) : Intertw φ (eA a j) (eA (Units.map (φ : k →* k') a) j) := by
  unfold eA; rw [← map_pow]; exact intertw_modelE _ j

lemma intertw_cross (a : k) {e : ℕ → Module.End k (ModelSpace k)} {e' : ℕ → Module.End k' (ModelSpace k')}
    (he : ∀ j, Intertw φ (e j) (e' j)) (i : ℕ) : Intertw φ (cross a e i) (cross (φ a) e' i) := by
  unfold cross
  have := (Intertw.one (φ := φ)).smul a |>.add ((he i).smul a⁻¹)
  rwa [map_inv₀] at this

lemma intertw_strandT (a : k) {e : ℕ → Module.End k (ModelSpace k)} {e' : ℕ → Module.End k' (ModelSpace k')}
    (he : ∀ j, Intertw φ (e j) (e' j)) (s : ℕ) : ∀ n, Intertw φ (strandT a e s n) (strandT (φ a) e' s n)
  | 0 => Intertw.one
  | n + 1 => (intertw_strandT a he s n).mul (intertw_cross a he (s + n))

lemma intertw_bundleX (a : k) {e : ℕ → Module.End k (ModelSpace k)} {e' : ℕ → Module.End k' (ModelSpace k')}
    (he : ∀ j, Intertw φ (e j) (e' j)) (s m : ℕ) : ∀ n, Intertw φ (bundleX a e s m n) (bundleX (φ a) e' s m n)
  | 0 => Intertw.one
  | n + 1 => (intertw_strandT a he (s + n) m).mul (intertw_bundleX a he s m n)

/-- **Closed values commute with field homomorphisms.** -/
lemma map_closedVal {T : Module.End k (ModelSpace k)} {T' : Module.End k' (ModelSpace k')} (hT : Intertw φ T T') :
    φ (closedVal T) = closedVal T' := by
  unfold closedVal vac
  rw [← mapM_apply, hT, mapM_single, map_one]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k k' : Type*} [Field k] [Field k'] {φ : k →+* k'}

/-- `sh` of a vertex under a field homomorphism. -/
lemma intertw_sh_Vop (s : ℕ) (q : kˣ) (a b i : ℕ) :
    Intertw φ (sh s (Vop q a b i)) (sh s (Vop (Units.map (φ : k →* k') q) a b i)) := intertw_sh s (intertw_Vop q a b i)

lemma intertw_sh_Wop (s : ℕ) (q : kˣ) (a b i : ℕ) :
    Intertw φ (sh s (Wop q a b i)) (sh s (Wop (Units.map (φ : k →* k') q) a b i)) := intertw_sh s (intertw_Wop q a b i)

lemma intertw_bundleX_eA (a : kˣ) (s m n : ℕ) :
    Intertw φ (bundleX (a : k) (eA a) s m n) (bundleX (φ a) (eA (Units.map (φ : k →* k') a)) s m n) :=
  intertw_bundleX _ (intertw_eA a) s m n

/-- Splits a word into its generators and applies the intertwining lemmas. -/
macro "intertw_word" : tactic => `(tactic| repeat (first
  | with_reducible refine Intertw.mul ?_ ?_
  | with_reducible exact intertw_nestCap _ _ _ | with_reducible exact intertw_nestCup _ _ _
  | with_reducible exact intertw_sh_Vop _ _ _ _ _ | with_reducible exact intertw_sh_Wop _ _ _ _ _
  | with_reducible exact intertw_bundleX_eA _ _ _ _))

lemma units_map_sq (a : kˣ) : (Units.map (φ : k →* k') a) ^ 2 = Units.map (φ : k →* k') (a ^ 2) :=
  (map_pow _ _ _).symm

/-- **The 15j network under a field homomorphism.** -/
theorem intertw_net15j (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Intertw φ (net15j a J I) (net15j (Units.map (φ : k →* k') a) J I) := by
  simp only [net15j, bandCross, units_map_sq, coe_units_map]
  intertw_word

/-- **The closed value of the 15j network under a field homomorphism** is the closed value at the image of `a`. -/
theorem map_closedVal_net15j (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    φ (closedVal (net15j a J I)) = closedVal (net15j (Units.map (φ : k →* k') a) J I) :=
  map_closedVal (intertw_net15j a J I)

theorem intertw_net15jCut3R (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Intertw φ (net15jCut3R a J I) (net15jCut3R (Units.map (φ : k →* k') a) J I) := by
  simp only [net15jCut3R, bandCross, units_map_sq, coe_units_map]
  intertw_word

theorem intertw_net15jCut1R (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    Intertw φ (net15jCut1R a J I) (net15jCut1R (Units.map (φ : k →* k') a) J I) := by
  simp only [net15jCut1R, bandCross, units_map_sq, coe_units_map]
  intertw_word

/-- On the unit circle complex conjugation inverts: `ā = a⁻¹`. -/
lemma units_map_conj {a : ℂˣ} (ha : Complex.normSq (a : ℂ) = 1) :
    Units.map ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ) a = a⁻¹ := by
  ext
  rw [coe_units_map, Units.val_inv_eq_inv_val, Complex.inv_def, ha, inv_one, Complex.ofReal_one, mul_one]

/-- **Complex conjugation of the 15j network** at `|a| = 1`: the closed value at `a⁻¹` (all generators at `q⁻¹`). -/
theorem conj_closedVal_net15j {a : ℂˣ} (ha : Complex.normSq (a : ℂ) = 1) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    starRingEnd ℂ (closedVal (net15j a J I)) = closedVal (net15j a⁻¹ J I) := by
  rw [← units_map_conj ha]; exact map_closedVal_net15j (φ := starRingEnd ℂ) a J I

end Lightlike.TV
