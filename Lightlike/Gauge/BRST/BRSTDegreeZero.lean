import Lightlike.Gauge.BRST.BRSTU1
import Lightlike.Gauge.BRST.BRSTGhostTerm

/-!
# The degree-0 BRST cohomology of a Hamiltonian action

`M` is a smooth manifold, `A = C^∞(M)` with a Poisson bracket `{·,·}` (bilinear, Leibniz in the second slot, Jacobi),
`𝔤` a Lie algebra with basis `b_1, …, b_n` acting by the moment map `μ : 𝔤 → C^∞(M)`, `{μ x, μ y} = μ [x, y]`, and `0` a
regular value of `Φ = (μ b_1, …, μ b_n) : M → ℝⁿ`. `K = Λ𝔤* ⊗ Λ𝔤 ⊗ A` with the BRST differential `D`
(`Lightlike/Gauge/BRST/BRSTComplex.lean`).

* `shuffleSign T₁ T₂ = (-1)^{#{(a, b) ∈ T₁ × T₂ | b < a}}`, the sign of `c^{T₁} c^{T₂} = ± c^{T₁ ∪ T₂}`.
* `brstMul` is the product of `K`, `(c^{T₁} e_{S₁} f)(c^{T₂} e_{S₂} g) = (-1)^{#S₁ #T₂} c^{T₁} c^{T₂} e_{S₁} e_{S₂} f g`
  (ghosts `c` and antighosts `e` anticommute among each other and with each other).
* `brstOne` is its unit `1 ∈ K^{0,0}`.

`brst_degree_zero`: with `M₀ = Φ⁻¹(0)` and `f` *invariant* if `{μ b_i, f}` vanishes on `M₀` for every `i` (the functions
on `M₀` annihilated by the Hamiltonian vector fields of the constraints, FO-K's `H⁰_V(M₀)`; for a connected group `G`
these are the `G`-invariant functions on `M₀`, the orbits being the leaves),
the map `ω ↦ ω_{∅∅}|_{M₀}` sends the degree-`0` cocycles of `D` onto
the invariant functions, its kernel is the coboundaries `D η` of degree `-1`, on which it vanishes, and it is
multiplicative for the product of `K` with `1 ↦ 1`. So `H⁰_BRST` is isomorphic, as an algebra, to the invariant
functions on `M₀`.

Source: J. M. Figueroa-O'Farrill and T. Kimura, *Homological approach to symplectic reduction* (1991), Theorem 3.18,
p. 17 ("`H^0_D ≅ C^∞(M̃)`", with (3.4) `H^0_V(M₀) ≅ C^∞(M̃)`), and §4 for the product.
-/

noncomputable section

namespace Lightlike.Gauge.BRST

open Finset
open scoped Manifold

/-- The smooth functions `C^∞(M)`. -/
abbrev SmoothFn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type*) [TopologicalSpace M]
    [ChartedSpace E M] : Type _ :=
  ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, ℝ) M ℝ (⊤ : ℕ∞)

/-- `c^{T₁} c^{T₂} = shuffleSign T₁ T₂ c^{T₁ ∪ T₂}` for disjoint `T₁`, `T₂`. -/
def shuffleSign {n : ℕ} (T₁ T₂ : Finset (Fin n)) : ℤ := (-1) ^ ((T₁ ×ˢ T₂).filter fun p => p.2 < p.1).card

/-- **The product of `K = Λ𝔤* ⊗ Λ𝔤 ⊗ A`**: `(ω ω')_{T,S} = Σ_{T₁ ⊆ T, S₁ ⊆ S} (-1)^{#S₁ #(T∖T₁)}
ε(T₁, T∖T₁) ε(S₁, S∖S₁) ω_{T₁,S₁} ω'_{T∖T₁, S∖S₁}`. -/
def brstMul {n : ℕ} {A : Type*} [CommRing A] (ω ω' : Finset (Fin n) → Finset (Fin n) → A)
    (T S : Finset (Fin n)) : A :=
  ∑ T₁ ∈ T.powerset, ∑ S₁ ∈ S.powerset,
    ((-1 : ℤ) ^ (S₁.card * (T \ T₁).card) * shuffleSign T₁ (T \ T₁) * shuffleSign S₁ (S \ S₁)) •
      (ω T₁ S₁ * ω' (T \ T₁) (S \ S₁))

/-- The unit `1 ∈ K^{0,0}`. -/
def brstOne {n : ℕ} {A : Type*} [CommRing A] (T S : Finset (Fin n)) : A := if T = ∅ ∧ S = ∅ then 1 else 0

section Product

variable {n : ℕ} {A : Type*} [CommRing A]

local notation "𝒦" => Finset (Fin n) → Finset (Fin n) → A

theorem card_filter_lt_eq_sum (X : Finset (Fin n)) (i : Fin n) :
    (X.filter (· < i)).card = ∑ b ∈ X, if b < i then 1 else 0 := card_filter _ _

theorem card_shuffle_eq_sum (X Y : Finset (Fin n)) :
    ((X ×ˢ Y).filter fun p => p.2 < p.1).card = ∑ a ∈ X, (Y.filter (· < a)).card := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

theorem ghostSign_union {X Y : Finset (Fin n)} (h : Disjoint X Y) (i : Fin n) :
    ghostSign (X ∪ Y) i = ghostSign X i * ghostSign Y i := by
  simp only [ghostSign, filter_union, card_union_of_disjoint (disjoint_filter_filter h), pow_add]

theorem shuffleSign_insert_left {X : Finset (Fin n)} (Y : Finset (Fin n)) {i : Fin n} (hi : i ∉ X) :
    shuffleSign (insert i X) Y = ghostSign Y i * shuffleSign X Y := by
  simp only [shuffleSign, ghostSign, card_shuffle_eq_sum, sum_insert hi, pow_add]

theorem shuffleSign_insert_right (X : Finset (Fin n)) {Y : Finset (Fin n)} {i : Fin n} (hi : i ∉ Y) :
    shuffleSign X (insert i Y) = shuffleSign X Y * (-1) ^ (X.filter (i < ·)).card := by
  simp only [shuffleSign, card_shuffle_eq_sum]
  rw [← pow_add, card_filter (i < ·), ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hi])]
  · rfl

theorem neg_one_pow_mul_self' (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_gt {X : Finset (Fin n)} {i : Fin n} (hi : i ∉ X) :
    (-1 : ℤ) ^ (X.filter (i < ·)).card = (-1) ^ X.card * ghostSign X i := by
  have h := card_filter_add_card_filter_not (s := X) (· < i)
  have h2 : X.filter (fun a => ¬ a < i) = X.filter (i < ·) := filter_congr fun a ha => by
    have : a ≠ i := fun e => hi (e ▸ ha)
    constructor
    · intro h; exact lt_of_le_of_ne (not_lt.1 h) this.symm
    · intro h; exact not_lt.2 h.le
  rw [h2] at h
  rw [ghostSign, ← h, pow_add]
  linear_combination -(-1 : ℤ) ^ (X.filter (i < ·)).card * neg_one_pow_mul_self' (X.filter (· < i)).card

theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The total parity `(-1)^{#T + #S}`. -/
def parK (ω : 𝒦) : 𝒦 := fun T S => (-1 : ℤ) ^ (T.card + S.card) • ω T S

/-- The summand of `brstMul`. -/
theorem brstMul_apply (x y : 𝒦) (T S : Finset (Fin n)) :
    brstMul x y T S = ∑ T₁ ∈ T.powerset, ∑ S₁ ∈ S.powerset,
      ((-1 : ℤ) ^ (S₁.card * (T \ T₁).card) * shuffleSign T₁ (T \ T₁) * shuffleSign S₁ (S \ S₁)) •
        (x T₁ S₁ * y (T \ T₁) (S \ S₁)) := rfl

theorem sdiff_insert_insert {T X : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    insert i T \ insert i X = T \ X := by
  ext a; simp only [mem_sdiff, mem_insert]; constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (Or.inl h1) h2
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
  · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, fun h => h.elim (fun e => hi (e ▸ h1)) h2⟩

theorem insert_sdiff_of_notMem' {T X : Finset (Fin n)} {i : Fin n} (hi : i ∉ X) :
    insert i T \ X = insert i (T \ X) := insert_sdiff_of_notMem _ hi

/-- `c^i (x y) = (c^i x) y`. -/
theorem ghostWedge_brstMul_left (i : Fin n) (x y : 𝒦) :
    ghostWedge i (brstMul x y) = brstMul (ghostWedge i x) y := by
  funext T S
  by_cases hT : i ∈ T
  · obtain ⟨T', hT', rfl⟩ : ∃ T', i ∉ T' ∧ T = insert i T' := ⟨T.erase i, notMem_erase i T, (insert_erase hT).symm⟩
    simp only [ghostWedge, hT, ↓reduceIte, erase_insert hT', Pi.smul_apply, brstMul_apply, smul_sum]
    symm
    rw [sum_powerset_insert hT', sum_eq_zero (s := T'.powerset) fun T₁ h₁ => sum_eq_zero fun S₁ _ => by
      rw [ite_eq_right fun h => hT' (mem_powerset.1 h₁ h)]; simp, zero_add]
    refine sum_congr rfl fun T₁ h₁ => sum_congr rfl fun S₁ _ => ?_
    have hT₁ : i ∉ T₁ := fun h => hT' (mem_powerset.1 h₁ h)
    rw [ite_eq_left (mem_insert_self _ _), erase_insert hT₁, sdiff_insert_insert hT',
      shuffleSign_insert_left _ hT₁, Pi.smul_apply, smul_mul_assoc, smul_smul, smul_smul]
    congr 1
    have hu : T' = T₁ ∪ (T' \ T₁) := (union_sdiff_of_subset (mem_powerset.1 h₁)).symm
    rw [hu, ghostSign_union disjoint_sdiff, ← hu]
    ring
  · simp only [ghostWedge, hT, ↓reduceIte, Pi.zero_apply, brstMul_apply]
    symm
    refine sum_eq_zero fun T₁ h₁ => sum_eq_zero fun S₁ _ => ?_
    rw [ite_eq_right fun h => hT (mem_powerset.1 h₁ h)]; simp

theorem ghostSign_mul_self' (X : Finset (Fin n)) (i : Fin n) : ghostSign X i * ghostSign X i = 1 :=
  neg_one_pow_mul_self' _

theorem shuffleSign_mul_self (X Y : Finset (Fin n)) : shuffleSign X Y * shuffleSign X Y = 1 :=
  neg_one_pow_mul_self' _

theorem ghostSign_split {T t : Finset (Fin n)} (h : t ⊆ T) (i : Fin n) :
    ghostSign T i = ghostSign t i * ghostSign (T \ t) i := by
  conv_lhs => rw [← union_sdiff_of_subset h]
  exact ghostSign_union disjoint_sdiff i

/-- `c^i (x y) = (-1)^{|x|} x (c^i y)`. -/
theorem ghostWedge_brstMul_right (i : Fin n) (x y : 𝒦) :
    ghostWedge i (brstMul x y) = brstMul (parK x) (ghostWedge i y) := by
  funext T S
  by_cases hT : i ∈ T
  · obtain ⟨T', hT', rfl⟩ : ∃ T', i ∉ T' ∧ T = insert i T' := ⟨T.erase i, notMem_erase i T, (insert_erase hT).symm⟩
    simp only [ghostWedge, hT, ↓reduceIte, erase_insert hT', Pi.smul_apply, brstMul_apply, smul_sum]
    symm
    rw [sum_powerset_insert hT', add_eq_left.2 (sum_eq_zero fun T₁ h₁ => sum_eq_zero fun S₁ _ => by
      have hT₁ : i ∉ T₁ := fun h => hT' (mem_powerset.1 h₁ h)
      rw [sdiff_insert_insert hT', ite_eq_right (fun h => hT' (mem_sdiff.1 h).1)]; simp)]
    refine sum_congr rfl fun T₁ h₁ => sum_congr rfl fun S₁ _ => ?_
    have hT₁ : i ∉ T₁ := fun h => hT' (mem_powerset.1 h₁ h)
    have hB : i ∉ T' \ T₁ := fun h => hT' (mem_sdiff.1 h).1
    rw [insert_sdiff_of_notMem' hT₁, ite_eq_left (mem_insert_self _ _), erase_insert hB, parK, Pi.smul_apply,
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, card_insert_of_notMem hB,
      shuffleSign_insert_right _ hB, neg_one_pow_gt hT₁, ghostSign_split (mem_powerset.1 h₁) i]
    congr 1
    rw [mul_add, mul_one, pow_add, pow_add]
    linear_combination (ghostSign T₁ i * ghostSign (T' \ T₁) i * ((-1) ^ (S₁.card * (T' \ T₁).card) *
      shuffleSign T₁ (T' \ T₁) * shuffleSign S₁ (S \ S₁))) * ((-1) ^ S₁.card * (-1) ^ S₁.card) *
        neg_one_pow_mul_self' T₁.card + (ghostSign T₁ i * ghostSign (T' \ T₁) i * ((-1) ^ (S₁.card *
          (T' \ T₁).card) * shuffleSign T₁ (T' \ T₁) * shuffleSign S₁ (S \ S₁))) * neg_one_pow_mul_self' S₁.card
  · simp only [ghostWedge, hT, ↓reduceIte, Pi.zero_apply, brstMul_apply]
    symm
    refine sum_eq_zero fun T₁ h₁ => sum_eq_zero fun S₁ _ => ?_
    rw [ite_eq_right fun h => hT (mem_sdiff.1 h).1]; simp

theorem brstMul_add_left (x x' y : 𝒦) : brstMul (x + x') y = brstMul x y + brstMul x' y := by
  funext T S; simp only [brstMul_apply, Pi.add_apply, add_mul, smul_add, sum_add_distrib]

theorem brstMul_add_right (x y y' : 𝒦) : brstMul x (y + y') = brstMul x y + brstMul x y' := by
  funext T S; simp only [brstMul_apply, Pi.add_apply, mul_add, smul_add, sum_add_distrib]

/-- `ι_i (x y) = (ι_i x) y + (-1)^{|x|} x (ι_i y)`. -/
theorem ghostIota_brstMul (i : Fin n) (x y : 𝒦) :
    ghostIota i (brstMul x y) = brstMul (ghostIota i x) y + brstMul (parK x) (ghostIota i y) := by
  funext T S
  by_cases hT : i ∈ T
  · obtain ⟨T', hT', rfl⟩ : ∃ T', i ∉ T' ∧ T = insert i T' := ⟨T.erase i, notMem_erase i T, (insert_erase hT).symm⟩
    simp only [ghostIota, hT, ↓reduceIte, Pi.zero_apply, Pi.add_apply, brstMul_apply]
    rw [sum_powerset_insert hT', sum_powerset_insert hT']
    simp only [mem_insert_self, ↓reduceIte, Pi.zero_apply, zero_mul, smul_zero, sum_const_zero, add_zero]
    simp only [← sum_add_distrib]
    symm
    refine sum_eq_zero fun t ht => sum_eq_zero fun S₁ _ => ?_
    have ht' : i ∉ t := fun h => hT' (mem_powerset.1 ht h)
    have hB : i ∉ T' \ t := fun h => hT' (mem_sdiff.1 h).1
    rw [ite_eq_right ht', ite_eq_left (mem_sdiff.2 ⟨mem_insert_self _ _, ht'⟩), sdiff_insert_insert hT',
      ite_eq_right hB,
      insert_sdiff_of_notMem' ht']
    simp only [Pi.zero_apply, mul_zero, smul_zero, parK, Pi.smul_apply, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    rw [zero_add, ← add_smul]
    convert zero_smul ℤ (x (insert i t) S₁ * y (insert i (T' \ t)) (S \ S₁)) using 2
    rw [card_insert_of_notMem hB, card_insert_of_notMem ht', shuffleSign_insert_right _ hB, neg_one_pow_gt ht',
      shuffleSign_insert_left _ ht']
    simp only [mul_add, mul_one, pow_add, pow_one]
    linear_combination ((-1) ^ (S₁.card * (T' \ t).card) * (-1) ^ S₁.card * (-1) ^ t.card * shuffleSign t (T' \ t) *
      shuffleSign S₁ (S \ S₁)) * (ghostSign_mul_self' t i - ghostSign_mul_self' (T' \ t) i)
  · simp only [ghostIota, hT, ↓reduceIte, Pi.smul_apply, Pi.add_apply, brstMul_apply, smul_sum]
    rw [sum_powerset_insert hT, add_comm]
    congr 1
    · refine sum_congr rfl fun t ht => sum_congr rfl fun S₁ _ => ?_
      have ht' : i ∉ t := fun h => hT (mem_powerset.1 ht h)
      rw [ite_eq_right ht', sdiff_insert_insert hT, Pi.smul_apply, smul_mul_assoc, smul_smul, smul_smul,
        shuffleSign_insert_left _ ht', ghostSign_split (mem_powerset.1 ht) i]
      congr 1
      linear_combination ((-1) ^ (S₁.card * (T \ t).card) * shuffleSign t (T \ t) * shuffleSign S₁ (S \ S₁) *
        ghostSign t i) * ghostSign_mul_self' (T \ t) i
    · refine sum_congr rfl fun t ht => sum_congr rfl fun S₁ _ => ?_
      have ht' : i ∉ t := fun h => hT (mem_powerset.1 ht h)
      have hB : i ∉ T \ t := fun h => hT (mem_sdiff.1 h).1
      rw [ite_eq_right hB, insert_sdiff_of_notMem' ht', parK, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_smul, smul_smul, card_insert_of_notMem hB, shuffleSign_insert_right _ hB, neg_one_pow_gt ht',
        ghostSign_split (mem_powerset.1 ht) i]
      congr 1
      simp only [mul_add, mul_one, pow_add]
      linear_combination ((-1) ^ (S₁.card * (T \ t).card) * shuffleSign t (T \ t) * shuffleSign S₁ (S \ S₁) *
        (-1) ^ t.card * (-1) ^ S₁.card * ghostSign (T \ t) i) * ghostSign_mul_self' t i

theorem neg_one_pow_card_split {T t : Finset (Fin n)} (h : t ⊆ T) :
    (-1 : ℤ) ^ T.card = (-1) ^ t.card * (-1) ^ (T \ t).card := by
  rw [← pow_add, ← card_sdiff_add_card_eq_card h, add_comm]

/-- The antighost wedge `e_k ∧` on `K`, past the ghosts: `(-1)^{#T} e_k ∧`. -/
def antiWedgeK (k : Fin n) (ω : 𝒦) : 𝒦 := fun T S => (-1 : ℤ) ^ T.card • ghostWedge k (ω T) S

/-- The antighost contraction `ι^l` on `K`, past the ghosts: `(-1)^{#T} ι^l`. -/
def antiIotaK (l : Fin n) (ω : 𝒦) : 𝒦 := fun T S => (-1 : ℤ) ^ T.card • ghostIota l (ω T) S

/-- `e_k (x y) = (e_k x) y`. -/
theorem antiWedgeK_brstMul_left (k : Fin n) (x y : 𝒦) :
    antiWedgeK k (brstMul x y) = brstMul (antiWedgeK k x) y := by
  funext T S
  by_cases hS : k ∈ S
  · obtain ⟨S', hS', rfl⟩ : ∃ S', k ∉ S' ∧ S = insert k S' := ⟨S.erase k, notMem_erase k S, (insert_erase hS).symm⟩
    simp only [antiWedgeK, ghostWedge, hS, ↓reduceIte, erase_insert hS', brstMul_apply, smul_sum]
    refine sum_congr rfl fun t ht => ?_
    symm
    rw [sum_powerset_insert hS', add_eq_right.2 (sum_eq_zero fun S₁ h₁ => by
      rw [ite_eq_right fun h => hS' (mem_powerset.1 h₁ h)]; simp)]
    refine sum_congr rfl fun S₁ h₁ => ?_
    have h₁' : k ∉ S₁ := fun h => hS' (mem_powerset.1 h₁ h)
    rw [ite_eq_left (mem_insert_self _ _), erase_insert h₁', sdiff_insert_insert hS', card_insert_of_notMem h₁',
      shuffleSign_insert_left _ h₁', ghostSign_split (mem_powerset.1 h₁) k, neg_one_pow_card_split (mem_powerset.1 ht)]
    simp only [smul_mul_assoc, smul_smul]
    congr 1
    simp only [add_mul, one_mul, pow_add]
    ring
  · simp only [antiWedgeK, ghostWedge, hS, ↓reduceIte, smul_zero, brstMul_apply]
    symm
    refine sum_eq_zero fun t _ => sum_eq_zero fun S₁ h₁ => ?_
    rw [ite_eq_right fun h => hS (mem_powerset.1 h₁ h)]; simp

/-- `e_k (x y) = (-1)^{|x|} x (e_k y)`. -/
theorem antiWedgeK_brstMul_right (k : Fin n) (x y : 𝒦) :
    antiWedgeK k (brstMul x y) = brstMul (parK x) (antiWedgeK k y) := by
  funext T S
  by_cases hS : k ∈ S
  · obtain ⟨S', hS', rfl⟩ : ∃ S', k ∉ S' ∧ S = insert k S' := ⟨S.erase k, notMem_erase k S, (insert_erase hS).symm⟩
    simp only [antiWedgeK, ghostWedge, hS, ↓reduceIte, erase_insert hS', brstMul_apply, smul_sum]
    refine sum_congr rfl fun t ht => ?_
    symm
    rw [sum_powerset_insert hS', add_eq_left.2 (sum_eq_zero fun S₁ h₁ => by
      rw [sdiff_insert_insert hS', ite_eq_right (fun h => hS' (mem_sdiff.1 h).1)]; simp)]
    refine sum_congr rfl fun S₁ h₁ => ?_
    have h₁' : k ∉ S₁ := fun h => hS' (mem_powerset.1 h₁ h)
    have hB : k ∉ S' \ S₁ := fun h => hS' (mem_sdiff.1 h).1
    rw [insert_sdiff_of_notMem' h₁', ite_eq_left (mem_insert_self _ _), erase_insert hB, parK,
      shuffleSign_insert_right _ hB, neg_one_pow_gt h₁', ghostSign_split (mem_powerset.1 h₁) k,
      neg_one_pow_card_split (mem_powerset.1 ht)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    simp only [pow_add]
    linear_combination ((-1) ^ t.card * (-1) ^ (T \ t).card * (ghostSign S₁ k * ghostSign (S' \ S₁) k) *
      ((-1) ^ (S₁.card * (T \ t).card) * shuffleSign t (T \ t) * shuffleSign S₁ (S' \ S₁))) *
        neg_one_pow_mul_self' S₁.card
  · simp only [antiWedgeK, ghostWedge, hS, ↓reduceIte, smul_zero, brstMul_apply]
    symm
    refine sum_eq_zero fun t _ => sum_eq_zero fun S₁ h₁ => ?_
    rw [ite_eq_right fun h => hS (mem_sdiff.1 h).1]; simp

/-- `(-1)^{|x y|} = (-1)^{|x|} (-1)^{|y|}`. -/
theorem parK_brstMul (x y : 𝒦) : parK (brstMul x y) = brstMul (parK x) (parK y) := by
  funext T S
  simp only [parK, brstMul_apply, smul_sum]
  refine sum_congr rfl fun t ht => sum_congr rfl fun S₁ h₁ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, pow_add, pow_add, pow_add,
    neg_one_pow_card_split (mem_powerset.1 ht), neg_one_pow_card_split (mem_powerset.1 h₁)]
  congr 1
  ring

/-- `ι^l (x y) = (ι^l x) y + (-1)^{|x|} x (ι^l y)`. -/
theorem antiIotaK_brstMul (l : Fin n) (x y : 𝒦) :
    antiIotaK l (brstMul x y) = brstMul (antiIotaK l x) y + brstMul (parK x) (antiIotaK l y) := by
  funext T S
  by_cases hS : l ∈ S
  · obtain ⟨S', hS', rfl⟩ : ∃ S', l ∉ S' ∧ S = insert l S' := ⟨S.erase l, notMem_erase l S, (insert_erase hS).symm⟩
    simp only [antiIotaK, ghostIota, hS, ↓reduceIte, smul_zero, Pi.add_apply, brstMul_apply,
      sum_powerset_insert hS', mem_insert_self, zero_mul, add_zero, sum_const_zero]
    simp only [← sum_add_distrib]
    symm
    refine sum_eq_zero fun t ht => sum_eq_zero fun S₁ h₁ => ?_
    have h₁' : l ∉ S₁ := fun h => hS' (mem_powerset.1 h₁ h)
    have hB : l ∉ S' \ S₁ := fun h => hS' (mem_sdiff.1 h).1
    rw [ite_eq_right h₁', ite_eq_left (mem_sdiff.2 ⟨mem_insert_self _ _, h₁'⟩), sdiff_insert_insert hS',
      ite_eq_right hB,
      insert_sdiff_of_notMem' h₁']
    simp only [mul_zero, smul_zero, zero_add, parK, smul_mul_assoc, mul_smul_comm, smul_smul, ← add_smul]
    convert zero_smul ℤ (x t (insert l S₁) * y (T \ t) (insert l (S' \ S₁))) using 2
    rw [card_insert_of_notMem h₁', shuffleSign_insert_right _ hB, neg_one_pow_gt h₁', shuffleSign_insert_left _ h₁']
    simp only [add_mul, one_mul, pow_add, pow_one]
    linear_combination ((-1) ^ (S₁.card * (T \ t).card) * (-1) ^ S₁.card * (-1) ^ t.card * shuffleSign t (T \ t) *
      shuffleSign S₁ (S' \ S₁)) * (ghostSign_mul_self' S₁ l - ((-1) ^ (T \ t).card * (-1) ^ (T \ t).card) *
        ghostSign_mul_self' (S' \ S₁) l - neg_one_pow_mul_self' (T \ t).card)
  · simp only [antiIotaK, ghostIota, hS, ↓reduceIte, Pi.add_apply, brstMul_apply, smul_sum]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_powerset_insert hS, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    have h₁' : l ∉ S₁ := fun h => hS (mem_powerset.1 h₁ h)
    have hB : l ∉ S \ S₁ := fun h => hS (mem_sdiff.1 h).1
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [ite_eq_right h₁', sdiff_insert_insert hS, card_insert_of_notMem h₁', shuffleSign_insert_left _ h₁',
        ghostSign_split (mem_powerset.1 h₁) l, neg_one_pow_card_split (mem_powerset.1 ht)]
      simp only [smul_mul_assoc, smul_smul]
      congr 1
      simp only [add_mul, one_mul, pow_add]
      linear_combination ((-1) ^ t.card * ghostSign S₁ l * ((-1) ^ (S₁.card * (T \ t).card) * shuffleSign t (T \ t) *
        shuffleSign S₁ (S \ S₁))) * (((-1) ^ (T \ t).card * (-1) ^ (T \ t).card) *
          ghostSign_mul_self' (S \ S₁) l + neg_one_pow_mul_self' (T \ t).card)
    · rw [ite_eq_right hB, insert_sdiff_of_notMem' h₁', parK, shuffleSign_insert_right _ hB, neg_one_pow_gt h₁',
        ghostSign_split (mem_powerset.1 h₁) l, neg_one_pow_card_split (mem_powerset.1 ht)]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      simp only [pow_add]
      linear_combination ((-1) ^ t.card * (-1) ^ (T \ t).card * ghostSign (S \ S₁) l * (-1) ^ S₁.card *
        ((-1) ^ (S₁.card * (T \ t).card) * shuffleSign t (T \ t) * shuffleSign S₁ (S \ S₁))) *
          ghostSign_mul_self' S₁ l

end Product

section Leibniz

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  {A : Type*} [CommRing A] [Algebra R A] (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A)

local notation "𝒦" => Finset (Fin n) → Finset (Fin n) → A

/-- Multiplication by `a ∈ A`. -/
def mulK (a : A) (ω : 𝒦) : 𝒦 := fun T S => a * ω T S

/-- `{a, ·}` on the coefficients. -/
def brK (a : A) (ω : 𝒦) : 𝒦 := fun T S => br a (ω T S)

/-- `ρ'_i` acting on `K`, ghost set by ghost set. -/
def rhoK (i : Fin n) (ω : 𝒦) : 𝒦 := fun T S => brstAction b br μ i (ω T) S

theorem ghostWedge_add' (i : Fin n) (x y : 𝒦) : ghostWedge i (x + y) = ghostWedge i x + ghostWedge i y :=
  (wedgeL (R := ℤ) i).map_add x y

theorem ghostWedge_sub' (i : Fin n) (x y : 𝒦) : ghostWedge i (x - y) = ghostWedge i x - ghostWedge i y :=
  (wedgeL (R := ℤ) i).map_sub x y

theorem ghostWedge_smul' (i : Fin n) (r : R) (x : 𝒦) : ghostWedge i (r • x) = r • ghostWedge i x :=
  (wedgeL (R := R) i).map_smul r x

theorem ghostWedge_sum' {ι : Type*} (s : Finset ι) (i : Fin n) (x : ι → 𝒦) :
    ghostWedge i (∑ l ∈ s, x l) = ∑ l ∈ s, ghostWedge i (x l) :=
  map_sum (wedgeL (R := ℤ) i) x s

theorem parK_parK (x : 𝒦) : parK (parK x) = x := by
  funext T S; simp only [parK, smul_smul, neg_one_pow_mul_self', one_smul]

theorem brstMul_sub_left (x x' y : 𝒦) : brstMul (x - x') y = brstMul x y - brstMul x' y := by
  funext T S; simp only [brstMul_apply, Pi.sub_apply, sub_mul, smul_sub, sum_sub_distrib]

theorem brstMul_sub_right (x y y' : 𝒦) : brstMul x (y - y') = brstMul x y - brstMul x y' := by
  funext T S; simp only [brstMul_apply, Pi.sub_apply, mul_sub, smul_sub, sum_sub_distrib]

theorem brstMul_smul_left (r : R) (x y : 𝒦) : brstMul (r • x) y = r • brstMul x y := by
  funext T S; simp only [brstMul_apply, Pi.smul_apply, smul_mul_assoc, smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem brstMul_smul_right (r : R) (x y : 𝒦) : brstMul x (r • y) = r • brstMul x y := by
  funext T S; simp only [brstMul_apply, Pi.smul_apply, mul_smul_comm, smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem brstMul_sum_left {ι : Type*} (s : Finset ι) (x : ι → 𝒦) (y : 𝒦) :
    brstMul (∑ l ∈ s, x l) y = ∑ l ∈ s, brstMul (x l) y := by
  classical
  induction s using Finset.induction_on with
  | empty => funext T S; simp [brstMul_apply]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, brstMul_add_left, ih]

theorem brstMul_sum_right {ι : Type*} (s : Finset ι) (x : 𝒦) (y : ι → 𝒦) :
    brstMul x (∑ l ∈ s, y l) = ∑ l ∈ s, brstMul x (y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext T S; simp [brstMul_apply]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, brstMul_add_right, ih]

theorem mulK_brstMul_left (a : A) (x y : 𝒦) : mulK a (brstMul x y) = brstMul (mulK a x) y := by
  funext T S; simp only [mulK, brstMul_apply, mul_sum, mul_smul_comm, mul_assoc]

theorem mulK_brstMul_right (a : A) (x y : 𝒦) : mulK a (brstMul x y) = brstMul x (mulK a y) := by
  funext T S; simp only [mulK, brstMul_apply, mul_sum, mul_smul_comm, mul_left_comm]

theorem parK_mulK (a : A) (x : 𝒦) : parK (mulK a x) = mulK a (parK x) := by
  funext T S; simp only [parK, mulK, mul_smul_comm]

/-- `{a, ·}` is an even derivation of the product of `K`. -/
theorem brK_brstMul (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h) (a : A) (x y : 𝒦) :
    brK br a (brstMul x y) = brstMul (brK br a x) y + brstMul x (brK br a y) := by
  funext T S
  simp only [brK, brstMul_apply, Pi.add_apply, map_sum, map_zsmul, hleib, smul_add, sum_add_distrib]

theorem rhoK_eq (i : Fin n) (ω : 𝒦) :
    rhoK b br μ i ω = ∑ j, ∑ k, structConst b i j k • antiWedgeK k (antiIotaK j ω) + brK br (μ (b i)) ω := by
  funext T S
  simp only [rhoK, brstAction, antiWedge, antiIota, antiWedgeK, brK, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1
  have : antiIotaK j ω T = (-1 : ℤ) ^ T.card • ghostIota j (ω T) := rfl
  rw [this, show ghostWedge k ((-1 : ℤ) ^ T.card • ghostIota j (ω T)) =
    (-1 : ℤ) ^ T.card • ghostWedge k (ghostIota j (ω T)) from (wedgeL (R := ℤ) k).map_smul _ _]
  simp only [Pi.smul_apply, smul_smul, neg_one_pow_mul_self', one_smul]

/-- `ρ'_i` is an even derivation of the product of `K`. -/
theorem rhoK_brstMul (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h) (i : Fin n) (x y : 𝒦) :
    rhoK b br μ i (brstMul x y) = brstMul (rhoK b br μ i x) y + brstMul x (rhoK b br μ i y) := by
  simp only [rhoK_eq, brstMul_add_left, brstMul_add_right, brstMul_sum_left, brstMul_sum_right,
    brstMul_smul_left, brstMul_smul_right, brK_brstMul br hleib, antiIotaK_brstMul]
  have h1 : ∀ j k, antiWedgeK k (brstMul (antiIotaK j x) y + brstMul (parK x) (antiIotaK j y)) =
      brstMul (antiWedgeK k (antiIotaK j x)) y + brstMul x (antiWedgeK k (antiIotaK j y)) := fun j k => by
    have hadd : ∀ u v : 𝒦, antiWedgeK k (u + v) = antiWedgeK k u + antiWedgeK k v := fun u v => by
      funext T S; simp only [antiWedgeK, Pi.add_apply, ghostWedge]; split_ifs <;> simp [smul_add]
    rw [hadd, antiWedgeK_brstMul_left, antiWedgeK_brstMul_right, parK_parK]
  simp only [h1, smul_add, sum_add_distrib]
  abel

theorem mulK_add (a : A) (u v : 𝒦) : mulK a (u + v) = mulK a u + mulK a v := by
  funext T S; simp only [mulK, Pi.add_apply, mul_add]

theorem brstD_decomp (ω : 𝒦) :
    brstD b br μ ω = ∑ l, mulK (μ (b l)) (antiIotaK l ω) + (∑ i, ghostWedge i (rhoK b br μ i ω) -
      ∑ i, ∑ j, ∑ k ∈ Ioi j, structConst b j k i • ghostWedge j (ghostWedge k (ghostIota i ω))) := by
  funext T S
  simp only [brstD, ceD, brstKoszul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  congr 1
  rw [smul_sum, show (Sᶜ : Finset (Fin n)) = univ.filter (· ∉ S) by ext; simp, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  simp only [mulK, antiIotaK, ghostIota]
  by_cases h : l ∈ S
  · simp [h]
  · simp only [h, not_false_eq_true, ↓reduceIte, zsmul_eq_mul]
    ring

theorem mulJ_brstMul (a : A) (l : Fin n) (x y : 𝒦) :
    mulK a (antiIotaK l (brstMul x y)) =
      brstMul (mulK a (antiIotaK l x)) y + brstMul (parK x) (mulK a (antiIotaK l y)) := by
  rw [antiIotaK_brstMul, mulK_add, mulK_brstMul_left, mulK_brstMul_right]

theorem wedgeRho_brstMul (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h) (i : Fin n) (x y : 𝒦) :
    ghostWedge i (rhoK b br μ i (brstMul x y)) =
      brstMul (ghostWedge i (rhoK b br μ i x)) y + brstMul (parK x) (ghostWedge i (rhoK b br μ i y)) := by
  rw [rhoK_brstMul b br μ hleib, ghostWedge_add', ghostWedge_brstMul_left i (rhoK b br μ i x) y,
    ghostWedge_brstMul_right i x (rhoK b br μ i y)]

theorem ghostTerm_brstMul (i j k : Fin n) (x y : 𝒦) :
    ghostWedge j (ghostWedge k (ghostIota i (brstMul x y))) =
      brstMul (ghostWedge j (ghostWedge k (ghostIota i x))) y +
        brstMul (parK x) (ghostWedge j (ghostWedge k (ghostIota i y))) := by
  rw [ghostIota_brstMul, ghostWedge_add', ghostWedge_add', ghostWedge_brstMul_left k (ghostIota i x) y,
    ghostWedge_brstMul_left j _ y, ghostWedge_brstMul_right k (parK x) (ghostIota i y), parK_parK,
    ghostWedge_brstMul_right j x]

/-- **`D` is an odd derivation** of the product of `K`: `D (x y) = (D x) y + (-1)^{|x|} x (D y)`. -/
theorem brstD_brstMul (hleib : ∀ f g h : A, br f (g * h) = br f g * h + g * br f h) (x y : 𝒦) :
    brstD b br μ (brstMul x y) = brstMul (brstD b br μ x) y + brstMul (parK x) (brstD b br μ y) := by
  simp only [brstD_decomp, mulJ_brstMul, wedgeRho_brstMul b br μ hleib, ghostTerm_brstMul, smul_add,
    sum_add_distrib, brstMul_add_left, brstMul_add_right, brstMul_sub_left, brstMul_sub_right, brstMul_sum_left,
    brstMul_sum_right, brstMul_smul_left, brstMul_smul_right]
  abel

end Leibniz

section Levels

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  {A : Type*} [CommRing A] [Algebra R A] (b : Module.Basis (Fin n) R L) (br : A →ₗ[R] A →ₗ[R] A) (μ : L →ₗ[R] A)

theorem card_insert_erase_erase {T : Finset (Fin n)} {i j k : Fin n} (hj : j ∈ T) (hk : k ∈ T.erase j)
    (hi : i ∉ (T.erase j).erase k) : (insert i ((T.erase j).erase k)).card + 1 = T.card := by
  rw [card_insert_of_notMem hi, card_erase_of_mem hk, card_erase_of_mem hj]
  have h1 : 1 ≤ T.card := card_pos.2 ⟨j, hj⟩
  have h2 : 1 ≤ (T.erase j).card := card_pos.2 ⟨k, hk⟩
  rw [card_erase_of_mem hj] at h2
  omega

/-- `D ω` at ghost set `T` only sees `ω` at `T` (through `δ_K`) and at ghost sets with one element fewer (through
`δ_1`). -/
theorem brstD_eq_koszul_of (ω : Finset (Fin n) → Finset (Fin n) → A) (T : Finset (Fin n))
    (h : ∀ T' : Finset (Fin n), T'.card + 1 = T.card → ω T' = 0) :
    brstD b br μ ω T = (-1 : ℤ) ^ T.card • brstKoszul b μ ω T := by
  funext S
  simp only [brstD, ceD, Pi.add_apply, Pi.smul_apply, add_eq_left]
  have h1 : ∀ i, ghostWedge i (fun S' => brstAction b br μ i (ω S')) T = 0 := fun i => by
    funext S'
    simp only [ghostWedge]
    split_ifs with hi
    · rw [h _ (by rw [card_erase_of_mem hi]; have := card_pos.2 ⟨i, hi⟩; omega), brstAction_zero]; simp
    · rfl
  have h2 : ∀ i j k, ghostWedge j (ghostWedge k (ghostIota i ω)) T = 0 := fun i j k => by
    funext S'
    simp only [ghostWedge, ghostIota]
    split_ifs with hj hk hi
    · simp
    · rw [h _ (card_insert_erase_erase hj hk hi)]; simp
    · simp
    · rfl
  simp only [h1, h2, smul_zero, Finset.sum_const_zero, sub_zero, Pi.zero_apply]

theorem brstKoszul_of_zero (ω : Finset (Fin n) → Finset (Fin n) → A) (T : Finset (Fin n)) (h : ω T = 0) :
    brstKoszul b μ ω T = 0 := by
  funext S; simp [brstKoszul, h]

theorem brstD_zero_of (ω : Finset (Fin n) → Finset (Fin n) → A) (T : Finset (Fin n))
    (h : ∀ T' : Finset (Fin n), (T'.card = T.card ∨ T'.card + 1 = T.card) → ω T' = 0) :
    brstD b br μ ω T = 0 := by
  rw [brstD_eq_koszul_of b br μ ω T fun T' hT' => h T' (Or.inr hT'),
    brstKoszul_of_zero b μ ω T (h T (Or.inl rfl)), smul_zero]

/-- `D` raises the degree `#T - #S` by one. -/
theorem brstDegree_brstD {q : ℤ} {ω : Finset (Fin n) → Finset (Fin n) → A} (hω : brstDegree q ω) :
    brstDegree (q + 1) (brstD b br μ ω) := by
  intro T S hTS
  simp only [brstD, brstKoszul, ceD, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, ghostWedge,
    ghostIota]
  have hK : ∀ i ∈ Sᶜ, ghostSign S i • (μ (b i) * ω T (insert i S)) = 0 := fun i hi => by
    rw [hω T _ (by rw [card_insert_of_notMem (by simpa using hi)]; push_cast; omega)]; simp
  rw [Finset.sum_eq_zero hK, smul_zero, zero_add]
  rw [sub_eq_zero]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
  · intro i _
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hj hk hi
    · simp
    · have hc : ((insert i ((T.erase j).erase k)).card : ℤ) = T.card - 1 := by
        have := card_insert_erase_erase hj hk hi; omega
      simp only [Pi.smul_apply]
      rw [hω _ S (by omega)]; simp
    · simp
    · simp
  · intro i _
    split_ifs with hi
    · have hc : ((T.erase i).card : ℤ) = T.card - 1 := by
        have := card_erase_of_mem hi; have := card_pos.2 ⟨i, hi⟩; omega
      simp only [Pi.smul_apply, brstAction, antiWedge, antiIota, ghostWedge, ghostIota]
      rw [hω _ S (by omega), map_zero, add_zero]
      rw [Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_, smul_zero]
      split_ifs with hk hjk
      · simp
      · have hc' : ((insert j (S.erase k)).card : ℤ) = S.card := by
          rw [card_insert_of_notMem hjk, card_erase_of_mem hk]; have := card_pos.2 ⟨k, hk⟩; omega
        rw [hω _ _ (by omega)]; simp
      · simp
    · rfl

/-- The Koszul differential on `Λ𝔤 ⊗ A`: `(K χ)_S = Σ_{i ∉ S} ε(S, i) φ_i χ_{S ∪ {i}}`. -/
def koszulSm (χ : Finset (Fin n) → A) (S : Finset (Fin n)) : A :=
  ∑ i ∈ Sᶜ, ghostSign S i • (μ (b i) * χ (insert i S))

theorem brstKoszul_eq_koszulSm (ω : Finset (Fin n) → Finset (Fin n) → A) (T : Finset (Fin n)) :
    brstKoszul b μ ω T = koszulSm b μ (ω T) := rfl

theorem brstD_eq_op (ω : Finset (Fin n) → Finset (Fin n) → A) :
    brstD b br μ ω = (parityL * pointL (koszulOp b μ) + ceOp b (brstRho b br μ) :
      Module.End R (Finset (Fin n) → Finset (Fin n) → A)) ω := by
  have hact : brstAction b br μ = fun i m => brstRho b br μ i m := funext fun i => funext fun ν =>
    brstAction_eq b br μ i ν
  funext T
  simp only [brstD, hact, ceD_eq, LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, parityL_apply,
    pointL_apply]
  congr 2
  funext S
  exact brstKoszul_eq b μ ω T S

theorem brstD_add (ω ω' : Finset (Fin n) → Finset (Fin n) → A) :
    brstD b br μ (ω + ω') = brstD b br μ ω + brstD b br μ ω' := by
  simp only [brstD_eq_op, map_add]

theorem brstD_sub (ω ω' : Finset (Fin n) → Finset (Fin n) → A) :
    brstD b br μ (ω - ω') = brstD b br μ ω - brstD b br μ ω' := by
  simp only [brstD_eq_op, map_sub]

theorem brstD_zero : brstD b br μ (0 : Finset (Fin n) → Finset (Fin n) → A) = 0 := by
  simp only [brstD_eq_op, map_zero]

/-- With no components at `S = ∅`, `D ω` at `S = ∅` is the Koszul part. -/
theorem brstD_empty_of (ω : Finset (Fin n) → Finset (Fin n) → A) (h : ∀ T, ω T ∅ = 0) (T : Finset (Fin n)) :
    brstD b br μ ω T ∅ = (-1 : ℤ) ^ T.card • brstKoszul b μ ω T ∅ := by
  simp only [brstD, ceD, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, add_eq_left]
  rw [sub_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero]
  · intro i _
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    simp only [ghostWedge, ghostIota]
    split_ifs <;> simp [h]
  · intro i _
    simp only [ghostWedge]
    split_ifs
    · simp [brstAction, antiWedge, ghostWedge, h]
    · rfl

/-- `D ω` at `T = ∅` is the Koszul part. -/
theorem brstD_empty_ghost (ω : Finset (Fin n) → Finset (Fin n) → A) :
    brstD b br μ ω ∅ = brstKoszul b μ ω ∅ := by
  rw [brstD_eq_koszul_of b br μ ω ∅ fun T' h => by simp at h]
  simp

/-- `(D ω)_{{i},∅} = {φ_i, ω_{∅∅}} - (δ_K ω)_{{i},∅}`. -/
theorem brstD_single_empty (ω : Finset (Fin n) → Finset (Fin n) → A) (i : Fin n) :
    brstD b br μ ω {i} ∅ = br (μ (b i)) (ω ∅ ∅) - brstKoszul b μ ω {i} ∅ := by
  simp only [brstD, ceD, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, card_singleton, pow_one,
    neg_smul, one_smul]
  have h2 : ∀ i' j k, (ghostWedge j (ghostWedge k (ghostIota i' ω)) {i} : Finset (Fin n) → A) = 0 :=
    fun i' j k => by
      funext S'
      simp only [ghostWedge, mem_singleton]
      split_ifs with hj hk
      · subst hj; simp at hk
      · simp
      · rfl
  simp only [h2, smul_zero, Finset.sum_const_zero, sub_zero, Pi.zero_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [ghostWedge, hj]) (by simp)]
  simp only [ghostWedge, mem_singleton, ↓reduceIte, erase_singleton, ghostSign_empty, one_smul, brstAction,
    antiWedge, notMem_empty, smul_zero, Finset.sum_const_zero, zero_add]
  simp only [Pi.neg_apply]
  abel

end Levels

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin n) ℝ L) (μ : L →ₗ[ℝ] SmoothFn E M)

theorem smoothFn_eval (f : SmoothFn E M) (x : M) : ContMDiffMap.evalRingHom x f = f x := rfl

theorem koszulSm_apply (χ : Finset (Fin n) → SmoothFn E M) (S : Finset (Fin n)) (x : M) :
    koszulSm b μ χ S x = koszulD (fun y i => μ (b i) y) (fun S' => ⇑(χ S')) S x := by
  rw [← smoothFn_eval, koszulSm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_mul, smoothFn_eval, smoothFn_eval, zsmul_eq_mul, koszulSign, ghostSign]
  push_cast; ring

theorem koszulSm_vanish (χ : Finset (Fin n) → SmoothFn E M) (S : Finset (Fin n)) {x : M}
    (hx : ∀ i, μ (b i) x = 0) : koszulSm b μ χ S x = 0 := by
  rw [koszulSm_apply]; simp [koszulD, hx]

theorem koszulSm_zsmul (z : ℤ) (χ : Finset (Fin n) → SmoothFn E M) :
    koszulSm b μ (z • χ) = z • koszulSm b μ χ := by
  funext S; simp only [koszulSm, Pi.smul_apply, Finset.smul_sum, mul_smul_comm]; rw [Finset.sum_congr rfl]
  intro i _; rw [smul_comm]

/-- The Koszul complex of `Φ` over `C^∞(M)` is acyclic in positive degrees and its `H_0` is the functions on
`Φ⁻¹(0)` (`koszul_resolution`), in the form used here. -/
theorem koszul_solve [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M] [SecondCountableTopology M]
    (hreg : ∀ x : M, (∀ i, μ (b i) x = 0) →
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) (fun y i => μ (b i) y) x))
    (p : ℕ) (χ : Finset (Fin n) → SmoothFn E M) (hdeg : ∀ S : Finset (Fin n), S.card ≠ p → χ S = 0)
    (hcyc : 0 < p → koszulSm b μ χ = 0) (h0 : p = 0 → ∀ x, (∀ i, μ (b i) x = 0) → χ ∅ x = 0) :
    ∃ ν : Finset (Fin n) → SmoothFn E M, (∀ S : Finset (Fin n), S.card ≠ p + 1 → ν S = 0) ∧
      koszulSm b μ ν = χ := by
  set Φ : M → Fin n → ℝ := fun y i => μ (b i) y
  have hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) (⊤ : ℕ∞) Φ :=
    contMDiff_pi_module_iff.2 fun i => (μ (b i)).contMDiff
  have hKR := koszul_resolution hΦ fun x hx => hreg x fun i => congrFun hx i
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨c, hc, hcd, hcf⟩ := (hKR.2.2.1 (χ ∅) (χ ∅).contMDiff).1 fun x hx => h0 rfl x fun i => congrFun hx i
    refine ⟨fun S => ⟨c S, hc S⟩, fun S hS => ?_, ?_⟩
    · ext x; simp [hcd S hS]
    · funext S; ext x
      refine (koszulSm_apply b μ _ S x).trans ?_
      by_cases hS : S = ∅
      · subst hS; exact congrFun hcf x
      · rw [hdeg S (by simpa using hS)]
        show koszulD Φ c S x = 0
        refine Finset.sum_eq_zero fun i hi => ?_
        have : (insert i S).card ≠ 1 := by
          rw [card_insert_of_notMem (by simpa using hi)]
          have := card_pos.2 (nonempty_iff_ne_empty.2 hS); omega
        simp [hcd _ this]
  · have hcyc' : koszulD Φ (fun S => ⇑(χ S)) = 0 := by
      funext S x; rw [← koszulSm_apply, hcyc hp]; rfl
    obtain ⟨c, hc, hcd, hcf⟩ := hKR.2.1 p hp (fun S => χ S) (fun S => (χ S).contMDiff)
      (fun S hS => by rw [hdeg S hS]; rfl) hcyc'
    refine ⟨fun S => ⟨c S, hc S⟩, fun S hS => ?_, ?_⟩
    · ext x; simp [hcd S hS]
    · funext S; ext x
      refine (koszulSm_apply b μ _ S x).trans ?_
      exact congrFun (congrFun hcf S) x

theorem zsmul_neg_one_pow_cancel {G : Type*} [AddCommGroup G] (k : ℕ) (x : G) :
    ((-1 : ℤ) ^ k) • ((-1 : ℤ) ^ k • x) = x := by
  rw [smul_smul, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, one_smul]

/-- **Exactness of `D`**: a cocycle of degree `q` whose components at `S = ∅` vanish on `Φ⁻¹(0)` is `D ν` with `ν` of
degree `q - 1` and no components at `S = ∅`. Built level by level in `#T` from the Koszul resolution. -/
theorem brst_exact [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M] [SecondCountableTopology M]
    (br : SmoothFn E M →ₗ[ℝ] SmoothFn E M →ₗ[ℝ] SmoothFn E M)
    (hleib : ∀ f g h, br f (g * h) = br f g * h + g * br f h)
    (hjac : ∀ f g h, br f (br g h) = br (br f g) h + br g (br f h))
    (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)
    (hreg : ∀ x : M, (∀ i, μ (b i) x = 0) →
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) (fun y i => μ (b i) y) x))
    (q : ℤ) (ψ : Finset (Fin n) → Finset (Fin n) → SmoothFn E M) (hdeg : brstDegree q ψ)
    (hD : brstD b br μ ψ = 0) (h0 : ∀ T x, (∀ i, μ (b i) x = 0) → ψ T ∅ x = 0) :
    ∃ ν, brstDegree (q - 1) ν ∧ (∀ T, ν T ∅ = 0) ∧ brstD b br μ ν = ψ := by
  have key : ∀ k : ℕ, ∃ ν : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree (q - 1) ν ∧
      (∀ T, ν T ∅ = 0) ∧ ∀ T : Finset (Fin n), T.card < k → brstD b br μ ν T = ψ T := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ _ _ => rfl, fun _ => rfl, fun T h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨ν, hνdeg, hν0, hνk⟩ := ih
      set r := ψ - brstD b br μ ν with hr
      have hrdeg : brstDegree q r := fun T S h => by
        have h' := brstDegree_brstD b br μ hνdeg
        rw [sub_add_cancel] at h'
        simp only [hr, Pi.sub_apply, hdeg T S h, h' T S h, sub_zero]
      have hrD : brstD b br μ r = 0 := by
        rw [hr, brstD_sub, hD, brstD_brstD b br hleib hjac μ hμ, sub_zero]
      have hrlow : ∀ T : Finset (Fin n), T.card < k → r T = 0 := fun T hT => by
        simp only [hr, Pi.sub_apply, hνk T (by omega), sub_self]
      have hr0 : ∀ T x, (∀ i, μ (b i) x = 0) → r T ∅ x = 0 := fun T x hx => by
        simp only [hr, Pi.sub_apply]
        rw [brstD_empty_of b br μ ν hν0 T, ← smoothFn_eval, map_sub, map_zsmul, smoothFn_eval, smoothFn_eval,
          h0 T x hx, brstKoszul_eq_koszulSm, koszulSm_vanish b μ _ _ hx]
        simp
      have hsol : ∀ T : Finset (Fin n), ∃ σ : Finset (Fin n) → SmoothFn E M,
          (∀ S : Finset (Fin n), (T.card : ℤ) - S.card ≠ q - 1 → σ S = 0) ∧ σ ∅ = 0 ∧
            (T.card = k → koszulSm b μ σ = r T) := by
        intro T
        by_cases hTk : T.card = k
        · by_cases hq : (k : ℤ) - q < 0
          · refine ⟨0, fun _ _ => rfl, rfl, fun _ => ?_⟩
            funext S
            rw [hrdeg T S (by omega)]
            simp [koszulSm]
          · obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = k - q := ⟨(k - q).toNat, Int.toNat_of_nonneg (by omega)⟩
            have hcyc : 0 < p → koszulSm b μ (r T) = 0 := fun _ => by
              have h1 := congrFun hrD T
              rw [brstD_eq_koszul_of b br μ r T fun T' hT' => hrlow T' (by omega), brstKoszul_eq_koszulSm]
                at h1
              have h2 := congrArg (fun y => ((-1 : ℤ) ^ T.card) • y) h1
              simp only [zsmul_neg_one_pow_cancel, Pi.zero_apply, smul_zero] at h2
              exact h2
            obtain ⟨σ, hσdeg, hσ⟩ := koszul_solve b μ hreg p (r T)
              (fun S hS => hrdeg T S (by omega)) hcyc (fun _ x hx => hr0 T x hx)
            exact ⟨σ, fun S hS => hσdeg S (by omega), hσdeg ∅ (by simp), fun _ => hσ⟩
        · exact ⟨0, fun _ _ => rfl, rfl, fun h => absurd h hTk⟩
      choose σ hσdeg hσ0 hσ using hsol
      set ν' : Finset (Fin n) → Finset (Fin n) → SmoothFn E M :=
        fun T => if T.card = k then (-1 : ℤ) ^ k • σ T else 0 with hν'
      refine ⟨ν + ν', fun T S h => ?_, fun T => ?_, fun T hT => ?_⟩
      · simp only [hν', Pi.add_apply, hνdeg T S h, zero_add]
        split_ifs <;> simp [hσdeg T S h]
      · simp only [hν', Pi.add_apply, hν0 T, zero_add]
        split_ifs <;> simp [hσ0 T]
      · rw [brstD_add, Pi.add_apply]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hT with hlt | heq
        · rw [hνk T hlt, brstD_zero_of b br μ ν' T fun T' hT' => by
            simp only [hν']; rw [ite_eq_right_iff.2 fun h => absurd h (by omega)], add_zero]
        · rw [brstD_eq_koszul_of b br μ ν' T fun T' hT' => by
              simp only [hν']; rw [ite_eq_right_iff.2 fun h => absurd h (by omega)],
            brstKoszul_eq_koszulSm]
          simp only [hν', heq, ↓reduceIte, koszulSm_zsmul, zsmul_neg_one_pow_cancel, hσ T heq, hr, Pi.sub_apply]
          abel
  obtain ⟨ν, h1, h2, h3⟩ := key (n + 1)
  refine ⟨ν, h1, h2, funext fun T => h3 T ?_⟩
  have := card_le_univ T
  simp only [Fintype.card_fin] at this
  omega

end Smooth

/-- **`H⁰_BRST` of a Hamiltonian action** (Figueroa-O'Farrill–Kimura, Theorem 3.18): if `0` is a regular value of
`Φ = (μ b_i)_i`, then `ω ↦ ω_{∅∅}|_{Φ⁻¹(0)}` maps the degree-`0` cocycles of `D` onto the functions `f` with
`{μ b_i, f} = 0` on `Φ⁻¹(0)`, its kernel is the coboundaries of degree `-1`, it vanishes on these, and it is
multiplicative with `1 ↦ 1`. -/
theorem brst_degree_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M]
    [SecondCountableTopology M] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin n) ℝ L)
    (br : SmoothFn E M →ₗ[ℝ] SmoothFn E M →ₗ[ℝ] SmoothFn E M)
    (hleib : ∀ f g h, br f (g * h) = br f g * h + g * br f h)
    (hjac : ∀ f g h, br f (br g h) = br (br f g) h + br g (br f h))
    (μ : L →ₗ[ℝ] SmoothFn E M) (hμ : ∀ x y : L, br (μ x) (μ y) = μ ⁅x, y⁆)
    (hreg : ∀ x : M, (∀ i, μ (b i) x = 0) →
      Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) (fun y i => μ (b i) y) x)) :
    (∀ ω : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree 0 ω → brstD b br μ ω = 0 →
      ∀ i, ∀ x : M, (∀ j, μ (b j) x = 0) → br (μ (b i)) (ω ∅ ∅) x = 0) ∧
    (∀ f : SmoothFn E M, (∀ i, ∀ x : M, (∀ j, μ (b j) x = 0) → br (μ (b i)) f x = 0) →
      ∃ ω, brstDegree 0 ω ∧ brstD b br μ ω = 0 ∧ ω ∅ ∅ = f) ∧
    (∀ ω : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree 0 ω → brstD b br μ ω = 0 →
      (∀ x : M, (∀ j, μ (b j) x = 0) → ω ∅ ∅ x = 0) →
        ∃ η, brstDegree (-1) η ∧ brstD b br μ η = ω) ∧
    (∀ η : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstDegree (-1) η →
      ∀ x : M, (∀ j, μ (b j) x = 0) → brstD b br μ η ∅ ∅ x = 0) ∧
    (∀ ω ω' : Finset (Fin n) → Finset (Fin n) → SmoothFn E M,
      brstDegree 0 ω → brstD b br μ ω = 0 → brstDegree 0 ω' → brstD b br μ ω' = 0 →
        brstDegree 0 (brstMul ω ω') ∧ brstD b br μ (brstMul ω ω') = 0 ∧
          brstMul ω ω' ∅ ∅ = ω ∅ ∅ * ω' ∅ ∅) ∧
    (brstDegree 0 (brstOne (n := n) (A := SmoothFn E M)) ∧ brstD b br μ (brstOne (A := SmoothFn E M)) = 0 ∧
      (brstOne (n := n) ∅ ∅ : SmoothFn E M) = 1) := by
  have hone : ∀ f : SmoothFn E M, br f 1 = 0 := fun f => by
    have h := hleib f 1 1
    simp only [mul_one, one_mul] at h
    exact (left_eq_add.1 h)
  -- `ω_{∅∅}` of a cocycle is invariant
  have hinv : ∀ ω : Finset (Fin n) → Finset (Fin n) → SmoothFn E M, brstD b br μ ω = 0 →
      ∀ i, ∀ x : M, (∀ j, μ (b j) x = 0) → br (μ (b i)) (ω ∅ ∅) x = 0 := fun ω hD i x hx => by
    have h := congrFun (congrFun hD {i}) ∅
    rw [brstD_single_empty, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at h
    rw [h, brstKoszul_eq_koszulSm, koszulSm_vanish b μ _ _ hx]
  -- cocycles whose `S = ∅` part vanishes on `Φ⁻¹(0)` are exact
  have hex := brst_exact b μ br hleib hjac hμ hreg
  refine ⟨fun ω _ hD => hinv ω hD, fun f hf => ?_, fun ω hω hD h0 => ?_, fun η _ x hx => ?_,
    fun ω ω' hω hD hω' hD' => ?_,
    ?_⟩
  · -- every invariant `f` is hit
    set ω₀ : Finset (Fin n) → Finset (Fin n) → SmoothFn E M := fun T S => if T = ∅ ∧ S = ∅ then f else 0 with hω₀
    have hdeg₀ : brstDegree 0 ω₀ := fun T S h => by
      simp only [hω₀]; rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; simp at h
    have hψdeg := brstDegree_brstD b br μ hdeg₀
    rw [zero_add] at hψdeg
    obtain ⟨ν, hνdeg, hν0, hνD⟩ := hex 1 (brstD b br μ ω₀) hψdeg (brstD_brstD b br hleib hjac μ hμ ω₀)
      (fun T x hx => by
        by_cases hT : T.card = 1
        · obtain ⟨i, rfl⟩ := card_eq_one.1 hT
          rw [brstD_single_empty, ← smoothFn_eval, map_sub, smoothFn_eval, smoothFn_eval,
            brstKoszul_eq_koszulSm, koszulSm_vanish b μ _ _ hx, sub_zero]
          exact hf i x hx
        · rw [hψdeg T ∅ (by simpa using hT)]; rfl)
    refine ⟨ω₀ - ν, fun T S h => ?_, ?_, ?_⟩
    · simp only [Pi.sub_apply, hdeg₀ T S h, hνdeg T S (by simpa using h), sub_zero]
    · rw [brstD_sub, hνD, sub_self]
    · simp [hω₀, hν0]
  · -- the kernel is the coboundaries
    obtain ⟨ν, hνdeg, -, hνD⟩ := hex 0 ω hω hD (fun T x hx => by
      by_cases hT : T = ∅
      · subst hT; exact h0 x hx
      · rw [hω T ∅ (by simpa using hT)]; rfl)
    exact ⟨ν, by simpa using hνdeg, hνD⟩
  · -- coboundaries vanish on `Φ⁻¹(0)`
    rw [brstD_empty_ghost, brstKoszul_eq_koszulSm, koszulSm_vanish b μ _ _ hx]
  · -- the product of two cocycles of degree `0`
    refine ⟨fun T S h => ?_, ?_, ?_⟩
    · rw [brstMul_apply]
      refine sum_eq_zero fun t ht => sum_eq_zero fun S₁ h₁ => ?_
      by_cases h' : (t.card : ℤ) - S₁.card = 0
      · rw [hω' (T \ t) (S \ S₁) (by
          rw [card_sdiff_of_subset (mem_powerset.1 ht), card_sdiff_of_subset (mem_powerset.1 h₁)]
          have := card_le_card (mem_powerset.1 ht); have := card_le_card (mem_powerset.1 h₁); omega)]
        simp
      · rw [hω t S₁ h']; simp
    · rw [brstD_brstMul b br μ hleib, hD, hD']
      funext T S
      simp [brstMul_apply]
    · simp [brstMul_apply, shuffleSign]
  · -- the unit
    have hdeg₁ : brstDegree 0 (brstOne (n := n) (A := SmoothFn E M)) := fun T S h => by
      simp only [brstOne]; rw [ite_eq_right]; rintro ⟨rfl, rfl⟩; simp at h
    refine ⟨hdeg₁, ?_, by simp [brstOne]⟩
    have hψdeg := brstDegree_brstD b br μ hdeg₁
    rw [zero_add] at hψdeg
    funext T S
    by_cases hTS : (T.card : ℤ) - S.card = 1
    · by_cases hS : S = ∅
      · subst hS
        obtain ⟨i, rfl⟩ := card_eq_one.1 (by simp at hTS; omega)
        rw [brstD_single_empty]
        simp [brstOne, hone, brstKoszul]
      · have h1 := card_pos.2 (nonempty_iff_ne_empty.2 hS)
        rw [brstD_zero_of b br μ _ T fun T' hT' => ?_]
        · rfl
        funext S'
        have hT'0 : T' ≠ ∅ := by rintro rfl; simp at hT'; omega
        simp [brstOne, hT'0]
    · exact hψdeg T S hTS

end Lightlike.Gauge.BRST

end
