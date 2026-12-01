import Lightlike.TuraevViro.CraneYetterNet15j
import Lightlike.TemperleyLieb.BandSum

/-!
# Words of the 3-3 star: the 15j network opened at a tetrahedron, and gluing

The Blob-lemma evaluation of a star glues the 15j networks (`net15j`) of its 4-simplices along the inner tetrahedra.
To glue along the band of a tetrahedron, one network is opened at that band and inserted on the band of the other:

* `net15jRot`: the 15j network with the arc of the face `024` taken over the point at infinity (the cup of `024` at the
  right end, its cap at the top), so that the band of `3̂` is the leftmost band after its bottom vertex;
* `net15jOpen3`: the network opened at the band of `3̂`, an operator on that band (the input enters the top vertex of
  `3̂`; the output leaves its bottom vertex, bent around the network by one cup and one cap);
* `net15jIns`: the 15j network with operators inserted on the bands of `3̂` and `4̂` (`net15jIns_one_one`);
* `net15jIns_sandwich`: an inserted sandwich `p O p = ε p` acts by its scalar, and `ε = tr (p O p) / Δ`
  (`sandwich_scalar`);
* the star of `σ = {0, 1, 2}` before the 3-3 move (`01245`, `01235`, `01234`, glued along `0125` and `0124`):
  `star33Before`, with `closedVal (star33Before) = ⟨01235⟩ / Δ_{0125} · ⟨01234⟩ / Δ_{0124} · ⟨01245⟩`
  (`closedVal_star33Before`), given the sandwich property of the opened networks and the opening identities
  `⟨net15j⟩ = tr (p O p)` (isotopies: the rotation over infinity and the straightening of the bent band; checked
  numerically to `10⁻¹⁴`);
* after the move (`01345`, `12345`, `02345`, glued along `1345` and `0345`): the networks are opened at the band of
  `1̂` (`net15jOpen1`), which is the rightmost band after its bottom vertex, so no rotation is needed; the host takes
  them on the bands of `0̂` and `1̂` (`net15jIns01`): `star33After`, `closedVal_star33After`.
-/

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

section words

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the rotated 15j network above the bottom vertex of `3̂` (all of it but the first cups and that
vertex). In the rotation the arc of the face `024` runs over the top and down the right side, so the band `I 3` is the
leftmost band after its bottom vertex. -/
noncomputable def net15jRotTop : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4; let f234 := j 2 3 4; let f124 := j 1 2 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  -- the cap of `024`, last
  nestCap q 0 f024 *
  nestCap q f024 f012 * nestCap q (f024 + 2 * f012) f023 * nestCap q (f024 + f012) f013 *
    nestCap q (f024 + f012 + f013) f034 *
  sh (f024 + f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh (f024 + f012) (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f024 + f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh (f024 + f012) (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f024 + f012 + f014 + f134 + f034) f013 *
  bandCross a (f024 + f012 + f014 + f134) f123 f034 *
  bandCross a (f024 + f012 + f014) f123 f134 *
  sh (f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh 0 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0)))

/-- The first cups and the bottom vertex of `3̂` of the rotated network, translated by `s` (the cup of `024` at the
right end). -/
noncomputable def net15jRotBase (s : ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f234 := j 2 3 4; let f124 := j 1 2 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh s (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (s + 2 * f124 + 2 * f234 + 2 * f014) f024 * nestCup q (s + f124) f014 * nestCup q (s + 2 * f124) f234 *
    nestCup q s f124

/-- **The 15j network rotated on the sphere**: the arc of the face `024` taken over the point at infinity. -/
noncomputable def net15jRot : Module.End k (ModelSpace k) := net15jRotTop a J I * net15jRotBase a J I 0

/-- **The 15j network opened at the band of `3̂`**, as an operator on that band: the input enters the top vertex of
`3̂`, the output leaves its bottom vertex, bent by one cup and one cap around the whole network. -/
noncomputable def net15jOpen3 : Module.End k (ModelSpace k) :=
  net15jRotTop a J I * nestCap (a ^ 2) (I 3) (I 3) * net15jRotBase a J I (2 * I 3) * nestCup (a ^ 2) (I 3) (I 3)

/-- The 15j network with operators inserted on the band of `3̂` (after its bottom vertex) and on the band of `4̂`. -/
noncomputable def net15jIns (O₃ O₄ : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) O₄ *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 O₃ *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

/-- With nothing inserted it is the 15j network. -/
theorem net15jIns_one_one : (net15jIns a J I 1 1 : Module.End k (ModelSpace k)) = net15j a J I := by
  simp only [net15jIns, net15j, sh_one, one_mul, mul_one, mul_assoc]

end words

/-- An operator sandwiched by the projector of a band that a vertex just produced acts by its scalar. -/
lemma sh_sandwich_mul (q : kˣ) {c x y i : ℕ} (s : ℕ) {O : Module.End k (ModelSpace k)} {ε : k}
    (hO : jwAt q 0 c * (O * jwAt q 0 c) = ε • jwAt q 0 c)
    (hW : jwAt q 0 c * Wop q x y i = Wop q x y i) (Z : Module.End k (ModelSpace k)) :
    sh s (jwAt q 0 c * (O * jwAt q 0 c)) * (sh s (Wop q x y i) * Z) = ε • (sh s (Wop q x y i) * Z) := by
  rw [hO, sh_smul, smul_mul_assoc, ← mul_assoc, ← sh_mul, hW]

/-- The bottom vertex of a band of colour `c` with legs `x, y` is absorbed by `p_c`. -/
lemma jwAt_mul_Wop_of_triad (q : kˣ) {x y c : ℕ} (hd : ∀ j, j ≤ x + y → chebD (loopVal q) j ≠ 0)
    (h1 : c ≤ x + y) (h2 : x ≤ y + c) (h3 : y ≤ x + c) (h4 : (x + y + c) % 2 = 0) :
    jwAt q 0 c * Wop q x y ((x + y - c) / 2) = Wop q x y ((x + y - c) / 2) := by
  have := jwAt_mul_Wop q x y hd (i := (x + y - c) / 2) (by omega) (by omega)
  rwa [show x + y - 2 * ((x + y - c) / 2) = c by omega] at this

/-- **Inserting two closed networks into the 15j network** on the bands of `3̂` and `4̂`: if `p O₃ p = ε₃ p` and
`p O₄ p = ε₄ p` on these bands, the network with the sandwiched operators inserted is `ε₃ ε₄` times the 15j network. -/
theorem net15jIns_sandwich (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hd : ∀ j, j ≤ J {1, 2, 4} + J {0, 1, 4} + J {0, 1, 3} + J {1, 2, 3} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (h31 : I 3 ≤ J {1, 2, 4} + J {0, 1, 4}) (h32 : J {1, 2, 4} ≤ J {0, 1, 4} + I 3)
    (h33 : J {0, 1, 4} ≤ J {1, 2, 4} + I 3) (h34 : (J {1, 2, 4} + J {0, 1, 4} + I 3) % 2 = 0)
    (h41 : I 4 ≤ J {0, 1, 3} + J {1, 2, 3}) (h42 : J {0, 1, 3} ≤ J {1, 2, 3} + I 4)
    (h43 : J {1, 2, 3} ≤ J {0, 1, 3} + I 4) (h44 : (J {0, 1, 3} + J {1, 2, 3} + I 4) % 2 = 0)
    {O₃ O₄ : Module.End k (ModelSpace k)} {ε₃ ε₄ : k}
    (hO₃ : jwAt (a ^ 2) 0 (I 3) * O₃ * jwAt (a ^ 2) 0 (I 3) = ε₃ • jwAt (a ^ 2) 0 (I 3))
    (hO₄ : jwAt (a ^ 2) 0 (I 4) * O₄ * jwAt (a ^ 2) 0 (I 4) = ε₄ • jwAt (a ^ 2) 0 (I 4)) :
    net15jIns a J I (jwAt (a ^ 2) 0 (I 3) * O₃ * jwAt (a ^ 2) 0 (I 3))
        (jwAt (a ^ 2) 0 (I 4) * O₄ * jwAt (a ^ 2) 0 (I 4)) = (ε₃ * ε₄) • net15j a J I := by
  have hW₃ := jwAt_mul_Wop_of_triad (a ^ 2) (fun j hj => hd j (by omega)) h31 h32 h33 h34
  have hW₄ := jwAt_mul_Wop_of_triad (a ^ 2) (x := J {0, 1, 3}) (y := J {1, 2, 3}) (fun j hj => hd j (by omega))
    h41 h42 h43 h44
  rw [mul_assoc] at hO₃ hO₄
  unfold net15jIns net15j
  simp only [mul_assoc]
  rw [sh_sandwich_mul _ _ hO₄ hW₄, sh_sandwich_mul _ _ hO₃ hW₃]
  simp only [mul_smul_comm, smul_smul, mul_comm ε₄ ε₃]

/-- The closed value of the 15j network with two inserted sandwiches. -/
theorem closedVal_net15jIns_sandwich (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hd : ∀ j, j ≤ J {1, 2, 4} + J {0, 1, 4} + J {0, 1, 3} + J {1, 2, 3} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (h31 : I 3 ≤ J {1, 2, 4} + J {0, 1, 4}) (h32 : J {1, 2, 4} ≤ J {0, 1, 4} + I 3)
    (h33 : J {0, 1, 4} ≤ J {1, 2, 4} + I 3) (h34 : (J {1, 2, 4} + J {0, 1, 4} + I 3) % 2 = 0)
    (h41 : I 4 ≤ J {0, 1, 3} + J {1, 2, 3}) (h42 : J {0, 1, 3} ≤ J {1, 2, 3} + I 4)
    (h43 : J {1, 2, 3} ≤ J {0, 1, 3} + I 4) (h44 : (J {0, 1, 3} + J {1, 2, 3} + I 4) % 2 = 0)
    {O₃ O₄ : Module.End k (ModelSpace k)} {ε₃ ε₄ : k}
    (hO₃ : jwAt (a ^ 2) 0 (I 3) * O₃ * jwAt (a ^ 2) 0 (I 3) = ε₃ • jwAt (a ^ 2) 0 (I 3))
    (hO₄ : jwAt (a ^ 2) 0 (I 4) * O₄ * jwAt (a ^ 2) 0 (I 4) = ε₄ • jwAt (a ^ 2) 0 (I 4)) :
    closedVal (net15jIns a J I (jwAt (a ^ 2) 0 (I 3) * O₃ * jwAt (a ^ 2) 0 (I 3))
        (jwAt (a ^ 2) 0 (I 4) * O₄ * jwAt (a ^ 2) 0 (I 4))) = ε₃ * ε₄ * closedVal (net15j a J I) := by
  rw [net15jIns_sandwich a J I hd h31 h32 h33 h34 h41 h42 h43 h44 hO₃ hO₄, closedVal_smul]

/-- **The scalar of a sandwich is the trace over the band**: if `p O p = ε p` on a band of colour `c` with
`Δ_c ≠ 0`, then `ε = tr_c (p O p) / Δ_c`. -/
lemma sandwich_scalar (q : kˣ) {c : ℕ} (hd : ∀ j, j < c → chebD (loopVal q) j ≠ 0) (hc : chebD (loopVal q) c ≠ 0)
    {O : Module.End k (ModelSpace k)} {ε : k} (hO : jwAt q 0 c * O * jwAt q 0 c = ε • jwAt q 0 c) :
    ε = mtr q c (jwAt q 0 c * O * jwAt q 0 c) / chebD (loopVal q) c := by
  rw [hO, mtr_smul, mtr_jwAt q hd]; field_simp

/-! ### The 3-3 star of `σ = {0, 1, 2}`, before the move -/

/-- The face colours of a 4-simplex `v 0 < … < v 4` of the six vertices, read from a global colouring. -/
def locCol (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) : Finset (Fin 5) → ℕ := fun F => c (F.image v)

/-- The tetrahedron colours of the 4-simplex: `m ↦` the colour of the face omitting `v m`. -/
def locTet (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) : Fin 5 → ℕ := fun m => c ((Finset.univ.erase m).image v)

/-- The three 4-simplices around `σ = {0, 1, 2}`: `01245`, `01235`, `01234`. -/
def v01245 : Fin 5 → Fin 6 := ![0, 1, 2, 4, 5]
/-- The 4-simplex `01235`. -/
def v01235 : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]
/-- The 4-simplex `01234`. -/
def v01234 : Fin 5 → Fin 6 := ![0, 1, 2, 3, 4]

/-- The tetrahedron `3̂` of `01245` is `0125`, that of `01235` too; `4̂` of `01245` is `0124`, which is `3̂` of `01234`. -/
lemma locTet_shared (c : Finset (Fin 6) → ℕ) :
    locTet v01245 c 3 = locTet v01235 c 3 ∧ locTet v01245 c 4 = locTet v01234 c 3 := by
  constructor <;> simp only [locTet] <;> congr 1 <;> decide

/-- **The glued word of the star before the 3-3 move** (`σ = 012`): the 15j network of `01245` with the networks of
`01235` and `01234`, opened at their tetrahedra `0125` and `0124`, inserted on the bands of these tetrahedra. -/
noncomputable def star33Before (a : kˣ) (c : Finset (Fin 6) → ℕ) : Module.End k (ModelSpace k) :=
  net15jIns a (locCol v01245 c) (locTet v01245 c)
    (jwAt (a ^ 2) 0 (locTet v01245 c 3) * net15jOpen3 a (locCol v01235 c) (locTet v01235 c) * jwAt (a ^ 2) 0 (locTet v01245 c 3))
    (jwAt (a ^ 2) 0 (locTet v01245 c 4) * net15jOpen3 a (locCol v01234 c) (locTet v01234 c) * jwAt (a ^ 2) 0 (locTet v01245 c 4))

/-- **The glued word evaluates to the product of the three networks** over the dimensions of the two glued bands.
Hypotheses: the triads of the two bottom vertices of `01245` at the glued bands; nonvanishing quantum integers; the
sandwich property of the opened networks (`p O p ∈ k p`, true for planar words in the Temperley–Lieb algebra); and the
opening identities `closedVal (net15j v) = tr_I (p O_v p)` (the isotopy targets of the rotation and the opening). -/
theorem closedVal_star33Before (a : kˣ) (c : Finset (Fin 6) → ℕ)
    (hd : ∀ j, j ≤ locCol v01245 c {1, 2, 4} + locCol v01245 c {0, 1, 4} + locCol v01245 c {0, 1, 3} + locCol v01245 c {1, 2, 3} →
      chebD (loopVal (a ^ 2)) j ≠ 0)
    (hdB : ∀ j, j ≤ locTet v01245 c 3 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hdC : ∀ j, j ≤ locTet v01245 c 4 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (h31 : locTet v01245 c 3 ≤ locCol v01245 c {1, 2, 4} + locCol v01245 c {0, 1, 4})
    (h32 : locCol v01245 c {1, 2, 4} ≤ locCol v01245 c {0, 1, 4} + locTet v01245 c 3)
    (h33 : locCol v01245 c {0, 1, 4} ≤ locCol v01245 c {1, 2, 4} + locTet v01245 c 3)
    (h34 : (locCol v01245 c {1, 2, 4} + locCol v01245 c {0, 1, 4} + locTet v01245 c 3) % 2 = 0)
    (h41 : locTet v01245 c 4 ≤ locCol v01245 c {0, 1, 3} + locCol v01245 c {1, 2, 3})
    (h42 : locCol v01245 c {0, 1, 3} ≤ locCol v01245 c {1, 2, 3} + locTet v01245 c 4)
    (h43 : locCol v01245 c {1, 2, 3} ≤ locCol v01245 c {0, 1, 3} + locTet v01245 c 4)
    (h44 : (locCol v01245 c {0, 1, 3} + locCol v01245 c {1, 2, 3} + locTet v01245 c 4) % 2 = 0)
    {εB εC : k}
    (hOB : jwAt (a ^ 2) 0 (locTet v01245 c 3) * net15jOpen3 a (locCol v01235 c) (locTet v01235 c) * jwAt (a ^ 2) 0 (locTet v01245 c 3) =
      εB • jwAt (a ^ 2) 0 (locTet v01245 c 3))
    (hOC : jwAt (a ^ 2) 0 (locTet v01245 c 4) * net15jOpen3 a (locCol v01234 c) (locTet v01234 c) * jwAt (a ^ 2) 0 (locTet v01245 c 4) =
      εC • jwAt (a ^ 2) 0 (locTet v01245 c 4))
    (hopenB : closedVal (net15j a (locCol v01235 c) (locTet v01235 c)) = mtr (a ^ 2) (locTet v01245 c 3)
      (jwAt (a ^ 2) 0 (locTet v01245 c 3) * net15jOpen3 a (locCol v01235 c) (locTet v01235 c) * jwAt (a ^ 2) 0 (locTet v01245 c 3)))
    (hopenC : closedVal (net15j a (locCol v01234 c) (locTet v01234 c)) = mtr (a ^ 2) (locTet v01245 c 4)
      (jwAt (a ^ 2) 0 (locTet v01245 c 4) * net15jOpen3 a (locCol v01234 c) (locTet v01234 c) * jwAt (a ^ 2) 0 (locTet v01245 c 4))) :
    closedVal (star33Before a c) =
      closedVal (net15j a (locCol v01235 c) (locTet v01235 c)) / chebD (loopVal (a ^ 2)) (locTet v01245 c 3) *
        (closedVal (net15j a (locCol v01234 c) (locTet v01234 c)) / chebD (loopVal (a ^ 2)) (locTet v01245 c 4)) *
          closedVal (net15j a (locCol v01245 c) (locTet v01245 c)) := by
  have eB := sandwich_scalar (a ^ 2) (fun j hj => hdB j (by omega)) (hdB _ le_rfl) hOB
  have eC := sandwich_scalar (a ^ 2) (fun j hj => hdC j (by omega)) (hdC _ le_rfl) hOC
  rw [star33Before, closedVal_net15jIns_sandwich a _ _ hd h31 h32 h33 h34 h41 h42 h43 h44 hOB hOC, hopenB, hopenC,
    ← eB, ← eC]

section words

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The part of the 15j network above the bottom vertex of `1̂`. -/
noncomputable def net15jTop1 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f134 := j 1 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  nestCup q (f012 + f014 + f134 + f034) f013 *
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  nestCap q 0 f024 *
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3)))

/-- The part of the 15j network up to and including the bottom vertex of `1̂`. -/
noncomputable def net15jBot1 : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

lemma net15j_eq_top1_bot1 : (net15j a J I : Module.End k (ModelSpace k)) = net15jTop1 a J I * net15jBot1 a J I := by
  simp only [net15j, net15jTop1, net15jBot1, mul_assoc]

/-- **The 15j network opened at the band of `1̂`**, which is the rightmost band after its bottom vertex: the
network translated past the output band, the output bent around the network on the left by one cup and one cap. -/
noncomputable def net15jOpen1 : Module.End k (ModelSpace k) :=
  sh (I 1) (net15jTop1 a J I) *
    nestCap (a ^ 2) (I 1 + (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)) (I 1) *
    sh (I 1) (net15jBot1 a J I) * nestCup (a ^ 2) 0 (I 1)

/-- The 15j network with operators inserted on the bands of `0̂` and `1̂` (after their bottom vertices). -/
noncomputable def net15jIns01 (O₀ O₁ : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f014 := j 0 1 4; let f024 := j 0 2 4; let f124 := j 1 2 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  net15jTop1 a J I *
  sh (f024 + I 3 + f014 + I 0) O₁ *
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) O₀ *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

theorem net15jIns01_one_one : (net15jIns01 a J I 1 1 : Module.End k (ModelSpace k)) = net15j a J I := by
  rw [net15j_eq_top1_bot1]; simp only [net15jIns01, net15jBot1, sh_one, one_mul, mul_assoc]

end words

/-- Inserting two sandwiches on the bands of `0̂` and `1̂` multiplies the 15j network by their scalars. -/
theorem net15jIns01_sandwich (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hd : ∀ j, j ≤ J {1, 2, 4} + J {2, 3, 4} + J {0, 2, 4} → chebD (loopVal (a ^ 2)) j ≠ 0)
    (h01 : I 0 ≤ J {1, 2, 4} + J {2, 3, 4}) (h02 : J {1, 2, 4} ≤ J {2, 3, 4} + I 0)
    (h03 : J {2, 3, 4} ≤ J {1, 2, 4} + I 0) (h04 : (J {1, 2, 4} + J {2, 3, 4} + I 0) % 2 = 0)
    (h11 : I 1 ≤ J {2, 3, 4} + J {0, 2, 4}) (h12 : J {2, 3, 4} ≤ J {0, 2, 4} + I 1)
    (h13 : J {0, 2, 4} ≤ J {2, 3, 4} + I 1) (h14 : (J {2, 3, 4} + J {0, 2, 4} + I 1) % 2 = 0)
    {O₀ O₁ : Module.End k (ModelSpace k)} {ε₀ ε₁ : k}
    (hO₀ : jwAt (a ^ 2) 0 (I 0) * O₀ * jwAt (a ^ 2) 0 (I 0) = ε₀ • jwAt (a ^ 2) 0 (I 0))
    (hO₁ : jwAt (a ^ 2) 0 (I 1) * O₁ * jwAt (a ^ 2) 0 (I 1) = ε₁ • jwAt (a ^ 2) 0 (I 1)) :
    net15jIns01 a J I (jwAt (a ^ 2) 0 (I 0) * O₀ * jwAt (a ^ 2) 0 (I 0))
        (jwAt (a ^ 2) 0 (I 1) * O₁ * jwAt (a ^ 2) 0 (I 1)) = (ε₀ * ε₁) • net15j a J I := by
  have hW₀ := jwAt_mul_Wop_of_triad (a ^ 2) (x := J {1, 2, 4}) (y := J {2, 3, 4}) (fun j hj => hd j (by omega))
    h01 h02 h03 h04
  have hW₁ := jwAt_mul_Wop_of_triad (a ^ 2) (x := J {2, 3, 4}) (y := J {0, 2, 4}) (fun j hj => hd j (by omega))
    h11 h12 h13 h14
  rw [mul_assoc] at hO₀ hO₁
  rw [net15j_eq_top1_bot1]
  unfold net15jIns01 net15jBot1
  simp only [mul_assoc]
  rw [sh_sandwich_mul _ _ hO₁ hW₁, sh_sandwich_mul _ _ hO₀ hW₀]
  simp only [mul_smul_comm, smul_smul, mul_comm ε₁ ε₀]

/-! ### The 3-3 star of `σ = {0, 1, 2}`, after the move -/

/-- The three 4-simplices around `τ = {3, 4, 5}`: `01345`, `12345`, `02345`. -/
def v01345 : Fin 5 → Fin 6 := ![0, 1, 3, 4, 5]
/-- The 4-simplex `12345`. -/
def v12345 : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
/-- The 4-simplex `02345`. -/
def v02345 : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]

/-- `0̂` of `01345` is `1345`, which is `1̂` of `12345`; `1̂` of `01345` is `0345`, which is `1̂` of `02345`. -/
lemma locTet_shared_after (c : Finset (Fin 6) → ℕ) :
    locTet v01345 c 0 = locTet v12345 c 1 ∧ locTet v01345 c 1 = locTet v02345 c 1 := by
  constructor <;> simp only [locTet] <;> congr 1 <;> decide

/-- **The glued word of the star after the 3-3 move**: the 15j network of `01345` with the networks of `12345` and
`02345`, opened at their tetrahedra `1345` and `0345` (both at `1̂`), inserted on the bands of these tetrahedra. -/
noncomputable def star33After (a : kˣ) (c : Finset (Fin 6) → ℕ) : Module.End k (ModelSpace k) :=
  net15jIns01 a (locCol v01345 c) (locTet v01345 c)
    (jwAt (a ^ 2) 0 (locTet v01345 c 0) * net15jOpen1 a (locCol v12345 c) (locTet v12345 c) *
      jwAt (a ^ 2) 0 (locTet v01345 c 0))
    (jwAt (a ^ 2) 0 (locTet v01345 c 1) * net15jOpen1 a (locCol v02345 c) (locTet v02345 c) *
      jwAt (a ^ 2) 0 (locTet v01345 c 1))

/-- **The glued word after the move evaluates to the product of the three networks** over the dimensions of the two
glued bands (hypotheses as in `closedVal_star33Before`; the opening at `1̂` needs no rotation). -/
theorem closedVal_star33After (a : kˣ) (c : Finset (Fin 6) → ℕ)
    (hd : ∀ j, j ≤ locCol v01345 c {1, 2, 4} + locCol v01345 c {2, 3, 4} + locCol v01345 c {0, 2, 4} →
      chebD (loopVal (a ^ 2)) j ≠ 0)
    (hd₀ : ∀ j, j ≤ locTet v01345 c 0 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hd₁ : ∀ j, j ≤ locTet v01345 c 1 → chebD (loopVal (a ^ 2)) j ≠ 0)
    (h01 : locTet v01345 c 0 ≤ locCol v01345 c {1, 2, 4} + locCol v01345 c {2, 3, 4})
    (h02 : locCol v01345 c {1, 2, 4} ≤ locCol v01345 c {2, 3, 4} + locTet v01345 c 0)
    (h03 : locCol v01345 c {2, 3, 4} ≤ locCol v01345 c {1, 2, 4} + locTet v01345 c 0)
    (h04 : (locCol v01345 c {1, 2, 4} + locCol v01345 c {2, 3, 4} + locTet v01345 c 0) % 2 = 0)
    (h11 : locTet v01345 c 1 ≤ locCol v01345 c {2, 3, 4} + locCol v01345 c {0, 2, 4})
    (h12 : locCol v01345 c {2, 3, 4} ≤ locCol v01345 c {0, 2, 4} + locTet v01345 c 1)
    (h13 : locCol v01345 c {0, 2, 4} ≤ locCol v01345 c {2, 3, 4} + locTet v01345 c 1)
    (h14 : (locCol v01345 c {2, 3, 4} + locCol v01345 c {0, 2, 4} + locTet v01345 c 1) % 2 = 0)
    {ε₀ ε₁ : k}
    (hO₀ : jwAt (a ^ 2) 0 (locTet v01345 c 0) * net15jOpen1 a (locCol v12345 c) (locTet v12345 c) *
      jwAt (a ^ 2) 0 (locTet v01345 c 0) = ε₀ • jwAt (a ^ 2) 0 (locTet v01345 c 0))
    (hO₁ : jwAt (a ^ 2) 0 (locTet v01345 c 1) * net15jOpen1 a (locCol v02345 c) (locTet v02345 c) *
      jwAt (a ^ 2) 0 (locTet v01345 c 1) = ε₁ • jwAt (a ^ 2) 0 (locTet v01345 c 1))
    (hopen₀ : closedVal (net15j a (locCol v12345 c) (locTet v12345 c)) = mtr (a ^ 2) (locTet v01345 c 0)
      (jwAt (a ^ 2) 0 (locTet v01345 c 0) * net15jOpen1 a (locCol v12345 c) (locTet v12345 c) *
        jwAt (a ^ 2) 0 (locTet v01345 c 0)))
    (hopen₁ : closedVal (net15j a (locCol v02345 c) (locTet v02345 c)) = mtr (a ^ 2) (locTet v01345 c 1)
      (jwAt (a ^ 2) 0 (locTet v01345 c 1) * net15jOpen1 a (locCol v02345 c) (locTet v02345 c) *
        jwAt (a ^ 2) 0 (locTet v01345 c 1))) :
    closedVal (star33After a c) =
      closedVal (net15j a (locCol v12345 c) (locTet v12345 c)) / chebD (loopVal (a ^ 2)) (locTet v01345 c 0) *
        (closedVal (net15j a (locCol v02345 c) (locTet v02345 c)) / chebD (loopVal (a ^ 2)) (locTet v01345 c 1)) *
          closedVal (net15j a (locCol v01345 c) (locTet v01345 c)) := by
  have e₀ := sandwich_scalar (a ^ 2) (fun j hj => hd₀ j (by omega)) (hd₀ _ le_rfl) hO₀
  have e₁ := sandwich_scalar (a ^ 2) (fun j hj => hd₁ j (by omega)) (hd₁ _ le_rfl) hO₁
  rw [star33After, net15jIns01_sandwich a _ _ hd h01 h02 h03 h04 h11 h12 h13 h14 hO₀ hO₁, closedVal_smul, hopen₀,
    hopen₁, ← e₀, ← e₁]

end Lightlike.TV
