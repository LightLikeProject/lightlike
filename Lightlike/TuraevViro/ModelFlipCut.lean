import Lightlike.TuraevViro.ModelFlip

/-!
# The bit flip of the cut words of the 15j network

The cut words of the 15j network (`net15jCut1R`, its mirror `net15jCut1RH`, `net15jCut3R`) with the Temperley–Lieb
parameter and the crossing coefficient apart, and their bit flip `q ↦ q⁻¹`: each is carried to the same word at `q⁻¹`
from the window of its lower legs to the window of its upper legs, with the factor `(-q)^d`, `d` half the difference of
the windows (`flipZ_net15jCut1RQ`, `flipZ_net15jCut1RHQ`, `flipZ_net15jCut3RQ`).
-/

namespace Lightlike.TV

open Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A flip with a different exponent and output window, equal to the given ones. -/
lemma FlipZ.of_eq {q : kˣ} {d D : ℤ} {T T' : Module.End k (ModelSpace k)} {N M M' : ℤ} (h : FlipZ q d T T' N M)
    (hd : d = D) (hM : M = M') : FlipZ q D T T' N M' := by subst hd hM; exact h

/-- The cut word at `1̂` with the Temperley–Lieb parameter `q` and the crossing coefficient `a` apart. -/
noncomputable def net15jCut1RQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  let n := f234 + f024
  let p1 := f024 + I 3 + f014 + I 0
  nestCap q 0 n *
  nestCap q n f024 * nestCap q (n + f024) f124 * nestCap q (n + f024 + 2 * f124) f234 *
    nestCap q (n + f024 + f124) f014 *
  sh (n + f024) (Vop q f124 f014 (arms f124 f014 (I 3))) *
  sh (n + f024 + I 3 + f014) (Vop q f124 f234 (arms f124 f234 (I 0))) *
  nestCup q (n + p1) n *
  sh (n + f024) (Wop q f024 f012 (arms f024 f012 (I 3))) *
  sh (n + 2 * f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
  nestCup q n f024 *
  bundleX a (modelE q) (n + f012 + f014) f134 f123 * bundleX a (modelE q) (n + f012 + f014 + f134) f034 f123 *
  nestCap q (n + f012 + f014 + f134 + f034) f013 *
  sh (n + f012) (Vop q f014 f134 (arms f014 f134 (I 2))) *
  sh (n + f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
  sh (n + f012) (Wop q f013 f034 (arms f013 f034 (I 2))) *
  sh (n + f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
  nestCup q (n + f012 + f013) f034 * nestCup q (n + f012) f013 * nestCup q (n + 2 * f012) f023 * nestCup q n f012

lemma net15jCut1R_eq_net15jCut1RQ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15jCut1R a J I : Module.End k (ModelSpace k)) = net15jCut1RQ (a ^ 2) (a : k) J I := rfl

set_option maxHeartbeats 1000000 in
/-- **The bit flip of the cut word at `1̂`**: from the window of the lower legs to the window of the upper legs. -/
theorem flipZ_net15jCut1RQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h124_014_3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (h124_234_0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h024_012_3 : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h123_134_0 : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h014_134_2 : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h013_123_4 : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    (h013_034_2 : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h012_023_4 : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    FlipZ q (((J {0, 3, 4} + J {0, 2, 3} : ℕ) : ℤ) / 2 - ((J {2, 3, 4} + J {0, 2, 4} : ℕ) : ℤ) / 2) (net15jCut1RQ q a J I) (net15jCut1RQ q⁻¹ a J I) (J {2, 3, 4} + J {0, 2, 4} : ℕ) (J {0, 3, 4} + J {0, 2, 3} : ℕ) := by
  have v124_014_3 := arms_spec h124_014_3
  have v124_234_0 := arms_spec h124_234_0
  have v024_012_3 := arms_spec h024_012_3
  have v123_134_0 := arms_spec h123_134_0
  have v014_134_2 := arms_spec h014_134_2
  have v013_123_4 := arms_spec h013_123_4
  have v013_034_2 := arms_spec h013_034_2
  have v012_023_4 := arms_spec h012_023_4
  clear h124_014_3 h124_234_0 h024_012_3 h123_134_0 h014_134_2 h013_123_4 h013_034_2 h012_023_4
  dsimp only [net15jCut1RQ]
  generalize (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2 = i124_014_3 at v124_014_3 ⊢
  generalize (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = i124_234_0 at v124_234_0 ⊢
  generalize (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = i024_012_3 at v024_012_3 ⊢
  generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = i123_134_0 at v123_134_0 ⊢
  generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = i014_134_2 at v014_134_2 ⊢
  generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = i013_123_4 at v013_123_4 ⊢
  generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = i013_034_2 at v013_034_2 ⊢
  generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = i012_023_4 at v012_023_4 ⊢
  obtain ⟨e124_014_3, l124_014_3, r124_014_3⟩ := v124_014_3
  obtain ⟨e124_234_0, l124_234_0, r124_234_0⟩ := v124_234_0
  obtain ⟨e024_012_3, l024_012_3, r024_012_3⟩ := v024_012_3
  obtain ⟨e123_134_0, l123_134_0, r123_134_0⟩ := v123_134_0
  obtain ⟨e014_134_2, l014_134_2, r014_134_2⟩ := v014_134_2
  obtain ⟨e013_123_4, l013_123_4, r013_123_4⟩ := v013_123_4
  obtain ⟨e013_034_2, l013_034_2, r013_034_2⟩ := v013_034_2
  obtain ⟨e012_023_4, l012_023_4, r012_023_4⟩ := v012_023_4
  apply FlipZ.of_eq
  · flip_word
  · omega
  · omega

/-- The left-right mirror of the cut word at `1̂` with the Temperley–Lieb parameter `q` and the crossing coefficient `a` apart. -/
noncomputable def net15jCut1RHQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  nestCap q (f023 + f034) (f024 + f234) *
  nestCap q (f023 + f024 + f034 + f234) f024 *
  nestCap q (f023 + 2 * f024 + f034 + f234) f124 *
  nestCap q (f023 + 2 * f024 + f034 + f234) f234 *
  nestCap q (f023 + 2 * f024 + f034 + f124 + 3 * f234) f014 *
  sh (f014 + f023 + 2 * f024 + f034 + f124 + 3 * f234) (Vop q f014 f124 (arms f014 f124 (I 3))) *
  sh (f023 + 2 * f024 + f034 + 2 * f234) (Vop q f234 f124 (arms f234 f124 (I 0))) *
  nestCup q (f023 + f034) (f024 + f234) *
  sh (I 0 + f014 + f023 + f034) (Wop q f012 f024 (arms f012 f024 (I 3))) *
  sh (f023 + f034) (Wop q f134 f123 (arms f134 f123 (I 0))) *
  nestCup q (f012 + f014 + f023 + f034 + f123 + f134) f024 *
  bundleX a (modelE q) (f023 + f034) f123 f134 *
  bundleX a (modelE q) f023 f123 f034 *
  nestCap q (f023 + f123) f013 *
  sh (2 * f013 + f023 + f034 + f123) (Vop q f134 f014 (arms f134 f014 (I 2))) *
  sh f023 (Vop q f123 f013 (arms f123 f013 (I 4))) *
  sh (I 4 + f013 + f023 + f034) (Wop q f034 f013 (arms f034 f013 (I 2))) *
  sh f023 (Wop q f023 f012 (arms f023 f012 (I 4))) *
  nestCup q (f012 + f013 + 2 * f023) f034 *
  nestCup q (f012 + 2 * f023) f013 *
  nestCup q 0 f023 *
  nestCup q 0 f012

lemma net15jCut1RH_eq_net15jCut1RHQ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15jCut1RH a J I : Module.End k (ModelSpace k)) = net15jCut1RHQ (a ^ 2) (a : k) J I := rfl

set_option maxHeartbeats 1000000 in
/-- **The bit flip of the left-right mirror of the cut word at `1̂`**: from the window of the lower legs to the window of the upper legs. -/
theorem flipZ_net15jCut1RHQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h014_124_3 : IsTriad (J {0, 1, 4}) (J {1, 2, 4}) (I 3))
    (h234_124_0 : IsTriad (J {2, 3, 4}) (J {1, 2, 4}) (I 0))
    (h012_024_3 : IsTriad (J {0, 1, 2}) (J {0, 2, 4}) (I 3))
    (h134_123_0 : IsTriad (J {1, 3, 4}) (J {1, 2, 3}) (I 0))
    (h134_014_2 : IsTriad (J {1, 3, 4}) (J {0, 1, 4}) (I 2))
    (h123_013_4 : IsTriad (J {1, 2, 3}) (J {0, 1, 3}) (I 4))
    (h034_013_2 : IsTriad (J {0, 3, 4}) (J {0, 1, 3}) (I 2))
    (h023_012_4 : IsTriad (J {0, 2, 3}) (J {0, 1, 2}) (I 4)) :
    FlipZ q (((J {0, 2, 3} + J {0, 3, 4} : ℕ) : ℤ) / 2 - ((J {0, 2, 4} + J {2, 3, 4} : ℕ) : ℤ) / 2) (net15jCut1RHQ q a J I) (net15jCut1RHQ q⁻¹ a J I) (J {0, 2, 4} + J {2, 3, 4} : ℕ) (J {0, 2, 3} + J {0, 3, 4} : ℕ) := by
  have v014_124_3 := arms_spec h014_124_3
  have v234_124_0 := arms_spec h234_124_0
  have v012_024_3 := arms_spec h012_024_3
  have v134_123_0 := arms_spec h134_123_0
  have v134_014_2 := arms_spec h134_014_2
  have v123_013_4 := arms_spec h123_013_4
  have v034_013_2 := arms_spec h034_013_2
  have v023_012_4 := arms_spec h023_012_4
  clear h014_124_3 h234_124_0 h012_024_3 h134_123_0 h134_014_2 h123_013_4 h034_013_2 h023_012_4
  dsimp only [net15jCut1RHQ]
  generalize (J {0, 1, 4} + J {1, 2, 4} - I 3) / 2 = i014_124_3 at v014_124_3 ⊢
  generalize (J {2, 3, 4} + J {1, 2, 4} - I 0) / 2 = i234_124_0 at v234_124_0 ⊢
  generalize (J {0, 1, 2} + J {0, 2, 4} - I 3) / 2 = i012_024_3 at v012_024_3 ⊢
  generalize (J {1, 3, 4} + J {1, 2, 3} - I 0) / 2 = i134_123_0 at v134_123_0 ⊢
  generalize (J {1, 3, 4} + J {0, 1, 4} - I 2) / 2 = i134_014_2 at v134_014_2 ⊢
  generalize (J {1, 2, 3} + J {0, 1, 3} - I 4) / 2 = i123_013_4 at v123_013_4 ⊢
  generalize (J {0, 3, 4} + J {0, 1, 3} - I 2) / 2 = i034_013_2 at v034_013_2 ⊢
  generalize (J {0, 2, 3} + J {0, 1, 2} - I 4) / 2 = i023_012_4 at v023_012_4 ⊢
  obtain ⟨e014_124_3, l014_124_3, r014_124_3⟩ := v014_124_3
  obtain ⟨e234_124_0, l234_124_0, r234_124_0⟩ := v234_124_0
  obtain ⟨e012_024_3, l012_024_3, r012_024_3⟩ := v012_024_3
  obtain ⟨e134_123_0, l134_123_0, r134_123_0⟩ := v134_123_0
  obtain ⟨e134_014_2, l134_014_2, r134_014_2⟩ := v134_014_2
  obtain ⟨e123_013_4, l123_013_4, r123_013_4⟩ := v123_013_4
  obtain ⟨e034_013_2, l034_013_2, r034_013_2⟩ := v034_013_2
  obtain ⟨e023_012_4, l023_012_4, r023_012_4⟩ := v023_012_4
  apply FlipZ.of_eq
  · flip_word
  · omega
  · omega

/-- The cut word at `3̂` with the Temperley–Lieb parameter `q` and the crossing coefficient `a` apart. -/
noncomputable def net15jCut3RQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  let m := f024 + f012
  let n := f124 + f014
  nestCap q m n * nestCap q (m + n) f124 * nestCap q (m + n + 2 * f124) f234 * nestCap q (m + n + f124) f014 *
    nestCap q (m + n + 2 * f124 + 2 * f234 + 2 * f014) f024 * nestCup q m n *
  sh (m + f014) (Vop q f124 f234 (arms f124 f234 (I 0))) *
  sh (m + f014 + I 0) (Vop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + f012 + f014) (Wop q f123 f134 (arms f123 f134 (I 0))) *
  sh (f024 + f012 + f014 + f123 + f134) (Wop q f034 f023 (arms f034 f023 (I 1))) *
  bundleX a (modelE q) (f024 + f012 + f014) f134 f123 * bundleX a (modelE q) (f024 + f012 + f014 + f134) f034 f123 *
  nestCap q (f024 + f012 + f014 + f134 + f034) f013 *
  sh (f024 + f012) (Vop q f014 f134 (arms f014 f134 (I 2))) *
  sh (f024 + f012 + I 2 + f034 + f013) (Vop q f013 f123 (arms f013 f123 (I 4))) *
  sh (f024 + f012) (Wop q f013 f034 (arms f013 f034 (I 2))) *
  sh (f024 + f012 + 2 * f013 + 2 * f034) (Wop q f012 f023 (arms f012 f023 (I 4))) *
  nestCup q (f024 + f012 + f013) f034 * nestCup q (f024 + f012) f013 * nestCup q (f024 + 2 * f012) f023 *
    nestCup q f024 f012 * nestCup q 0 f024

lemma net15jCut3R_eq_net15jCut3RQ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15jCut3R a J I : Module.End k (ModelSpace k)) = net15jCut3RQ (a ^ 2) (a : k) J I := rfl

set_option maxHeartbeats 1000000 in
/-- **The bit flip of the cut word at `3̂`**: from the window of the lower legs to the window of the upper legs. -/
theorem flipZ_net15jCut3RQ (q : kˣ) (a : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h124_234_0 : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h234_024_1 : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1))
    (h123_134_0 : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h034_023_1 : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h014_134_2 : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2))
    (h013_123_4 : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4))
    (h013_034_2 : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h012_023_4 : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    FlipZ q (((J {0, 2, 4} + J {0, 1, 2} : ℕ) : ℤ) / 2 - ((J {1, 2, 4} + J {0, 1, 4} : ℕ) : ℤ) / 2) (net15jCut3RQ q a J I) (net15jCut3RQ q⁻¹ a J I) (J {1, 2, 4} + J {0, 1, 4} : ℕ) (J {0, 2, 4} + J {0, 1, 2} : ℕ) := by
  have v124_234_0 := arms_spec h124_234_0
  have v234_024_1 := arms_spec h234_024_1
  have v123_134_0 := arms_spec h123_134_0
  have v034_023_1 := arms_spec h034_023_1
  have v014_134_2 := arms_spec h014_134_2
  have v013_123_4 := arms_spec h013_123_4
  have v013_034_2 := arms_spec h013_034_2
  have v012_023_4 := arms_spec h012_023_4
  clear h124_234_0 h234_024_1 h123_134_0 h034_023_1 h014_134_2 h013_123_4 h013_034_2 h012_023_4
  dsimp only [net15jCut3RQ]
  generalize (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = i124_234_0 at v124_234_0 ⊢
  generalize (J {2, 3, 4} + J {0, 2, 4} - I 1) / 2 = i234_024_1 at v234_024_1 ⊢
  generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = i123_134_0 at v123_134_0 ⊢
  generalize (J {0, 3, 4} + J {0, 2, 3} - I 1) / 2 = i034_023_1 at v034_023_1 ⊢
  generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = i014_134_2 at v014_134_2 ⊢
  generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = i013_123_4 at v013_123_4 ⊢
  generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = i013_034_2 at v013_034_2 ⊢
  generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = i012_023_4 at v012_023_4 ⊢
  obtain ⟨e124_234_0, l124_234_0, r124_234_0⟩ := v124_234_0
  obtain ⟨e234_024_1, l234_024_1, r234_024_1⟩ := v234_024_1
  obtain ⟨e123_134_0, l123_134_0, r123_134_0⟩ := v123_134_0
  obtain ⟨e034_023_1, l034_023_1, r034_023_1⟩ := v034_023_1
  obtain ⟨e014_134_2, l014_134_2, r014_134_2⟩ := v014_134_2
  obtain ⟨e013_123_4, l013_123_4, r013_123_4⟩ := v013_123_4
  obtain ⟨e013_034_2, l013_034_2, r013_034_2⟩ := v013_034_2
  obtain ⟨e012_023_4, l012_023_4, r012_023_4⟩ := v012_023_4
  apply FlipZ.of_eq
  · flip_word
  · omega
  · omega

end Lightlike.TV
