import Lightlike.SpinFoam.Vertex
import Lightlike.Recoupling.Simplex

/-!
# The Ooguri vertex amplitude and the 15j symbol: the exact relation

`vertexAmp` is defined as `ampP` of the colours of the 4-simplex, and `ampP` is an explicit sign
times the 4-simplex contraction `fifteenJSimplex`. This file states the exact relation with the
15j symbol of the first kind `fifteenJ` (doubled units):

`ampP J K = ampSign J K * √((K₀+1)(K₁+1)(K₂+1)(K₃+1)(K₄+1)) * {15j}(a, b, c)`

with rows `a = (K₀, J₀₄, K₄, J₃₄, K₃)`, `b = (J₂₃, K₂, J₁₂, K₁, J₀₁)`,
`c = (J₀₂, J₂₄, J₁₄, J₁₃, J₀₃)`, and `|ampSign J K| = 1`.

Convention: the vertex amplitude of the library is the 15j symbol times the sign `ampSign` and the
normalisation `√(Π (K_a + 1))` of the five intertwiners (`K_a` doubled spins, so `K_a + 1 = 2k_a + 1`):
the intertwiners in `fifteenJSimplex` are normalised, the 15j symbol is the contraction of
unnormalised 3j pairs. The identities of the Pachner moves are therefore identities of 15j symbols
after these factors are divided out.
-/

open Finset Lightlike.Recoupling

namespace Lightlike.SpinFoam

/-- The sign in front of `fifteenJSimplex` in `ampP` (leg permutations and three reversed
strands). -/
noncomputable def ampSign (J : Fin 5 → Fin 5 → ℕ) (K : Fin 5 → ℕ) : ℝ :=
  (-1) ^ J 0 2 * (-1) ^ J 0 4 * (-1) ^ J 2 4 * (-1) ^ K 0 * (-1) ^ ((J 1 3 + J 0 1 + K 1) / 2) *
    ((-1) ^ ((K 2 + J 2 4 + J 1 2) / 2) * (-1) ^ ((J 2 3 + J 0 2 + K 2) / 2) * (-1) ^ K 2) *
    (-1) ^ ((K 3 + J 3 4 + J 1 3) / 2) * (-1) ^ K 4

/-- `ampSign` is a sign. -/
theorem abs_ampSign (J : Fin 5 → Fin 5 → ℕ) (K : Fin 5 → ℕ) : |ampSign J K| = 1 := by
  simp [ampSign, abs_mul, abs_pow]

/-- **The vertex amplitude `ampP` and the 15j symbol, exactly**: `ampP` is the 15j symbol of the
first kind times the sign `ampSign` (`|ampSign| = 1`) and the intertwiner normalisation
`√(Π (K_a + 1))`. `vertexAmp s hs col` is `ampP` of the colours of `s` by definition. -/
theorem ampP_eq_fifteenJ (J : Fin 5 → Fin 5 → ℕ) (K : Fin 5 → ℕ) :
    ampP J K = ampSign J K *
      (Real.sqrt (((K 0 : ℝ) + 1) * ((K 2 : ℝ) + 1) * ((K 4 : ℝ) + 1) * ((K 1 : ℝ) + 1) *
          ((K 3 : ℝ) + 1)) *
        fifteenJ ![K 0, J 0 4, K 4, J 3 4, K 3] ![J 2 3, K 2, J 1 2, K 1, J 0 1]
          ![J 0 2, J 2 4, J 1 4, J 1 3, J 0 3]) := by
  rw [ampP, fifteenJSimplex_eq, ampSign]

end Lightlike.SpinFoam
