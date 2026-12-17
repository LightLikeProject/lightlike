import Lightlike.TuraevViro.Star24AfterChan
import Lightlike.TuraevViro.Star24AfterGlue

/-!
# The pending cotree triads of the steps of the joins

At each of the six steps of the joins of the star of `45`, the cotree tetrahedra `0145`, `0245`, `0345` that are not yet
joined still carry their weights `cyTetWeight`, each with two triads. `cotTriads k` lists the triads still pending at
the step `k`, and `CotOK r k ν` says that they are admissible within the level. `ChanOKOfCotOK r` is the statement that
every channel of every step is admissible where the outer triads of the star of `45` and the pending cotree triads are;
it is proved in `Star24AfterChanQAdm` (`chanOKOfCotOK_holds`), and the joins take it as a hypothesis so that they do
not import that module.
-/

namespace Lightlike.TV

/-- The cotree triads still pending at the step `k` of the joins: the triads of the tetrahedron weights of `0145`,
`0245`, `0345` (two each, `cyTetWeight`) that neither an earlier step nor the step `k` itself sums. The step `k` sums its
own channel triad `(e₀, x, y)`, which is therefore not listed. -/
def cotTriads : Fin 6 → List (Lab × Lab × Lab) :=
  ![[({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5}), ({0, 2, 5}, {2, 4, 5}, {0, 2, 4, 5}),
      ({0, 4, 5}, {0, 2, 4}, {0, 2, 4, 5}), ({0, 4, 5}, {0, 3, 4}, {0, 3, 4, 5})],
    [({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5}), ({0, 2, 5}, {2, 4, 5}, {0, 2, 4, 5}),
      ({0, 4, 5}, {0, 2, 4}, {0, 2, 4, 5})],
    [({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 2, 4}, {0, 2, 4, 5})],
    [({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5})],
    [({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5})],
    []]

/-- **The pending cotree triads of the step `k` are admissible** within the level `r` at `ν`. -/
def CotOK (r : ℕ) (k : Fin 6) (ν : Lab → ℕ) : Prop :=
  ∀ t ∈ cotTriads k, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2)

/-- **Every channel of a join step is admissible where the pending cotree triads and the outer triads are**, at the level
`r`: the statement of `chanOK_of_cotOK`, as a proposition (proved by `chanOKOfCotOK_holds`). -/
def ChanOKOfCotOK (r : ℕ) : Prop :=
  ∀ (k : Fin 6) (ν : Lab → ℕ), (∀ F, ν F ≤ r - 2) → star45OutAdm r ν → CotOK r k ν →
    ∀ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k)

end Lightlike.TV
