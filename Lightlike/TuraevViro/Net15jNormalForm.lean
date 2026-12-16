import Lightlike.TuraevViro.GlobalJoinSlots
import Lightlike.TuraevViro.Net15jLegSlide

/-!
# The bands of the slotted 15j word in standard position

`net15jD` is the word `net15jWord` of Net15jLegSlide.lean (`net15jD_eq_net15jWord`, by definition). The normal forms
there apply to every slotted word whose sliding slot is its dumbbell. That slot is `net15jDumb_zero`, `_one` or `_two`
written as a vertex times the other vertex.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

theorem net15jD_eq_net15jWord (D : Fin 5 → Module.End k (ModelSpace k)) : net15jD a J D = net15jWord a J D := rfl

theorem net15jDumb_zero : (net15jDumb a J I 0 : Module.End k (ModelSpace k)) =
    Vop (a ^ 2) (J {1, 2, 3}) (J {1, 3, 4}) (arms15 (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) *
      Wop (a ^ 2) (J {1, 2, 4}) (J {2, 3, 4}) (arms15 (J {1, 2, 4}) (J {2, 3, 4}) (I 0)) := rfl

theorem net15jDumb_one : (net15jDumb a J I 1 : Module.End k (ModelSpace k)) =
    Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) (arms15 (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) *
      Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) (arms15 (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) := rfl

theorem net15jDumb_two : (net15jDumb a J I 2 : Module.End k (ModelSpace k)) =
    Vop (a ^ 2) (J {0, 1, 3}) (J {0, 3, 4}) (arms15 (J {0, 1, 3}) (J {0, 3, 4}) (I 2)) *
      Wop (a ^ 2) (J {0, 1, 4}) (J {1, 3, 4}) (arms15 (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) := rfl

end Lightlike.TV
