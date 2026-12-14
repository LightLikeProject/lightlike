import Lightlike.Gauge.ConstraintsAPI
import Lightlike.Tests.Constraints

/-!
# Constraint counting, the Dirac bracket and the particle on a circle

One place for the facts on constrained Hamiltonian systems of `Lightlike/Gauge/ConstraintsAPI.lean` and their example:
a second-class set has an even number of constraints (`Gauge.even_of_isSecondClass`), the Dirac bracket of any
function with a constraint vanishes where the bracket matrix is invertible (`Gauge.diracBracket_constraint`), for a
linear symplectic action at a zero of its moment map the reduced tangent space has dimension `dim E - 2 dim (orbit)`
(`Gauge.finrank_reducedTangent`), and the particle on a circle, with the constraints `|q|² - 1` and `⟨p, q⟩`, is
second class (`Gauge.circle_isSecondClass`, a check in `Lightlike/Tests/Constraints.lean`).

## References

* M. Henneaux and C. Teitelboim, *Quantization of Gauge Systems*, Princeton University Press (1992), Chapter 1.
-/
