import Mathlib
import Lightlike.Diagram.BandCert

/-!
# Two drawings of one network reduced to isomorphic drawings: the shared data

`jbWord` and `jbWord'` are two band words of one trivalent network with projectors on every band, the second drawn
with the opposite orientation of its labels. Each is carried by a checked chain of local rewrites (`BandCert.lean`) to
a word without projectors: `jbWord` to `jbWordEnd` in 182 steps and `jbWord'` to `jbWordEnd'` in 209 steps. The
projectors are absorbed by the vertices (far commutations, passes through crossings, slides round caps and cups, leg
absorptions); the crossings are then moved by quarter turns, rotations round caps and cups, cancellations and passes,
and the vertices turned and bent, until the two drawings have isomorphic labelled maps.

Every step holds for widths `ν` satisfying the triangle conditions with parity at the triads `jbCertT` and with
projectors defined on the labels `jbCertLs` (`CertHyp`): `eval_jbWord`, `eval_jbWord'`.

Band labels (faces of the network, as sets of vertex indices): 0 = 013, 1 = 014, 2 = 015, 3 = 023, 4 = 024, 5 = 025, 6 = 034, 7 = 035, 8 = 045, 9 = 123, 10 = 124, 11 = 125, 12 = 134, 13 = 135, 14 = 145, 15 = 234, 16 = 235, 17 = 245, 18 = 0134, 19 = 0135, 20 = 0145, 21 = 0234, 22 = 0235, 23 = 0245, 24 = 1234, 25 = 1235, 26 = 1245.
-/

namespace Lightlike.TemperleyLieb

/-- The triads at which a certificate step uses the triangle conditions. -/
def jbCertT : List (ℕ × ℕ × ℕ) := [(0, 6, 18), (1, 8, 20), (1, 12, 18), (2, 14, 20), (3, 6, 21), (3, 7, 22), (4, 8, 23), (5, 16, 22), (5, 17, 23), (6, 3, 21), (7, 0, 19), (7, 3, 22), (8, 1, 20), (8, 20, 1), (9, 12, 24), (9, 13, 25), (9, 24, 12), (10, 15, 24), (11, 16, 25), (12, 9, 24), (13, 2, 19), (14, 2, 20), (14, 10, 26), (15, 4, 21), (15, 10, 24), (16, 5, 22), (17, 11, 26), (20, 2, 14), (20, 8, 1), (21, 15, 4), (22, 5, 16), (24, 10, 15), (24, 15, 10), (25, 16, 11)]

/-- The labels on which a certificate step uses a projector. -/
def jbCertLs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25]

end Lightlike.TemperleyLieb
