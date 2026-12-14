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

Band labels (faces of the network, as sets of vertex indices): 1 = 013, 2 = 014, 3 = 015, 4 = 023, 5 = 024, 6 = 025, 7 = 034, 8 = 035, 9 = 045, 10 = 123, 11 = 124, 12 = 125, 13 = 134, 14 = 135, 15 = 145, 16 = 234, 17 = 235, 18 = 245, 19 = 0134, 20 = 0135, 21 = 0145, 22 = 0234, 23 = 0235, 24 = 0245, 25 = 1234, 26 = 1235, 27 = 1245.
-/

namespace Lightlike.TemperleyLieb

/-- The triads at which a certificate step uses the triangle conditions. -/
def jbCertT : List (ℕ × ℕ × ℕ) := [(1, 7, 19), (2, 9, 21), (2, 13, 19), (3, 15, 21), (4, 7, 22), (4, 8, 23), (5, 9, 24), (6, 17, 23), (6, 18, 24), (7, 4, 22), (8, 1, 20), (8, 4, 23), (9, 2, 21), (9, 21, 2), (10, 13, 25), (10, 14, 26), (10, 25, 13), (11, 16, 25), (12, 17, 26), (13, 10, 25), (14, 3, 20), (15, 3, 21), (15, 11, 27), (16, 5, 22), (16, 11, 25), (17, 6, 23), (18, 12, 27), (21, 3, 15), (21, 9, 2), (22, 16, 5), (23, 6, 17), (25, 11, 16), (25, 16, 11), (26, 17, 12)]

/-- The labels on which a certificate step uses a projector. -/
def jbCertLs : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26]

end Lightlike.TemperleyLieb
