# Statement card: Tutte's count of rooted planar maps (RN2)

| | |
|---|---|
| Result | not written yet: the milestone RN2 (v2.0), whose checklist is to be written. Elsewhere (cite only): Tau Ceti `TauCeti.PermutationTriple` (maps as permutation triples, genus) |
| Source | J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, arXiv:1101.4856, §5.4, Theorem 5.5 and Corollary 5.6 |
| Card written | 2 Dec 2026, from the arXiv PDF (text extracted; §5.4 and Corollary 5.6 read) |

## 1. The source, word for word

§5.4: "the set M_n of all rooted maps with n edges is a finite set … 'what is the cardinality of M_n?'. Tutte answered
this question". Corollary 5.6: "We have the following formula for every n ≥ 1: #M_n = #Q_n = (2/(n+2)) 3ⁿ Cat_n",
with Q_n the rooted quadrangulations with n faces, proved through the Cori–Vauquelin–Schaeffer bijection
(Theorem 5.5) and "#T_n × {−1, 1} = 2 · 3ⁿ #A_n = 2 · 3ⁿ Cat_n".

## 2. The intended Lean statement

For n ≥ 1, the number of rooted planar maps with n edges (as permutation triples (σ, α, φ) on 2n darts with
σαφ = 1, α a fixed-point-free involution, transitive, genus 0, up to rooted isomorphism) is
2 · 3ⁿ (2n)! / (n! (n + 2)!).

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| (2/(n+2)) 3ⁿ Cat_n | 2·3ⁿ(2n)!/(n!(n+2)!) | Equal, since Cat_n = (2n)!/(n!(n+1)!). The values at n = 1, 2, 3 are 2, 9, 54, the trust check. |
| maps as embedded graphs up to isomorphism | maps as permutation triples | Equivalent combinatorial encodings; the statement names the encoding and the rooting. |

## 4. Conjecture check

Not a conjecture: Le Gall–Miermont, Corollary 5.6, read (Tutte 1963).
