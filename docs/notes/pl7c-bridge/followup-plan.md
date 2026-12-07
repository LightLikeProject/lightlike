# PL7 follow-up: forward confluence up to relabelling — pre-registered rules

Written before the first run of `followup.py`. Numbers only; no Lean. Script: `followup.py` in this folder,
run as `python3 -u -I followup.py <experiment>`; output in `results-followup-<experiment>.txt`. Every run
prints progress per item and stops itself if its peak resident memory passes 8 GB (a watchdog on
`resource.getrusage`, since macOS has no `RLIMIT_AS`). A run silent for an hour is stopped and fixed.

Terms. A *forward move* is a 2-3 move (a triangle in exactly two tetrahedra whose apexes are not joined)
or a 1-4 move. *Labelled join* (`CommonForward`): one complex, with its labels, reached from both
sides; free labels are renamed canonically (as in `forward_search.py`). *Join up to isomorphism*:
forward descendants of the two sides that are isomorphic as simplicial complexes. "At depth `d`" means
at most `d` forward moves on each side, searched exhaustively. A level is the unit named in each
experiment. **Owner's standing rule:** a check with a control counts towards a pass only at levels
where the control fails in at least 5 cases; a level with fewer is reported as non-discriminating and
does not count.

## E1. The reduction (a claim, unchecked)

Claims: starring a tetrahedron is one 1-4 move; starring a triangle `abc` (in `abcd`, `abce`) is the
1-4 move on `abcd` followed by the 2-3 move on `abc` with apexes the new vertex `v` and `e`; starring an
edge `ab` whose link is the cycle `c₁ … c_k` is the 1-4 move on `abc₁c₂`, then the 2-3 moves on
`abc_j` with apexes `v`, `c_{j+1}` for `j = 2, …, k − 1`, then one 3-2 move on `ab` (link `v c_k c₁`).

Cases: every tetrahedron and every triangle of the six spheres; every edge of `C_k ⋆ C_k` for
`k = 3, 4, 5, 6` (each edge has link of length `k`; level = `k`, `2k ≥ 6` edges per level).
**Pass:** every move in every chain is legal (the library's conditions) and the result equals the
stellar subdivision exactly, as a labelled complex. **Control:** the edge chain without its final 3-2
move must differ from the stellar subdivision (it still contains `ab`); it must fail in every case.

## E2. The local question

Is the final 3-2 move of an edge starring replaceable — do the complex `W` before that move and the
stellar subdivision `S` have a common forward descendant? Prediction (from the moves): the inverse of
the final 3-2 move is a legal 2-3 move from `S` (triangle `v c_k c₁`, in exactly the tetrahedra
`a v c_k c₁`, `b v c_k c₁`, and `ab` is not an edge of `S`), so `S → W` in one step: `W` itself is a
labelled common forward descendant, and the answer is yes, labels kept.

Cases: every edge of the six spheres; of the two counterexample pairs of `pl7c-bridge.md` (the two
2-3 moves `Y_f`, `Y_{f'}` of the suspended octahedron through faces `f ≠ f'`, and `C₃ ⋆ C₃` with its
relabelling by `(0 3)`); and of every combinatorial 3-sphere with at most 7 vertices. Those are
enumerated up to isomorphism by bistellar moves through complexes with at most 8 vertices; the counts
must come out as the known 1, 2, 5 for 5, 6, 7 vertices (Grünbaum–Sreedharan; Altshuler–Steinberg),
otherwise the enumeration is invalid and the run is stopped. Level = complex.
**Pass:** for every edge, `W` and `S` are labelled-joined at depth 1. **Control:** `S` is not a forward
descendant of the starting complex `K` within the chain's length (it lacks the edge `ab`, which forward
moves never remove): this must fail in every case, at least 5 edges per complex.

## E3. Conjecture (a), forward confluence up to relabelling

Cases: all pairs of non-isomorphic 3-spheres with the same number of vertices among those of E2 (5, 6
and 7 vertices) and the pair `susp-octahedron`, `C3*C5` (8 vertices); level = number of vertices.
Bound: depth 3 per side, searched up to isomorphism. **Pass (evidence, not proof):** every pair is joined
up to isomorphism within the bound. **Fail:** a pair not joined at the bound; it is then searched again at
depth 4 before being reported. **Control:** the labelled join of the same pair (both on the labels
`0, …, n − 1`, depth 3) must fail in at least 5 pairs at the level.

## E4. Conjecture (b), Wu-class completeness

Cases: `X` and `φX` for every permutation `φ` of the vertex labels, one `φ` per distinct complex `φX`,
for `X` = `susp-bd-tet`, `C3*C3`, `C3*C4`; level = `X`. Bound: labelled join at depth 3.
**Pass:** a pair is joined exactly when the Wu classes of the graph of common edges agree up to sign
(`linking.wu_obstructed`), with no Wu-obstructed pair joined (that would contradict Lemma D, and is a
bug) and every unobstructed pair joined. **Control:** the Wu test must obstruct at least 5 distinct
`φX` at the level.

## What is reported

For each experiment: the counts per level, the control's failures per level, the verdict, and the
first failing case if any. Fail on (a) or (b): what fails, and how it sharpens (b).

## E3b. Conjecture (a) on all 8-vertex spheres (added after E3, before running E3b)

E3 joined every pair up to isomorphism, but its labelled control failed in fewer than 5 pairs at each
level, so no level counted. E3b adds the level of all 3-spheres with 8 vertices (the 39 found by the E2
enumeration, which matches the known count): all pairs, depth 3 per side up to isomorphism, a pair not
joined searched again at depth 4. Same pass rule and control as E3: every pair joined up to isomorphism,
and the labelled join (labels `0, …, 7`, depth 3) fails in at least 5 pairs.

## E3c. Conjecture (a), the 13 pairs E3b left open (added before running E3c)

Cases: the 13 pairs marked "open at the bound" in `open-pairs-e3b.txt` (8-vertex 3-spheres `A`, `B`,
`A` with fewer tetrahedra, difference `Δ` from 1 to 4); level = these 13 pairs.

Bound. Equal vertex counts force equal numbers of 1-4 moves on the two sides, so the side with fewer
tetrahedra makes `Δ` more 2-3 moves. The search therefore allows depth 2 on `B` and depth `Δ + 2` on
`A`, up to isomorphism, and keeps only states of `A` with at most two 1-4 moves (at most 10 vertices),
which is exact: no common descendant within the bound is lost. Runtime cap 60 minutes per pair; peak
memory 8 GB; cap 0.5 parts in all (PROXY: tokens and wall time, as the other steps). A pair that hits a
cap is reported as "cap reached", not as joined or unjoined.

**Pass:** all 13 pairs are joined up to isomorphism within the bound; then (a) holds, within finite
bounds, on all 741 pairs of 8-vertex 3-spheres. **Fail:** a pair not joined within the bound. That is
evidence, not a counterexample: the report gives the two complexes, the moves searched and the depths,
and says what it would sharpen in (b). **Control:** the labelled join of the same pair (labels
`0, …, 7`, depth 3 per side, as in E3b) must fail in at least 5 of the 13 pairs.

## E3d. Conjecture (a), the 9 pairs E3c left unjoined (added before running E3d)

Cases: the 9 pairs that E3c reports "NOT joined" (`results-followup-e3c.txt`); level = these 9 pairs.

Bound. With equal vertex counts both sides make the same number of 1-4 moves, so a common descendant
reached in `d_B` moves on the side with more tetrahedra is reached in exactly `d_B + Δ` moves on the
other. Hence the exact bound for depth `d_B` on the larger side is `d_B + Δ` on the smaller side; it
contains the bound "`d_B` on the larger side, `Δ + 2` on the other", and it accounts for the 1-4 move that
a neighbourly sphere must make first (that move counts in `d_B` and is matched on the other side). States
of the smaller side that cannot reach the size (vertices, tetrahedra) of any state of the larger side's
search in the moves left are pruned; this loses nothing.

Tier 1: `d_B = 4`. Tier 2, only if every pair of tier 1 finished inside the caps: `d_B = 5` for the pairs
tier 1 left unjoined. Caps: 60 minutes per pair and tier, peak memory 8 GB, 0.3 parts in all (PROXY).

**Pass:** all 9 pairs joined up to isomorphism within the bound of the last tier run. **Fail:** a pair
not joined is reported as "unjoined within bound (`d_B`, `d_B + Δ`)", never as a counterexample.
**Control:** the labelled join of the same pair (labels `0, …, 7`, depth 3 per side) must fail in at least
5 of the 9 pairs.

## E3e. Conjecture (a), the 47 pairs E3b excluded by counting (added before running E3e)

Cases: the 47 pairs marked "excluded by counting" in `open-pairs-e3b.txt` (tetrahedron difference
`Δ = 5` or `6`), searched in order of `Δ`, smallest first; level = these 47 pairs. Bound: the exact bound
of E3d with `d = 4`: depth 4 on the side with more tetrahedra, `4 + Δ` on the other, up to isomorphism,
with the same size pruning. Caps: 60 minutes per pair, peak memory 8 GB, 0.3 parts in all (PROXY). A pair
that hits its cap is reported as "unresolved within cap", never as unjoined.

**Pass:** all 47 pairs joined up to isomorphism within the bound. Otherwise the counts of joined,
unjoined within the bound, and unresolved pairs are reported. **Control:** the labelled join of the same
pair (labels `0, …, 7`, depth 3 per side) must fail in at least 5 of the 47.

## E5. Conjecture (a) off the sphere: S² × S¹ (added before running E5)

Complexes. Triangulations of `S² × S¹`, smallest first. The minimum is 10 vertices (Walkup, 1970,
*Acta Math.* 125; cited from memory, not read). They are generated, not taken from a census: randomised
bistellar reduction (`followup.s2s1_reduced`, seeds 0–19: a 4-1 move when one exists, else a 3-2 move
with probability 0.9, else a 2-3 move) from the 12-vertex staircase triangulation `S2xS1` of
`forward_search.py`. Since every complex found is reached by bistellar moves, each is PL homeomorphic
to `S² × S¹`. The reduction found 10 vertices and no fewer; the classes with the fewest tetrahedra, 10
vertices and 30 tetrahedra, are the ten listed in `s2s1-complexes.txt` (indices 0–9). Checked before the
run, for each: a closed combinatorial 3-manifold (every triangle in two tetrahedra, every vertex link a
2-sphere), Euler characteristic 0, and integral homology `ℤ, ℤ, ℤ, ℤ` in degrees 0 to 3 (Smith normal
form, `followup.homology`). The list is what the reduction found, not a claim that it is complete.

Pairs: all 45 pairs of the ten. All have the same numbers of vertices and tetrahedra (`Δ = 0`).

Bound: the exact bound with `Δ = 0`, depth `d` on each side, up to isomorphism. Tier 1: `d = 3`. Tier 2,
only if tier 1 finished inside the caps: `d = 4` for the pairs tier 1 left unjoined. Caps: 60 minutes per
complex and tier for its search, peak memory 8 GB, 0.3 parts in all (PROXY). A pair whose search hits a
cap is "unresolved within cap".

**Pass:** all 45 pairs joined up to isomorphism within the bound of the last tier run. Otherwise the
counts of joined, unjoined within the bound, and unresolved pairs are reported. **Control:** the
labelled join of the same pair (the labels of `s2s1-complexes.txt`, depth 2 per side) must fail in at
least 5 of the 45 pairs.
