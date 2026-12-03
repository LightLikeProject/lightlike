# PL7 follow-up: forward confluence up to relabelling — pre-registered rules

Written before any run (2026-12-03 20:41 EET, before the first run of followup.py). Numbers only; no Lean. Script: `followup.py` in this folder,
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

## E1. The reduction (owner's claim, unchecked)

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

## E3b. Conjecture (a) on all 8-vertex spheres (added 2026-12-03 20:43 EET, after E3, before running E3b)

E3 joined every pair up to isomorphism, but its labelled control failed in fewer than 5 pairs at each
level, so no level counted. E3b adds the level of all 3-spheres with 8 vertices (the 39 found by the E2
enumeration, which matches the known count): all pairs, depth 3 per side up to isomorphism, a pair not
joined searched again at depth 4. Same pass rule and control as E3: every pair joined up to isomorphism,
and the labelled join (labels `0, …, 7`, depth 3) fails in at least 5 pairs.
