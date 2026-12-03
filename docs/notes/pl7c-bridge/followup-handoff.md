# PL7 follow-up: handoff (2026-12-03 21:29 EET)

Done: E1, E2, E3, E3b, E4 of `followup-plan.md`; results in `../pl7c-bridge.md` §6 and
`results-followup-*.txt`; the 60 pairs E3b left unjoined in `open-pairs-e3b.txt`.

Left: the 13 pairs marked "open at the bound". A symmetric depth bound wastes the search on them: with
equal vertex counts the side with fewer tetrahedra must make the difference `Δ` in extra 2-3 moves. The
next run (to be registered in `followup-plan.md` first) searches each open pair up to isomorphism with
depth `Δ + 2` on the smaller side and 2 on the larger, a function `e3c` in `followup.py` built
from `reach_iso`:

    cd docs/notes/pl7c-bridge && python3 -u -I followup.py e3c > results-followup-e3c.txt 2>&1

Expected cost: depth up to 6 on one side from 8-vertex spheres, minutes to an hour per pair (PROXY,
from the depth-4 timings of about 7 s per complex).
