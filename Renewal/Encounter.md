# How far must an encounter look to certify a completed order?

Take an open word of two carrier kinds. Every internal run has length at most $h$. Runs touching a physical end are exempt. This is a constraint on admissible traffic and has to be supplied by the model.

[Encounter.lean](Encounter.lean) checks a word by counting zeros since the previous one whenever the next one arrives. It runs the same scan on the reversed complement to check the internal one runs. At a chosen $01$ meeting, if the preceding $h$ other positions contain only zeros and the following $h$ only ones, then the entire file is in order. A hidden one on the left would bracket at least $h+1$ zeros with the visible one. The reflected argument handles the other side. The test stops at a real end.

[EncounterRadius.lean](EncounterRadius.lean) proves this radius is sharp. For each $k<h$ the meetings in $1\,0^{k+1}1^{k+2}$ and $0^{k+2}1^{k+2}$ present identical radius-$k$ neighborhoods and hide both physical ends. Only the second file is sorted. This file also identifies the exact obstruction to extending the zero run on a proposed $10\to01$ swap. In nearest-first order the preceding $h+1$ entries must read $0^h1$ to block this side. The reversed complement supplies the other test.

[EncounterProgress.lean](EncounterProgress.lean) proves that at $h\ge2$ every legal word has a legal forward sorting path. A blocked left side exposes an earlier descent followed by at least two zeros, so its right side is free. Continuing strictly left terminates. Reflection handles a right block. Each swap removes one inversion and preserves both counts. All legal words of given counts therefore reach the same sorted word. At $h=1$, the proof checks both possible descents of $1010$ and neither can advance.

The proofs cover the order and the rank tests of *When the Encounter Is Enough*, MLXIII–MLXIV. They do not assume a scheduler that selects forward swaps, establish arrival times for symmetric dynamics or compile a switch on occupied payloads.
