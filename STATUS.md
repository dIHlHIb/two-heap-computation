# Review status

**Research manuscript. Reviewed by AI systems only. No human expert or journal has reviewed it.**

Proofs, programs and text were produced with heavy use of AI systems.

| Part | State |
|---|---|
| Paper | Two independent AI reviews re-derived the proofs. The first found two errors, corrected here: Section 2 now excludes ordinary wires into input gates, and in Section 8 the sample for column j has y−x = −Wj, so that the witness for column zero lies on equal heaps. The second found no further error. A third AI reading, by a system that wrote none of the package, found no error in the proofs. It made small changes to the wording and references, and simulated small cases of the clock of Section 6.2, the pulses of Section 6.3 and the schedule of Lemma 7. |
| `check.py` | Runs successfully. It covers the small example of Section 10 and selected arithmetic identities, not the general theorems. |
| `lean/` | Checked by Lean 4.19.0 with the standard axioms `propext`, `Classical.choice`, `Quot.sound` only. The third AI reading compared the definitions and statements with the text and rebuilt the files. |

## Proved in Lean

* Normal play, scaling, and the criterion for one added move (Lemma 6).
* The layout: isolation, coverage and the row lemma (Lemmas 3, 4, 5), also for the row version and for the version symmetric in the heaps.
* The simulation of an arbitrary finite radius-one automaton, read on equal heaps and at every cell (the content of Theorem 2 for automata).
* For every Turing machine M, two explicit games one move apart that are equivalent exactly if M does not halt on the empty tape.
* One fixed game for any three machines: positions, equivalence after one added move, periodicity on all lines and on equal heaps, each expressed by a property of one machine. See `Machine.main` in `lean/TwoHeap/Main.lean`.
* Two one-heap games with moves up to M are equivalent if they agree up to M + 2^M.

## Not proved in Lean

* Every statement about complexity classes: EXPTIME-, Π⁰₁-, Σ⁰₂- and Π⁰₃-completeness, upper and lower bounds.
* The existence of a universal machine, and the machine programs of Sections 6.1 to 6.3 and of Lemma 7. The Lean development replaces Lemma 7 by a different construction.
* The numbers of the small example in Section 10.
