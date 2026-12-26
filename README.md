# Computation by two-heap subtraction

**dIHlHIb · 26 December 2026 · Research manuscript, reviewed by AI systems only**

[Paper (PDF)](paper.pdf) · [Paper (TeX)](paper.tex) · [Check program](check.py) · [Lean proofs](lean/TwoHeap/Main.lean) · [Status](STATUS.md)

## Earlier results and open questions

[Larsson and Wästlund](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p41/pdf/) proved undecidability of equality of losing sets for invariant games and asked on p. 11 how many heaps are needed and whether moves must be able to add tokens. They guessed that three heaps suffice, and perhaps even two. [Larsson](https://arxiv.org/abs/1201.1039) had obtained undecidability on two heaps for games in which the moves allowed depend on the previous move. [Gurvich and Vyalyi](https://doi.org/10.3390/a14030071) conjectured in Section 8, Conjecture 1, that with all differences nonnegative, any fixed game admits polynomial-time position recognition. [Larsson, Saha and Yokoo](https://arxiv.org/pdf/2307.12458v4#page=31) posed two-dimensional Turing completeness as Problem 63.

[NHLOCAL](https://itsdavis.com/solved-conjectures/results/planar-subtraction-games/) already gave a nonperiodic line and a nonsemilinear losing set. [Ananthanarayanan](https://github.com/AniruthAnanth/subtraction-machines) implemented a circular tape using one-heap NOR gates, reserved offsets and one variable delay. The paper builds on these ideas. It uses two adjacent displacements to initialize an unbounded computation from the ordinary boundary of the board.

## Results

A position is a pair of nonnegative integers. A move subtracts one vector from a fixed finite list while keeping both heaps nonnegative. The first player unable to move loses. There is **one fixed list** S in which every move decreases both heaps and all except one are positive multiples of a single primitive vector v. Write S[m] for S with the single move m v added, for positive m.

| Input | Decision | Result |
|---|---|---|
| Binary n | Is (n,n) losing for S? | EXPTIME-complete |
| m | Does S[m] have exactly the same losing positions as S? | Π⁰₁-complete |
| m | Do the diagonal outcomes of S[m] eventually repeat? | Σ⁰₂-complete |
| m | Do outcomes eventually repeat separately on every positive rational line? | Π⁰₃-complete |

These four statements are proved in the paper, not in Lean. The section on Lean below says what has been checked formally.

By the time hierarchy theorem the first row gives a counterexample to the polynomial-time conjecture. The second shows that two heaps suffice and are necessary for undecidable equivalence. The test for adjoining a move is [standard](https://arxiv.org/pdf/2612.03786#page=3). The difficulty lies in recognizing which displacements join two losses of this fixed game.

Sections 2–5 give an effective simulation of a finite-state radius-one cellular automaton with a quiescent blank. A chosen head word occupies cell zero, followed by marks on cells 1 through e−2 and blanks elsewhere. A single additional move selects e ≥ 2. For a universal machine the head also marks cell zero, so the unary input has length e−1. The rule set varies with that input. Every single position remains decidable. With the fixed base game the binary position itself selects the query in the first row.

## Reproduce the finite checks

From this directory, using standard Python 3.9 or later, run

```sh
python3 check.py
```

No downloads or other dependencies are needed. Leave assertions enabled. The checks normally take seconds. They test the coordinate and clock formulas and verify the address conditions for two layouts. The smaller one runs the elementary cellular automaton with truth table 110. Its [557 ordinary lengths](horizontal.txt) specify the moves (d,d) together with the exceptional (238,239). Adding (1927,1927) selects the one-cell seed. The file contains plain decimal lengths in increasing order.

* The row version uses (d,0) and (238,1). Direct evaluation checks 3,686,400 positions over four initializations and eight additional move tests.
* The positive version and its reflection-symmetric extension are each evaluated directly on a 2880 by 2880 square. Each of the 8,294,400 bits per square must agree with the independently evolved automaton and the specified intermediate gate values.

The direct engine receives only the integer moves. Its comparison uses a separate truth-table recurrence. The small example is not the universal game from the existence proof.

## Lean

`lean/` contains a development for Lean 4.19.0 without further libraries. With `lean` on the path,

```sh
sh lean/build.sh
```

checks it in two to three minutes and prints the axioms used (only the three standard ones). Read the statements in [Main.lean](lean/TwoHeap/Main.lean).

* `Machine.equivalent_iff_not_halts`: for every Turing machine M two explicit two-heap games, one move apart, have the same losing positions exactly if M does not halt on the empty tape.
* `Machine.main`: for any three machines one fixed game with three kinds of questions. Equal-heap positions tell whether the first machine is on cell zero in a given state at a given time. Equivalence after one added move tells whether the second ever is on a given cell to the right of its start in a given state. Eventual periodicity on all lines tells whether the third, on a unary input and assumed never to go left of its start, is on each cell only finitely often in a chosen state. A similar statement holds for equal heaps.

**The four completeness statements in the table are not proved in Lean.** The development has no complexity classes, universal machine or computable reductions. These parts rest on the text of the paper. [STATUS.md](STATUS.md) lists what is covered.

## Limits and review

The hardness results concern binary inputs or questions about infinitely many positions. In unary, a rectangle computation takes polynomial time. The existence construction can have enormous constants. The supplied program checks a small example and provides no general compiler or practical solver for arbitrary large queries. The construction does not give a minimum move count or classify three-move games. The general proofs are mathematical arguments. Passing a finite check does not establish them. The source search is a bounded prior-art check, and novelty remains subject to review.

Proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs, and errors found by the first of them are corrected here. The Lean files were written by an AI system and then read by another one that had not written them. No human expert or journal has reviewed the work. [License](LICENSE) covers code under MIT and text under CC BY 4.0.
