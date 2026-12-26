import TwoHeap.Examples
/-!
Prints the axioms behind the main results. Expected for each: `propext`, `Classical.choice`,
`Quot.sound` and nothing else.
-/
open TwoHeap
#print axioms Machine.equivalent_iff_not_halts
#print axioms Machine.haltGame_shape
#print axioms Machine.main
#print axioms Machine.main_affine
#print axioms Automaton.losing_cell
#print axioms Automaton.losing_diagonal
#print axioms Automaton.probe_equivalent
#print axioms Automaton.lines_iff
#print axioms Net.losing_game
#print axioms Net.losing_rowGame
#print axioms Net.losing_symGame
#print axioms adjoin_iff
#print axioms one_heap
#print axioms Machine.busy_periodic
#print axioms Machine.busy_not_periodic
