import TwoHeap.Turing
/-!
# Independent tracks and the mask (Section 6)
-/
namespace TwoHeap
namespace Automaton

/-- Two automata side by side in the same cells. -/
def prod (A B : Automaton) : Automaton where
  Cell := A.Cell × B.Cell
  cells := A.cells.flatMap fun a => B.cells.map fun b => (a, b)
  all := by
    rintro ⟨a, b⟩
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, A.all a, b, B.all b, rfl⟩
  blank := (A.blank, B.blank)
  rule := fun u l c r => (A.rule u l.1 c.1 r.1, B.rule u l.2 c.2 r.2)
  quiet := fun u => by simp only [A.quiet, B.quiet]
  head := (A.head, B.head)
  mark := (A.mark, B.mark)
  bits := A.bits + B.bits
  bit := fun c k => if k < A.bits then A.bit c.1 k else B.bit c.2 (k - A.bits)
  bit_blank := by
    intro k hk
    split
    · next h => exact A.bit_blank k h
    · next h => exact B.bit_blank _ (by omega)
  bit_inj := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h1 : a = a' := A.bit_inj _ _ fun k hk => by
      have := h k (by omega)
      simpa only [if_pos hk] using this
    have h2 : b = b' := B.bit_inj _ _ fun k hk => by
      have := h (A.bits + k) (by omega)
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this
      exact this
    rw [h1, h2]

/-- The automaton that erases every cell in the blocks behind the cut. -/
def masked (A : Automaton) : Automaton :=
  { A with
    rule := fun u l c r => if u then A.rule true l c r else A.blank
    quiet := fun u => by cases u <;> simp [A.quiet] }

theorem run_prod (A B : Automaton) (cut : Option Nat) (t : Nat) : ∀ j : Int,
    (A.prod B).run cut t j = (A.run cut t j, B.run cut t j) := by
  induction t with
  | zero =>
    intro j
    unfold run
    split
    · rfl
    · split <;> rfl
  | succ t ih =>
    intro j
    rw [run, ih, ih, ih, run, run]
    rfl

theorem run_masked (A : Automaton) (t : Nat) : ∀ j : Int,
    A.masked.run none t j = A.run none t j := by
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    rw [run, ih, ih, ih, run]
    rfl

theorem masked_gone (A : Automaton) (e t : Nat) (h : e < t) (j : Int) :
    A.masked.run (some e) t j = A.blank := by
  by_cases hj : j < -(t : Int)
  · exact A.masked.run_left (some e) t j hj
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [run]
    show (if _ then _ else _) = _
    rw [if_neg]
    simp only [inside, decide_eq_true_eq]
    omega

theorem prod_bit_left (A B : Automaton) (c : A.Cell × B.Cell) {k : Nat} (h : k < A.bits) :
    (A.prod B).bit c k = A.bit c.1 k := if_pos h

theorem prod_bit_right (A B : Automaton) (c : A.Cell × B.Cell) (k : Nat) :
    (A.prod B).bit c (A.bits + k) = B.bit c.2 k := by
  show (if _ then _ else _) = _
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- A masked track does not affect the periodicity questions. -/
theorem sublinear_prod (A B : Automaton) {e : Nat} (h : B.Sublinear e) :
    (A.masked.prod B).Sublinear e := by
  intro k
  obtain ⟨s, hs⟩ := h k
  refine ⟨s + e + 1, fun t ht j hj => hs t (by omega) j fun hb => hj ?_⟩
  rw [run_prod, A.masked_gone e t (by omega), hb]
  rfl

theorem ep_prod (A B : Automaton) (e : Nat) (j : Int) :
    (EP fun t => (A.masked.prod B).run (some e) t j) ↔ EP fun t => B.run (some e) t j := by
  constructor
  · intro h
    refine EP.of_tail 0 (fun t => ?_) (h.map Prod.snd)
    rw [run_prod]
    rfl
  · intro h
    refine EP.of_tail (e + 1) (fun t => ?_) ((h.map fun b => (A.blank, b)).sample (e + 1) 1)
    rw [run_prod, A.masked_gone e _ (by omega), Nat.one_mul, Nat.add_comm t]

end Automaton
end TwoHeap
