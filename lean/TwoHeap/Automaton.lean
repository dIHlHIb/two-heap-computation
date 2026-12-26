import TwoHeap.Board
/-!
# Compiling a one-dimensional automaton into the circuit (Section 5)
-/
namespace TwoHeap

/-- A cellular automaton on the integer line with finitely many cell states, together with the two
seed states and an injective code of the states by bits. A cell reads itself and its two neighbours.
The first argument of `rule` is a flag that a run may use as a mask, see `run`. -/
structure Automaton where
  Cell : Type
  cells : List Cell
  all : ∀ c, c ∈ cells
  blank : Cell
  rule : Bool → Cell → Cell → Cell → Cell
  quiet : ∀ u, rule u blank blank blank = blank
  /-- the state of cell zero at time zero -/
  head : Cell
  /-- the state of the cells 1, 2, ... of the initial string at time zero -/
  mark : Cell
  bits : Nat
  bit : Cell → Nat → Bool
  bit_blank : ∀ k, k < bits → bit blank k = false
  bit_inj : ∀ a b, (∀ k, k < bits → bit a k = bit b k) → a = b

/-- `inside cut i`: block `i` lies before the cut. Without a cut every block does. -/
def inside : Option Nat → Nat → Bool
  | none, _ => true
  | some e, i => decide (i < e)

namespace Automaton

/-- The state of cell `j` at time `t`. Initially cell zero holds `head`, and the cells `j ≥ 1` with
`j + 1 < e` hold `mark` (all cells `j ≥ 1` if there is no cut). The flag passed to the rule for cell
`j` at time `t` is `j + 2 t + 1 < e`, and `true` without a cut. -/
def run (A : Automaton) (cut : Option Nat) : Nat → Int → A.Cell
  | 0, j => if j = 0 then A.head else if 0 < j ∧ inside cut (j + 1).toNat then A.mark else A.blank
  | t + 1, j => A.rule (inside cut (j + 2 * (t + 1 : Nat) + 1).toNat)
      (run A cut t (j - 1)) (run A cut t j) (run A cut t (j + 1))

/-- The same evolution listed by blocks: block `i` in row `t` holds cell `i - 2 t - 1`. -/
def block (A : Automaton) (cut : Option Nat) (t i : Nat) : A.Cell := A.run cut t (i - 2 * t - 1)

theorem run_left (A : Automaton) (cut : Option Nat) (t : Nat) :
    ∀ j : Int, j < -(t : Int) → A.run cut t j = A.blank := by
  induction t with
  | zero =>
    intro j hj
    unfold run
    rw [if_neg (by omega), if_neg (by omega)]
  | succ t ih =>
    intro j hj
    unfold run
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), A.quiet]

/-- The state `h + 1` blocks back in the previous row, blank if there is none. -/
def back (A : Automaton) (cut : Option Nat) (h i t : Nat) : A.Cell :=
  if h + 1 ≤ i ∧ 1 ≤ t then A.block cut (t - 1) (i - h - 1) else A.blank

theorem block_zero (A : Automaton) (cut : Option Nat) (t : Nat) : A.block cut t 0 = A.blank :=
  A.run_left cut t _ (by omega)

theorem block_seed (A : Automaton) (cut : Option Nat) (i : Nat) : A.block cut 0 i =
    if i = 1 then A.head else if 2 ≤ i ∧ inside cut i then A.mark else A.blank := by
  unfold block run
  have e1 : ((i : Int) - 2 * (0 : Nat) - 1 = 0) ↔ i = 1 := by omega
  have e2 : (0 < (i : Int) - 2 * (0 : Nat) - 1) ↔ 2 ≤ i := by omega
  have e3 : ((i : Int) - 2 * (0 : Nat) - 1 + 1).toNat = i := by omega
  simp only [e1, e2, e3]

theorem block_step (A : Automaton) (cut : Option Nat) {i t : Nat} (hi : 0 < i) (ht : 0 < t) :
    A.block cut t i =
      A.rule (inside cut i) (A.back cut 2 i t) (A.back cut 1 i t) (A.back cut 0 i t) := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hb : ∀ h : Nat, h ≤ 2 → A.back cut h i (t + 1) =
      A.run cut t ((i : Int) - 2 * (t + 1 : Nat) - 1 + (1 - h)) := by
    intro h hh
    unfold back
    split
    · unfold block
      congr 1
      omega
    · rw [A.run_left]
      omega
  rw [hb 2 (by omega), hb 1 (by omega), hb 0 (by omega)]
  unfold block
  rw [run]
  have e1 : (i : Int) - 2 * (t + 1 : Nat) - 1 + (1 - (2 : Nat)) = (i : Int) - 2 * (t + 1 : Nat) - 1 - 1 := by omega
  have e2 : (i : Int) - 2 * (t + 1 : Nat) - 1 + (1 - (1 : Nat)) = (i : Int) - 2 * (t + 1 : Nat) - 1 := by omega
  have e3 : (i : Int) - 2 * (t + 1 : Nat) - 1 + (1 - (0 : Nat)) = (i : Int) - 2 * (t + 1 : Nat) - 1 + 1 := by omega
  have e4 : ((i : Int) - 2 * (t + 1 : Nat) - 1 + 2 * (t + 1 : Nat) + 1).toNat = i := by omega
  rw [e1, e2, e3, e4]

/-- The names of the gates. -/
inductive Gate where
  | Ic | Oc | clk | one | U | nU | first | lt2 | ge2 | hdd | mrk
  | I (k : Nat) | O (k : Nat) | C (k : Nat) | L (h k : Nat) | T (v : Nat) | neg (k : Nat) | P (k : Nat)

open Gate

/-- All neighbourhoods, with the flag. -/
def nbrs (A : Automaton) : List (Bool × A.Cell × A.Cell × A.Cell) :=
  [true, false].flatMap fun u => A.cells.flatMap fun a => A.cells.flatMap fun b =>
    A.cells.map fun c => (u, a, b, c)

theorem mem_nbrs (A : Automaton) (x) : x ∈ A.nbrs := by
  obtain ⟨u, a, b, c⟩ := x
  simp [nbrs, A.all]

def nb (A : Automaton) (v : Nat) : Bool × A.Cell × A.Cell × A.Cell :=
  A.nbrs.getD v (true, A.blank, A.blank, A.blank)

theorem exists_nb (A : Automaton) (x) : ∃ v, v < A.nbrs.length ∧ A.nb v = x := by
  obtain ⟨v, hv, h⟩ := List.getElem_of_mem (A.mem_nbrs x)
  exact ⟨v, hv, by simp [nb, List.getD, hv, h]⟩

/-- The wire testing bit `k` of the state `c` expected `h + 1` blocks back. -/
def lit (A : Automaton) (h k : Nat) (c : A.Cell) : Gate × Nat :=
  if A.bit c k then (L h k, 0) else (C k, h)

/-- The wires into each gate, as (source, delay in blocks). -/
def ins (A : Automaton) (cut : Option Nat) : Gate → List (Gate × Nat)
  | Ic => [] | Oc => [] | I _ => [] | one => []
  | clk => [(Ic, 0)]
  | U => match cut with
    | none => []
    | some e => [(one, e)]
  | nU => [(U, 0)]
  | first => [(one, 1)]
  | lt2 => [(one, 2)]
  | ge2 => [(lt2, 0)]
  | hdd => [(first, 0), (clk, 0), (ge2, 0)]
  | mrk => [(lt2, 0), (clk, 0), (nU, 0)]
  | C k => [(I k, 0)]
  | L h k => [(C k, h)]
  | T v => (Ic, 0) :: ((if (A.nb v).1 then nU else U), 0) ::
      (List.range A.bits).flatMap fun k =>
        [A.lit 2 k (A.nb v).2.1, A.lit 1 k (A.nb v).2.2.1, A.lit 0 k (A.nb v).2.2.2]
  | neg k => (if A.bit A.head k then [(hdd, 0)] else []) ++
      (if A.bit A.mark k then [(mrk, 0)] else []) ++
      ((List.range A.nbrs.length).filter fun v =>
        A.bit (A.rule (A.nb v).1 (A.nb v).2.1 (A.nb v).2.2.1 (A.nb v).2.2.2) k).map fun v => (T v, 0)
  | O k => [(neg k, 0)]
  | P k => [(neg k, 0)]

def lev : Gate → Nat
  | Ic => 0 | I _ => 0 | Oc => 2 | O _ => 2 | _ => 1

def ix (r n : Nat) : Gate → Nat
  | Ic => 0 | Oc => 0 | I k => k + 1 | O k => k + 1
  | clk => r + 1 | one => r + 2 | U => r + 3 | nU => r + 4 | first => r + 5 | lt2 => r + 6
  | ge2 => r + 7 | hdd => r + 8 | mrk => r + 9
  | C k => r + 10 + k
  | L h k => 2 * r + 10 + 3 * k + h
  | T v => 5 * r + 10 + v
  | neg k => 5 * r + 10 + n + k
  | P k => 6 * r + 10 + n + k

def gates (r n : Nat) : List Gate :=
  [Ic, Oc, clk, one, U, nU, first, lt2, ge2, hdd, mrk] ++
  (List.range r).flatMap (fun k => [I k, O k, C k, L 0 k, L 1 k, L 2 k, neg k, P k]) ++
  (List.range n).map T

def valid (r n : Nat) : Gate → Prop
  | I k => k < r | O k => k < r | C k => k < r | L h k => h < 3 ∧ k < r | T v => v < n
  | neg k => k < r | P k => k < r | _ => True

theorem mem_gates {r n : Nat} {g : Gate} : g ∈ gates r n ↔ valid r n g := by
  cases g <;> simp [gates, valid]
  constructor
  · rintro ⟨a, ha, h | h | h⟩ <;> omega
  · rintro ⟨h, hk⟩
    exact ⟨_, hk, by omega⟩

def mate : Gate → Gate
  | Ic => Oc | I k => O k | g => g

/-- The circuit of the automaton. The cut enters only through one wire from `one` to `U`. -/
def net (A : Automaton) (cut : Option Nat) : Net Gate where
  s := 7 * A.bits + A.nbrs.length + 10
  gates := gates A.bits A.nbrs.length
  lev := lev
  ix := ix A.bits A.nbrs.length
  ins := A.ins cut
  mate := mate

set_option maxHeartbeats 2000000 in
theorem ix_inj {r n : Nat} {g g' : Gate} (h : valid r n g) (h' : valid r n g')
    (e : ix r n g = ix r n g') : g = g' ∨ (lev g = 0 ∧ lev g' = 2) ∨ (lev g = 2 ∧ lev g' = 0) := by
  cases g <;> cases g' <;> simp only [ix, valid, lev] at * <;>
    first
      | (left; rfl)
      | (exfalso; omega)
      | (right; left; simp; done)
      | (right; right; simp; done)
      | (left; congr 1 <;> omega)

theorem ins_ok (A : Automaton) (cut : Option Nat) {g : Gate} (hg : valid A.bits A.nbrs.length g)
    {w : Gate × Nat} (hw : w ∈ A.ins cut g) :
    valid A.bits A.nbrs.length w.1 ∧ (lev w.1 = 1 ∨ lev g = 1) ∧ lev w.1 ≤ lev g ∧
      (lev w.1 = lev g → ix A.bits A.nbrs.length w.1 < ix A.bits A.nbrs.length g) := by
  cases g <;> simp only [ins, List.mem_cons, List.not_mem_nil, or_false] at hw
  case U =>
    cases cut with
    | none => simp at hw
    | some e => simp at hw; subst hw; simp [valid, lev, ix]
  case hdd => rcases hw with rfl | rfl | rfl <;> simp [valid, lev, ix]
  case mrk => rcases hw with rfl | rfl | rfl <;> simp [valid, lev, ix]
  case T v =>
    rcases hw with rfl | rfl | hw
    · simp [valid, lev, ix]
    · split <;> simp [valid, lev, ix] <;> omega
    · obtain ⟨k, hk, hw⟩ := List.mem_flatMap.1 hw
      have hk := List.mem_range.1 hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, lit] at hw
      rcases hw with rfl | rfl | rfl <;> split <;> simp [valid, lev, ix, hk] <;> omega
  case neg k =>
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hw
    rcases hw with (hw | hw) | ⟨v, hv, rfl⟩
    · split at hw <;> simp at hw
      subst hw; simp [valid, lev, ix]; omega
    · split at hw <;> simp at hw
      subst hw; simp [valid, lev, ix]; omega
    · simp [valid, lev, ix, hv.1]; omega
  all_goals subst hw; simp_all [valid, lev, ix] <;> omega

theorem net_good (A : Automaton) (cut : Option Nat) : (A.net cut).Good where
  ix_lt g hg := by
    have := mem_gates.1 hg
    cases g <;> simp only [net, ix, valid] at * <;> omega
  lev_le g _ := by cases g <;> simp [net, lev]
  inj g hg g' hg' e l := by
    rcases ix_inj (mem_gates.1 hg) (mem_gates.1 hg') e with h | h | h
    · exact h
    · simp only [net] at l; omega
    · simp only [net] at l; omega
  mid g hg g' hg' e l := by
    rcases ix_inj (mem_gates.1 hg) (mem_gates.1 hg') e with h | h | h
    · exact h
    · simp only [net] at l; omega
    · simp only [net] at l; omega
  src_mem g hg w hw := mem_gates.2 (A.ins_ok cut (mem_gates.1 hg) hw).1
  ne g hg w hw h := by
    have := (A.ins_ok cut (mem_gates.1 hg) hw).2.2.2
    rw [h] at this
    exact Nat.lt_irrefl _ (this rfl)
  mid_end g hg w hw := (A.ins_ok cut (mem_gates.1 hg) hw).2.1
  no_input g _ h := by cases g <;> simp_all [net, lev, ins]
  fwd g hg w hw _ := by
    have := (A.ins_ok cut (mem_gates.1 hg) hw).2.2
    simp only [net]
    rcases Nat.lt_or_ge (lev w.1) (lev g) with h | h
    · exact Or.inl h
    · have e : lev w.1 = lev g := by omega
      exact Or.inr ⟨e, this.2 e⟩
  mate_mem g hg h := by
    have := mem_gates.1 hg
    refine mem_gates.2 ?_
    cases g <;> simp_all [net, lev, mate, valid]
  mate_lev g _ h := by cases g <;> simp_all [net, lev, mate]
  mate_ix g _ h := by cases g <;> simp_all [net, lev, mate, ix]

/-- The meaning of every gate, in block `i` of row `t`. -/
def val (A : Automaton) (cut : Option Nat) : Gate → Nat → Nat → Bool
  | Ic, i, t => !decide (0 < i ∧ 0 < t)
  | Oc, _, _ => true
  | clk, i, t => decide (0 < i ∧ 0 < t)
  | one, _, _ => true
  | U, i, _ => inside cut i
  | nU, i, _ => !inside cut i
  | first, i, _ => decide (i = 0)
  | lt2, i, _ => decide (i < 2)
  | ge2, i, _ => decide (2 ≤ i)
  | hdd, i, t => decide (i = 1 ∧ t = 0)
  | mrk, i, t => decide (2 ≤ i ∧ t = 0 ∧ inside cut i = true)
  | I k, i, t => !A.bit (A.back cut 0 i t) k
  | C k, i, t => A.bit (A.back cut 0 i t) k
  | L h k, i, t => !A.bit (A.back cut h i t) k
  | T v, i, t => decide (0 < i ∧ 0 < t ∧ (A.nb v).1 = inside cut i) &&
      (List.range A.bits).all fun k =>
        A.bit (A.nb v).2.1 k == A.bit (A.back cut 2 i t) k &&
        (A.bit (A.nb v).2.2.1 k == A.bit (A.back cut 1 i t) k &&
        A.bit (A.nb v).2.2.2 k == A.bit (A.back cut 0 i t) k)
  | neg k, i, t => !A.bit (A.block cut t i) k
  | O k, i, t => A.bit (A.block cut t i) k
  | P k, i, t => A.bit (A.block cut t i) k

theorem back_sub (A : Automaton) (cut : Option Nat) {h i t : Nat} (hh : h ≤ i) :
    A.back cut 0 (i - h) t = A.back cut h i t := by
  unfold back
  have e1 : (0 + 1 ≤ i - h ∧ 1 ≤ t) ↔ (h + 1 ≤ i ∧ 1 ≤ t) := by omega
  have e2 : i - h - 0 - 1 = i - h - 1 := by omega
  simp only [e1, e2]

theorem back_none (A : Automaton) (cut : Option Nat) {h i t : Nat} (hh : ¬ h ≤ i) :
    A.back cut h i t = A.blank := by
  unfold back
  rw [if_neg (by omega)]

/-- A wire leaves the target alone. -/
def Off (A : Automaton) (cut : Option Nat) (i t : Nat) (w : Gate × Nat) : Prop :=
  w.2 ≤ i → ¬ A.val cut w.1 (i - w.2) t = true

theorem off_lit (A : Automaton) (cut : Option Nat) {h k i t : Nat} (hk : k < A.bits)
    (c : A.Cell) : A.Off cut i t (A.lit h k c) ↔ A.bit c k = A.bit (A.back cut h i t) k := by
  unfold Off lit
  cases hc : A.bit c k with
  | true => simp [val]
  | false =>
    simp only [Bool.false_eq_true, if_false, val]
    by_cases hh : h ≤ i
    · rw [A.back_sub cut hh]
      simp [hh]
    · rw [A.back_none cut hh, A.bit_blank k hk]
      simp [hh]

theorem val_T (A : Automaton) (cut : Option Nat) (v i t : Nat) : A.val cut (T v) i t = true ↔
    0 < i ∧ 0 < t ∧
      A.nb v = (inside cut i, A.back cut 2 i t, A.back cut 1 i t, A.back cut 0 i t) := by
  simp only [val, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ?_⟩
    have e1 := A.bit_inj _ _ fun k hk => (h4 k hk).1
    have e2 := A.bit_inj _ _ fun k hk => (h4 k hk).2.1
    have e3 := A.bit_inj _ _ fun k hk => (h4 k hk).2.2
    rw [← h3, ← e1, ← e2, ← e3]
  · rintro ⟨h1, h2, h3⟩
    rw [h3]
    exact ⟨⟨h1, h2, rfl⟩, fun k _ => ⟨rfl, rfl, rfl⟩⟩

theorem sat_T (A : Automaton) (cut : Option Nat) (v i t : Nat) :
    A.val cut (T v) i t = true ↔ ∀ w ∈ A.ins cut (T v), A.Off cut i t w := by
  have hr : ∀ P : Gate × Nat → Prop, (∀ w ∈ A.ins cut (T v), P w) ↔
      P (Ic, 0) ∧ P ((if (A.nb v).1 then nU else U), 0) ∧ ∀ k < A.bits,
        P (A.lit 2 k (A.nb v).2.1) ∧ P (A.lit 1 k (A.nb v).2.2.1) ∧ P (A.lit 0 k (A.nb v).2.2.2) := by
    intro P
    simp only [ins, List.forall_mem_cons, List.mem_flatMap, List.mem_range]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro H k hk
      exact ⟨H _ ⟨k, hk, by simp⟩, H _ ⟨k, hk, by simp⟩, H _ ⟨k, hk, by simp⟩⟩
    · rintro H w ⟨k, hk, hw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (H k hk).1
      · exact (H k hk).2.1
      · exact (H k hk).2.2
  rw [hr]
  have h1 : A.Off cut i t (Ic, 0) ↔ 0 < i ∧ 0 < t := by
    simp [Off, val]; omega
  have h2 : A.Off cut i t ((if (A.nb v).1 then nU else U), 0) ↔ (A.nb v).1 = inside cut i := by
    unfold Off
    cases (A.nb v).1 <;> cases h : inside cut i <;> simp [val, h]
  rw [h1, h2]
  simp only [val, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b, c⟩, H⟩
    exact ⟨⟨a, b⟩, c, fun k hk => ⟨(A.off_lit cut hk _).2 (H k hk).1,
      (A.off_lit cut hk _).2 (H k hk).2.1, (A.off_lit cut hk _).2 (H k hk).2.2⟩⟩
  · rintro ⟨⟨a, b⟩, c, H⟩
    exact ⟨⟨a, b, c⟩, fun k hk => ⟨(A.off_lit cut hk _).1 (H k hk).1,
      (A.off_lit cut hk _).1 (H k hk).2.1, (A.off_lit cut hk _).1 (H k hk).2.2⟩⟩

theorem sat_neg (A : Automaton) (cut : Option Nat) {k : Nat} (hk : k < A.bits) (i t : Nat) :
    A.val cut (neg k) i t = true ↔ ∀ w ∈ A.ins cut (neg k), A.Off cut i t w := by
  have hr : ∀ P : Gate × Nat → Prop, (∀ w ∈ A.ins cut (neg k), P w) ↔
      (A.bit A.head k = true → P (hdd, 0)) ∧ (A.bit A.mark k = true → P (mrk, 0)) ∧
      ∀ v < A.nbrs.length, A.bit (A.rule (A.nb v).1 (A.nb v).2.1 (A.nb v).2.2.1 (A.nb v).2.2.2) k
        = true → P (T v, 0) := by
    intro P
    simp only [ins, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · intro H
      refine ⟨fun h => H _ (Or.inl (Or.inl (by simp [h]))),
        fun h => H _ (Or.inl (Or.inr (by simp [h]))), fun v hv h => H _ (Or.inr ⟨v, ⟨hv, h⟩, rfl⟩)⟩
    · rintro ⟨H1, H2, H3⟩ w ((hw | hw) | ⟨v, ⟨hv, h⟩, rfl⟩)
      · split at hw
        · next h => simp at hw; subst hw; exact H1 h
        · simp at hw
      · split at hw
        · next h => simp at hw; subst hw; exact H2 h
        · simp at hw
      · exact H3 v hv h
  rw [hr]
  have off0 : ∀ g, A.Off cut i t (g, 0) ↔ ¬ A.val cut g i t = true := fun g => by simp [Off]
  simp only [off0, val_T]
  have h1 : A.val cut hdd i t = true ↔ i = 1 ∧ t = 0 := by simp [val]
  have h2 : A.val cut mrk i t = true ↔ 2 ≤ i ∧ t = 0 ∧ inside cut i = true := by simp [val]
  have h3 : A.val cut (neg k) i t = true ↔ ¬ A.bit (A.block cut t i) k = true := by simp [val]
  rw [h1, h2, h3]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [A.block_zero, A.bit_blank k hk]
    simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [A.block_seed]
    by_cases hi1 : i = 1
    · subst hi1; simp
    · rw [if_neg hi1]
      by_cases hc : 2 ≤ i ∧ inside cut i = true
      · rw [if_pos hc]; simp [hc, hi1]
      · rw [if_neg hc, A.bit_blank k hk]
        have : ¬ (2 ≤ i ∧ inside cut i = true) := hc
        simp only [Nat.lt_irrefl, false_and, and_false, hi1, not_false_eq_true, implies_true,
          true_and, and_true, Bool.false_eq_true, true_iff]
        exact fun _ => hc
  · rw [A.block_step cut hi ht]
    constructor
    · intro H
      refine ⟨fun _ => by omega, fun _ => by omega, ?_⟩
      rintro v _ h ⟨_, _, e⟩
      rw [e] at h
      exact H h
    · rintro ⟨_, _, H⟩ h
      obtain ⟨v, hv, e⟩ := A.exists_nb
        (inside cut i, A.back cut 2 i t, A.back cut 1 i t, A.back cut 0 i t)
      exact H v hv (by rw [e]; exact h) ⟨hi, ht, e⟩

theorem net_sat (A : Automaton) (cut : Option Nat) : (A.net cut).Satisfies (A.val cut) := by
  intro g hg i t
  have hv := mem_gates.1 hg
  have mid : lev g ≠ 0 → (A.val cut g i t = true ↔ ∀ w ∈ A.ins cut g, A.Off cut i t w) →
      (A.val cut g i t = true ↔
      (∀ w ∈ (A.net cut).ins g, w.2 ≤ i → ¬ A.val cut w.1 (i - w.2) t = true) ∧
      ((A.net cut).lev g = 0 → 0 < i → 0 < t →
        ¬ A.val cut ((A.net cut).mate g) (i - 1) (t - 1) = true)) := by
    intro h0 h
    rw [h]
    exact ⟨fun H => ⟨H, fun h => absurd h h0⟩, fun H => H.1⟩
  cases g
  case Ic => simp [net, ins, val, lev, mate]; omega
  case I k =>
    simp only [net, ins, val, lev, mate, List.not_mem_nil, false_implies, implies_true, true_and,
      forall_const, Bool.not_eq_true', Bool.not_eq_true]
    unfold back
    by_cases h : 0 + 1 ≤ i ∧ 1 ≤ t
    · rw [if_pos h]
      exact ⟨fun H _ _ => H, fun H => H h.1 h.2⟩
    · rw [if_neg h, A.bit_blank k hv]
      simp only [true_iff]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ h
  case T v => exact mid (by simp [lev]) (A.sat_T cut v i t)
  case neg k => exact mid (by simp [lev]) (A.sat_neg cut hv i t)
  case Oc => exact mid (by simp [lev]) (by simp [ins, val])
  case one => exact mid (by simp [lev]) (by simp [ins, val])
  case clk => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case U =>
    refine mid (by simp [lev]) ?_
    cases cut with
    | none => simp [ins, val, inside]
    | some e => simp [ins, val, Off, inside]
  case nU => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case first => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case lt2 => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case ge2 => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case hdd =>
    refine mid (by simp [lev]) ?_
    simp [ins, val, Off]
    omega
  case mrk =>
    refine mid (by simp [lev]) ?_
    cases h : inside cut i <;> simp [ins, val, Off, h]
    omega
  case C k => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case L h k =>
    refine mid (by simp [lev]) ?_
    simp only [ins, List.mem_singleton, forall_eq, Off, val]
    by_cases hh : h ≤ i
    · rw [A.back_sub cut hh]; simp [hh]
    · rw [A.back_none cut hh, A.bit_blank k hv.2]; simp [hh]
  case O k => exact mid (by simp [lev]) (by simp [ins, val, Off])
  case P k => exact mid (by simp [lev]) (by simp [ins, val, Off])

end Automaton
end TwoHeap
