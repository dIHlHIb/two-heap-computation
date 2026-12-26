import TwoHeap.Periodic
/-!
# Turing machines
-/
namespace TwoHeap

inductive Move where
  | left | stay | right
  deriving DecidableEq

/-- A deterministic one-tape Turing machine, given by its finite table. States are `0, ..., n`,
symbols are `0, ..., m`. State 0 is the start state and symbol 0 the blank. An entry `none` means
that the machine halts. -/
structure Machine where
  n : Nat
  m : Nat
  table : Fin (n + 1) → Fin (m + 1) → Option (Fin (m + 1) × Move × Fin (n + 1))

namespace Machine

/-- A two-way infinite tape, the place of the head, and the state. -/
structure Config (M : Machine) where
  tape : Int → Fin (M.m + 1)
  pos : Int
  state : Fin (M.n + 1)

def Move.shift : Move → Int
  | .left => -1 | .stay => 0 | .right => 1

/-- One step. A halted machine does not change. -/
def step (M : Machine) (c : M.Config) : M.Config :=
  match M.table c.state (c.tape c.pos) with
  | none => c
  | some (a, d, q) => ⟨fun j => if j = c.pos then a else c.tape j, c.pos + Move.shift d, q⟩

/-- The configuration at time `t`, started from the given tape in state 0 on cell 0. -/
def config (M : Machine) (tape : Int → Fin (M.m + 1)) : Nat → M.Config
  | 0 => ⟨tape, 0, 0⟩
  | t + 1 => M.step (M.config tape t)

/-- The machine halts when started on the given tape. -/
def Halts (M : Machine) (tape : Int → Fin (M.m + 1)) : Prop :=
  ∃ t, M.table (M.config tape t).state ((M.config tape t).tape (M.config tape t).pos) = none

/-- The empty tape. -/
def empty (M : Machine) : Int → Fin (M.m + 1) := fun _ => 0

/-- The tape with the symbol `a` on the cells `0, ..., len - 1` and blanks elsewhere. -/
def unary (M : Machine) (a : Fin (M.m + 1)) (len : Nat) : Int → Fin (M.m + 1) :=
  fun j => if 0 ≤ j ∧ j < len then a else 0

/-! ### The automaton of a machine -/

/-- A cell holds a symbol, the state of the head if the head is here, a tag for the origin, and an
alarm that spreads in both directions once the machine has halted. -/
structure Cell (M : Machine) where
  sym : Fin (M.m + 1)
  head : Option (Fin (M.n + 1))
  origin : Bool
  alarm : Bool
  deriving DecidableEq

/-- What the machine does at this cell: symbol left behind, and the direction and state of the
leaving head. -/
def act (M : Machine) (c : M.Cell) : Fin (M.m + 1) × Move × Option (Fin (M.n + 1)) :=
  match c.head with
  | none => (c.sym, .stay, none)
  | some q => match M.table q c.sym with
    | none => (c.sym, .stay, some q)
    | some (a, d, q') => (a, d, some q')

def arrive (M : Machine) (d : Move) (c : M.Cell) : Option (Fin (M.n + 1)) :=
  if (M.act c).2.1 = d then (M.act c).2.2 else none

def halted (M : Machine) (c : M.Cell) : Bool :=
  match c.head with
  | none => false
  | some q => (M.table q c.sym).isNone

def rule (M : Machine) (l c r : M.Cell) : M.Cell where
  sym := (M.act c).1
  head := (M.arrive .right l).or ((M.arrive .stay c).or (M.arrive .left r))
  origin := c.origin
  alarm := l.alarm || c.alarm || r.alarm || M.halted l || M.halted c || M.halted r

/-- Bit 0 is the origin tag, bit 1 the alarm, bits `2 + q` say that the head is here in state `q`,
bits `n + 3 + a` say that the symbol is `a` (used for `a ≠ 0`). -/
def code (M : Machine) (c : M.Cell) (k : Nat) : Bool :=
  if k = 0 then c.origin else if k = 1 then c.alarm
  else if k < M.n + 3 then decide (c.head.map Fin.val = some (k - 2))
  else decide (c.sym.val = k - (M.n + 3) ∧ c.sym.val ≠ 0)

def allFin (n : Nat) : List (Fin n) := List.ofFn id

theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := by
  unfold allFin; rw [List.mem_ofFn]; exact ⟨i, rfl⟩

/-- The automaton, with the symbol `a` on the initial string. -/
def auto (M : Machine) (a : Fin (M.m + 1)) : Automaton where
  Cell := M.Cell
  cells := (allFin (M.m + 1)).flatMap fun s => (none :: (allFin (M.n + 1)).map some).flatMap fun h =>
    [true, false].flatMap fun o => [true, false].map fun f => ⟨s, h, o, f⟩
  all := by
    rintro ⟨s, h, o, f⟩
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨s, mem_allFin s, h, ?_, o, by cases o <;> simp, f, by cases f <;> simp, rfl⟩
    cases h with
    | none => simp
    | some q => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_allFin q))
  blank := ⟨0, none, false, false⟩
  rule := fun _ => M.rule
  quiet := fun _ => rfl
  head := ⟨a, some 0, true, false⟩
  mark := ⟨a, none, false, false⟩
  bits := M.n + M.m + 4
  bit := M.code
  bit_blank := by
    intro k _
    unfold code
    split
    · rfl
    · split
      · rfl
      · split <;> simp
  bit_inj := by
    rintro ⟨s, h, o, f⟩ ⟨s', h', o', f'⟩ H
    have h0 := H 0 (by omega)
    have h1 := H 1 (by omega)
    simp only [code, if_true, if_false, Nat.one_ne_zero, reduceIte] at h0 h1
    have h2 : h = h' := by
      cases h with
      | none =>
        cases h' with
        | none => rfl
        | some q =>
          have := H (2 + q) (by omega)
          rw [code, code, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)] at this
          simp at this
          exact absurd this (by omega)
      | some q =>
        have := H (2 + q) (by omega)
        rw [code, code, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)] at this
        cases h' with
        | none =>
          simp at this
          exact absurd this (by omega)
        | some q' =>
          simp at this
          have : q = q' := Fin.ext (by omega)
          rw [this]
    have h3 : s = s' := by
      apply Fin.ext
      have a1 := H (M.n + 3 + s) (by omega)
      have a2 := H (M.n + 3 + s') (by omega)
      rw [code, code, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)] at a1 a2
      dsimp only at a1 a2
      rw [decide_eq_decide] at a1 a2
      omega
    subst h0 h1 h2 h3
    rfl

/-- The tape described by a cut: `a` on the initial string, blank elsewhere. -/
def seed (M : Machine) (a : Fin (M.m + 1)) (cut : Option Nat) : Int → Fin (M.m + 1) := fun j =>
  if j = 0 ∨ (0 < j ∧ inside cut (j + 1).toNat = true) then a else 0

/-- The automaton follows the machine: symbols, head and origin. -/
theorem auto_run (M : Machine) (a : Fin (M.m + 1)) (cut : Option Nat) (t : Nat) : ∀ j : Int,
    ((M.auto a).run cut t j).sym = (M.config (M.seed a cut) t).tape j ∧
    ((M.auto a).run cut t j).head =
      (if j = (M.config (M.seed a cut) t).pos then some (M.config (M.seed a cut) t).state else none) ∧
    ((M.auto a).run cut t j).origin = decide (j = 0) := by
  induction t with
  | zero =>
    intro j
    unfold Automaton.run config seed
    by_cases h : j = 0
    · simp [h, auto]
    · by_cases h' : 0 < j ∧ inside cut (j + 1).toNat = true
      · simp only [h, if_neg h, if_pos h', false_or]
        simp [auto, h]
      · simp only [h, if_neg h, if_neg h', false_or]
        simp [auto, h]
  | succ t ih =>
    intro j
    rw [Automaton.run, config]
    generalize M.config (M.seed a cut) t = c at ih
    generalize hR : (M.auto a).run cut t = R at ih
    show (M.rule (R (j - 1)) (R j) (R (j + 1))).sym = _ ∧
      (M.rule (R (j - 1)) (R j) (R (j + 1))).head = _ ∧
      (M.rule (R (j - 1)) (R j) (R (j + 1))).origin = _
    have away : ∀ j, j ≠ c.pos → M.act (R j) = (c.tape j, .stay, none) := by
      intro j h
      have := (ih j).2.1
      rw [if_neg h] at this
      unfold act
      rw [this, (ih j).1]
    refine ⟨?_, ?_, (ih j).2.2⟩
    · unfold rule step
      simp only
      by_cases h : j = c.pos
      · have h1 := (ih j).2.1
        rw [if_pos h] at h1
        unfold act
        rw [h1, (ih j).1]
        subst h
        simp only
        cases M.table c.state (c.tape c.pos) with
        | none => rfl
        | some w => obtain ⟨b, d, q⟩ := w; simp
      · rw [away j h]
        cases M.table c.state (c.tape c.pos) with
        | none => rfl
        | some w => obtain ⟨b, d, q⟩ := w; simp [h]
    · have here : M.act (R c.pos) = match M.table c.state (c.tape c.pos) with
          | none => (c.tape c.pos, .stay, some c.state)
          | some (b, d, q) => (b, d, some q) := by
        have h1 := (ih c.pos).2.1
        rw [if_pos rfl] at h1
        unfold act
        rw [h1, (ih c.pos).1]
      unfold rule step arrive
      simp only
      have hl : j - 1 ≠ c.pos ∨ j - 1 = c.pos := by omega
      have hc : j ≠ c.pos ∨ j = c.pos := by omega
      have hr : j + 1 ≠ c.pos ∨ j + 1 = c.pos := by omega
      rcases hl with hl | hl
      · rw [away _ hl]
        rcases hc with hc | hc
        · rw [away _ hc]
          rcases hr with hr | hr
          · rw [away _ hr]
            cases M.table c.state (c.tape c.pos) with
            | none => simp [hc]
            | some w =>
              obtain ⟨b, d, q⟩ := w
              cases d <;> simp [Move.shift] <;>
              first | omega | (split <;> first | rfl | (exfalso; omega))
          · rw [hr, here]
            cases M.table c.state (c.tape c.pos) with
            | none => simp [hc]
            | some w =>
              obtain ⟨b, d, q⟩ := w
              cases d <;> simp [Move.shift] <;>
              first | omega | (split <;> first | rfl | (exfalso; omega))
        · have hr : j + 1 ≠ c.pos := by omega
          rw [away _ hr, hc, here]
          cases M.table c.state (c.tape c.pos) with
          | none => simp
          | some w =>
            obtain ⟨b, d, q⟩ := w
            cases d <;> simp [Move.shift] <;>
              first | omega | (split <;> first | rfl | (exfalso; omega))
      · have hc : j ≠ c.pos := by omega
        have hr : j + 1 ≠ c.pos := by omega
        rw [away _ hc, away _ hr, hl, here]
        cases M.table c.state (c.tape c.pos) with
        | none => simp [hc]
        | some w =>
          obtain ⟨b, d, q⟩ := w
          cases d <;> simp [Move.shift] <;>
              first | omega | (split <;> first | rfl | (exfalso; omega))

theorem halted_iff (M : Machine) (a : Fin (M.m + 1)) (cut : Option Nat) (t : Nat) (j : Int) :
    M.halted ((M.auto a).run cut t j) = true ↔ j = (M.config (M.seed a cut) t).pos ∧
      M.table (M.config (M.seed a cut) t).state
        ((M.config (M.seed a cut) t).tape (M.config (M.seed a cut) t).pos) = none := by
  obtain ⟨h1, h2, _⟩ := M.auto_run a cut t j
  unfold halted
  rw [h2, h1]
  by_cases h : j = (M.config (M.seed a cut) t).pos
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

theorem alarm_step (M : Machine) (a : Fin (M.m + 1)) (cut : Option Nat) (t : Nat) (j : Int) :
    ((M.auto a).run cut (t + 1) j).alarm = true ↔
      ∃ i : Int, (i = j - 1 ∨ i = j ∨ i = j + 1) ∧
        (((M.auto a).run cut t i).alarm = true ∨ M.halted ((M.auto a).run cut t i) = true) := by
  rw [Automaton.run]
  show (M.rule _ _ _).alarm = true ↔ _
  unfold rule
  simp only [Bool.or_eq_true]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨_, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Or.inl h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), Or.inl h⟩
    · exact ⟨_, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Or.inr h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), Or.inr h⟩
  · rintro ⟨i, rfl | rfl | rfl, h | h⟩ <;> simp [h]

theorem halts_of_alarm (M : Machine) (a : Fin (M.m + 1)) (cut : Option Nat) (t : Nat) :
    ∀ j : Int, ((M.auto a).run cut t j).alarm = true → M.Halts (M.seed a cut) := by
  induction t with
  | zero =>
    intro j h
    exfalso
    rw [Automaton.run] at h
    revert h
    split
    · simp [auto]
    · split <;> simp [auto]
  | succ t ih =>
    intro j h
    obtain ⟨i, _, h | h⟩ := (M.alarm_step a cut t j).1 h
    · exact ih i h
    · exact ⟨t, ((M.halted_iff a cut t i).1 h).2⟩

theorem alarm_of_halts (M : Machine) (a : Fin (M.m + 1)) (cut : Option Nat)
    (h : M.Halts (M.seed a cut)) (j : Int) : ∃ t, ((M.auto a).run cut t j).alarm = true := by
  obtain ⟨s, hs⟩ := h
  have spread : ∀ (d : Nat) (j : Int), (j - (M.config (M.seed a cut) s).pos).natAbs ≤ d →
      ((M.auto a).run cut (s + 1 + d) j).alarm = true := by
    intro d
    induction d with
    | zero =>
      intro j hj
      exact (M.alarm_step a cut s j).2
        ⟨j, Or.inr (Or.inl rfl), Or.inr ((M.halted_iff a cut s j).2 ⟨by omega, hs⟩)⟩
    | succ d ih =>
      intro j hj
      refine (M.alarm_step a cut (s + 1 + d) j).2 ?_
      by_cases h0 : (j - (M.config (M.seed a cut) s).pos).natAbs ≤ d
      · exact ⟨j, Or.inr (Or.inl rfl), Or.inl (ih j h0)⟩
      · by_cases h1 : (M.config (M.seed a cut) s).pos < j
        · exact ⟨j - 1, Or.inl rfl, Or.inl (ih _ (by omega))⟩
        · exact ⟨j + 1, Or.inr (Or.inr rfl), Or.inl (ih _ (by omega))⟩
  exact ⟨_, spread _ j (Nat.le_refl _)⟩

theorem seed_empty (M : Machine) (cut : Option Nat) : M.seed 0 cut = M.empty := by
  funext j; unfold seed empty; split <;> rfl

theorem seed_unary (M : Machine) (a : Fin (M.m + 1)) {len : Nat} (h : 0 < len) :
    M.seed a (some (len + 1)) = M.unary a len := by
  funext j
  unfold seed unary inside
  have : (j = 0 ∨ 0 < j ∧ decide ((j + 1).toNat < len + 1) = true) ↔ (0 ≤ j ∧ j < len) := by
    rw [decide_eq_true_eq]; omega
  simp only [this]

theorem code_origin (M : Machine) (c : M.Cell) : M.code c 0 = c.origin := rfl
theorem code_alarm (M : Machine) (c : M.Cell) : M.code c 1 = c.alarm := rfl

theorem code_head (M : Machine) (c : M.Cell) (q : Fin (M.n + 1)) :
    M.code c (2 + q) = decide (c.head = some q) := by
  unfold code
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  cases c.head with
  | none => simp
  | some q' => simp [Fin.ext_iff]

theorem code_sym (M : Machine) (c : M.Cell) (b : Fin (M.m + 1)) (hb : b ≠ 0) :
    M.code c (M.n + 3 + b) = decide (c.sym = b) := by
  have hb' : b.val ≠ 0 := fun h => hb (Fin.ext h)
  unfold code
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left,
    decide_eq_decide, Fin.ext_iff]
  omega

end Machine
end TwoHeap
