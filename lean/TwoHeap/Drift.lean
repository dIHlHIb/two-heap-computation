import TwoHeap.Product
/-!
# A track that settles exactly if every column is reported finitely often (for Lemma 7)

The configurations of a machine are recomputed round by round in a frame that moves one cell to the
right in each round. In round `n` the frame starts at cell `n`, a marker stands at cell `2 n`, and
the frame ends at cell `len + 2 n`. A signal runs to the right end and back, computing the next
configuration on its way. If the head is found in the state `q` on machine cell `j ≤ n`, two signals
of different speeds meet exactly on the absolute cell `j`, without touching any cell left of it.
-/
namespace TwoHeap
namespace Machine

/-- Markers and signals in a cell. -/
structure Sig where
  reg : Bool
  k : Bool
  h1 : Bool
  h2 : Bool
  af : Bool
  z : Bool
  a : Bool
  a1 : Bool
  b : Bool
  f : Bool
  s0 : Bool
  s1 : Bool
  t0 : Bool
  t1 : Bool
  u : Bool
  g : Bool
  deriving DecidableEq

/-- A cell of the track: markers and signals, the current machine cell, and two stored ones. -/
structure DCell (M : Machine) where
  sig : Sig
  con : M.Cell
  p : M.Cell
  pp : M.Cell
  deriving DecidableEq

variable (M : Machine)

def nil : M.Cell := ⟨0, none, false, false⟩
def noSig : Sig := ⟨false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false⟩
def dblank : M.DCell := ⟨noSig, M.nil, M.nil, M.nil⟩

/-- Forget the alarm. -/
def strip {M : Machine} (c : M.Cell) : M.Cell := { c with alarm := false }

/-- The machine rule without the alarm. -/
def rule' (l c r : M.Cell) : M.Cell := strip (M.rule l c r)

/-- The head is here in state `q`. -/
def rep {M : Machine} (q : Fin (M.n + 1)) (c : M.Cell) : Bool := decide (c.head = some q)

/-- The local rule. -/
def drule (q : Fin (M.n + 1)) (l c r : M.DCell) : M.DCell where
  sig :=
    { reg := (c.sig.reg && !c.sig.z) || c.sig.a
      k := (c.sig.k && !c.sig.h1 && !c.sig.h2) || (l.sig.k && (l.sig.h1 || l.sig.h2))
      h1 := c.sig.k && (c.sig.a || c.sig.z)
      h2 := l.sig.k && l.sig.h1
      af := if c.sig.a then l.sig.af || rep q (M.rule' l.pp l.p c.con)
        else if c.sig.z then false else c.sig.af
      z := (c.sig.b && !l.sig.reg) || (c.sig.g && c.sig.reg)
      a := l.sig.z || (l.sig.a && !l.sig.a1)
      a1 := l.sig.a && !l.sig.a1 && !l.sig.reg
      b := (c.sig.a && c.sig.a1) || (r.sig.b && c.sig.reg && !(r.sig.k && c.sig.af))
      f := (r.sig.b && r.sig.k && c.sig.af) || (r.sig.f && c.sig.reg)
      s0 := r.sig.s1
      s1 := (c.sig.b && c.sig.k && l.sig.af) || (c.sig.s0 && !rep q c.con)
      t0 := r.sig.t1
      t1 := (c.sig.f && !l.sig.reg) || (c.sig.t0 && !c.sig.u)
      u := (r.sig.s0 && rep q r.con) || (r.sig.u && !r.sig.t0)
      g := (l.sig.u && l.sig.t0) || (l.sig.g && !l.sig.reg) }
  con := if c.sig.a then M.rule' l.pp l.p c.con else c.con
  p := if c.sig.a || c.sig.z then c.con else c.p
  pp := if c.sig.a then l.p else if c.sig.z then M.nil else c.pp

/-- No moving signal in the cell. -/
def Quiet {M : Machine} (c : M.DCell) : Prop :=
  c.sig.h1 = false ∧ c.sig.h2 = false ∧ c.sig.z = false ∧ c.sig.a = false ∧ c.sig.b = false ∧
  c.sig.f = false ∧ c.sig.s0 = false ∧ c.sig.s1 = false ∧ c.sig.t0 = false ∧ c.sig.t1 = false ∧
  c.sig.u = false ∧ c.sig.g = false

/-- Away from signals nothing changes, provided the cell has no stray end marker. -/
theorem drule_still (q : Fin (M.n + 1)) {l c r : M.DCell} (hl : Quiet l) (hc : Quiet c)
    (hr : Quiet r) (h1 : c.sig.a1 = false) : M.drule q l c r = c := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hc
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hr
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩ := c
  simp only at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 h1
  simp only [drule, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, c1, c2, c3, c4, c5, c6, c7,
    c8, c9, c10, c11, c12, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, h1,
    Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.and_true,
    Bool.false_eq_true, if_false]

/-! ### The configurations -/

/-- Cell `i` of the configuration at time `n`, without the alarm. -/
def conf (a : Fin (M.m + 1)) (cut : Option Nat) (n : Nat) (i : Int) : M.Cell :=
  strip ((M.auto a).run cut n i)

theorem conf_step (a : Fin (M.m + 1)) (cut : Option Nat) (n : Nat) (i : Int) :
    M.conf a cut (n + 1) i =
      M.rule' (M.conf a cut n (i - 1)) (M.conf a cut n i) (M.conf a cut n (i + 1)) := by
  unfold conf
  rw [Automaton.run]
  rfl

theorem rep_conf (a : Fin (M.m + 1)) (cut : Option Nat) (q : Fin (M.n + 1)) (n : Nat) (i : Int) :
    rep q (M.conf a cut n i) = true ↔ i = (M.config (M.seed a cut) n).pos ∧
      (M.config (M.seed a cut) n).state = q := by
  unfold rep conf strip
  rw [decide_eq_true_eq]
  show ((M.auto a).run cut n i).head = some q ↔ _
  rw [(M.auto_run a cut n i).2.1]
  by_cases h : i = (M.config (M.seed a cut) n).pos
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

/-- The tape of a machine whose head never goes left of the origin. -/
theorem tape_left (a : Fin (M.m + 1)) (cut : Option Nat)
    (h : ∀ t, 0 ≤ (M.config (M.seed a cut) t).pos) (n : Nat) :
    ∀ i : Int, i < 0 → (M.config (M.seed a cut) n).tape i = 0 := by
  induction n with
  | zero => intro i hi; show M.seed a cut i = 0; unfold seed; rw [if_neg (by omega)]
  | succ n ih =>
    intro i hi
    have hn := h n
    rw [config, step]
    split
    · exact ih i hi
    · simp only
      rw [if_neg (by omega)]
      exact ih i hi

theorem tape_right (a : Fin (M.m + 1)) {len : Nat} (hl : 0 < len) (n : Nat) :
    (M.config (M.seed a (some (len + 1))) n).pos ≤ n ∧
    ∀ i : Int, (len : Int) + n ≤ i → (M.config (M.seed a (some (len + 1))) n).tape i = 0 := by
  induction n with
  | zero =>
    refine ⟨Int.le_refl _, fun i hi => ?_⟩
    show M.seed a _ i = 0
    rw [M.seed_unary a hl]; unfold unary; rw [if_neg (by omega)]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [config, step]
    split
    · exact ⟨by omega, fun i hi => h2 i (by omega)⟩
    · next b d s _ =>
      simp only
      refine ⟨by cases d <;> simp only [Move.shift] <;> omega, fun i hi => ?_⟩
      rw [if_neg (by omega)]
      exact h2 i (by omega)

theorem conf_eq (a : Fin (M.m + 1)) (cut : Option Nat) (n : Nat) (i : Int) :
    M.conf a cut n i = ⟨(M.config (M.seed a cut) n).tape i,
      if i = (M.config (M.seed a cut) n).pos then some (M.config (M.seed a cut) n).state else none,
      decide (i = 0), false⟩ := by
  obtain ⟨h1, h2, h3⟩ := M.auto_run a cut n i
  unfold conf strip
  rw [h1, h2, h3]

theorem conf_left (a : Fin (M.m + 1)) (cut : Option Nat)
    (h : ∀ t, 0 ≤ (M.config (M.seed a cut) t).pos) (n : Nat) (i : Int) (hi : i < 0) :
    M.conf a cut n i = M.nil := by
  have := h n
  rw [conf_eq, M.tape_left a cut h n i hi, if_neg (by omega)]
  unfold nil
  congr 1
  simp only [decide_eq_false_iff_not]; omega

theorem conf_right (a : Fin (M.m + 1)) {len : Nat} (hl : 0 < len) (n : Nat) (i : Int)
    (hi : (len : Int) + n ≤ i) : M.conf a (some (len + 1)) n i = M.nil := by
  obtain ⟨h1, h2⟩ := M.tape_right a hl n
  rw [conf_eq, h2 i hi, if_neg (by omega)]
  unfold nil
  congr 1
  simp only [decide_eq_false_iff_not]; omega

end Machine
end TwoHeap
