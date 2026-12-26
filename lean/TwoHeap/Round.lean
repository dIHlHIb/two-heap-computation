import TwoHeap.Drift
/-!
# One round of the drifting track, in closed form
-/
namespace TwoHeap
namespace Machine

/-- The places of the markers and signals. -/
structure Sh {M : Machine} (s : Int → M.DCell)
    (reg k h1 h2 z a a1 b f s0 s1 t0 t1 u g : Int → Prop) : Prop where
  reg : ∀ x, (s x).sig.reg = true ↔ reg x
  k : ∀ x, (s x).sig.k = true ↔ k x
  h1 : ∀ x, (s x).sig.h1 = true ↔ h1 x
  h2 : ∀ x, (s x).sig.h2 = true ↔ h2 x
  z : ∀ x, (s x).sig.z = true ↔ z x
  a : ∀ x, (s x).sig.a = true ↔ a x
  a1 : ∀ x, (s x).sig.a1 = true ↔ a1 x
  b : ∀ x, (s x).sig.b = true ↔ b x
  f : ∀ x, (s x).sig.f = true ↔ f x
  s0 : ∀ x, (s x).sig.s0 = true ↔ s0 x
  s1 : ∀ x, (s x).sig.s1 = true ↔ s1 x
  t0 : ∀ x, (s x).sig.t0 = true ↔ t0 x
  t1 : ∀ x, (s x).sig.t1 = true ↔ t1 x
  u : ∀ x, (s x).sig.u = true ↔ u x
  g : ∀ x, (s x).sig.g = true ↔ g x

/-- One step of the whole track. -/
def dstep (M : Machine) (q : Fin (M.n + 1)) (s : Int → M.DCell) : Int → M.DCell :=
  fun x => M.drule q (s (x - 1)) (s x) (s (x + 1))

theorem notb (b : Bool) : ((!b) = true) ↔ ¬ (b = true) := by cases b <;> simp

/-- All signals lie between `lo` and `hi`. -/
def Within {M : Machine} (s : Int → M.DCell) (lo hi : Int) : Prop :=
  ∀ x, ¬ (lo ≤ x ∧ x ≤ hi) → Quiet (s x) ∧ (s x).sig.a1 = false

theorem within_of {M : Machine} {s : Int → M.DCell}
    {reg k h1 h2 z a a1 b f s0 s1 t0 t1 u g : Int → Prop}
    (h : Sh s reg k h1 h2 z a a1 b f s0 s1 t0 t1 u g) {lo hi : Int}
    (H : ∀ x, ¬ (lo ≤ x ∧ x ≤ hi) → ¬ h1 x ∧ ¬ h2 x ∧ ¬ z x ∧ ¬ a x ∧ ¬ a1 x ∧ ¬ b x ∧ ¬ f x ∧
      ¬ s0 x ∧ ¬ s1 x ∧ ¬ t0 x ∧ ¬ t1 x ∧ ¬ u x ∧ ¬ g x) : Within s lo hi := by
  intro x hx
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := H x hx
  have c : ∀ {b : Bool} {p : Prop}, (b = true ↔ p) → ¬ p → b = false := by
    intro b p i j; cases b <;> simp_all
  exact ⟨⟨c (h.h1 x) e1, c (h.h2 x) e2, c (h.z x) e3, c (h.a x) e4, c (h.b x) e6, c (h.f x) e7,
    c (h.s0 x) e8, c (h.s1 x) e9, c (h.t0 x) e10, c (h.t1 x) e11, c (h.u x) e12, c (h.g x) e13⟩,
    c (h.a1 x) e5⟩

variable {M : Machine} (C : Nat → Int → M.Cell) (len : Nat) (q : Fin (M.n + 1))

/-- The beginning of round `n`. -/
structure Start (n : Nat) (s : Int → M.DCell) : Prop where
  sh : Sh s (fun x => (n : Int) ≤ x ∧ x < len + 2 * n) (fun x => x = 2 * n) (fun _ => False)
    (fun _ => False) (fun x => x = n) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => False)
  con : ∀ x : Int, (n : Int) ≤ x → (s x).con = C n (x - n)

/-- The signal running right, `v` steps after the beginning of round `n`. `P` is the next place of
the head and `r` says that the next state is `q`. -/
structure Right (n : Nat) (P : Int) (r : Prop) (v : Int) (s : Int → M.DCell) : Prop where
  sh : Sh s (fun x => (n : Int) + 1 ≤ x ∧ (x < len + 2 * n ∨ x < n + v))
    (fun x => (v ≤ n + 1 ∧ x = 2 * n) ∨ (v = n + 2 ∧ x = 2 * n + 1) ∨ (n + 3 ≤ v ∧ x = 2 * n + 2))
    (fun x => v = n + 1 ∧ x = 2 * n) (fun x => v = n + 2 ∧ x = 2 * n + 1)
    (fun _ => False) (fun x => x = n + v) (fun x => x = n + v ∧ v = len + n + 1) (fun _ => False)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => False)
  old : ∀ x : Int, n + v ≤ x → (s x).con = C n (x - n)
  new : ∀ x : Int, (n : Int) + 1 ≤ x → x < n + v → (s x).con = C (n + 1) (x - n - 1)
  p : ∀ x : Int, x = n + v - 1 → (s x).p = C n (x - n)
  pp : ∀ x : Int, x = n + v - 1 → (s x).pp = C n (x - n - 1)
  af : ∀ x : Int, (n : Int) ≤ x → x < n + v → ((s x).sig.af = true ↔ r ∧ P + n + 1 ≤ x)

/-- What stays fixed after the signal has turned. -/
structure Rest (n : Nat) (P : Int) (r : Prop) (s : Int → M.DCell) : Prop where
  con : ∀ x : Int, (n : Int) + 1 ≤ x → (s x).con = C (n + 1) (x - n - 1)
  af : ∀ x : Int, (n : Int) ≤ x → x < len + 2 * n + 2 → ((s x).sig.af = true ↔ r ∧ P + n + 1 ≤ x)

/-- The signal running left, `v` steps after the turn. -/
structure Left (n : Nat) (P : Int) (r : Prop) (v : Int) (s : Int → M.DCell) : Prop where
  sh : Sh s (fun x => (n : Int) + 1 ≤ x ∧ x < len + 2 * n + 2) (fun x => x = 2 * n + 2)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun x => x = len + 2 * n + 1 - v) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
  rest : Rest C len n P r s

/-- The two signals that find cell `P`, `v` steps after the left signal met the marker. -/
structure Seek (n : Nat) (P : Int) (r : Prop) (v : Int) (s : Int → M.DCell) : Prop where
  sh : Sh s (fun x => (n : Int) + 1 ≤ x ∧ x < len + 2 * n + 2) (fun x => x = 2 * n + 2)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False)
    (fun x => x = 2 * n + 2 - v ∧ v ≤ n + 1)
    (fun x => 2 * (2 * n + 2 - x) = v ∧ v ≤ 2 * (n + 1 - P))
    (fun x => 2 * (2 * n + 2 - x) + 1 = v ∧ v ≤ 2 * (n + 1 - P))
    (fun x => n + 1 < v ∧ 2 * (n + 1 - x) = v - (n + 1))
    (fun x => n + 1 < v ∧ 2 * (n + 1 - x) + 1 = v - (n + 1))
    (fun x => 2 * (n + 1 - P) < v ∧ x = P + n + 1 - (v - 2 * (n + 1 - P)))
    (fun _ => False)
  rest : Rest C len n P r s

/-- The signal returning to the left end, `v` steps after the meeting. -/
structure Back (n : Nat) (P : Int) (r : Prop) (v : Int) (s : Int → M.DCell) : Prop where
  sh : Sh s (fun x => (n : Int) + 1 ≤ x ∧ x < len + 2 * n + 2) (fun x => x = 2 * n + 2)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => False) (fun _ => False) (fun x => x = P + v)
  rest : Rest C len n P r s

/-- Facts about the configurations used below. -/
structure Conf (C : Nat → Int → M.Cell) (len : Nat) (q : Fin (M.n + 1)) (n : Nat) (P : Int) (r : Prop) : Prop where
  step : ∀ i, C (n + 1) i = M.rule' (C n (i - 1)) (C n i) (C n (i + 1))
  left : ∀ i < 0, C n i = M.nil
  rep : ∀ i, rep q (C (n + 1) i) = true ↔ i = P ∧ r
  pos : 0 ≤ P
  right : ∀ m, n ≤ m → ∀ i, (len : Int) + m ≤ i → C m i = M.nil

variable {C len q}
variable {n : Nat} {P : Int} {r : Prop} {s : Int → M.DCell}

open Lean.Parser.Tactic in
/-- Unfold one step of a marker or signal and insert the closed forms. -/
macro "sig_step" h:term : tactic => `(tactic| simp only [dstep, drule, Bool.or_eq_true,
  Bool.and_eq_true, notb, ($h).reg, ($h).k, ($h).h1, ($h).h2, ($h).z, ($h).a, ($h).a1, ($h).b,
  ($h).f, ($h).s0, ($h).s1, ($h).t0, ($h).t1, ($h).u, ($h).g, and_false, false_and, or_false,
  false_or, not_false_eq_true, and_true, true_and, not_true_eq_false, false_iff, iff_false])

theorem start_step (H : Conf C len q n P r) (hl : 0 < len) (h : Start C len n s) :
    Right C len n P r 1 (dstep M q s) := by
  have hp := H.pos
  have na : ∀ x, (s x).sig.a = false := fun x => by
    have := h.sh.a x; cases e : (s x).sig.a <;> simp_all
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (intro x; sig_step h.sh <;> omega)
  · intro x hx
    simp only [dstep, drule, na, Bool.false_eq_true, if_false]
    exact h.con x (by omega)
  · intro x hx
    have hz := (h.sh.z x).2 (by omega)
    simp only [dstep, drule, na, hz, Bool.or_true, if_true]
    exact h.con x (by omega)
  · intro x hx
    have hz := (h.sh.z x).2 (by omega)
    simp only [dstep, drule, na, hz, Bool.false_eq_true, if_false, if_true]
    exact (H.left _ (by omega)).symm
  · intro x h1 h2
    have hz := (h.sh.z x).2 (by omega)
    simp only [dstep, drule, na, hz, Bool.false_eq_true, if_false, if_true, false_iff]
    omega

theorem b_false {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all

theorem right_step (H : Conf C len q n P r) {v : Int} (hv : 1 ≤ v) (hv' : v ≤ len + n)
    (h : Right C len n P r v s) : Right C len n P r (v + 1) (dstep M q s) := by
  have hp := H.pos
  have key : ∀ x : Int, x = n + v →
      M.rule' (s (x - 1)).pp (s (x - 1)).p (s x).con = C (n + 1) (x - n - 1) := by
    intro x hx
    rw [h.pp _ (by omega), h.p _ (by omega), h.old _ (by omega), H.step]
    congr 2 <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (intro x; sig_step h.sh <;> omega)
  · intro x hx
    have ha := b_false (mt (h.sh.a x).1 (by omega))
    simp only [dstep, drule, ha, Bool.false_eq_true, if_false]
    exact h.old x (by omega)
  · intro x h1 h2
    by_cases hx : x = n + v
    · have ha := (h.sh.a x).2 hx
      simp only [dstep, drule, ha, if_true]
      exact key x hx
    · have ha := b_false (mt (h.sh.a x).1 (by omega))
      simp only [dstep, drule, ha, Bool.false_eq_true, if_false]
      exact h.new x h1 (by omega)
  · intro x hx
    have ha := (h.sh.a x).2 (by omega)
    simp only [dstep, drule, ha, Bool.true_or, if_true]
    exact h.old x (by omega)
  · intro x hx
    have ha := (h.sh.a x).2 (by omega)
    simp only [dstep, drule, ha, if_true]
    rw [h.p _ (by omega)]
    congr 1; omega
  · intro x h1 h2
    by_cases hx : x = n + v
    · have ha := (h.sh.a x).2 hx
      simp only [dstep, drule, ha, if_true]
      rw [key x hx, Bool.or_eq_true, H.rep, h.af (x - 1) (by omega) (by omega)]
      by_cases hr : r
      · simp only [hr, true_and, and_true]; omega
      · simp only [hr, false_and, and_false, or_self]
    · have ha := b_false (mt (h.sh.a x).1 (by omega))
      have hz := b_false (h.sh.z x).1
      simp only [dstep, drule, ha, hz, Bool.false_eq_true, if_false]
      exact h.af x h1 (by omega)

theorem right_end (H : Conf C len q n P r) (hl : 0 < len) (h : Right C len n P r (len + n + 1) s) :
    Left C len n P r 0 (dstep M q s) := by
  have hp := H.pos
  have key : ∀ x : Int, x = n + (len + n + 1) →
      M.rule' (s (x - 1)).pp (s (x - 1)).p (s x).con = C (n + 1) (x - n - 1) := by
    intro x hx
    rw [h.pp _ (by omega), h.p _ (by omega), h.old _ (by omega), H.step]
    congr 2 <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try (intro x; sig_step h.sh <;> omega)
  · intro x h1
    by_cases hx : x = n + (len + n + 1)
    · have ha := (h.sh.a x).2 hx
      simp only [dstep, drule, ha, if_true]
      exact key x hx
    · have ha := b_false (mt (h.sh.a x).1 (by omega))
      simp only [dstep, drule, ha, Bool.false_eq_true, if_false]
      by_cases h2 : x < n + (len + n + 1)
      · exact h.new x h1 h2
      · rw [h.old x (by omega), H.right n (Nat.le_refl _) _ (by omega),
          H.right (n + 1) (by omega) _ (by omega)]
  · intro x h1 h2
    by_cases hx : x = n + (len + n + 1)
    · have ha := (h.sh.a x).2 hx
      simp only [dstep, drule, ha, if_true]
      rw [key x hx, Bool.or_eq_true, H.rep, h.af (x - 1) (by omega) (by omega)]
      by_cases hr : r
      · simp only [hr, true_and, and_true]; omega
      · simp only [hr, false_and, and_false, or_self]
    · have ha := b_false (mt (h.sh.a x).1 (by omega))
      have hz := b_false (h.sh.z x).1
      simp only [dstep, drule, ha, hz, Bool.false_eq_true, if_false]
      exact h.af x h1 (by omega)

/-- Without the signals `z` and `a` the contents rest. -/
theorem rest_step (ha : ∀ x, (s x).sig.a = true ↔ False) (hz : ∀ x, (s x).sig.z = true ↔ False)
    (h : Rest C len n P r s) : Rest C len n P r (dstep M q s) := by
  constructor
  · intro x hx
    simp only [dstep, drule, b_false (ha x).1, Bool.false_eq_true, if_false]
    exact h.con x hx
  · intro x h1 h2
    simp only [dstep, drule, b_false (ha x).1, b_false (hz x).1, Bool.false_eq_true, if_false]
    exact h.af x h1 h2

theorem Rest.af' (h : Rest C len n P r s) (x : Int) :
    x < n ∨ len + 2 * n + 2 ≤ x ∨ ((s x).sig.af = true ↔ r ∧ P + n + 1 ≤ x) := by
  by_cases h1 : (n : Int) ≤ x
  · by_cases h2 : x < len + 2 * n + 2
    · exact Or.inr (Or.inr (h.af x h1 h2))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

theorem Rest.rep' (H : Conf C len q n P r) (h : Rest C len n P r s) (x : Int) :
    x < n + 1 ∨ (rep q (s x).con = true ↔ x - n - 1 = P ∧ r) := by
  by_cases h1 : (n : Int) + 1 ≤ x
  · right; rw [h.con x h1, H.rep]
  · left; omega

/-- Closes a goal about a marker or signal that also reads the flag or the report. -/
macro "sig_read" h:term ", " hr:term ", " H:term : tactic => `(tactic| (
  intro x
  have a0 := ($hr).af' x
  have a1 := ($hr).af' (x - 1)
  have r0 := ($hr).rep' $H x
  have r1 := ($hr).rep' $H (x + 1)
  sig_step $h
  (by_cases e0 : (s x).sig.af = true <;> by_cases e1 : (s (x - 1)).sig.af = true <;>
      by_cases e2 : rep q (s x).con = true <;> by_cases e3 : rep q (s (x + 1)).con = true <;>
      by_cases hr : r <;>
      simp only [e0, e1, e2, e3, hr, true_iff, false_iff, true_and, false_and, and_true, and_false,
        not_true_eq_false, not_false_eq_true, or_false, false_or, Bool.false_eq_true, or_true, true_or] at * <;>
      omega)))

set_option maxHeartbeats 1000000 in
theorem left_step (H : Conf C len q n P r) {v : Int} (hv : 0 ≤ v) (hv' : v < len + n)
    (hE : v + 1 < len ∨ ¬ (r ∧ P ≤ n)) (h : Left C len n P r v s) :
    Left C len n P r (v + 1) (dstep M q s) := by
  have hp := H.pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rest_step h.sh.a h.sh.z h.rest⟩
  all_goals first
    | (intro x; sig_step h.sh <;> omega)
    | sig_read h.sh, h.rest, H

theorem left_end (H : Conf C len q n P r) {v : Int} (hv : v = len + n)
    (h : Left C len n P r v s) : Start C len (n + 1) (dstep M q s) := by
  have hp := H.pos
  have hR := rest_step (q := q) h.sh.a h.sh.z h.rest
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  case refine_16 => rw [hR.con x (by omega)]; congr 1; omega
  all_goals first
    | (intro x; sig_step h.sh <;> omega)
    | sig_read h.sh, h.rest, H

set_option maxHeartbeats 1000000 in
theorem seek_start (H : Conf C len q n P r) {v : Int} (hv : v + 1 = len) (hr : r) (hP : P ≤ n)
    (h : Left C len n P r v s) : Seek C len n P r 1 (dstep M q s) := by
  have hp := H.pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rest_step h.sh.a h.sh.z h.rest⟩
  all_goals first
    | (intro x; sig_step h.sh <;> omega)
    | sig_read h.sh, h.rest, H

set_option maxHeartbeats 2000000 in
theorem seek_step (H : Conf C len q n P r) {v : Int} (hv : 1 ≤ v) (hr : r)
    (hv' : v < 3 * (n + 1) - 2 * P) (h : Seek C len n P r v s) :
    Seek C len n P r (v + 1) (dstep M q s) := by
  have hp := H.pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rest_step h.sh.a h.sh.z h.rest⟩
  all_goals first
    | (intro x; sig_step h.sh <;> omega)
    | sig_read h.sh, h.rest, H

set_option maxHeartbeats 2000000 in
theorem seek_end (H : Conf C len q n P r) {v : Int} (hP : P ≤ n)
    (hv : v = 3 * (n + 1) - 2 * P) (h : Seek C len n P r v s) :
    Back C len n P r 1 (dstep M q s) := by
  have hp := H.pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rest_step h.sh.a h.sh.z h.rest⟩
  all_goals first
    | (intro x; sig_step h.sh <;> omega)
    | sig_read h.sh, h.rest, H

theorem back_step (H : Conf C len q n P r) {v : Int} (hv' : P + v < n + 1)
    (h : Back C len n P r v s) : Back C len n P r (v + 1) (dstep M q s) := by
  have hp := H.pos
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rest_step h.sh.a h.sh.z h.rest⟩
  all_goals (intro x; sig_step h.sh <;> omega)

theorem back_end (hl : 0 < len) {v : Int} (hv : P + v = n + 1)
    (h : Back C len n P r v s) : Start C len (n + 1) (dstep M q s) := by
  have hR := rest_step (q := q) h.sh.a h.sh.z h.rest
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  case refine_16 => rw [hR.con x (by omega)]; congr 1; omega
  all_goals (intro x; sig_step h.sh <;> omega)

/-- What one round does. -/
structure RoundOf (C : Nat → Int → M.Cell) (len : Nat) (n : Nat) (P : Int) (r : Prop)
    (st : Nat → Int → M.DCell) (t t' : Nat) : Prop where
  long : t + n + 1 ≤ t'
  next : Start C len (n + 1) (st t')
  within : ∀ i, t ≤ i → i < t' → ∀ m : Int, m ≤ n → (r → P ≤ n → m ≤ P) →
    Within (st i) m (len + 2 * n + 1)
  early : ∀ i, t ≤ i → i ≤ t + n → ∀ x, (st i x).sig.t0 = false
  hit : r → P ≤ n → ∃ i, t ≤ i ∧ i < t' ∧ (st i P).sig.t0 = true

theorem round (H : Conf C len q n P r) (hl : 0 < len) (st : Nat → Int → M.DCell)
    (hst : ∀ t, st (t + 1) = dstep M q (st t)) (t : Nat) (h : Start C len n (st t)) :
    ∃ t', RoundOf C len n P r st t t' := by
  have hp := H.pos
  have right : ∀ v : Nat, v ≤ len + n → Right C len n P r (v + 1 : Nat) (st (t + v + 1)) := by
    intro v
    induction v with
    | zero => intro _; rw [hst]; exact start_step H hl h
    | succ v ih =>
      intro hv
      rw [hst]
      exact right_step H (by omega) (by omega) (ih (by omega))
  have left0 : Left C len n P r (0 : Nat) (st (t + len + n + 2)) := by
    have := right (len + n) (Nat.le_refl _)
    rw [show t + len + n + 2 = t + (len + n) + 1 + 1 by omega, hst]
    exact right_end H hl (by
      have e : ((len + n + 1 : Nat) : Int) = len + n + 1 := by omega
      rwa [e] at this)
  have wS : ∀ m : Int, m ≤ n → Within (st t) m (len + 2 * n + 1) := fun m hm =>
    within_of h.sh (by intro x hx; simp only [not_false_eq_true, true_and, and_true]; omega)
  have wR : ∀ {i v} (m : Int), Right C len n P r v (st i) → m ≤ n → 1 ≤ v → v ≤ len + n + 1 →
      Within (st i) m (len + 2 * n + 1) := fun m hR hm h1 h2 =>
    within_of hR.sh (by intro x hx; simp only [not_false_eq_true, true_and, and_true]; omega)
  have wL : ∀ {i v} (m : Int), Left C len n P r v (st i) → m ≤ n → 0 ≤ v → v ≤ len + n →
      Within (st i) m (len + 2 * n + 1) := fun m hR hm h1 h2 =>
    within_of hR.sh (by intro x hx; simp only [not_false_eq_true, true_and, and_true]; omega)
  have early : ∀ i, t ≤ i → i ≤ t + n → ∀ x, (st i x).sig.t0 = false := by
    intro i h1 h2 x
    by_cases h3 : i = t
    · subst h3; exact b_false (h.sh.t0 x).1
    · obtain ⟨v, rfl⟩ : ∃ v, i = t + v + 1 := ⟨i - t - 1, by omega⟩
      exact b_false ((right v (by omega)).sh.t0 x).1
  by_cases hE : r ∧ P ≤ n
  · obtain ⟨hr, hP⟩ := hE
    obtain ⟨j, rfl⟩ : ∃ j : Nat, P = j := ⟨P.toNat, by omega⟩
    have left : ∀ v : Nat, v + 1 ≤ len → Left C len n j r v (st (t + len + n + 2 + v)) := by
      intro v
      induction v with
      | zero => intro _; exact left0
      | succ v ih =>
        intro hv
        rw [← Nat.add_assoc, hst]
        have := left_step H (v := v) (by omega) (by omega) (Or.inl (by omega)) (ih (by omega))
        exact_mod_cast this
    have seek : ∀ v : Nat, v + 1 ≤ 3 * (n + 1) - 2 * j →
        Seek C len n j r (v + 1 : Nat) (st (t + 2 * len + n + 2 + v)) := by
      intro v
      induction v with
      | zero =>
        intro _
        have := left (len - 1) (by omega)
        rw [show t + 2 * len + n + 2 + 0 = t + len + n + 2 + (len - 1) + 1 by omega, hst]
        exact seek_start H (by omega) hr hP this
      | succ v ih =>
        intro hv
        rw [← Nat.add_assoc, hst]
        have := seek_step H (v := (v + 1 : Nat)) (by omega) hr (by omega) (ih (by omega))
        exact_mod_cast this
    have back : ∀ v : Nat, v + 1 ≤ n + 1 - j →
        Back C len n j r (v + 1 : Nat) (st (t + 2 * len + 4 * n + 5 - 2 * j + v)) := by
      intro v
      induction v with
      | zero =>
        intro _
        have := seek (3 * (n + 1) - 2 * j - 1) (by omega)
        rw [show t + 2 * len + 4 * n + 5 - 2 * j + 0 =
          t + 2 * len + n + 2 + (3 * (n + 1) - 2 * j - 1) + 1 by omega, hst]
        exact seek_end H hP (by omega) this
      | succ v ih =>
        intro hv
        rw [← Nat.add_assoc, hst]
        have := back_step H (v := (v + 1 : Nat)) (by omega) (ih (by omega))
        exact_mod_cast this
    refine ⟨t + 2 * len + 5 * n + 6 - 3 * j, by omega, ?_, ?_, early, fun _ _ =>
      ⟨t + 2 * len + 4 * n + 4 - 2 * j, by omega, by omega, ?_⟩⟩
    · have := back (n - j) (by omega)
      rw [show t + 2 * len + 5 * n + 6 - 3 * j =
        t + 2 * len + 4 * n + 5 - 2 * j + (n - j) + 1 by omega, hst]
      exact back_end hl (v := (n - j + 1 : Nat)) (by omega) this
    · intro i h1 h2 m hm hm'
      have hm' := hm' hr hP
      by_cases c0 : i = t
      · subst c0; exact wS m hm
      by_cases c1 : i ≤ t + len + n + 1
      · obtain ⟨v, rfl⟩ : ∃ v, i = t + v + 1 := ⟨i - t - 1, by omega⟩
        exact wR m (right v (by omega)) hm (by omega) (by omega)
      by_cases c2 : i ≤ t + 2 * len + n + 1
      · obtain ⟨v, rfl⟩ : ∃ v, i = t + len + n + 2 + v := ⟨i - (t + len + n + 2), by omega⟩
        exact wL m (left v (by omega)) hm (by omega) (by omega)
      by_cases c3 : i ≤ t + 2 * len + 4 * n + 4 - 2 * j
      · obtain ⟨v, rfl⟩ : ∃ v, i = t + 2 * len + n + 2 + v :=
          ⟨i - (t + 2 * len + n + 2), by omega⟩
        exact within_of (seek v (by omega)).sh (by
          intro x hx; simp only [not_false_eq_true, true_and, and_true]; omega)
      · obtain ⟨v, rfl⟩ : ∃ v, i = t + 2 * len + 4 * n + 5 - 2 * j + v :=
          ⟨i - (t + 2 * len + 4 * n + 5 - 2 * j), by omega⟩
        exact within_of (back v (by omega)).sh (by
          intro x hx; simp only [not_false_eq_true, true_and, and_true]; omega)
    · have := seek (3 * (n + 1) - 2 * j - 1) (by omega)
      rw [show t + 2 * len + 4 * n + 4 - 2 * j =
        t + 2 * len + n + 2 + (3 * (n + 1) - 2 * j - 1) by omega]
      exact (this.sh.t0 j).2 (by omega)
  · have left : ∀ v : Nat, v ≤ len + n → Left C len n P r v (st (t + len + n + 2 + v)) := by
      intro v
      induction v with
      | zero => intro _; exact left0
      | succ v ih =>
        intro hv
        rw [← Nat.add_assoc, hst]
        have := left_step H (v := v) (by omega) (by omega) (Or.inr hE) (ih (by omega))
        exact_mod_cast this
    refine ⟨t + 2 * len + 2 * n + 3, by omega, ?_, ?_, early, fun h1 h2 => absurd ⟨h1, h2⟩ hE⟩
    · have := left (len + n) (Nat.le_refl _)
      rw [show t + 2 * len + 2 * n + 3 = t + len + n + 2 + (len + n) + 1 by omega, hst]
      exact left_end H (by omega) this
    · intro i h1 h2 m hm _
      by_cases c0 : i = t
      · subst c0; exact wS m hm
      by_cases c1 : i ≤ t + len + n + 1
      · obtain ⟨v, rfl⟩ : ∃ v, i = t + v + 1 := ⟨i - t - 1, by omega⟩
        exact wR m (right v (by omega)) hm (by omega) (by omega)
      · obtain ⟨v, rfl⟩ : ∃ v, i = t + len + n + 2 + v := ⟨i - (t + len + n + 2), by omega⟩
        exact wL m (left v (by omega)) hm (by omega) (by omega)

end Machine
end TwoHeap
