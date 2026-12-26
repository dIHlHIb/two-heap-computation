import TwoHeap.Simulation
/-!
# Eventual periodicity on lines (Section 8)
-/
namespace TwoHeap

/-- `f` is eventually periodic. -/
def EP {α : Type} (f : Nat → α) : Prop := ∃ N T : Nat, 0 < T ∧ ∀ n, N ≤ n → f (n + T) = f n

/-- The outcomes on equal heaps are eventually periodic. -/
def DiagonalPeriodic (S : Game) : Prop := EP fun n => losing S n n

/-- The outcomes are eventually periodic on every line with positive rational slope, sampled as
`(x + a n, y + b n)`. Start and period may depend on the line. -/
def LinesPeriodic (S : Game) : Prop :=
  ∀ x y a b : Nat, 0 < a → 0 < b → EP fun n => losing S (x + a * n) (y + b * n)

namespace EP
variable {α β γ : Type}

theorem iter {f : Nat → α} {N T : Nat} (h : ∀ n, N ≤ n → f (n + T) = f n) (k : Nat) :
    ∀ n, N ≤ n → f (n + T * k) = f n := by
  induction k with
  | zero => intro n _; rfl
  | succ k ih =>
    intro n hn
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih n hn]

theorem const (c : α) : EP fun _ => c := ⟨0, 1, by omega, fun _ _ => rfl⟩

theorem map {f : Nat → α} (h : EP f) (F : α → β) : EP fun n => F (f n) := by
  obtain ⟨N, T, hT, h⟩ := h
  exact ⟨N, T, hT, fun n hn => by simp only [h n hn]⟩

theorem pair {f : Nat → α} {g : Nat → β} (hf : EP f) (hg : EP g) : EP fun n => (f n, g n) := by
  obtain ⟨N, T, hT, hf⟩ := hf
  obtain ⟨M, U, hU, hg⟩ := hg
  refine ⟨N + M, T * U, Nat.mul_pos hT hU, fun n hn => ?_⟩
  simp only
  rw [iter hf U n (by omega), Nat.mul_comm, iter hg T n (by omega)]

/-- Only the tail matters. -/
theorem of_tail {f g : Nat → α} (m : Nat) (h : ∀ n, f (n + m) = g n) (hg : EP g) : EP f := by
  obtain ⟨N, T, hT, hg⟩ := hg
  refine ⟨N + m, T, hT, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + m := ⟨n - m, by omega⟩
  have e : n + m + T = n + T + m := by omega
  rw [e, h, h, hg n (by omega)]

/-- Arithmetic subsequences. -/
theorem sample {f : Nat → α} (h : EP f) (c d : Nat) : EP fun n => f (c + d * n) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_mul]; exact const _
  obtain ⟨N, T, hT, h⟩ := h
  refine ⟨N, T, hT, fun n hn => ?_⟩
  have e : c + d * (n + T) = c + d * n + T * d := by rw [Nat.mul_add, Nat.mul_comm d T]; omega
  have : 1 * n ≤ d * n := Nat.mul_le_mul_right _ hd
  simp only
  rw [e, iter h d _ (by omega)]

theorem common {f : Nat → Nat → α} (K : Nat) (h : ∀ r, r < K → EP (f r)) :
    ∃ N T, 0 < T ∧ ∀ r, r < K → ∀ n, N ≤ n → f r (n + T) = f r n := by
  induction K with
  | zero => exact ⟨0, 1, by omega, fun r hr => by omega⟩
  | succ K ih =>
    obtain ⟨N, T, hT, h1⟩ := ih fun r hr => h r (by omega)
    obtain ⟨M, U, hU, h2⟩ := h K (by omega)
    refine ⟨N + M, T * U, Nat.mul_pos hT hU, fun r hr n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact iter (h1 r hr) U n (by omega)
    · rw [Nat.mul_comm]; exact iter h2 T n (by omega)

/-- Interleaving residue classes. -/
theorem interleave {f : Nat → α} {K : Nat} (hK : 0 < K)
    (h : ∀ r, r < K → EP fun m => f (r + K * m)) : EP f := by
  obtain ⟨N, T, hT, h⟩ := common (f := fun r m => f (r + K * m)) K h
  refine ⟨K * N, K * T, Nat.mul_pos hK hT, fun n hn => ?_⟩
  have := h (n % K) (Nat.mod_lt _ hK) (n / K) ((Nat.le_div_iff_mul_le hK).2 (by rwa [Nat.mul_comm]))
  simp only at this
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div] at this
  exact this

end EP

namespace Automaton
open Gate

/-- On the input cut at `e` the nonblank cells stay within a distance from the origin that grows
slower than the time. -/
def Sublinear (A : Automaton) (e : Nat) : Prop :=
  ∀ h : Nat, ∃ t₀ : Nat, ∀ t, t₀ ≤ t → ∀ j : Int, A.run (some e) t j ≠ A.blank → h * j.natAbs < t

theorem run_right (A : Automaton) (e t : Nat) :
    ∀ j : Int, (e : Int) + t < j → A.run (some e) t j = A.blank := by
  induction t with
  | zero =>
    intro j hj
    unfold run
    rw [if_neg (by omega), if_neg]
    rintro ⟨_, h⟩
    simp only [inside, decide_eq_true_eq] at h
    omega
  | succ t ih =>
    intro j hj
    unfold run
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), A.quiet]

/-- The state along a line in space and time. -/
theorem cell_line (A : Automaton) {e : Nat} (hs : A.Sublinear e)
    (hp : ∀ j : Int, EP fun t => A.run (some e) t j) (t₀ B : Nat) (j₀ C : Int)
    (hBC : B = 0 → 0 < C) : EP fun n : Nat => A.run (some e) (t₀ + B * n) (j₀ + C * n) := by
  have big : ∀ n : Nat, C ≠ 0 → n ≤ (j₀ + C * n).natAbs + j₀.natAbs := by
    intro n hC
    have h1 : (C * n).natAbs = C.natAbs * n := by rw [Int.natAbs_mul]; simp
    have h2 : 1 * n ≤ C.natAbs * n := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hC : C = 0
  · subst hC
    simp only [Int.zero_mul, Int.add_zero]
    exact (hp j₀).sample t₀ B
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · refine EP.of_tail (g := fun _ => A.blank) (e + t₀ + j₀.natAbs + 1) (fun n => ?_) (EP.const _)
    simp only [Nat.zero_mul, Nat.add_zero]
    apply A.run_right
    have h0 := hBC rfl
    have h1 : 1 * ((n + (e + t₀ + j₀.natAbs + 1) : Nat) : Int) ≤
      C * ((n + (e + t₀ + j₀.natAbs + 1) : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · obtain ⟨s, hs⟩ := hs (B + 1)
    refine EP.of_tail (g := fun _ => A.blank) (s + t₀ + (B + 1) * j₀.natAbs) (fun n => ?_)
      (EP.const _)
    simp only
    generalize hm : n + (s + t₀ + (B + 1) * j₀.natAbs) = m
    apply Classical.byContradiction
    intro hne
    have h1 : 1 * m ≤ B * m := Nat.mul_le_mul_right _ hB
    have h2 := hs (t₀ + B * m) (by omega) _ hne
    have h3 : (B + 1) * m ≤ (B + 1) * ((j₀ + C * m).natAbs + j₀.natAbs) :=
      Nat.mul_le_mul_left _ (big m hC)
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul] at h3
    omega

/-- Every gate is eventually periodic along every line on which the block grows. -/
theorem gate_line (A : Automaton) {e : Nat} (hs : A.Sublinear e)
    (hp : ∀ j : Int, EP fun t => A.run (some e) t j) {g : Gate}
    (hg : valid A.bits A.nbrs.length g) (i₀ a t₀ B : Nat) (ha : 0 < a) :
    EP fun n => A.val (some e) g (i₀ + a * n) (t₀ + B * n) := by
  have grow : ∀ n, n ≤ a * n := fun n => by
    have := Nat.mul_le_mul_right n ha; omega
  -- the current states
  have hb : EP fun n => A.block (some e) (t₀ + B * n) (i₀ + a * n) := by
    have := A.cell_line hs hp t₀ B ((i₀ : Int) - 2 * t₀ - 1) ((a : Int) - 2 * B) (by omega)
    refine EP.of_tail 0 (fun n => ?_) this
    unfold block
    congr 1
    simp only [Nat.add_zero, Int.sub_mul]
    rw [Int.mul_assoc]
    push_cast
    omega
  -- the states read from the preceding row
  have hc : ∀ h, EP fun n => A.back (some e) h (i₀ + a * n) (t₀ + B * n) := by
    intro h
    by_cases h0 : t₀ + B * (h + 1) = 0
    · have h1 : t₀ = 0 := by omega
      have h2 : B = 0 := by
        rcases Nat.eq_zero_or_pos B with h2 | h2
        · exact h2
        · have : 0 < B * (h + 1) := Nat.mul_pos h2 (by omega)
          omega
      subst h1 h2
      refine EP.of_tail 0 (fun n => ?_) (EP.const A.blank)
      unfold back
      rw [if_neg (by simp)]
    · have hah := grow (h + 1)
      have := A.cell_line hs hp (t₀ + B * (h + 1) - 1) B
        ((i₀ + a * (h + 1) : Nat) - h - 1 - 2 * ((t₀ + B * (h + 1) - 1 : Nat) : Int) - 1)
        ((a : Int) - 2 * B) (by omega)
      refine EP.of_tail (h + 1) (fun n => ?_) this
      have e1 : a * (n + (h + 1)) = a * n + a * (h + 1) := Nat.mul_add _ _ _
      have e2 : B * (n + (h + 1)) = B * n + B * (h + 1) := Nat.mul_add _ _ _
      unfold back block
      rw [if_pos (by omega)]
      have e3 : t₀ + B * (n + (h + 1)) - 1 = t₀ + B * (h + 1) - 1 + B * n := by omega
      rw [e3, e1]
      congr 1
      simp only [Int.sub_mul]
      rw [Int.mul_assoc, ← Int.ofNat_mul a n, ← Int.ofNat_mul B n]
      generalize a * (h + 1) = u at *
      generalize a * n = v at *
      generalize B * (h + 1) = s at *
      generalize B * n = w at *
      omega
  -- the tests of block and row
  have ht : EP fun n => decide (0 < t₀ + B * n) := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp only [Nat.zero_mul]; exact EP.const _
    · refine EP.of_tail 1 (fun n => ?_) (EP.const true)
      have : 0 < B * (n + 1) := Nat.mul_pos hB (by omega)
      simp only [decide_eq_true_eq]
      omega
  have key := (hb.pair ((hc 0).pair ((hc 1).pair ((hc 2).pair ht))))
  obtain ⟨F, hF⟩ : ∃ F : A.Cell × A.Cell × A.Cell × A.Cell × Bool → Bool, ∀ i t, e + 2 ≤ i →
      A.val (some e) g i t = F (A.block (some e) t i, A.back (some e) 0 i t, A.back (some e) 1 i t,
        A.back (some e) 2 i t, decide (0 < t)) := by
    have hin : ∀ i, e + 2 ≤ i → inside (some e) i = false := by
      intro i hi; simp [inside]; omega
    have h0 : ∀ i t : Nat, e + 2 ≤ i → (0 < i ∧ 0 < t ↔ 0 < t) := by intro i t hi; omega
    cases g
    case Ic => exact ⟨fun s => !s.2.2.2.2, fun i t hi => by simp only [val, h0 i t hi]⟩
    case clk => exact ⟨fun s => s.2.2.2.2, fun i t hi => by simp only [val, h0 i t hi]⟩
    case Oc => exact ⟨fun _ => true, fun i t hi => rfl⟩
    case one => exact ⟨fun _ => true, fun i t hi => rfl⟩
    case U => exact ⟨fun _ => false, fun i t hi => by simp only [val, hin i hi]⟩
    case nU => exact ⟨fun _ => true, fun i t hi => by simp only [val, hin i hi]; rfl⟩
    case first => exact ⟨fun _ => false, fun i t hi => by simp only [val, decide_eq_false_iff_not]; omega⟩
    case lt2 => exact ⟨fun _ => false, fun i t hi => by simp only [val, decide_eq_false_iff_not]; omega⟩
    case ge2 => exact ⟨fun _ => true, fun i t hi => by simp only [val, decide_eq_true_eq]; omega⟩
    case hdd => exact ⟨fun _ => false, fun i t hi => by simp only [val, decide_eq_false_iff_not]; omega⟩
    case mrk => exact ⟨fun _ => false, fun i t hi => by simp [val, hin i hi]⟩
    case I k => exact ⟨fun s => !A.bit s.2.1 k, fun i t hi => rfl⟩
    case C k => exact ⟨fun s => A.bit s.2.1 k, fun i t hi => rfl⟩
    case O k => exact ⟨fun s => A.bit s.1 k, fun i t hi => rfl⟩
    case P k => exact ⟨fun s => A.bit s.1 k, fun i t hi => rfl⟩
    case neg k => exact ⟨fun s => !A.bit s.1 k, fun i t hi => rfl⟩
    case L h k =>
      have hh : h = 0 ∨ h = 1 ∨ h = 2 := by have := hg.1; omega
      rcases hh with rfl | rfl | rfl
      · exact ⟨fun s => !A.bit s.2.1 k, fun i t hi => rfl⟩
      · exact ⟨fun s => !A.bit s.2.2.1 k, fun i t hi => rfl⟩
      · exact ⟨fun s => !A.bit s.2.2.2.1 k, fun i t hi => rfl⟩
    case T v =>
      refine ⟨fun s => (s.2.2.2.2 && ((A.nb v).1 == false)) && (List.range A.bits).all fun k =>
        A.bit (A.nb v).2.1 k == A.bit s.2.2.2.1 k && (A.bit (A.nb v).2.2.1 k == A.bit s.2.2.1 k &&
        A.bit (A.nb v).2.2.2 k == A.bit s.2.1 k), fun i t hi => ?_⟩
      simp only [val, hin i hi]
      congr 1
      have h1 : 0 < i := by omega
      cases (A.nb v).1 <;> simp [h1]
  refine EP.of_tail (e + 2) (fun n => ?_) ((key.map F).sample (e + 2) 1)
  have := grow (n + (e + 2))
  rw [hF _ _ (by omega)]
  simp only [Nat.one_mul]
  rw [Nat.add_comm n (e + 2)]

/-- Straightening a line of the board into a line of blocks and rows. -/
theorem straighten {W : Nat} (hW : 0 < W) (X Y a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ m i₀ r a' t₀ B, r < W ∧ 0 < a' ∧ ∀ n,
      min (X + W * (a * (n + m))) (Y + W * (b * (n + m))) = W * (i₀ + a' * n) + r ∧
      Y + W * (b * (n + m)) - (X + W * (a * (n + m))) = t₀ + B * n := by
  have hd := Nat.div_add_mod
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
    have hWc : 0 < W * c := Nat.mul_pos hW (by omega)
    refine ⟨X, (X + W * (a * X)) / W, (X + W * (a * X)) % W, a, Y + W * (c * X) - X, W * c,
      Nat.mod_lt _ hW, ha, fun n => ?_⟩
    have h0 := hd (X + W * (a * X)) W
    have h1 : 1 * X ≤ W * c * X := Nat.mul_le_mul_right _ hWc
    have e1 : W * ((a + c) * (n + X)) = W * (a * (n + X)) + W * (c * n) + W * (c * X) := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    have e2 : W * (a * (n + X)) = W * (a * n) + W * (a * X) := by simp only [Nat.mul_add]
    have e3 : W * ((X + W * (a * X)) / W + a * n) = W * ((X + W * (a * X)) / W) + W * (a * n) :=
      Nat.mul_add _ _ _
    rw [e3, e1, e2, Nat.mul_assoc W c n]
    rw [Nat.mul_assoc W c X] at h1
    omega
  · refine ⟨0, min X Y / W, min X Y % W, a, Y - X, 0, Nat.mod_lt _ hW, ha, fun n => ?_⟩
    have h0 := hd (min X Y) W
    have e3 : W * (min X Y / W + a * n) = W * (min X Y / W) + W * (a * n) := Nat.mul_add _ _ _
    rw [e3]
    simp only [Nat.add_zero, Nat.zero_mul]
    omega
  · obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
    have hWc : 0 < W * c := Nat.mul_pos hW (by omega)
    refine ⟨Y, (Y + W * (b * Y)) / W, (Y + W * (b * Y)) % W, b, 0, 0,
      Nat.mod_lt _ hW, hb, fun n => ?_⟩
    have h0 := hd (Y + W * (b * Y)) W
    have h1 : 1 * Y ≤ W * c * Y := Nat.mul_le_mul_right _ hWc
    have e1 : W * ((b + c) * (n + Y)) = W * (b * (n + Y)) + W * (c * n) + W * (c * Y) := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    have e2 : W * (b * (n + Y)) = W * (b * n) + W * (b * Y) := by simp only [Nat.mul_add]
    have e3 : W * ((Y + W * (b * Y)) / W + b * n) = W * ((Y + W * (b * Y)) / W) + W * (b * n) :=
      Nat.mul_add _ _ _
    rw [e3, e1, e2]
    rw [Nat.mul_assoc W c Y] at h1
    simp only [Nat.zero_mul]
    omega

/-- If every cell is eventually periodic, so are the outcomes on every line. -/
theorem lines_of_cells (A : Automaton) {e : Nat} (hs : A.Sublinear e)
    (hp : ∀ j : Int, EP fun t => A.run (some e) t j) : LinesPeriodic (A.gameAt (some e)) := by
  intro x y a b ha hb
  have hK : 0 < A.p * A.q * A.W := Nat.mul_pos (Nat.mul_pos A.p_pos A.q_pos) A.W_pos
  refine EP.interleave hK fun r _ => ?_
  have ex : ∀ m, (x + a * (r + A.p * A.q * A.W * m)) / A.p =
      (x + a * r) / A.p + A.W * (a * A.q * m) := by
    intro m
    have : x + a * (r + A.p * A.q * A.W * m) = x + a * r + A.p * (A.W * (a * A.q * m)) := by
      rw [Nat.mul_add, Nat.add_assoc]
      congr 2
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [this, Nat.add_mul_div_left _ _ A.p_pos]
  have ey : ∀ m, (y + b * (r + A.p * A.q * A.W * m)) / A.q =
      (y + b * r) / A.q + A.W * (b * A.p * m) := by
    intro m
    have : y + b * (r + A.p * A.q * A.W * m) = y + b * r + A.q * (A.W * (b * A.p * m)) := by
      rw [Nat.mul_add, Nat.add_assoc]
      congr 2
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [this, Nat.add_mul_div_left _ _ A.q_pos]
  obtain ⟨m, i₀, s, a', t₀, B, hsW, ha', key⟩ := straighten A.W_pos ((x + a * r) / A.p)
    ((y + b * r) / A.q) (a * A.q) (b * A.p) (Nat.mul_pos ha A.q_pos) (Nat.mul_pos hb A.p_pos)
  by_cases hg : ∃ g, valid A.bits A.nbrs.length g ∧ A.at_ g = s
  · obtain ⟨g, hg, rfl⟩ := hg
    refine EP.of_tail m (fun n => ?_) (A.gate_line hs hp hg i₀ a' t₀ B ha')
    apply bool_eq_of_iff
    rw [losing_gameAt, ex, ey, (key n).1, (key n).2]
    exact A.pred_gate' (some e) hg _ _
  · refine EP.of_tail (g := fun _ => decide (s ∈ Net.guards)) m (fun n => ?_) (EP.const _)
    apply bool_eq_of_iff
    rw [losing_gameAt, ex, ey, (key n).1, (key n).2, decide_eq_true_eq]
    refine (Net.pred_at (N := A.net none) hsW).trans ⟨?_, Or.inl⟩
    rintro (h | ⟨g, h1, h2, _⟩)
    · exact h
    · exact absurd ⟨g, mem_gates.1 h1, h2⟩ hg

theorem cell_of_bits (A : Automaton) (cut : Option Nat) (j : Int)
    (h : ∀ k, k < A.bits → EP fun t => A.bit (A.run cut t j) k) : EP fun t => A.run cut t j := by
  obtain ⟨N, T, hT, h⟩ := EP.common (f := fun k t => A.bit (A.run cut t j) k) A.bits h
  exact ⟨N, T, hT, fun n hn => A.bit_inj _ _ fun k hk => h k hk n hn⟩

/-- Periodic outcomes on the lines of slope one force every cell to be eventually periodic. -/
theorem cells_of_lines (A : Automaton) (cut : Option Nat)
    (h : ∀ x y, EP fun n => losing (A.gameAt cut) (x + n) (y + n)) (j : Int) :
    EP fun t => A.run cut t j := by
  refine A.cell_of_bits cut j fun k hk => ?_
  -- start at a time when the cell has a block
  let s : Nat := j.natAbs
  obtain ⟨i, hi⟩ : ∃ i : Nat, (i : Int) = j + 2 * s + 1 := ⟨(j + 2 * s + 1).toNat, by omega⟩
  let a := A.at_ (O k)
  have ha : a < A.W := A.at_lt (g := O k) hk
  refine EP.of_tail s (fun n => ?_) ((h (A.p * (A.W * i + a)) (A.q * (A.W * i + a + s))).sample 0
    (A.p * (2 * A.W)))
  have e1 : 0 + A.p * (2 * A.W) * n = A.p * (A.W * (2 * n)) := by
    rw [Nat.zero_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have e2 : A.p * (A.W * (2 * n)) = A.q * (A.W * (2 * n) + n) := by
    have : A.W * (2 * n) = A.q * n := by
      unfold q; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [Nat.mul_add, this]
    unfold p
    rw [show 2 * A.W = A.q from rfl, Nat.add_mul, Nat.one_mul]
  have e3 : A.W * (i + 2 * n) = A.W * i + A.W * (2 * n) := Nat.mul_add _ _ _
  rw [e1]
  rw [A.losing_gate cut (g := O k) hk (i := i + 2 * n) (t := s + n)]
  · simp only [val, block]
    congr 2
    · omega
    · push_cast; omega
  · rw [← Nat.mul_add, Nat.mul_div_cancel_left _ A.p_pos, e3]
    show A.W * i + a + _ = _ + a
    omega
  · rw [e2, ← Nat.mul_add, Nat.mul_div_cancel_left _ A.q_pos, e3]
    show A.W * i + a + s + _ = _ + a + _
    omega

/-- **Periodicity on all lines.** -/
theorem lines_iff (A : Automaton) {e : Nat} (hs : A.Sublinear e) :
    LinesPeriodic (A.gameAt (some e)) ↔ ∀ j : Int, EP fun t => A.run (some e) t j := by
  refine ⟨fun h => A.cells_of_lines _ fun x y => ?_, A.lines_of_cells hs⟩
  have := h x y 1 1 (by omega) (by omega)
  refine EP.of_tail 0 (fun n => ?_) this
  simp only [Nat.one_mul, Nat.add_zero]

/-- **Periodicity on equal heaps**, necessary condition. -/
theorem origin_of_diagonal (A : Automaton) (cut : Option Nat)
    (h : DiagonalPeriodic (A.gameAt cut)) : EP fun t => A.run cut t 0 := by
  refine A.cell_of_bits cut 0 fun k hk => ?_
  have := EP.sample h (A.diagonal k 0) (A.p * (2 * A.W))
  refine EP.of_tail 0 (fun n => ?_) this
  have e : A.diagonal k 0 + A.p * (2 * A.W) * n = A.diagonal k n := by
    unfold diagonal
    rw [Nat.mul_assoc A.p, ← Nat.mul_add]
    congr 1
    omega
  rw [e, A.losing_diagonal cut hk]
  rfl

/-- **Periodicity on equal heaps**, sufficient condition. -/
theorem diagonal_of_cells (A : Automaton) {e : Nat} (hs : A.Sublinear e)
    (hp : ∀ j : Int, EP fun t => A.run (some e) t j) : DiagonalPeriodic (A.gameAt (some e)) := by
  have := A.lines_of_cells hs hp 0 0 1 1 (by omega) (by omega)
  refine EP.of_tail 0 (fun n => ?_) this
  simp only [Nat.one_mul, Nat.add_zero, Nat.zero_add]

end Automaton
end TwoHeap
