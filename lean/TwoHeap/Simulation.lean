import TwoHeap.Automaton
/-!
# One finite game with positive moves simulates the automaton
-/
namespace TwoHeap
namespace Automaton
open Gate

/-- The block width of the game of `A`. -/
def W (A : Automaton) : Nat := (A.net none).W
/-- The first coordinate of the common direction `v = (p, q)` of all moves but one. -/
def p (A : Automaton) : Nat := 2 * A.W + 1
/-- The second coordinate of the direction `v = (p, q)`. -/
def q (A : Automaton) : Nat := 2 * A.W
/-- The address of a gate in a block. -/
def at_ (A : Automaton) (g : Gate) : Nat := (A.net none).addr g

/-- The fixed game of the automaton: the multiples `d v` for `d` in a finite list, and the one
exceptional move `(p D, q (D + 1))`. -/
def game (A : Automaton) : Game := stretch A.p A.q (A.net none).game

/-- The move `m v`. -/
def parallel (A : Automaton) (m : Nat) : Nat × Nat := (A.p * m, A.q * m)

/-- The length `m_e` whose move cuts the initial string at `e`. -/
def cutLength (A : Automaton) (e : Nat) : Nat := e * A.W + A.at_ U - A.at_ one

/-- The game with the initial string cut at `e`, or the fixed game itself. -/
def gameAt (A : Automaton) : Option Nat → Game
  | none => A.game
  | some e => A.parallel (A.cutLength e) :: A.game

theorem W_pos (A : Automaton) : 0 < A.W := Net.W_pos
theorem p_pos (A : Automaton) : 0 < A.p := by unfold p; omega
theorem q_pos (A : Automaton) : 0 < A.q := by have := A.W_pos; unfold q; omega

theorem gate_mem (A : Automaton) {g : Gate} (h : valid A.bits A.nbrs.length g) :
    g ∈ (A.net none).gates := mem_gates.2 h

theorem at_lt (A : Automaton) {g : Gate} (h : valid A.bits A.nbrs.length g) : A.at_ g < A.W := by
  have h1 := Net.live_lt (A.net_good none) (Net.addr_live (A.gate_mem h))
  have := (A.net none).R_pos
  unfold at_ W Net.W
  omega

theorem mem_net_game (A : Automaton) (cut : Option Nat) (s : Nat × Nat) :
    s ∈ (A.net cut).game ↔ s = ((A.net none).D, (A.net none).D + 1) ∨
      ∃ d, (d ∈ (A.net none).fillers ∨ ∃ g ∈ (A.net none).gates, ∃ w ∈ A.ins cut g,
        d = (A.net none).len g w) ∧ s = (d, d) := by
  have h : ∀ d, d ∈ (A.net cut).lengths ↔ (d ∈ (A.net none).fillers ∨
      ∃ g ∈ (A.net none).gates, ∃ w ∈ A.ins cut g, d = (A.net none).len g w) := by
    intro d
    unfold Net.lengths Net.wires
    rw [List.mem_append, List.mem_flatMap]
    refine or_congr Iff.rfl (exists_congr fun g => and_congr Iff.rfl ?_)
    rw [List.mem_map]
    exact ⟨fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩, fun ⟨w, h, e⟩ => ⟨w, h, e.symm⟩⟩
  unfold Net.game
  rw [List.mem_cons, List.mem_map]
  refine or_congr Iff.rfl (exists_congr fun d => and_congr (h d) ⟨Eq.symm, Eq.symm⟩)

theorem gameAt_mem (A : Automaton) (cut : Option Nat) (s : Nat × Nat) :
    s ∈ A.gameAt cut ↔ s ∈ stretch A.p A.q (A.net cut).game := by
  cases cut with
  | none => rfl
  | some e =>
    have key : ∀ s, s ∈ (A.net (some e)).game ↔
        s = (A.cutLength e, A.cutLength e) ∨ s ∈ (A.net none).game := by
      intro s
      rw [mem_net_game, mem_net_game]
      constructor
      · rintro (h | ⟨d, h | ⟨g, hg, w, hw, h⟩, hs⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨d, Or.inl h, hs⟩)
        · cases g
          case U =>
            simp only [ins, List.mem_singleton] at hw
            subst hw
            left; rw [hs, h]; rfl
          all_goals exact Or.inr (Or.inr ⟨d, Or.inr ⟨_, hg, w, hw, h⟩, hs⟩)
      · rintro (h | h | ⟨d, h | ⟨g, hg, w, hw, h⟩, hs⟩)
        · exact Or.inr ⟨_, Or.inr ⟨U, A.gate_mem trivial, (one, e), by simp [ins], rfl⟩, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨d, Or.inl h, hs⟩
        · cases g
          case U => simp [ins] at hw
          all_goals exact Or.inr ⟨d, Or.inr ⟨_, hg, w, hw, h⟩, hs⟩
    unfold gameAt game stretch parallel
    rw [List.mem_cons, List.mem_map, List.mem_map]
    constructor
    · rintro (h | ⟨a, h, e⟩)
      · exact ⟨_, (key _).2 (Or.inl rfl), h.symm⟩
      · exact ⟨a, (key _).2 (Or.inr h), e⟩
    · rintro ⟨a, h, e⟩
      rcases (key _).1 h with h | h
      · left; rw [← e, h]
      · exact Or.inr ⟨a, h, e⟩

/-- All losing positions of the game, through the block of the smaller scaled heap. -/
theorem losing_gameAt (A : Automaton) (cut : Option Nat) (x y : Nat) :
    losing (A.gameAt cut) x y = true ↔
      (A.net none).Pred (A.val cut) (min (x / A.p) (y / A.q)) (y / A.q - x / A.p) := by
  rw [losing_congr (A.gameAt_mem cut), losing_stretch A.p_pos A.q_pos,
    Net.losing_game (A.net_good cut) (A.net_sat cut)]
  exact Iff.rfl

theorem pred_gate' (A : Automaton) (cut : Option Nat) {g : Gate}
    (h : valid A.bits A.nbrs.length g) (i t : Nat) :
    (A.net none).Pred (A.val cut) (A.W * i + A.at_ g) t ↔ A.val cut g i t = true :=
  Net.pred_gate (A.net_good none) (A.gate_mem h)

/-- Two heaps whose scaled values are `M` and `M + t`, with `M` at a gate. -/
theorem losing_gate (A : Automaton) (cut : Option Nat) {g : Gate}
    (h : valid A.bits A.nbrs.length g) {x y i t : Nat} (hx : x / A.p = A.W * i + A.at_ g)
    (hy : y / A.q = A.W * i + A.at_ g + t) :
    losing (A.gameAt cut) x y = A.val cut g i t := by
  apply bool_eq_of_iff
  rw [losing_gameAt, hx, hy, ← A.pred_gate' cut h]
  have e1 : min (A.W * i + A.at_ g) (A.W * i + A.at_ g + t) = A.W * i + A.at_ g := by omega
  have e2 : A.W * i + A.at_ g + t - (A.W * i + A.at_ g) = t := by omega
  rw [e1, e2]

/-- The equal-heap position showing bit `k` of cell zero at time `t`. -/
def diagonal (A : Automaton) (k t : Nat) : Nat := A.p * (2 * A.W * t + A.W + A.at_ (O k))

theorem diagonal_div (A : Automaton) {k : Nat} (hk : k < A.bits) (t : Nat) :
    A.diagonal k t / A.p = A.W * (2 * t + 1) + A.at_ (O k) ∧
    A.diagonal k t / A.q = A.W * (2 * t + 1) + A.at_ (O k) + t := by
  have ha := A.at_lt (g := O k) hk
  have e : 2 * A.W * t + A.W + A.at_ (O k) = A.W * (2 * t + 1) + A.at_ (O k) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm A.W 2]
  constructor
  · unfold diagonal
    rw [Nat.mul_div_cancel_left _ A.p_pos, e]
  · have : A.diagonal k t = A.q * (2 * A.W * t + A.W + A.at_ (O k) + t) + (A.W + A.at_ (O k)) := by
      unfold diagonal p q
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (2 * A.W) _ t]
      omega
    rw [this, Nat.mul_add_div A.q_pos, Nat.div_eq_of_lt (by unfold q; omega), Nat.add_zero, e]

/-- **Simulation on equal heaps.** -/
theorem losing_diagonal (A : Automaton) (cut : Option Nat) {k : Nat} (hk : k < A.bits) (t : Nat) :
    losing (A.gameAt cut) (A.diagonal k t) (A.diagonal k t) = A.bit (A.run cut t 0) k := by
  have h := A.diagonal_div hk t
  rw [A.losing_gate cut (g := O k) hk h.1 h.2]
  simp only [val, block]
  congr 2
  omega

/-- **Simulation of all cells.** The cell `j` at time `t` is read in block `i = j + 2 t + 1`. Cells
with `j < -t` are blank by `run_left`, so all cells that matter have such a block. -/
theorem losing_cell (A : Automaton) (cut : Option Nat) {k : Nat} (hk : k < A.bits) (t i : Nat) :
    losing (A.gameAt cut) (A.p * (A.W * i + A.at_ (O k))) (A.q * (A.W * i + A.at_ (O k) + t)) =
      A.bit (A.run cut t ((i : Int) - 2 * t - 1)) k := by
  rw [A.losing_gate cut (g := O k) hk (Nat.mul_div_cancel_left _ A.p_pos)
    (Nat.mul_div_cancel_left _ A.q_pos)]
  rfl

/-- The length of the move that compares bit `k` of a cell with bit `l` of the cell `j` places to
its right. -/
def probeLength (A : Automaton) (k l j : Nat) : Nat := j * A.W + A.at_ (P l) - A.at_ (P k)

/-- **One added parallel move.** It changes the set of losing positions exactly if at some time some
cell has bit `k` and the cell `j` places to its right has bit `l`. -/
theorem probe_equivalent (A : Automaton) {k l j : Nat} (hk : k < A.bits) (hl : l < A.bits)
    (hkl : k ≠ l) (hj : 0 < j) :
    Equivalent (A.parallel (A.probeLength k l j) :: A.game) A.game ↔
      ¬ ∃ (t : Nat) (c : Int), A.bit (A.run none t c) k = true ∧
        A.bit (A.run none t (c + j)) l = true := by
  have hW := A.W_pos
  have ha := A.at_lt (g := P k) hk
  have hb := A.at_lt (g := P l) hl
  have hjW : A.W * 1 ≤ A.W * j := Nat.mul_le_mul_left _ hj
  have hlen : A.probeLength k l j + A.at_ (P k) = A.W * j + A.at_ (P l) := by
    unfold probeLength; rw [Nat.mul_comm j]; omega
  have hpos : 0 < A.probeLength k l j := by omega
  have G := A.net_good none
  rw [adjoin_iff _ _ (by
    have := Nat.mul_pos A.p_pos hpos
    simp only [parallel]; omega)]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x, y, h1, h2⟩
    have h1 := (A.losing_gameAt none x y).1 h1
    have h2 := (A.losing_gameAt none _ _).1 h2
    simp only [parallel] at h2
    rw [Nat.add_mul_div_left _ _ A.p_pos, Nat.add_mul_div_left _ _ A.q_pos] at h2
    generalize x / A.p = X at h1 h2
    generalize y / A.q = Y at h1 h2
    generalize hL : A.probeLength k l j = L at *
    have e1 : min (X + L) (Y + L) = min X Y + L := by omega
    have e2 : Y + L - (X + L) = Y - X := by omega
    rw [e1, e2] at h2
    generalize min X Y = b at h1 h2
    generalize Y - X = t at h1 h2
    have split : ∀ b, ∃ i r, r < A.W ∧ b = A.W * i + r := fun b =>
      ⟨b / A.W, b % A.W, Nat.mod_lt _ hW, (Nat.div_add_mod b A.W).symm⟩
    obtain ⟨i, r, hr, rfl⟩ := split b
    obtain ⟨i', r', hr', e⟩ := split (A.W * i + r + L)
    rw [e] at h2
    have l1 : r ∈ (A.net none).live := Net.pred_live (N := A.net none) (i := i) hr h1
    have l2 : r' ∈ (A.net none).live := Net.pred_live (N := A.net none) (i := i') hr' h2
    have b1 := Net.live_lt G l1
    have b2 := Net.live_lt G l2
    have b3 : A.at_ (P k) < 440 * (A.net none).R := Net.live_lt G (Net.addr_live (A.gate_mem hk))
    have b4 : A.at_ (P l) < 440 * (A.net none).R := Net.live_lt G (Net.addr_live (A.gate_mem hl))
    have hWR : A.W = 960 * (A.net none).R := rfl
    obtain ⟨k1, k2⟩ := mul_split (W := A.W) (i := i') (x := r' + A.at_ (P k)) (j := i + j)
      (y := r + A.at_ (P l)) (by omega) (by omega) (by rw [Nat.mul_add]; omega)
    obtain ⟨rfl, rfl⟩ := Net.isolation G l1 l2 (g := P l) (f := P k) (A.gate_mem hl)
      (A.gate_mem hk) (by intro h; injection h with h; exact hkl h) (Or.inl rfl) k2
    have v1 := (A.pred_gate' none (g := P k) hk i t).1 h1
    have v2 := (A.pred_gate' none (g := P l) hl i' t).1 h2
    refine ⟨t, (i : Int) - 2 * t - 1, v1, ?_⟩
    simp only [val, block] at v2
    have : (i : Int) - 2 * t - 1 + j = (i' : Int) - 2 * t - 1 := by omega
    rw [this]; exact v2
  · rintro ⟨t, c, h1, h2⟩
    have hc : -(t : Int) ≤ c := by
      by_cases h : c < -(t : Int)
      · rw [A.run_left none t c h, A.bit_blank k hk] at h1
        exact absurd h1 (by simp)
      · omega
    obtain ⟨i, hi⟩ : ∃ i : Nat, (i : Int) = c + 2 * t + 1 := ⟨(c + 2 * t + 1).toNat, by omega⟩
    refine ⟨A.p * (A.W * i + A.at_ (P k)), A.q * (A.W * i + A.at_ (P k) + t), ?_, ?_⟩
    · have := A.losing_gate none (g := P k) hk (Nat.mul_div_cancel_left _ A.p_pos)
        (Nat.mul_div_cancel_left (A.W * i + A.at_ (P k) + t) A.q_pos)
      refine this.trans ?_
      simp only [val, block]
      have e : (i : Int) - 2 * t - 1 = c := by omega
      rw [e]; exact h1
    · simp only [parallel]
      rw [← Nat.mul_add, ← Nat.mul_add]
      have e0 : A.W * (i + j) = A.W * i + A.W * j := Nat.mul_add _ _ _
      have := A.losing_gate none (g := P l) hl (i := i + j) (t := t)
        (x := A.p * (A.W * i + A.at_ (P k) + A.probeLength k l j))
        (y := A.q * (A.W * i + A.at_ (P k) + t + A.probeLength k l j))
        (by rw [Nat.mul_div_cancel_left _ A.p_pos]; omega)
        (by rw [Nat.mul_div_cancel_left _ A.q_pos]; omega)
      refine this.trans ?_
      simp only [val, block]
      have e : ((i + j : Nat) : Int) - 2 * t - 1 = c + j := by omega
      rw [e]; exact h2

/-- The shape of the game: both coordinates of every move are positive, all moves but one are
multiples of `(p, q)`, and `p = q + 1`, so that `(p, q)` is primitive. -/
theorem game_shape (A : Automaton) : ∃ D : Nat, ∃ H : List Nat, 0 < D ∧ (∀ d ∈ H, 0 < d) ∧
    A.p = A.q + 1 ∧ 0 < A.q ∧
    A.game = (A.p * D, A.q * (D + 1)) :: H.map A.parallel := by
  refine ⟨(A.net none).D, (A.net none).lengths, ?_, fun d => Net.lengths_pos (A.net_good none),
    rfl, A.q_pos, ?_⟩
  · have := (A.net none).R_pos; unfold Net.D; omega
  · simp [game, Net.game, stretch, parallel, Function.comp_def]

theorem probe_pos (A : Automaton) {k l j : Nat} (hk : k < A.bits) (hj : 0 < j) :
    0 < A.probeLength k l j := by
  have ha := A.at_lt (g := P k) hk
  have : 1 * A.W ≤ j * A.W := Nat.mul_le_mul_right _ hj
  unfold probeLength; omega

theorem probe_affine (A : Automaton) {k l : Nat} (hk : k < A.bits) (j : Nat) :
    A.probeLength k l (j + 1) = A.W * j + A.probeLength k l 1 := by
  have ha := A.at_lt (g := P k) hk
  unfold probeLength
  rw [Nat.add_mul, Nat.mul_comm j]; omega

theorem cut_pos (A : Automaton) : 0 < A.cutLength 2 := by
  have ha := A.at_lt (g := one) trivial
  unfold cutLength; omega

theorem cut_affine (A : Automaton) (len : Nat) :
    A.cutLength (len + 1 + 1) = A.W * len + A.cutLength 2 := by
  have ha := A.at_lt (g := one) trivial
  unfold cutLength
  rw [Nat.add_assoc, Nat.add_mul, Nat.mul_comm len]; omega

end Automaton
end TwoHeap
