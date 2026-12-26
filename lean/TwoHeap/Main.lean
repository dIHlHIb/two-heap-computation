import TwoHeap.Settle
/-!
# Main results

Everything needed to read the statements below is in
* `Game.lean`: `Game`, `losing`, `Equivalent`,
* `Turing.lean`: `Machine`, `step`, `config`, `Halts`, `empty`, `unary`,
* `Periodic.lean`: `EP`, `DiagonalPeriodic`, `LinesPeriodic`,
and in the definitions of this file.
-/
namespace TwoHeap
namespace Machine

/-! ## Undecidability of equivalence, as a reduction from the halting problem -/

/-- The game built from the table of `M`. -/
def haltGame (M : Machine) : Game := (M.auto 0).game
/-- The one additional move built from the table of `M`. -/
def haltMove (M : Machine) : Nat × Nat := (M.auto 0).parallel ((M.auto 0).probeLength 0 1 1)

/-- **Halting reduces to equivalence of two-heap games.** The two finite games are computed from the
table of `M` by the definitions above. They differ in one move, and they have the same losing
positions exactly if `M` does not halt on the empty tape. -/
theorem equivalent_iff_not_halts (M : Machine) :
    Equivalent (M.haltMove :: M.haltGame) M.haltGame ↔ ¬ M.Halts M.empty := by
  have hb : (M.auto 0).bits = M.n + M.m + 4 := rfl
  unfold haltMove haltGame
  rw [(M.auto 0).probe_equivalent (by omega) (by omega) (by omega) (by omega)]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨t, c, _, h⟩
    have := M.halts_of_alarm 0 none t _ h
    rwa [seed_empty] at this
  · intro h
    rw [← M.seed_empty none] at h
    obtain ⟨t, ht⟩ := M.alarm_of_halts 0 none h 1
    exact ⟨t, 0, (M.auto_run 0 none t 0).2.2, ht⟩

/-- All moves of the two games are positive in both coordinates. All but one are multiples of one
vector `(q + 1, q)`, and so is the added move. -/
theorem haltGame_shape (M : Machine) : ∃ q D m : Nat, ∃ H : List Nat, 0 < q ∧ 0 < D ∧ 0 < m ∧
    (∀ d ∈ H, 0 < d) ∧
    M.haltGame = ((q + 1) * D, q * (D + 1)) :: H.map (fun d => ((q + 1) * d, q * d)) ∧
    M.haltMove = ((q + 1) * m, q * m) := by
  obtain ⟨D, H, h1, h2, h3, h4, h5⟩ := (M.auto 0).game_shape
  refine ⟨(M.auto 0).q, D, _, H, h4, h1, ?_, h2, ?_, by unfold haltMove Automaton.parallel; rw [h3]⟩
  · exact (M.auto 0).probe_pos (by show 0 < M.n + M.m + 4; omega) (by omega)
  · rw [← h3]; exact h5

/-! ## One fixed game for three machines -/

/-- At time `t` the head is on cell `j` in state `s`. -/
def At (M : Machine) (tape : Int → Fin (M.m + 1)) (t : Nat) (j : Int) (s : Fin (M.n + 1)) : Prop :=
  (M.config tape t).pos = j ∧ (M.config tape t).state = s

/-- From some time on the machine is never on cell `j` in state `s`. -/
def FinitelyOften (M : Machine) (tape : Int → Fin (M.m + 1)) (j : Int) (s : Fin (M.n + 1)) : Prop :=
  ∃ N : Nat, ∀ t, N ≤ t → ¬ M.At tape t j s

variable (M₁ M₂ M₃ : Machine) (a : Fin (M₃.m + 1)) (q : Fin (M₃.n + 1))

/-- Three machines on independent tracks. The first two are erased behind the cut. The third runs in
a slowly moving frame and reports its visits in state `q`. -/
def tracks : Automaton := ((M₁.auto 0).prod (M₂.auto 0)).masked.prod (M₃.drift a q)

/-- The fixed game. -/
def oneGame : Game := (tracks M₁ M₂ M₃ a q).game
/-- The equal-heap position that answers whether `M₁` is on cell 0 in state `s` at time `t`. -/
def lookAt (s : Fin (M₁.n + 1)) (t : Nat) : Nat := (tracks M₁ M₂ M₃ a q).diagonal (2 + s) t
/-- The move that asks whether `M₂` ever is on cell `j` in state `s`. -/
def probeMove (s : Fin (M₂.n + 1)) (j : Nat) : Nat × Nat :=
  (tracks M₁ M₂ M₃ a q).parallel
    ((tracks M₁ M₂ M₃ a q).probeLength (M₁.n + M₁.m + 4) (M₁.n + M₁.m + 4 + (2 + s)) j)
/-- The move that gives `len` symbols `a` as input to `M₃`. -/
def inputMove (len : Nat) : Nat × Nat :=
  (tracks M₁ M₂ M₃ a q).parallel ((tracks M₁ M₂ M₃ a q).cutLength (len + 1))

theorem code_head_iff (M : Machine) (b : Fin (M.m + 1)) (cut : Option Nat) (t : Nat) (j : Int)
    (s : Fin (M.n + 1)) : M.code ((M.auto b).run cut t j) (2 + s) = true ↔
      M.At (M.seed b cut) t j s := by
  rw [code_head, decide_eq_true_eq, (M.auto_run b cut t j).2.1]
  unfold At
  by_cases h : j = (M.config (M.seed b cut) t).pos
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [Ne.symm h]

theorem finitely_common (M : Machine) (tape : Int → Fin (M.m + 1)) (s : Fin (M.n + 1))
    (h : ∀ j : Nat, M.FinitelyOften tape j s) (K : Nat) :
    ∃ N : Nat, ∀ t, N ≤ t → ∀ j : Nat, j < K → ¬ M.At tape t j s := by
  induction K with
  | zero => exact ⟨0, fun t _ j hj => by omega⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := h K
    refine ⟨N + N', fun t ht j hj => ?_⟩
    by_cases e : j = K
    · subst e; exact hN' t (by omega)
    · exact hN t (by omega) j (by omega)

/-- All cells of the drifting track settle exactly if every column is reported finitely often. -/
theorem drift_iff (M : Machine) (a : Fin (M.m + 1)) (q : Fin (M.n + 1)) {len : Nat} (hl : 0 < len)
    (h : ∀ t, 0 ≤ (M.config (M.seed a (some (len + 1))) t).pos) :
    (∀ x : Int, EP fun t => (M.drift a q).run (some (len + 1)) t x) ↔
      ∀ j : Nat, M.FinitelyOften (M.seed a (some (len + 1))) j q := by
  constructor
  · intro H j
    apply Classical.byContradiction
    intro hj
    refine drift_not_ep hl h j (fun N => ?_) (H j)
    apply Classical.byContradiction
    intro hN
    refine hj ⟨N + 1, fun t ht hA => hN ⟨t - 1, by omega, ?_⟩⟩
    unfold Rep place
    rw [Nat.sub_add_cancel (by omega)]
    exact ⟨hA.2, hA.1⟩
  · intro H x
    obtain ⟨N, hN⟩ := M.finitely_common _ q H (x + 2).toNat
    refine drift_settles hl h x N fun n hn hr => ?_
    have hp := h (n + 1)
    have := hN (n + 1) (by omega) (M.place a len n).toNat
    unfold place at this ⊢
    by_cases c : x + 2 ≤ (M.config (M.seed a (some (len + 1))) (n + 1)).pos
    · exact c
    · exact absurd ⟨by omega, hr⟩ (this (by omega))

/-- **One game, every question.** For any three machines, `oneGame` is a finite game whose moves are
positive in both coordinates and all but one of them multiples of one primitive vector.

1. *Positions.* An explicit equal-heap position, affine in the time `t`, is losing exactly if `M₁`,
   started on the empty tape, is on cell 0 in state `s` at time `t`.
2. *Equivalence.* Adding `probeMove s j` changes no outcome exactly if `M₂`, started on the empty
   tape, never is on cell `j` in state `s`.
3. *Lines.* Let `M₃` be started on the input `a ... a` of length `len` and never go left of cell 0.
   After adding `inputMove len` the outcomes are eventually periodic on every line of positive
   rational slope exactly if `M₃` visits every cell only finitely often in state `q`.
4. *Diagonal.* If moreover `M₃` is in state `q` only on cell 0, the equal-heap outcomes are
   eventually periodic exactly if `M₃` is in state `q` only finitely often. -/
theorem main :
    (∃ w D : Nat, ∃ H : List Nat, 0 < w ∧ 0 < D ∧ (∀ d ∈ H, 0 < d) ∧
      oneGame M₁ M₂ M₃ a q = ((w + 1) * D, w * (D + 1)) :: H.map (fun d => ((w + 1) * d, w * d))) ∧
    (∀ s t, losing (oneGame M₁ M₂ M₃ a q) (lookAt M₁ M₂ M₃ a q s t) (lookAt M₁ M₂ M₃ a q s t) = true ↔
      M₁.At M₁.empty t 0 s) ∧
    (∀ s (j : Nat), 0 < j →
      (Equivalent (probeMove M₁ M₂ M₃ a q s j :: oneGame M₁ M₂ M₃ a q) (oneGame M₁ M₂ M₃ a q) ↔
        ¬ ∃ t, M₂.At M₂.empty t j s)) ∧
    (∀ len, 0 < len → (∀ t, 0 ≤ (M₃.config (M₃.unary a len) t).pos) →
      (LinesPeriodic (inputMove M₁ M₂ M₃ a q len :: oneGame M₁ M₂ M₃ a q) ↔
        ∀ j : Nat, M₃.FinitelyOften (M₃.unary a len) j q) ∧
      ((∀ t j, M₃.At (M₃.unary a len) t j q → j = 0) →
        (DiagonalPeriodic (inputMove M₁ M₂ M₃ a q len :: oneGame M₁ M₂ M₃ a q) ↔
          M₃.FinitelyOften (M₃.unary a len) 0 q))) := by
  have b1 : (M₁.auto 0).bits = M₁.n + M₁.m + 4 := rfl
  have b2 : (M₂.auto 0).bits = M₂.n + M₂.m + 4 := rfl
  have bP : ((M₁.auto 0).prod (M₂.auto 0)).masked.bits = (M₁.auto 0).bits + (M₂.auto 0).bits := rfl
  have bT : (tracks M₁ M₂ M₃ a q).bits = (M₁.auto 0).bits + (M₂.auto 0).bits + (M₃.drift a q).bits := rfl
  -- the bits of the first two tracks in the game without a cut
  have r12 : ∀ t j, ((tracks M₁ M₂ M₃ a q).run none t j).1 =
      ((M₁.auto 0).run none t j, (M₂.auto 0).run none t j) := by
    intro t j
    unfold tracks
    rw [Automaton.run_prod, Automaton.run_masked, Automaton.run_prod]
  have bit1 : ∀ t j k, k < (M₁.auto 0).bits →
      (tracks M₁ M₂ M₃ a q).bit ((tracks M₁ M₂ M₃ a q).run none t j) k =
        M₁.code ((M₁.auto 0).run none t j) k := by
    intro t j k hk
    refine (Automaton.prod_bit_left ((M₁.auto 0).prod (M₂.auto 0)).masked (M₃.drift a q) _
      (k := k) (by omega)).trans ?_
    rw [r12]
    exact Automaton.prod_bit_left _ _ _ hk
  have bit2 : ∀ t j k, k < (M₂.auto 0).bits →
      (tracks M₁ M₂ M₃ a q).bit ((tracks M₁ M₂ M₃ a q).run none t j) (M₁.n + M₁.m + 4 + k) =
        M₂.code ((M₂.auto 0).run none t j) k := by
    intro t j k hk
    refine (Automaton.prod_bit_left ((M₁.auto 0).prod (M₂.auto 0)).masked (M₃.drift a q) _
      (k := M₁.n + M₁.m + 4 + k) (by omega)).trans ?_
    rw [r12]
    exact Automaton.prod_bit_right (M₁.auto 0) (M₂.auto 0) (_, _) k
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨D, H, h1, h2, h3, h4, h5⟩ := (tracks M₁ M₂ M₃ a q).game_shape
    exact ⟨_, D, H, h4, h1, h2, by rw [← h3]; exact h5⟩
  · intro s t
    unfold oneGame lookAt
    have := (tracks M₁ M₂ M₃ a q).losing_diagonal none (k := 2 + s) (by omega) t
    rw [bit1 _ _ _ (by omega)] at this
    have h := M₁.code_head_iff 0 none t 0 s
    rw [seed_empty] at h
    exact (iff_of_eq (congrArg (fun b : Bool => b = true) this)).trans h
  · intro s j hj
    unfold oneGame probeMove
    rw [(tracks M₁ M₂ M₃ a q).probe_equivalent (by omega) (by omega) (by omega) hj]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨t, c, h1, h2⟩
      have h1 := (bit2 t c 0 (by omega)).symm.trans h1
      rw [code_origin, (M₂.auto_run 0 none t c).2.2, decide_eq_true_eq] at h1
      subst h1
      rw [bit2 _ _ _ (by omega), code_head_iff, seed_empty, Int.zero_add] at h2
      exact ⟨t, h2⟩
    · rintro ⟨t, h⟩
      refine ⟨t, 0, (bit2 t 0 0 (by omega)).trans ?_, ?_⟩
      · rw [code_origin, (M₂.auto_run 0 none t 0).2.2]; rfl
      · rw [bit2 _ _ _ (by omega), code_head_iff, seed_empty, Int.zero_add]
        exact h
  · intro len hlen hpos
    rw [← M₃.seed_unary a hlen] at hpos ⊢
    have hs : (tracks M₁ M₂ M₃ a q).Sublinear (len + 1) :=
      Automaton.sublinear_prod _ _ (drift_sublinear hlen hpos)
    have hv : ∀ j, (EP fun t => (tracks M₁ M₂ M₃ a q).run (some (len + 1)) t j) ↔
        EP fun t => (M₃.drift a q).run (some (len + 1)) t j := fun j => Automaton.ep_prod _ _ _ j
    have hd := M₃.drift_iff a q hlen hpos
    refine ⟨((tracks M₁ M₂ M₃ a q).lines_iff hs).trans ((forall_congr' hv).trans hd),
      fun h0 => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := (hv 0).1 ((tracks M₁ M₂ M₃ a q).origin_of_diagonal (some (len + 1)) h)
      apply Classical.byContradiction
      intro hj
      refine drift_not_ep hlen hpos 0 (fun N => ?_) h1
      apply Classical.byContradiction
      intro hN
      refine hj ⟨N + 1, fun t ht hA => hN ⟨t - 1, by omega, ?_⟩⟩
      unfold Rep place
      rw [Nat.sub_add_cancel (by omega)]
      exact ⟨hA.2, hA.1⟩
    · refine (tracks M₁ M₂ M₃ a q).diagonal_of_cells hs fun j => (hv j).2 (hd.2 (fun i => ?_) j)
      by_cases hi : i = 0
      · subst hi; exact h
      · exact ⟨0, fun t _ hA => hi (by have := h0 t i hA; omega)⟩

/-- The positions and moves used above are affine functions of the time, of the distance and of the
input length. -/
theorem main_affine : ∃ W, 0 < W ∧
    (∀ s t, lookAt M₁ M₂ M₃ a q s t = lookAt M₁ M₂ M₃ a q s 0 + 2 * W * (2 * W + 1) * t) ∧
    (∀ s, ∃ c, 0 < c ∧ ∀ j, probeMove M₁ M₂ M₃ a q s (j + 1) =
      ((2 * W + 1) * (W * j + c), 2 * W * (W * j + c))) ∧
    (∃ c, 0 < c ∧ ∀ len, inputMove M₁ M₂ M₃ a q (len + 1) =
      ((2 * W + 1) * (W * len + c), 2 * W * (W * len + c))) := by
  have b1 : (M₁.auto 0).bits = M₁.n + M₁.m + 4 := rfl
  have b2 : (M₂.auto 0).bits = M₂.n + M₂.m + 4 := rfl
  have bT : (tracks M₁ M₂ M₃ a q).bits = (M₁.auto 0).bits + (M₂.auto 0).bits + (M₃.drift a q).bits := rfl
  have hp : (tracks M₁ M₂ M₃ a q).p = 2 * (tracks M₁ M₂ M₃ a q).W + 1 := rfl
  have hq : (tracks M₁ M₂ M₃ a q).q = 2 * (tracks M₁ M₂ M₃ a q).W := rfl
  refine ⟨(tracks M₁ M₂ M₃ a q).W, (tracks M₁ M₂ M₃ a q).W_pos, fun s t => ?_, fun s => ?_, ?_⟩
  · unfold lookAt Automaton.diagonal
    rw [hp]
    generalize (tracks M₁ M₂ M₃ a q).W = W
    generalize (tracks M₁ M₂ M₃ a q).at_ _ = c
    rw [Nat.mul_comm (2 * W) (2 * W + 1), Nat.mul_assoc (2 * W + 1), ← Nat.mul_add]
    congr 1
    omega
  · refine ⟨(tracks M₁ M₂ M₃ a q).probeLength (M₁.n + M₁.m + 4) (M₁.n + M₁.m + 4 + (2 + s)) 1,
      (tracks M₁ M₂ M₃ a q).probe_pos (by omega) (by omega), fun j => ?_⟩
    unfold probeMove Automaton.parallel
    rw [(tracks M₁ M₂ M₃ a q).probe_affine (by omega) j, hp, hq]
  · refine ⟨(tracks M₁ M₂ M₃ a q).cutLength 2, (tracks M₁ M₂ M₃ a q).cut_pos, fun len => ?_⟩
    unfold inputMove Automaton.parallel
    rw [(tracks M₁ M₂ M₃ a q).cut_affine len, hp, hq]

end Machine
end TwoHeap
