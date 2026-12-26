import TwoHeap.Main
/-!
# Other move restrictions (Section 9) and one heap (Section 6.3)
-/
namespace TwoHeap
namespace Net
variable {γ : Type} {N : Net γ}

/-- The version in which only one move touches the second heap. -/
def rowGame (N : Net γ) : Game := (N.D, 1) :: N.lengths.map fun d => (d, 0)

theorem losing_rowGame (G : N.Good) {val : γ → Nat → Nat → Bool} (S : N.Satisfies val) (X Y : Nat) :
    losing N.rowGame X Y = true ↔ N.Pred val X Y := by
  refine kernel_unique _ (fun X Y => N.Pred val X Y) ?_ X Y
  intro X Y
  simp only []
  rw [nor_eq G S]
  constructor
  · rintro ⟨H1, H2⟩ s hs h1 h2 h3 hp
    rcases List.mem_cons.1 hs with rfl | hs
    · exact H2 h2 h1 hp
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hs
      exact H1 d hd h1 hp
  · intro H
    refine ⟨fun d hd hle hp => ?_, fun ht hle hp => ?_⟩
    · exact H (d, 0) (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)) hle (Nat.zero_le _)
        (lengths_pos G hd) hp
    · exact H (N.D, 1) (List.mem_cons_self ..) hle ht (Nat.succ_pos _) hp

/-- The version that is invariant under exchange of the heaps. -/
def symGame (N : Net γ) : Game := (N.D + 1, N.D) :: N.game

theorem losing_symGame (G : N.Good) {val : γ → Nat → Nat → Bool} (S : N.Satisfies val) (X Y : Nat) :
    losing N.symGame X Y = true ↔ N.Pred val (min X Y) (max X Y - min X Y) := by
  refine kernel_unique _ (fun X Y => N.Pred val (min X Y) (max X Y - min X Y)) ?_ X Y
  intro X Y
  simp only []
  rw [nor_eq G S]
  constructor
  · rintro ⟨H1, H2⟩ s hs h1 h2 h3 hp
    have main := (nor_eq G S (min X Y) (max X Y - min X Y)).2 ⟨H1, H2⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · simp only at h1 h2 hp
      by_cases hXY : Y < X
      · refine H2 (by omega) (by omega) ?_
        have e1 : min X Y - N.D = min (X - (N.D + 1)) (Y - N.D) := by omega
        have e2 : max X Y - min X Y - 1 =
          max (X - (N.D + 1)) (Y - N.D) - min (X - (N.D + 1)) (Y - N.D) := by omega
        rw [e2, e1]; exact hp
      · have e1 : min (X - (N.D + 1)) (Y - N.D) = min X Y - (N.D + 1) := by omega
        rw [e1] at hp
        exact inert G (by omega) main hp
    rcases List.mem_cons.1 hs with rfl | hs
    · simp only at h1 h2 hp
      by_cases hXY : X < Y
      · refine H2 (by omega) (by omega) ?_
        have e1 : min X Y - N.D = min (X - N.D) (Y - (N.D + 1)) := by omega
        have e2 : max X Y - min X Y - 1 =
          max (X - N.D) (Y - (N.D + 1)) - min (X - N.D) (Y - (N.D + 1)) := by omega
        rw [e2, e1]; exact hp
      · have e1 : min (X - N.D) (Y - (N.D + 1)) = min X Y - (N.D + 1) := by omega
        rw [e1] at hp
        exact inert G (by omega) main hp
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hs
      simp only at h1 h2 hp
      refine H1 d hd (by omega) ?_
      have e1 : min X Y - d = min (X - d) (Y - d) := by omega
      have e2 : max X Y - min X Y = max (X - d) (Y - d) - min (X - d) (Y - d) := by omega
      rw [e2, e1]; exact hp
  · intro H
    refine ⟨fun d hd hle hp => ?_, fun ht hle hp => ?_⟩
    · refine H (d, d) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)))
        (by simp only; omega) (by simp only; omega)
        (by have := lengths_pos G hd; simp only; omega) ?_
      simp only
      have e1 : min X Y - d = min (X - d) (Y - d) := by omega
      have e2 : max X Y - min X Y = max (X - d) (Y - d) - min (X - d) (Y - d) := by omega
      rw [← e2, ← e1]; exact hp
    · by_cases hXY : X < Y
      · refine H (N.D, N.D + 1) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          (by simp only; omega) (by simp only; omega) (by simp only; omega) ?_
        simp only
        have e1 : min X Y - N.D = min (X - N.D) (Y - (N.D + 1)) := by omega
        have e2 : max X Y - min X Y - 1 =
          max (X - N.D) (Y - (N.D + 1)) - min (X - N.D) (Y - (N.D + 1)) := by omega
        rw [← e2, ← e1]; exact hp
      · refine H (N.D + 1, N.D) (List.mem_cons_self ..)
          (by simp only; omega) (by simp only; omega) (by simp only; omega) ?_
        simp only
        have e1 : min X Y - N.D = min (X - (N.D + 1)) (Y - N.D) := by omega
        have e2 : max X Y - min X Y - 1 =
          max (X - (N.D + 1)) (Y - N.D) - min (X - (N.D + 1)) (Y - N.D) := by omega
        rw [← e2, ← e1]; exact hp

end Net

/-! ### One heap -/

/-- Losing positions of the one-heap game that subtracts a number from the list. -/
def losing1 (S : List Nat) (x : Nat) : Bool :=
  S.all fun d => if _h : d ≤ x ∧ 0 < d then !losing1 S (x - d) else true
termination_by x
decreasing_by omega

theorem pigeonhole (K : Nat) : ∀ f : Nat → Nat, (∀ i, i ≤ K → f i < K) →
    ∃ i j, i < j ∧ j ≤ K ∧ f i = f j := by
  induction K with
  | zero => intro f h; exact absurd (h 0 (Nat.le_refl _)) (by omega)
  | succ K ih =>
    intro f h
    by_cases hc : ∃ i, i ≤ K ∧ f i = f (K + 1)
    · obtain ⟨i, h1, h2⟩ := hc
      exact ⟨i, K + 1, by omega, Nat.le_refl _, h2⟩
    · -- move the value `K` into the place of `f (K + 1)`
      have h9 := h (K + 1) (Nat.le_refl _)
      have hne : ∀ i, i ≤ K → f i ≠ f (K + 1) := fun i hi e => hc ⟨i, hi, e⟩
      obtain ⟨i, j, h1, h2, h3⟩ := ih (fun i => if f i = K then f (K + 1) else f i) (by
        intro i hi
        have := h i (by omega)
        have := hne i hi
        simp only
        split <;> omega)
      refine ⟨i, j, h1, by omega, ?_⟩
      have := hne i (by omega)
      have := hne j h2
      split at h3 <;> split at h3 <;> omega

/-- The number with binary digits `f 0, ..., f (M - 1)`. -/
def window (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => 2 * window f M + (f M).toNat

theorem window_lt (f : Nat → Bool) (M : Nat) : window f M < 2 ^ M := by
  induction M with
  | zero => simp [window]
  | succ M ih =>
    have : (f M).toNat ≤ 1 := by cases f M <;> simp
    rw [window, Nat.pow_succ]; omega

theorem window_inj {f g : Nat → Bool} {M : Nat} (h : window f M = window g M) :
    ∀ i, i < M → f i = g i := by
  induction M with
  | zero => intro i hi; omega
  | succ M ih =>
    have h1 : (f M).toNat ≤ 1 := by cases f M <;> simp
    have h2 : (g M).toNat ≤ 1 := by cases g M <;> simp
    rw [window, window] at h
    intro i hi
    by_cases e : i = M
    · subst e
      have : (f i).toNat = (g i).toNat := by omega
      revert this; cases f i <;> cases g i <;> simp
    · exact ih (by omega) i (by omega)

/-- Equal windows of length `M` have equal continuations. -/
theorem losing1_shift {S : List Nat} {M : Nat} (hS : ∀ d ∈ S, d ≤ M) {i j : Nat}
    (h : ∀ k, k < M → losing1 S (i + k) = losing1 S (j + k)) :
    ∀ k, losing1 S (i + k) = losing1 S (j + k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < M
    · exact h k hk
    · rw [losing1, losing1, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun d => forall_congr' fun hd => ?_
      have := hS d hd
      by_cases h0 : 0 < d
      · rw [dif_pos ⟨by omega, h0⟩, dif_pos ⟨by omega, h0⟩,
          show i + k - d = i + (k - d) by omega, show j + k - d = j + (k - d) by omega,
          ih (k - d) (by omega)]
      · rw [dif_neg (by omega), dif_neg (by omega)]

/-- **One heap is decidable.** Two one-heap games with moves up to `M` have the same losing
positions as soon as they agree on the heaps up to `M + 2 ^ M`. -/
theorem one_heap (S T : List Nat) (M : Nat) (hS : ∀ d ∈ S, d ≤ M) (hT : ∀ d ∈ T, d ≤ M)
    (h : ∀ x, x ≤ M + 2 ^ M → losing1 S x = losing1 T x) : ∀ x, losing1 S x = losing1 T x := by
  obtain ⟨i, j, hij, hj, e⟩ := pigeonhole (2 ^ M) (fun i => window (fun k => losing1 S (i + k)) M)
    fun i _ => window_lt _ M
  have wS := window_inj e
  have cS := losing1_shift hS wS
  have cT := losing1_shift (S := T) hT (i := i) (j := j) fun k hk => by
    rw [← h _ (by omega), ← h _ (by omega)]; exact wS k hk
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x ≤ M + 2 ^ M
    · exact h x hx
    · have a := cS (x - j)
      have b := cT (x - j)
      rw [show j + (x - j) = x by omega] at a b
      rw [← a, ← b]
      exact ih _ (by omega)

end TwoHeap
