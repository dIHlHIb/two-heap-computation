/-!
# Finite two-heap subtraction games under normal play
-/
namespace TwoHeap

/-- A finite move list. The entry `(a, b)` removes `a` tokens from the first heap and `b` from the
second. An entry `(0, 0)` is ignored. -/
abbrev Game := List (Nat × Nat)

/-- `losing S x y` is true exactly when the player to move loses from the heaps `(x, y)`: every
legal move leads to a position that is not losing. In particular a player without a move loses. -/
def losing (S : Game) (x y : Nat) : Bool :=
  S.all fun s =>
    if _h : s.1 ≤ x ∧ s.2 ≤ y ∧ 0 < s.1 + s.2 then !losing S (x - s.1) (y - s.2) else true
termination_by x + y
decreasing_by omega

/-- The two games have the same losing positions. -/
def Equivalent (S T : Game) : Prop := ∀ x y, losing S x y = losing T x y

theorem losing_iff (S : Game) (x y : Nat) :
    losing S x y = true ↔ ∀ s ∈ S, s.1 ≤ x → s.2 ≤ y → 0 < s.1 + s.2 →
      ¬ losing S (x - s.1) (y - s.2) = true := by
  rw [losing, List.all_eq_true]
  constructor
  · intro h s hs h1 h2 h3
    have := h s hs
    simpa [h1, h2, h3] using this
  · intro h s hs
    by_cases hc : s.1 ≤ x ∧ s.2 ≤ y ∧ 0 < s.1 + s.2
    · have := h s hs hc.1 hc.2.1 hc.2.2
      simpa [hc] using this
    · simp only [hc, dite_false]

/-- The recurrence has one solution. -/
theorem kernel_unique (S : Game) (c : Nat → Nat → Prop)
    (h : ∀ x y, c x y ↔ ∀ s ∈ S, s.1 ≤ x → s.2 ≤ y → 0 < s.1 + s.2 →
      ¬ c (x - s.1) (y - s.2)) : ∀ x y, losing S x y = true ↔ c x y := by
  have main : ∀ n x y, x + y < n → (losing S x y = true ↔ c x y) := by
    intro n
    induction n with
    | zero => intro x y hn; omega
    | succ n ih =>
      intro x y hn
      rw [losing_iff, h]
      constructor
      · intro H s hs h1 h2 h3 hc
        exact H s hs h1 h2 h3 ((ih _ _ (by omega)).2 hc)
      · intro H s hs h1 h2 h3 hc
        exact H s hs h1 h2 h3 ((ih _ _ (by omega)).1 hc)
  intro x y
  exact main (x + y + 1) x y (by omega)

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Only the set of moves matters. -/
theorem losing_congr {S T : Game} (h : ∀ s, s ∈ S ↔ s ∈ T) (x y : Nat) :
    losing S x y = losing T x y := by
  apply bool_eq_of_iff
  refine kernel_unique S (fun x y => losing T x y = true) ?_ x y
  intro x y
  simp only []
  rw [losing_iff]
  exact ⟨fun H s hs => H s ((h s).1 hs), fun H s hs => H s ((h s).2 hs)⟩

/-- Multiply the coordinates of every move by `p` and `q`. -/
def stretch (p q : Nat) (S : Game) : Game := S.map fun s => (p * s.1, q * s.2)

theorem stretch_step {p a x : Nat} (hp : 0 < p) : (p * a ≤ x ↔ a ≤ x / p) ∧
    (p * a ≤ x → (x - p * a) / p = x / p - a) := by
  constructor
  · rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
  · intro h
    exact Nat.sub_mul_div x p a h

theorem losing_stretch {p q : Nat} (hp : 0 < p) (hq : 0 < q) (S : Game) (x y : Nat) :
    losing (stretch p q S) x y = losing S (x / p) (y / q) := by
  apply bool_eq_of_iff
  refine kernel_unique _ (fun x y => losing S (x / p) (y / q) = true) ?_ x y
  intro x y
  simp only []
  rw [losing_iff]
  have pos : ∀ a b : Nat, 0 < p * a + q * b ↔ 0 < a + b := by
    intro a b
    have h1 : 0 < p * a ↔ 0 < a := by simp [Nat.mul_pos_iff_of_pos_left hp]
    have h2 : 0 < q * b ↔ 0 < b := by simp [Nat.mul_pos_iff_of_pos_left hq]
    omega
  constructor
  · intro H s hs h1 h2 h3
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    simp only at h1 h2 h3 ⊢
    rw [(stretch_step hp).2 h1, (stretch_step hq).2 h2]
    exact H r hr ((stretch_step hp).1.1 h1) ((stretch_step hq).1.1 h2) ((pos _ _).1 h3)
  · intro H s hs h1 h2 h3
    have := H _ (List.mem_map_of_mem hs) ((stretch_step hp).1.2 h1)
      ((stretch_step hq).1.2 h2) ((pos _ _).2 h3)
    rw [(stretch_step hp).2 ((stretch_step hp).1.2 h1),
      (stretch_step hq).2 ((stretch_step hq).1.2 h2)] at this
    exact this

/-- Lemma 6. Adding a move changes nothing exactly if it joins no two old losing positions. -/
theorem adjoin_iff (S : Game) (m : Nat × Nat) (hm : 0 < m.1 + m.2) :
    Equivalent (m :: S) S ↔
      ¬ ∃ x y, losing S x y = true ∧ losing S (x + m.1) (y + m.2) = true := by
  constructor
  · rintro H ⟨x, y, h1, h2⟩
    rw [← H, losing_iff] at h2
    have := h2 m (List.mem_cons_self ..) (by omega) (by omega) hm
    rw [H] at this
    simp only [Nat.add_sub_cancel] at this
    exact this h1
  · intro H x y
    apply bool_eq_of_iff
    refine kernel_unique _ (fun x y => losing S x y = true) ?_ x y
    intro x y
    constructor
    · intro h s hs h1 h2 h3 h4
      rcases List.mem_cons.1 hs with rfl | hs
      · exact H ⟨_, _, h4, by rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]⟩
      · exact (losing_iff S x y).1 h s hs h1 h2 h3 h4
    · intro h
      simp only []
      rw [losing_iff]
      exact fun s hs => h s (List.mem_cons_of_mem _ hs)

end TwoHeap
