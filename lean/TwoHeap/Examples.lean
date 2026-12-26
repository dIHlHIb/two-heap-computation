import TwoHeap.Extras
/-!
# The hypotheses can be met, and both answers occur
-/
namespace TwoHeap
namespace Machine

/-- Halts at once. -/
def idle : Machine := ⟨0, 0, fun _ _ => none⟩
/-- Goes from state 0 to state 1 and stays there for ever, on cell 0. -/
def busy : Machine := ⟨1, 0, fun _ _ => some (0, .stay, 1)⟩

theorem busy_config (tape : Int → Fin 1) (t : Nat) :
    (busy.config tape t).pos = 0 ∧ (0 < t → (busy.config tape t).state = 1) := by
  induction t with
  | zero => exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl _)⟩
  | succ t ih => exact ⟨by show (busy.config tape t).pos + 0 = 0; rw [ih.1]; rfl, fun _ => rfl⟩

theorem idle_changes : ¬ Equivalent (idle.haltMove :: idle.haltGame) idle.haltGame :=
  fun h => (equivalent_iff_not_halts idle).1 h ⟨0, rfl⟩

theorem busy_same : Equivalent (busy.haltMove :: busy.haltGame) busy.haltGame :=
  (equivalent_iff_not_halts busy).2 fun ⟨_, h⟩ => Option.noConfusion h

/-- With reports in state 0 the equal-heap outcomes of the enlarged game are eventually periodic. -/
theorem busy_periodic (len : Nat) (h : 0 < len) : DiagonalPeriodic
    (inputMove idle idle busy 0 0 len :: oneGame idle idle busy 0 0) :=
  (((main idle idle busy 0 0).2.2.2 len h fun t => by rw [(busy_config _ t).1]; exact Int.le_refl _).2
    fun t j hA => by rw [← hA.1, (busy_config _ t).1]).2
    ⟨1, fun t ht hA => by have := hA.2; rw [(busy_config _ t).2 ht] at this; exact absurd this (by decide)⟩

/-- With reports in state 1 they are not. -/
theorem busy_not_periodic (len : Nat) (h : 0 < len) : ¬ DiagonalPeriodic
    (inputMove idle idle busy 0 1 len :: oneGame idle idle busy 0 1) := fun hp => by
  obtain ⟨N, hN⟩ := (((main idle idle busy 0 1).2.2.2 len h fun t => by
    rw [(busy_config _ t).1]; exact Int.le_refl _).2
    fun t j hA => by rw [← hA.1, (busy_config _ t).1]).1 hp
  exact hN (N + 1) (by omega) ⟨(busy_config _ _).1, (busy_config _ _).2 (by omega)⟩

end Machine
end TwoHeap
