import TwoHeap.Layout
/-!
# The board computes the circuit (Lemma 5)
-/
namespace TwoHeap
namespace Net
variable {γ : Type} {N : Net γ}

/-- The bits `val g i t` (gate `g`, block `i`, row `t`) satisfy the NOR equations of the circuit.
An input is the complement of its paired output one block and one row earlier. Missing blocks and
rows contribute zero. -/
def Satisfies (N : Net γ) (val : γ → Nat → Nat → Bool) : Prop :=
  ∀ g ∈ N.gates, ∀ i t, val g i t = true ↔
    (∀ w ∈ N.ins g, w.2 ≤ i → ¬ val w.1 (i - w.2) t = true) ∧
    (N.lev g = 0 → 0 < i → 0 < t → ¬ val (N.mate g) (i - 1) (t - 1) = true)

/-- The predicted losing positions, for minimum coordinate `b` and row `t`. -/
def Pred (N : Net γ) (val : γ → Nat → Nat → Bool) (b t : Nat) : Prop :=
  b % N.W ∈ guards ∨ ∃ g ∈ N.gates, N.addr g = b % N.W ∧ val g (b / N.W) t = true

theorem W_pos : 0 < N.W := by have := N.R_pos; unfold W; omega

theorem pred_at {val : γ → Nat → Nat → Bool} {i r t : Nat} (hr : r < N.W) :
    N.Pred val (N.W * i + r) t ↔ r ∈ guards ∨ ∃ g ∈ N.gates, N.addr g = r ∧ val g i t = true := by
  unfold Pred
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div W_pos, Nat.div_eq_of_lt hr,
    Nat.add_zero]

theorem guard_live {r : Nat} (h : r ∈ guards) : r ∈ N.live := by
  unfold live; exact List.mem_append_left _ h

theorem addr_live {g : γ} (h : g ∈ N.gates) : N.addr g ∈ N.live :=
  N.mem_live.2 (Or.inr ⟨g, h, rfl⟩)

theorem pred_live {val : γ → Nat → Nat → Bool} {i r t : Nat} (hr : r < N.W)
    (h : N.Pred val (N.W * i + r) t) : r ∈ N.live := by
  rcases (pred_at hr).1 h with h | ⟨g, hg, rfl, _⟩
  · exact guard_live h
  · exact addr_live hg

theorem addr_not_guard (G : N.Good) {g : γ} (hg : g ∈ N.gates) : N.addr g ∉ guards := by
  have hR := N.R_pos
  obtain ⟨m, e, l, a⟩ := addr_form G hg
  simp only [guards, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem pred_gate (G : N.Good) {val : γ → Nat → Nat → Bool} {g : γ} (hg : g ∈ N.gates)
    {i t : Nat} : N.Pred val (N.W * i + N.addr g) t ↔ val g i t = true := by
  have hlt : N.addr g < N.W := by
    have := live_lt G (addr_live hg); have := N.R_pos; unfold W; omega
  rw [pred_at hlt]
  constructor
  · rintro (h | ⟨g', hg', h, hv⟩)
    · exact absurd h (addr_not_guard G hg)
    · rwa [← addr_inj G hg' hg h]
  · exact fun h => Or.inr ⟨g, hg, rfl, h⟩

theorem filler_step {i r i' r' d : Nat} (hr : r ∈ N.live) (hr' : r' ∈ N.live) (hrW : r < N.W)
    (hrW' : r' < N.W) (hd : d ∈ N.fillers) (h : N.W * i + r = N.W * i' + r' + d) : False := by
  obtain ⟨hdW, hd⟩ := mem_fillers.1 hd
  have : N.isDiff d = true := by
    refine isDiff_iff.2 ⟨r, hr, r', hr', ?_⟩
    by_cases hc : r' + d < N.W
    · left; exact (mul_split (i := i) (j := i') hrW hc (by omega)).2
    · right
      have := (mul_split (W := N.W) (i := i) (x := r) (j := i' + 1) (y := r' + d - N.W) hrW
        (by omega) (by rw [Nat.mul_add]; omega)).2
      omega
  rw [this] at hd
  exact absurd hd (by simp)

theorem len_add (G : N.Good) {g : γ} (hg : g ∈ N.gates) {w : γ × Nat} (hw : w ∈ N.ins g) :
    N.len g w + N.addr w.1 = N.W * w.2 + N.addr g ∧ 0 < N.len g w := by
  have hs := G.src_mem g hg w hw
  have h1 := live_lt G (addr_live hs)
  have hR := N.R_pos
  have hW : N.W = 960 * N.R := rfl
  unfold len
  rw [Nat.mul_comm w.2]
  rcases Nat.eq_zero_or_pos w.2 with h0 | h0
  · have : N.addr w.1 < N.addr g := by
      obtain ⟨m, e, l, a⟩ := addr_form G hg
      obtain ⟨m', e', l', a'⟩ := addr_form G hs
      rcases G.fwd g hg w hw h0 with h | ⟨h, h'⟩
      · omega
      · have := mark_mono (s := N.s) h'
        omega
    omega
  · have : N.W * 1 ≤ N.W * w.2 := Nat.mul_le_mul_left _ h0
    omega

theorem wire_step (G : N.Good) {i r i' r' : Nat} (hr : r ∈ N.live) (hr' : r' ∈ N.live)
    {g : γ} (hg : g ∈ N.gates) {w : γ × Nat} (hw : w ∈ N.ins g)
    (h : N.W * i + r = N.W * i' + r' + N.len g w) :
    r = N.addr g ∧ r' = N.addr w.1 ∧ i = i' + w.2 := by
  have hs := G.src_mem g hg w hw
  have h1 := live_lt G (addr_live hs)
  have h2 := live_lt G (addr_live hg)
  have h3 := live_lt G hr
  have h4 := live_lt G hr'
  have hW : N.W = 960 * N.R := rfl
  have h5 := (len_add G hg hw).1
  have key := mul_split (W := N.W) (i := i) (x := r + N.addr w.1) (j := i' + w.2)
    (y := r' + N.addr g) (by omega) (by omega) (by rw [Nat.mul_add]; omega)
  have := isolation G hr' hr hg hs (G.ne g hg w hw) (G.mid_end g hg w hw) key.2
  exact ⟨this.1, this.2, key.1⟩

theorem addr_mate (G : N.Good) {g : γ} (hg : g ∈ N.gates) (h0 : N.lev g = 0) :
    N.addr (N.mate g) = N.addr g + 160 * N.R := by
  unfold addr
  rw [G.mate_lev g hg h0, h0, G.mate_ix g hg h0]
  omega

/-- The NOR equation along the rows, away from the choice of coordinates. -/
theorem nor_eq (G : N.Good) {val : γ → Nat → Nat → Bool} (S : N.Satisfies val) (b t : Nat) :
    N.Pred val b t ↔ (∀ d ∈ N.lengths, d ≤ b → ¬ N.Pred val (b - d) t) ∧
      (0 < t → N.D ≤ b → ¬ N.Pred val (b - N.D) (t - 1)) := by
  have hR := N.R_pos
  have hW : N.W = 960 * N.R := rfl
  have hD : N.D = 800 * N.R := rfl
  have split : ∀ b, ∃ i r, r < N.W ∧ b = N.W * i + r := fun b =>
    ⟨b / N.W, b % N.W, Nat.mod_lt _ W_pos, (Nat.div_add_mod b N.W).symm⟩
  obtain ⟨i, r, hr, rfl⟩ := split b
  by_cases hl : r ∈ N.live
  · -- what a losing predecessor must look like
    have wires : ∀ d ∈ N.lengths, d ≤ N.W * i + r → N.Pred val (N.W * i + r - d) t →
        ∃ g ∈ N.gates, ∃ w ∈ N.ins g, r = N.addr g ∧ w.2 ≤ i ∧ val w.1 (i - w.2) t = true := by
      intro d hd hle hp
      obtain ⟨i', r', hr', e⟩ := split (N.W * i + r - d)
      rw [e] at hp
      have hl' := pred_live hr' hp
      rcases List.mem_append.1 hd with hd | hd
      · exact (filler_step (i := i) (i' := i') hl hl' hr hr' hd (by omega)).elim
      · obtain ⟨g, hg, hd⟩ := List.mem_flatMap.1 hd
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
        obtain ⟨h1, h2, h3⟩ := wire_step (i := i) (i' := i') G hl hl' hg hw (by omega)
        refine ⟨g, hg, w, hw, h1, by omega, ?_⟩
        rw [h2] at hp
        have := (pred_gate G (G.src_mem g hg w hw)).1 hp
        rwa [h3, Nat.add_sub_cancel]
    have trans : 0 < t → N.D ≤ N.W * i + r → N.Pred val (N.W * i + r - N.D) (t - 1) →
        ∃ g ∈ N.gates, N.lev g = 0 ∧ r = N.addr g ∧ 0 < i ∧
          val (N.mate g) (i - 1) (t - 1) = true := by
      intro ht hle hp
      obtain ⟨i', r', hr', e⟩ := split (N.W * i + r - N.D)
      rw [e] at hp
      have hl' := pred_live hr' hp
      have h3 := live_lt G hl
      obtain ⟨k1, k2⟩ := mul_split (W := N.W) (i := i) (x := r + 160 * N.R) (j := i' + 1)
        (y := r') (by omega) hr' (by rw [Nat.mul_add]; omega)
      obtain ⟨g, hg, h0, h1, h2⟩ := isolation_D G hl' hl k2
      refine ⟨g, hg, h0, h1, by omega, ?_⟩
      rw [h2] at hp
      have := (pred_gate G (G.mate_mem g hg h0)).1 hp
      rwa [k1, Nat.add_sub_cancel]
    rcases N.mem_live.1 hl with hg | ⟨g, hg, rfl⟩
    · have hg' : r ∈ guards := by simp [guards]; exact hg
      refine iff_of_true ((pred_at hr).2 (Or.inl hg')) ⟨?_, ?_⟩
      · intro d hd hle hp
        obtain ⟨g, hg, _, _, h, _⟩ := wires d hd hle hp
        exact addr_not_guard G hg (h ▸ hg')
      · intro ht hle hp
        obtain ⟨g, hg, _, h, _⟩ := trans ht hle hp
        exact addr_not_guard G hg (h ▸ hg')
    · rw [pred_gate G hg, S g hg]
      constructor
      · rintro ⟨H1, H2⟩
        refine ⟨?_, ?_⟩
        · intro d hd hle hp
          obtain ⟨g', hg', w, hw, h, h2, h3⟩ := wires d hd hle hp
          obtain rfl := addr_inj G hg hg' h
          exact H1 w hw h2 h3
        · intro ht hle hp
          obtain ⟨g', hg', h0, h, h2, h3⟩ := trans ht hle hp
          obtain rfl := addr_inj G hg hg' h
          exact H2 h0 h2 ht h3
      · rintro ⟨H1, H2⟩
        refine ⟨?_, ?_⟩
        · intro w hw hle hv
          have h5 := (len_add G hg hw).1
          have h6 : N.W * i = N.W * (i - w.2) + N.W * w.2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          refine H1 (N.len g w) (List.mem_append_right _
            (List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem hw⟩)) (by omega) ?_
          have : N.W * i + N.addr g - N.len g w = N.W * (i - w.2) + N.addr w.1 := by omega
          rw [this, pred_gate G (G.src_mem g hg w hw)]
          exact hv
        · intro h0 hi ht hv
          have h5 := addr_mate G hg h0
          have h6 : N.W * i = N.W * (i - 1) + N.W * 1 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hi]
          refine H2 ht (by omega) ?_
          have : N.W * i + N.addr g - N.D = N.W * (i - 1) + N.addr (N.mate g) := by omega
          rw [this, pred_gate G (G.mate_mem g hg h0)]
          exact hv
  · refine iff_of_false (fun h => hl (pred_live hr h)) ?_
    rintro ⟨H, _⟩
    obtain ⟨g, hg, d, hd, _, rfl⟩ := cover G hr hl
    refine H d (List.mem_append_left _ hd) (by omega) ?_
    have : N.W * i + (g + d) - d = N.W * i + g := by omega
    rw [this]
    exact (pred_at (by omega)).2 (Or.inl hg)

/-- Displacement `D + 1` joins no two predicted losing positions. -/
theorem inert (G : N.Good) {val : γ → Nat → Nat → Bool} {b t t' : Nat} (hb : N.D + 1 ≤ b)
    (h : N.Pred val b t) (h' : N.Pred val (b - (N.D + 1)) t') : False := by
  have hW : N.W = 960 * N.R := rfl
  have hD : N.D = 800 * N.R := rfl
  have split : ∀ b, ∃ i r, r < N.W ∧ b = N.W * i + r := fun b =>
    ⟨b / N.W, b % N.W, Nat.mod_lt _ W_pos, (Nat.div_add_mod b N.W).symm⟩
  obtain ⟨i, r, hr, rfl⟩ := split b
  obtain ⟨i', r', hr', e⟩ := split (N.W * i + r - (N.D + 1))
  rw [e] at h'
  have hl := pred_live hr h
  have hl' := pred_live hr' h'
  have h3 := live_lt G hl
  have h4 := live_lt G hl'
  have hR := N.R_pos
  exact isolation_D1 G hl' hl (mul_split (W := N.W) (i := i) (x := r + 160 * N.R) (j := i' + 1)
    (y := r' + 1) (by omega) (by omega) (by rw [Nat.mul_add]; omega)).2

theorem lengths_pos (G : N.Good) {d : Nat} (hd : d ∈ N.lengths) : 0 < d := by
  rcases List.mem_append.1 hd with hd | hd
  · rcases Nat.eq_zero_or_pos d with rfl | h
    · have h0 : N.isDiff 0 = true :=
        isDiff_iff.2 ⟨0, guard_live (by simp [guards]), 0, guard_live (by simp [guards]), by simp⟩
      rw [(mem_fillers.1 hd).2] at h0
      exact absurd h0 (by simp)
    · exact h
  · obtain ⟨g, hg, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
    exact (len_add G hg hw).2

/-- Lemma 5. The losing positions of the game are exactly the guards and the gates of value one, in
the block and row given by the smaller heap and by the difference of the heaps. -/
theorem losing_game (G : N.Good) {val : γ → Nat → Nat → Bool} (S : N.Satisfies val) (X Y : Nat) :
    losing N.game X Y = true ↔ N.Pred val (min X Y) (Y - X) := by
  refine kernel_unique _ (fun X Y => N.Pred val (min X Y) (Y - X)) ?_ X Y
  intro X Y
  simp only []
  rw [nor_eq G S]
  constructor
  · rintro ⟨H1, H2⟩ s hs h1 h2 h3 hp
    rcases List.mem_cons.1 hs with rfl | hs
    · simp only at h1 h2 hp
      by_cases hXY : X < Y
      · refine H2 (by omega) (by omega) ?_
        have e1 : min X Y - N.D = min (X - N.D) (Y - (N.D + 1)) := by omega
        have e2 : Y - X - 1 = Y - (N.D + 1) - (X - N.D) := by omega
        rw [e1, e2]; exact hp
      · have e1 : min (X - N.D) (Y - (N.D + 1)) = min X Y - (N.D + 1) := by omega
        rw [e1] at hp
        exact inert G (b := min X Y) (t := Y - X) (by omega) ((nor_eq G S _ _).2 ⟨H1, H2⟩) hp
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hs
      simp only at h1 h2 hp
      refine H1 d hd (by omega) ?_
      have e1 : min X Y - d = min (X - d) (Y - d) := by omega
      have e2 : Y - X = Y - d - (X - d) := by omega
      rw [e1, e2]; exact hp
  · intro H
    refine ⟨?_, ?_⟩
    · intro d hd hle hp
      refine H (d, d) (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)) (by simp only; omega)
        (by simp only; omega) (by have := lengths_pos G hd; simp only; omega) ?_
      simp only
      have e1 : min X Y - d = min (X - d) (Y - d) := by omega
      have e2 : Y - X = Y - d - (X - d) := by omega
      rw [← e1, ← e2]; exact hp
    · intro ht hle hp
      refine H (N.D, N.D + 1) (List.mem_cons_self ..) (by simp only; omega)
        (by simp only; omega) (by simp only; omega) ?_
      simp only
      have e1 : min X Y - N.D = min (X - N.D) (Y - (N.D + 1)) := by omega
      have e2 : Y - X - 1 = Y - (N.D + 1) - (X - N.D) := by omega
      rw [← e1, ← e2]; exact hp

end Net
end TwoHeap
