import TwoHeap.Game
/-!
# The layout of a NOR circuit in a block, and why the board computes it (Sections 2 to 4)
-/
namespace TwoHeap

theorem mul_split {W i x j y : Nat} (hx : x < W) (hy : y < W) (h : W * i + x = W * j + y) :
    i = j ∧ x = y := by
  have h1 : (W * i + x) / W = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]; rfl
  have h2 : (W * j + y) / W = j := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy]; rfl
  have : i = j := by rw [← h1, ← h2, h]
  subst this
  omega

theorem sq_lt {a b : Nat} (h : a < b) : a * a < b * b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (by omega))

/-- The marks `2 s² j + j²`. -/
def mark (s j : Nat) : Nat := 2 * (s * s) * j + j * j

theorem mark_lt {s j : Nat} (h : j < s) : mark s j < 2 * (s * s * s) + 1 := by
  unfold mark
  have h1 : 2 * (s * s) * (j + 1) ≤ 2 * (s * s) * s := Nat.mul_le_mul_left _ h
  have h2 : j * j ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 2 * (s * s) * s = 2 * (s * s * s) := by rw [Nat.mul_assoc]
  rw [Nat.mul_add] at h1
  omega

theorem mark_mono {s i j : Nat} (hi : i < j) : mark s i < mark s j := by
  unfold mark
  have h1 : 2 * (s * s) * i ≤ 2 * (s * s) * j := Nat.mul_le_mul_left _ (by omega)
  have h2 : i * i < j * j := sq_lt hi
  omega

theorem mark_inj {s i j : Nat} (h : mark s i = mark s j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := mark_mono (s := s) h1; omega
  · exact h1
  · have := mark_mono (s := s) h1; omega

/-- All differences of two marks are distinct. -/
theorem mark_diff {s a b c d : Nat} (ha : a < s) (hb : b < s) (hc : c < s) (hd : d < s)
    (h : mark s a + mark s d = mark s b + mark s c) : (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  have sq : ∀ {x}, x < s → x * x < s * s := fun hx => sq_lt hx
  have e1 := sq ha; have e2 := sq hb; have e3 := sq hc; have e4 := sq hd
  have key := mul_split (W := 2 * (s * s)) (i := a + d) (x := a * a + d * d) (j := b + c)
    (y := b * b + c * c) (by omega) (by omega) (by
      unfold mark at h
      rw [Nat.mul_add, Nat.mul_add]
      omega)
  obtain ⟨k1, k2⟩ := key
  have aux : ∀ {b d k : Nat}, (b + k) * (b + k) + d * d = b * b + (d + k) * (d + k) →
      k = 0 ∨ b = d := by
    intro b d k h
    simp only [Nat.mul_add, Nat.add_mul] at h
    rw [Nat.mul_comm k b, Nat.mul_comm k d] at h
    have h' : k * b = k * d := by rw [Nat.mul_comm k b, Nat.mul_comm k d]; omega
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left h0 h')
  rcases Nat.le_total b a with hab | hab
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain rfl : c = d + k := by omega
    rcases aux k2 with h | h <;> omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain rfl : d = c + k := by omega
    rcases aux k2.symm with h | h <;> omega

/-- A NOR circuit repeated along a row. Level 0 gates are inputs, level 1 middle gates, level 2
outputs. `ins g` lists the wires into `g` as pairs (source, delay in blocks). `mate g` is the output
paired with the input `g`. -/
structure Net (γ : Type) where
  s : Nat
  gates : List γ
  lev : γ → Nat
  ix : γ → Nat
  ins : γ → List (γ × Nat)
  mate : γ → γ

namespace Net
variable {γ : Type} (N : Net γ)

def R : Nat := 2 * (N.s * N.s * N.s) + 1
/-- The block width. -/
def W : Nat := 960 * N.R
/-- The address of a gate in its block. -/
def addr (g : γ) : Nat := 40 * (6 * N.R + 2 * N.R * N.lev g + mark N.s (N.ix g))
/-- The residues that are always losing. -/
def guards : List Nat := [0, 1, 4, 5, 16, 17]
def live : List Nat := guards ++ N.gates.map N.addr
/-- Is `d` a difference modulo `W` of two reserved residues? -/
def isDiff (d : Nat) : Bool :=
  N.live.any fun v => N.live.any fun u => v == u + d || v + N.W == u + d
def fillers : List Nat := (List.range N.W).filter fun d => !N.isDiff d
/-- The length of the wire with source `w.1` and delay `w.2` into `g`. -/
def len (g : γ) (w : γ × Nat) : Nat := w.2 * N.W + N.addr g - N.addr w.1
def wires : List Nat := N.gates.flatMap fun g => (N.ins g).map (N.len g)
/-- The displacement of the exceptional move. -/
def D : Nat := 800 * N.R
/-- The game: parallel moves `(d, d)` and the one exceptional move `(D, D+1)`. -/
def lengths : List Nat := N.fillers ++ N.wires
def game : Game := (N.D, N.D + 1) :: N.lengths.map fun d => (d, d)

/-- The conditions on a circuit in Section 2. (`no_input` is part of the paper's conditions. The form of
Lemma 5 proved in `Board.lean` does not need it.) -/
structure Good : Prop where
  ix_lt : ∀ g ∈ N.gates, N.ix g < N.s
  lev_le : ∀ g ∈ N.gates, N.lev g ≤ 2
  inj : ∀ g ∈ N.gates, ∀ g' ∈ N.gates, N.ix g = N.ix g' → N.lev g = N.lev g' → g = g'
  mid : ∀ g ∈ N.gates, ∀ g' ∈ N.gates, N.ix g = N.ix g' → N.lev g = 1 → g = g'
  src_mem : ∀ g ∈ N.gates, ∀ w ∈ N.ins g, w.1 ∈ N.gates
  ne : ∀ g ∈ N.gates, ∀ w ∈ N.ins g, w.1 ≠ g
  mid_end : ∀ g ∈ N.gates, ∀ w ∈ N.ins g, N.lev w.1 = 1 ∨ N.lev g = 1
  no_input : ∀ g ∈ N.gates, N.lev g = 0 → N.ins g = []
  fwd : ∀ g ∈ N.gates, ∀ w ∈ N.ins g, w.2 = 0 →
    N.lev w.1 < N.lev g ∨ (N.lev w.1 = N.lev g ∧ N.ix w.1 < N.ix g)
  mate_mem : ∀ g ∈ N.gates, N.lev g = 0 → N.mate g ∈ N.gates
  mate_lev : ∀ g ∈ N.gates, N.lev g = 0 → N.lev (N.mate g) = 2
  mate_ix : ∀ g ∈ N.gates, N.lev g = 0 → N.ix (N.mate g) = N.ix g

theorem R_pos : 0 < N.R := by unfold R; omega

theorem mem_live {r : Nat} : r ∈ N.live ↔
    (r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 16 ∨ r = 17) ∨ ∃ g ∈ N.gates, N.addr g = r := by
  simp [live, guards, or_assoc]

variable {N}

/-- The form of a gate address, linear in `R` and the mark. -/
theorem addr_form (G : N.Good) {g : γ} (hg : g ∈ N.gates) :
    ∃ m, m = mark N.s (N.ix g) ∧ m < N.R ∧
      ((N.lev g = 0 ∧ N.addr g = 40 * (6 * N.R + m)) ∨
       (N.lev g = 1 ∧ N.addr g = 40 * (8 * N.R + m)) ∨
       (N.lev g = 2 ∧ N.addr g = 40 * (10 * N.R + m))) := by
  refine ⟨_, rfl, mark_lt (G.ix_lt g hg), ?_⟩
  have := G.lev_le g hg
  unfold addr
  have h : N.lev g = 0 ∨ N.lev g = 1 ∨ N.lev g = 2 := by omega
  rcases h with h | h | h
  · left; rw [h]; omega
  · right; left; rw [h]; omega
  · right; right; rw [h]; omega

theorem addr_inj (G : N.Good) {g g' : γ} (hg : g ∈ N.gates) (hg' : g' ∈ N.gates)
    (h : N.addr g = N.addr g') : g = g' := by
  obtain ⟨m, e, l, a⟩ := addr_form G hg
  obtain ⟨m', e', l', a'⟩ := addr_form G hg'
  have : N.lev g = N.lev g' ∧ m = m' := by omega
  exact G.inj g hg g' hg' (mark_inj (by rw [← e, ← e', this.2])) this.1

theorem live_lt (G : N.Good) {r : Nat} (h : r ∈ N.live) : r < 440 * N.R := by
  have := N.R_pos
  rcases N.mem_live.1 h with h | ⟨g, hg, rfl⟩
  · omega
  · obtain ⟨m, e, l, a⟩ := addr_form G hg
    omega

/-- Lemma 3, wires: the displacement of a wire joins only its own ordered pair. -/
theorem isolation (G : N.Good) {u v : Nat} (hu : u ∈ N.live) (hv : v ∈ N.live) {g f : γ}
    (hg : g ∈ N.gates) (hf : f ∈ N.gates) (hne : f ≠ g) (hm : N.lev f = 1 ∨ N.lev g = 1)
    (h : v + N.addr f = u + N.addr g) : v = N.addr g ∧ u = N.addr f := by
  have hR := N.R_pos
  obtain ⟨mg, eg, lg, ag⟩ := addr_form G hg
  obtain ⟨mf, ef, lf, af⟩ := addr_form G hf
  have hna : N.addr f ≠ N.addr g := fun h => hne (addr_inj G hf hg h)
  rcases N.mem_live.1 hu with hu | ⟨a, ha, rfl⟩ <;> rcases N.mem_live.1 hv with hv | ⟨b, hb, rfl⟩
  · omega
  · obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    have key : N.lev b + N.lev f = N.lev a + N.lev g ∧ mb + mf = ma + mg := by
      apply mul_split (W := 2 * N.R) (by omega) (by omega)
      unfold addr at h
      rw [← eb, ← ea, ← ef, ← eg] at h
      rw [Nat.mul_add, Nat.mul_add]
      omega
    obtain ⟨k1, k2⟩ := key
    rw [ea, eb, ef, eg] at k2
    rcases mark_diff (G.ix_lt b hb) (G.ix_lt a ha) (G.ix_lt g hg) (G.ix_lt f hf) k2 with h1 | h1
    · exfalso
      rcases hm with hm | hm
      · exact hne (G.mid f hf g hg h1.2.symm hm)
      · exact hne (G.mid g hg f hf h1.2 hm).symm
    · rcases hm with hm | hm
      · have : f = a := G.mid f hf a ha h1.2.symm hm
        subst this
        have : b = g := G.inj b hb g hg h1.1 (by omega)
        subst this
        exact ⟨rfl, rfl⟩
      · have : g = b := G.mid g hg b hb h1.1.symm hm
        subst this
        have : a = f := G.inj a ha f hf h1.2 (by omega)
        subst this
        exact ⟨rfl, rfl⟩

/-- Lemma 3, the exceptional displacement joins only outputs to their inputs. -/
theorem isolation_D (G : N.Good) {u v : Nat} (hu : u ∈ N.live) (hv : v ∈ N.live)
    (h : v + 160 * N.R = u) :
    ∃ g ∈ N.gates, N.lev g = 0 ∧ v = N.addr g ∧ u = N.addr (N.mate g) := by
  have hR := N.R_pos
  rcases N.mem_live.1 hu with hu | ⟨a, ha, rfl⟩ <;> rcases N.mem_live.1 hv with hv | ⟨b, hb, rfl⟩
  · omega
  · obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    have k : N.lev b = 0 ∧ N.lev a = 2 ∧ ma = mb := by omega
    refine ⟨b, hb, k.1, rfl, ?_⟩
    have : a = N.mate b := by
      apply G.inj a ha _ (G.mate_mem b hb k.1)
      · rw [G.mate_ix b hb k.1]
        exact mark_inj (by rw [← ea, ← eb, k.2.2])
      · rw [G.mate_lev b hb k.1, k.2.1]
    rw [this]

/-- Lemma 3, displacement `D+1` joins no reserved residues. -/
theorem isolation_D1 (G : N.Good) {u v : Nat} (hu : u ∈ N.live) (hv : v ∈ N.live)
    (h : v + 160 * N.R = u + 1) : False := by
  have hR := N.R_pos
  rcases N.mem_live.1 hu with hu | ⟨a, ha, rfl⟩ <;> rcases N.mem_live.1 hv with hv | ⟨b, hb, rfl⟩
  · omega
  · obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    omega

theorem isDiff_iff {d : Nat} : N.isDiff d = true ↔
    ∃ v ∈ N.live, ∃ u ∈ N.live, v = u + d ∨ v + N.W = u + d := by
  simp [isDiff]

theorem mem_fillers {d : Nat} : d ∈ N.fillers ↔ d < N.W ∧ N.isDiff d = false := by
  simp [fillers]

/-- The residues that differences of reserved residues can have (weakened to conditions modulo 40). -/
def InGroup (R d : Nat) : Prop :=
    (d % 40 = 0 ∧ (d < 200 * R ∨ 760 * R < d)) ∨
    (d ≤ 17 ∧ d % 4 ≠ 2 ∧ d ≠ 7 ∧ d ≠ 8 ∧ d ≠ 9) ∨
    (960 * R ≤ d + 17 ∧ (960 * R - d) % 4 ≠ 2 ∧
      960 * R ≠ d + 7 ∧ 960 * R ≠ d + 8 ∧ 960 * R ≠ d + 9) ∨
    (240 * R ≤ d + 17 ∧ d < 440 * R ∧
      (d % 40 = 0 ∨ d % 40 = 39 ∨ d % 40 = 36 ∨ d % 40 = 35 ∨ d % 40 = 24 ∨ d % 40 = 23)) ∨
    (520 * R < d ∧ d ≤ 720 * R + 17 ∧
      (d % 40 = 0 ∨ d % 40 = 1 ∨ d % 40 = 4 ∨ d % 40 = 5 ∨ d % 40 = 16 ∨ d % 40 = 17))

theorem diff_groups (G : N.Good) {d : Nat} (hd : d < N.W) (h : N.isDiff d = true) :
    InGroup N.R d ∧
    (d % 40 = 0 → 240 * N.R ≤ d + 17 → d < 440 * N.R → ∃ g ∈ N.gates, N.addr g = d) := by
  have hR := N.R_pos
  have hW : N.W = 960 * N.R := rfl
  unfold InGroup
  obtain ⟨v, hv, u, hu, h⟩ := isDiff_iff.1 h
  rcases N.mem_live.1 hu with hu | ⟨a, ha, rfl⟩ <;> rcases N.mem_live.1 hv with hv | ⟨b, hb, rfl⟩
  · refine ⟨?_, fun _ _ _ => by omega⟩
    rcases h with h | h
    · right; left; omega
    · right; right; left; omega
  · obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    refine ⟨?_, fun _ _ _ => ⟨b, hb, by omega⟩⟩
    right; right; right; left; omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    refine ⟨?_, fun _ _ _ => by omega⟩
    right; right; right; right; omega
  · obtain ⟨ma, ea, la, aa⟩ := addr_form G ha
    obtain ⟨mb, eb, lb, ab⟩ := addr_form G hb
    refine ⟨?_, fun _ _ _ => by omega⟩
    left; omega

set_option maxHeartbeats 1000000 in
/-- Two consecutive members of the groups. -/
theorem consecutive {R r : Nat} (hR : 0 < R) (hr : r < 960 * R) (g0 : InGroup R r)
    (g1 : InGroup R (r - 1)) (ng : ¬ (r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 16 ∨ r = 17))
    (na : ¬ (r % 40 = 0 ∧ 240 * R ≤ r + 17 ∧ r < 440 * R)) :
    r = 12 ∨ r = 13 ∨ r + 4 = 960 * R ∨ r + 3 = 960 * R ∨ r + 12 = 960 * R ∨ r + 11 = 960 * R ∨
      r + 16 = 960 * R ∨ r + 15 = 960 * R ∨
      (240 * R ≤ r + 17 ∧ r < 440 * R ∧ (r % 40 = 36 ∨ r % 40 = 24)) ∨
      (520 * R < r ∧ r ≤ 720 * R + 18 ∧ (r % 40 = 1 ∨ r % 40 = 5 ∨ r % 40 = 17)) := by
  unfold InGroup at g0 g1
  rcases g1 with g1 | g1 | g1 | g1 | g1 <;> rcases g0 with g0 | g0 | g0 | g0 | g0 <;> omega

theorem step4 {R r : Nat} (hR : 0 < R)
    (h : r = 12 ∨ r = 13 ∨ r + 4 = 960 * R ∨ r + 3 = 960 * R ∨
      (520 * R < r ∧ r ≤ 720 * R + 18 ∧ r % 40 = 17)) : ¬ InGroup R (r - 4) := by
  unfold InGroup
  rintro (g | g | g | g | g) <;> omega

theorem step16 {R r : Nat} (hR : 0 < R)
    (h : r + 12 = 960 * R ∨ r + 11 = 960 * R ∨ r + 16 = 960 * R ∨ r + 15 = 960 * R ∨
      (240 * R ≤ r + 17 ∧ r < 440 * R ∧ (r % 40 = 36 ∨ r % 40 = 24)) ∨
      (520 * R < r ∧ r ≤ 720 * R + 18 ∧ (r % 40 = 1 ∨ r % 40 = 5))) :
    ¬ InGroup R (r - 16) := by
  unfold InGroup
  rintro (g | g | g | g | g) <;> omega

/-- Lemma 4: every unused residue is a filler above a guard. -/
theorem cover (G : N.Good) {r : Nat} (hr : r < N.W) (hl : r ∉ N.live) :
    ∃ g ∈ guards, ∃ d ∈ N.fillers, 0 < d ∧ r = g + d := by
  have hR := N.R_pos
  have hW : N.W = 960 * N.R := rfl
  have hl' := fun h => hl (N.mem_live.2 h)
  have ng : ¬ (r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 16 ∨ r = 17) := fun h => hl' (Or.inl h)
  have try_ : ∀ g, (g = 0 ∨ g = 1 ∨ g = 4 ∨ g = 16) → g < r → ¬ InGroup N.R (r - g) →
      ∃ g ∈ guards, ∃ d ∈ N.fillers, 0 < d ∧ r = g + d := by
    intro g hg hgr hd
    refine ⟨g, by simp [guards]; omega, r - g, mem_fillers.2 ⟨by omega, ?_⟩, by omega,
      by omega⟩
    cases h : N.isDiff (r - g) with
    | false => rfl
    | true => exact absurd (diff_groups G (by omega) h).1 hd
  cases h0 : N.isDiff r with
  | false => exact ⟨0, by simp [guards], r, mem_fillers.2 ⟨hr, h0⟩, by omega, by omega⟩
  | true =>
  obtain ⟨g0, a0⟩ := diff_groups G hr h0
  by_cases g1 : InGroup N.R (r - 1)
  · have na : ¬ (r % 40 = 0 ∧ 240 * N.R ≤ r + 17 ∧ r < 440 * N.R) :=
      fun h => hl' (Or.inr (a0 h.1 h.2.1 h.2.2))
    have key := consecutive hR (hW ▸ hr) g0 g1 ng na
    by_cases h4 : r = 12 ∨ r = 13 ∨ r + 4 = 960 * N.R ∨ r + 3 = 960 * N.R ∨
        (520 * N.R < r ∧ r ≤ 720 * N.R + 18 ∧ r % 40 = 17)
    · exact try_ 4 (by omega) (by omega) (step4 hR h4)
    · exact try_ 16 (by omega) (by omega) (step16 hR (by omega))
  · exact try_ 1 (by omega) (by omega) g1

end Net
end TwoHeap
