import TwoHeap.Round
/-!
# The drifting track as an automaton, and when its cells settle
-/
namespace TwoHeap

theorem mem_bools (b : Bool) : b ∈ [true, false] := by cases b <;> simp

namespace Machine

def allSig : List Sig :=
  let B := [true, false]
  B.flatMap fun x1 => B.flatMap fun x2 => B.flatMap fun x3 => B.flatMap fun x4 =>
  B.flatMap fun x5 => B.flatMap fun x6 => B.flatMap fun x7 => B.flatMap fun x8 =>
  B.flatMap fun x9 => B.flatMap fun x10 => B.flatMap fun x11 => B.flatMap fun x12 =>
  B.flatMap fun x13 => B.flatMap fun x14 => B.flatMap fun x15 => B.map fun x16 =>
    ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16⟩

theorem mem_allSig (s : Sig) : s ∈ allSig := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16⟩ := s
  unfold allSig
  exact List.mem_flatMap.2 ⟨x1, mem_bools _, List.mem_flatMap.2 ⟨x2, mem_bools _,
    List.mem_flatMap.2 ⟨x3, mem_bools _, List.mem_flatMap.2 ⟨x4, mem_bools _,
    List.mem_flatMap.2 ⟨x5, mem_bools _, List.mem_flatMap.2 ⟨x6, mem_bools _,
    List.mem_flatMap.2 ⟨x7, mem_bools _, List.mem_flatMap.2 ⟨x8, mem_bools _,
    List.mem_flatMap.2 ⟨x9, mem_bools _, List.mem_flatMap.2 ⟨x10, mem_bools _,
    List.mem_flatMap.2 ⟨x11, mem_bools _, List.mem_flatMap.2 ⟨x12, mem_bools _,
    List.mem_flatMap.2 ⟨x13, mem_bools _, List.mem_flatMap.2 ⟨x14, mem_bools _,
    List.mem_flatMap.2 ⟨x15, mem_bools _, List.mem_map_of_mem (mem_bools x16)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def allD (M : Machine) : List M.DCell :=
  allSig.flatMap fun s => (M.auto 0).cells.flatMap fun c => (M.auto 0).cells.flatMap fun p =>
    (M.auto 0).cells.map fun pp => ⟨s, c, p, pp⟩

theorem mem_allD (M : Machine) (d : M.DCell) : d ∈ M.allD := by
  obtain ⟨s, c, p, pp⟩ := d
  exact List.mem_flatMap.2 ⟨s, mem_allSig s, List.mem_flatMap.2 ⟨c, (M.auto 0).all c,
    List.mem_flatMap.2 ⟨p, (M.auto 0).all p, List.mem_map_of_mem ((M.auto 0).all pp)⟩⟩⟩

/-- The drifting track of `M` with reports in state `q`, for inputs made of the symbol `a`. Its
states are coded by one bit each. -/
def drift (M : Machine) (a : Fin (M.m + 1)) (q : Fin (M.n + 1)) : Automaton where
  Cell := M.DCell
  cells := M.allD
  all := M.mem_allD
  blank := M.dblank
  rule := fun _ => M.drule q
  quiet := fun _ => by
    have h : Quiet M.dblank := by simp [Quiet, dblank, noSig]
    exact M.drule_still q h h h rfl
  head := ⟨{ noSig with reg := true, k := true, z := true }, ⟨a, some 0, true, false⟩, M.nil, M.nil⟩
  mark := ⟨{ noSig with reg := true }, ⟨a, none, false, false⟩, M.nil, M.nil⟩
  bits := M.allD.length
  bit := fun c k => decide (c ≠ M.dblank ∧ M.allD[k]? = some c)
  bit_blank := by intro k _; simp
  bit_inj := by
    intro a b h
    have one : ∀ a b : M.DCell, (∀ k, k < M.allD.length → decide (a ≠ M.dblank ∧
        M.allD[k]? = some a) = decide (b ≠ M.dblank ∧ M.allD[k]? = some b)) →
        a ≠ M.dblank → a = b := by
      intro a b h ha
      obtain ⟨k, hk, e⟩ := List.getElem_of_mem (M.mem_allD a)
      have e' : M.allD[k]? = some a := by rw [List.getElem?_eq_getElem hk, e]
      have := h k hk
      rw [decide_eq_decide, e'] at this
      exact Option.some.inj (this.1 ⟨ha, rfl⟩).2
    by_cases ha : a = M.dblank
    · by_cases hb : b = M.dblank
      · rw [ha, hb]
      · exact (one b a (fun k hk => (h k hk).symm) hb).symm
    · exact one a b h ha

attribute [irreducible] allSig allD

section
variable (M : Machine) (a : Fin (M.m + 1)) (q : Fin (M.n + 1)) {len : Nat}

theorem drift_start (hl : 0 < len) :
    Start (M.conf a (some (len + 1))) len 0 ((M.drift a q).run (some (len + 1)) 0) := by
  have val : ∀ x : Int, (M.drift a q).run (some (len + 1)) 0 x =
      if x = 0 then (M.drift a q).head else if 0 < x ∧ x < len then (M.drift a q).mark
        else M.dblank := by
    intro x
    unfold Automaton.run inside
    have : (0 < x ∧ decide ((x + 1).toNat < len + 1) = true) ↔ (0 < x ∧ x < len) := by
      rw [decide_eq_true_eq]; omega
    simp only [this]; rfl
  refine ⟨?_, ?_⟩
  · constructor
    all_goals
      intro x
      rw [val]
      by_cases h0 : x = 0
      · rw [if_pos h0]; simp [drift, noSig, h0, hl]
      · rw [if_neg h0]
        by_cases h1 : 0 < x ∧ x < len
        · rw [if_pos h1]; simp [drift, noSig, h0]; try omega
        · rw [if_neg h1]; simp [dblank, noSig, h0]; try omega
  · intro x hx
    rw [val]
    unfold conf Automaton.run inside
    have h2 : (0 < x - (0 : Nat) ∧ decide ((x - (0 : Nat) + 1).toNat < len + 1) = true) ↔
        (0 < x ∧ x < len) := by rw [decide_eq_true_eq]; omega
    have h3 : (x - (0 : Nat) = 0) ↔ x = 0 := by omega
    simp only [h2, h3]
    split
    · rfl
    · split <;> rfl

/-- The head is on cell `P` in state `q` one step after `n`. -/
def Rep (len n : Nat) : Prop := (M.config (M.seed a (some (len + 1))) (n + 1)).state = q
def place (len n : Nat) : Int := (M.config (M.seed a (some (len + 1))) (n + 1)).pos

variable {M a q}

theorem conf_ok (hl : 0 < len) (h : ∀ t, 0 ≤ (M.config (M.seed a (some (len + 1))) t).pos)
    (n : Nat) : Conf (M.conf a (some (len + 1))) len q n (M.place a len n) (M.Rep a q len n) where
  step := M.conf_step a _ n
  left := M.conf_left a _ h n
  rep := M.rep_conf a _ q (n + 1)
  pos := h (n + 1)
  right := fun m _ i hi => M.conf_right a hl m i hi

/-- The times at which the rounds begin. -/
theorem rounds (hl : 0 < len) (h : ∀ t, 0 ≤ (M.config (M.seed a (some (len + 1))) t).pos) :
    ∃ T : Nat → Nat, T 0 = 0 ∧ ∀ n, RoundOf (M.conf a (some (len + 1))) len n (M.place a len n)
      (M.Rep a q len n) ((M.drift a q).run (some (len + 1))) (T n) (T (n + 1)) := by
  have ex := fun n t hs => round (conf_ok (q := q) hl h n) hl
    ((M.drift a q).run (some (len + 1))) (fun _ => rfl) t hs
  let f : ∀ n, { t // Start (M.conf a (some (len + 1))) len n
      ((M.drift a q).run (some (len + 1)) t) } := fun n =>
    Nat.rec ⟨0, M.drift_start a q hl⟩ (fun n p => ⟨(ex n p.1 p.2).choose,
      (ex n p.1 p.2).choose_spec.next⟩) n
  exact ⟨fun n => (f n).1, rfl, fun n => (ex n (f n).1 (f n).2).choose_spec⟩

theorem still_step {t : Nat} {x : Int} {e : Option Nat}
    (h : ∀ y, x - 1 ≤ y → y ≤ x + 1 → Quiet ((M.drift a q).run e t y) ∧
      ((M.drift a q).run e t y).sig.a1 = false) :
    (M.drift a q).run e (t + 1) x = (M.drift a q).run e t x :=
  M.drule_still q (h _ (by omega) (by omega)).1 (h _ (by omega) (by omega)).1
    (h _ (by omega) (by omega)).1 (h _ (by omega) (by omega)).2

theorem mono_of {T : Nat → Nat} (h : ∀ n, T n + n + 1 ≤ T (n + 1)) {m n : Nat} (hmn : m ≤ n) :
    T m ≤ T n := by
  induction n with
  | zero => rw [Nat.le_zero.1 hmn]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n + 1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega); have := h n; omega

theorem square_le {T : Nat → Nat} (h : ∀ n, T n + n + 1 ≤ T (n + 1)) (n : Nat) :
    n * n + n ≤ 2 * T n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := h n
    have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.mul_add, Nat.add_mul]; omega
    omega

theorem find_round {T : Nat → Nat} (h0 : T 0 = 0) (h : ∀ n, T n + n + 1 ≤ T (n + 1)) (t : Nat) :
    ∃ n, T n ≤ t ∧ t < T (n + 1) := by
  induction t with
  | zero => exact ⟨0, by omega, by have := h 0; omega⟩
  | succ t ih =>
    obtain ⟨n, h1, h2⟩ := ih
    by_cases h3 : t + 1 < T (n + 1)
    · exact ⟨n, by omega, h3⟩
    · exact ⟨n + 1, by omega, by have := h (n + 1); omega⟩

theorem drift_sublinear (hl : 0 < len)
    (h : ∀ t, 0 ≤ (M.config (M.seed a (some (len + 1))) t).pos) :
    (M.drift a q).Sublinear (len + 1) := by
  obtain ⟨T, T0, hT⟩ := rounds (q := q) hl h
  have hm := fun n => (hT n).long
  have out : ∀ (t n : Nat), t < T (n + 1) → ∀ x : Int, (x < -1 ∨ len + 2 * n + 2 < x) →
      (M.drift a q).run (some (len + 1)) t x = M.dblank := by
    intro t
    induction t with
    | zero =>
      intro n _ x hx
      unfold Automaton.run inside
      rw [if_neg (by omega), if_neg]
      · rfl
      · rw [decide_eq_true_eq]; omega
    | succ t ih =>
      intro n ht x hx
      rw [still_step, ih n (by omega) x hx]
      intro y h1 h2
      obtain ⟨n', h3, h4⟩ := find_round T0 hm t
      have hn : n' ≤ n := by
        by_cases c : n' ≤ n
        · exact c
        · have := mono_of hm (show n + 1 ≤ n' by omega); omega
      exact (hT n').within t h3 h4 0 (by omega) (fun _ _ => h (n' + 1)) y (by omega)
  intro k
  refine ⟨T (4 * k + 2 * k * (len + 2) + 1), fun t ht j hj => ?_⟩
  obtain ⟨n, h1, h2⟩ := find_round T0 hm t
  have hn : 4 * k + 2 * k * (len + 2) + 1 ≤ n := by
    by_cases c : 4 * k + 2 * k * (len + 2) + 1 ≤ n
    · exact c
    · have := mono_of hm (show n + 1 ≤ 4 * k + 2 * k * (len + 2) + 1 by omega); omega
  have hj' : j.natAbs ≤ len + 2 * n + 2 := by
    by_cases c : j < -1 ∨ len + 2 * n + 2 < j
    · exact absurd (out t n h2 j c) hj
    · omega
  have h3 := square_le hm n
  have h4 : k * j.natAbs ≤ k * (len + 2 * n + 2) := Nat.mul_le_mul_left _ hj'
  have h5 : (4 * k + 2 * k * (len + 2) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hn
  have h6 : 2 * k * (len + 2) * 1 ≤ 2 * k * (len + 2) * n := Nat.mul_le_mul_left _ (by omega)
  have h7 : k * (len + 2 * n + 2) = k * (len + 2) + 2 * (k * n) := by
    simp only [Nat.mul_add, Nat.mul_left_comm k 2 n]; omega
  have h8 : (4 * k + 2 * k * (len + 2) + 1) * n = 4 * (k * n) + 2 * k * (len + 2) * n + n := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 4]
  have h9 : 2 * k * (len + 2) = 2 * (k * (len + 2)) := Nat.mul_assoc _ _ _
  omega

/-- A cell settles if the columns up to its right neighbour are reported finitely often. -/
theorem drift_settles (hl : 0 < len)
    (h : ∀ t, 0 ≤ (M.config (M.seed a (some (len + 1))) t).pos) (x : Int) (N : Nat)
    (hN : ∀ n, N ≤ n → M.Rep a q len n → x + 2 ≤ M.place a len n) :
    EP fun t => (M.drift a q).run (some (len + 1)) t x := by
  obtain ⟨T, T0, hT⟩ := rounds (q := q) hl h
  have hm := fun n => (hT n).long
  refine ⟨T (N + (x + 2).toNat), 1, by omega, fun t ht => still_step fun y h1 h2 => ?_⟩
  obtain ⟨n, h3, h4⟩ := find_round T0 hm t
  have hn : N + (x + 2).toNat ≤ n := by
    by_cases c : N + (x + 2).toNat ≤ n
    · exact c
    · have := mono_of hm (show n + 1 ≤ N + (x + 2).toNat by omega); omega
  exact (hT n).within t h3 h4 (x + 2) (by omega) (fun h _ => hN n (by omega) h) y (by omega)

/-- A column reported infinitely often is not eventually periodic. -/
theorem drift_not_ep (hl : 0 < len)
    (h : ∀ t, 0 ≤ (M.config (M.seed a (some (len + 1))) t).pos) (j : Nat)
    (hj : ∀ N, ∃ n, N ≤ n ∧ M.Rep a q len n ∧ M.place a len n = j) :
    ¬ EP fun t => (M.drift a q).run (some (len + 1)) t j := by
  intro hE
  obtain ⟨N, U, hU, hp⟩ := hE.map fun c : M.DCell => c.sig.t0
  obtain ⟨T, T0, hT⟩ := rounds (q := q) hl h
  have hm := fun n => (hT n).long
  obtain ⟨n, hn, hr, hP⟩ := hj (N + U + j)
  obtain ⟨s, h1, h2, h3⟩ := (hT n).hit hr (by omega)
  rw [hP] at h3
  have h9 : ∀ m, m ≤ T m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih => have := hm m; omega
  have hs : N ≤ s := by have := h9 n; omega
  -- the first time congruent to `s` in the next round
  let k := (T (n + 1) - s + U - 1) / U
  have hk := Nat.div_add_mod (T (n + 1) - s + U - 1) U
  have hk' := Nat.mod_lt (T (n + 1) - s + U - 1) hU
  have := EP.iter (f := fun t => ((M.drift a q).run (some (len + 1)) t j).sig.t0) hp k s hs
  simp only at this
  rw [h3, (hT (n + 1)).early (s + U * k) (by show _ ≤ s + U * (_ / U); omega)
    (by show s + U * (_ / U) ≤ _; omega)] at this
  exact absurd this (by simp)

end
end Machine
end TwoHeap
