/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

public import ProblemExtraction

public section

problem_file {
  tags := [.Combinatorics]
  solutionImportedFrom :=
    "https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo2024Q5.lean",
}


/-!
# International Mathematical Olympiad 2024, Problem 5

Turbo the snail plays a game on a board with $2024$ rows and $2023$ columns. There are hidden
monsters in $2022$ of the cells. Initially, Turbo does not know where any of the monsters are,
but he knows that there is exactly one monster in each row except the first row and the last
row, and that each column contains at most one monster.

Turbo makes a series of attempts to go from the first row to the last row. On each attempt,
he chooses to start on any cell in the first row, then repeatedly moves to an adjacent cell
sharing a common side. (He is allowed to return to a previously visited cell.) If he reaches a
cell with a monster, his attempt ends and he is transported back to the first row to start a
new attempt. The monsters do not move, and Turbo remembers whether or not each cell he has
visited contains a monster. If he reaches any cell in the last row, his attempt ends and the
game is over.

Determine the minimum value of $n$ for which Turbo has a strategy that guarantees reaching
the last row on the $n$th attempt or earlier, regardless of the locations of the monsters.
-/

namespace Imo2024P5

/-! ### Definitions for setting up the problem -/

-- There are N monsters, N+1 columns and N+2 rows.
variable {N : ℕ}

/-- A cell on the board for the game. -/
abbrev Cell (N : ℕ) : Type := Fin (N + 2) × Fin (N + 1)

/-- A row that is neither the first nor the last (and thus contains a monster). -/
abbrev InteriorRow (N : ℕ) : Type := (Set.Icc 1 ⟨N, by lia⟩ : Set (Fin (N + 2)))

/-- Data for valid positions of the monsters. -/
abbrev MonsterData (N : ℕ) : Type := InteriorRow N ↪ Fin (N + 1)

/-- The cells with monsters as a Set, given an injection from rows to columns. -/
def MonsterData.monsterCells (m : MonsterData N) :
    Set (Cell N) :=
  Set.range (fun x : InteriorRow N ↦ ((x : Fin (N + 2)), m x))

/-- Whether two cells are adjacent. -/
def Adjacent (x y : Cell N) : Prop :=
  Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1

/-- A valid path from the first to the last row. -/
structure Path (N : ℕ) where
  /-- The cells on the path. -/
  cells : List (Cell N)
  nonempty : cells ≠ []
  head_first_row : (cells.head nonempty).1 = 0
  last_last_row : (cells.getLast nonempty).1 = Fin.last (N + 1)
  valid_move_seq : cells.IsChain Adjacent

/-- The first monster on a path, or `none`. -/
noncomputable def Path.firstMonster (p : Path N) (m : MonsterData N) : Option (Cell N) :=
  let := Classical.propDecidable
  p.cells.find? (fun x ↦ (x ∈ m.monsterCells : Bool))

/-- A strategy, given the results of initial attempts, returns a path for the next attempt. -/
abbrev Strategy (N : ℕ) : Type := ⦃k : ℕ⦄ → (Fin k → Option (Cell N)) → Path N

/-- Playing a strategy, k attempts. -/
noncomputable def Strategy.play (s : Strategy N) (m : MonsterData N) :
    (k : ℕ) → Fin k → Option (Cell N)
| 0 => Fin.elim0
| k + 1 => Fin.snoc (s.play m k) ((s (s.play m k)).firstMonster m)

/-- The predicate for a strategy winning within the given number of attempts. -/
def Strategy.WinsIn (s : Strategy N) (m : MonsterData N) (k : ℕ) : Prop :=
  none ∈ Set.range (s.play m k)

/-- Whether a strategy forces a win within the given number of attempts. -/
def Strategy.ForcesWinIn (s : Strategy N) (k : ℕ) : Prop :=
  ∀ m, s.WinsIn m k

snip begin

/-
We follow the standard strategy and lower bound for IMO 2024 Problem 5.
- Lower bound (`3 ≤ k`): On the first attempt, Turbo's path enters row 1 for the first time at
  some cell `m₁ = (1, c₁)` (after visiting only row 0); placing a monster at `m₁` stops the first
  attempt at `m₁`. On the second attempt, Turbo's path enters row 2 for the first time at some cell
  `m₂ = (2, c₂)` immediately after `(1, c₂)`. If `c₂ = c₁` then the second attempt hits `m₁`;
  otherwise placing a second monster at `m₂` stops the second attempt.
- Upper bound (`k = 3`):
  1. Attempt 1 sweeps row 1 from left to right and locates its monster `(1, c₁)`.
  2. If `c₁` is not on the left or right edge (`0 < c₁ < N`), Attempt 2 bypasses `(1, c₁)` via
     `(2, c₁ - 1)` into column `c₁` and straight down to the last row, while Attempt 3 bypasses via
     `(2, c₁ + 1)` into column `c₁`. At most one of `(2, c₁ - 1)` and `(2, c₁ + 1)` has a monster,
     so one of Attempts 2 and 3 succeeds.
  3. If `c₁ = 0`, Attempt 2 zigzags along `(0, 1), (1, 1), (1, 2), (2, 2), ..., (N, N), (N + 1, N)`.
     If it hits a first monster `x` in row `r` (`2 ≤ r ≤ N`), then `r ≤ x.2` and every cell of the
     zigzag up to `(r - 1, r - 1)` is monster-free; Attempt 3 follows the zigzag to `(r - 1, r - 1)`,
     steps to `(r, r - 1)`, walks left along row `r` to `(r, 0)`, and goes straight down column `0`.
  4. If `c₁ = N`, Attempts 2 and 3 are the horizontal reflections of the `c₁ = 0` case.
-/

/-! ### Basic lemmas about `MonsterData` and reflection -/

/-- Reflecting a cell horizontally across the board. -/
def Cell.reflect (c : Cell N) : Cell N := (c.1, c.2.rev)

/-- Reflecting monster positions horizontally across the board. -/
def MonsterData.reflect (m : MonsterData N) : MonsterData N :=
  m.trans ⟨Fin.rev, Fin.rev_injective⟩

lemma MonsterData.reflect_mem_iff {m : MonsterData N} {c : Cell N} :
    c.reflect ∈ m.monsterCells ↔ c ∈ m.reflect.monsterCells := by
  simp only [monsterCells, reflect, Cell.reflect, Set.mem_range, Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk, Prod.ext_iff]
  constructor <;> rintro ⟨r, h1, h2⟩ <;> exact ⟨r, h1, by simpa using congrArg Fin.rev h2⟩

lemma MonsterData.row_bounds {m : MonsterData N} {c : Cell N} (hc : c ∈ m.monsterCells) :
    1 ≤ (c.1 : ℕ) ∧ (c.1 : ℕ) ≤ N := by
  rcases hc with ⟨⟨r, h1, hN⟩, rfl⟩
  exact ⟨Fin.le_def.1 h1, Fin.le_def.1 hN⟩

lemma MonsterData.eq_of_fst_eq {m : MonsterData N} {x y : Cell N}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (h : x.1 = y.1) : x = y := by
  rcases hx with ⟨r₁, rfl⟩
  rcases hy with ⟨r₂, rfl⟩
  obtain rfl : r₁ = r₂ := Subtype.ext h
  rfl

lemma MonsterData.eq_of_snd_eq {m : MonsterData N} {x y : Cell N}
    (hx : x ∈ m.monsterCells) (hy : y ∈ m.monsterCells) (h : x.2 = y.2) : x = y := by
  rcases hx with ⟨r₁, rfl⟩
  rcases hy with ⟨r₂, rfl⟩
  obtain rfl : r₁ = r₂ := m.injective h
  rfl

lemma MonsterData.exists_in_row (m : MonsterData N) {r : Fin (N + 2)}
    (h1 : 1 ≤ (r : ℕ)) (hN : (r : ℕ) ≤ N) : ∃ c, (r, c) ∈ m.monsterCells :=
  ⟨m ⟨r, Fin.le_def.2 h1, Fin.le_def.2 hN⟩, ⟨⟨r, Fin.le_def.2 h1, Fin.le_def.2 hN⟩, rfl⟩⟩

/-! ### Basic lemmas about `Path` and `Strategy` -/

lemma Path.firstMonster_eq_none {p : Path N} {m : MonsterData N} :
    p.firstMonster m = none ↔ ∀ x ∈ p.cells, x ∉ m.monsterCells := by
  simp [Path.firstMonster]

lemma Path.mem_of_firstMonster_eq_some {p : Path N} {m : MonsterData N} {c : Cell N}
    (h : p.firstMonster m = some c) : c ∈ p.cells ∧ c ∈ m.monsterCells := by
  classical
  unfold firstMonster at h
  have h₂ := List.find?_some h
  simp only [decide_eq_true_eq] at h₂
  exact ⟨List.mem_of_find?_eq_some h, h₂⟩

lemma Path.firstMonster_eq_some_of_split {p : Path N} {m : MonsterData N}
    {l₁ l₂ : List (Cell N)} {x : Cell N}
    (hsplit : p.cells = l₁ ++ x :: l₂)
    (hl₁ : ∀ y ∈ l₁, y ∉ m.monsterCells) (hx : x ∈ m.monsterCells) :
    p.firstMonster m = some x := by
  classical
  unfold firstMonster
  rw [hsplit, List.find?_append, List.find?_eq_none.2 (by simpa using hl₁), Option.none_or,
    List.find?_cons_of_pos (by simpa using hx)]

lemma Path.firstMonster_eq_some_of_unique_prefix {p : Path N} {m : MonsterData N}
    {pre rest : List (Cell N)} {x : Cell N}
    (hsplit : p.cells = pre ++ rest) (hx : x ∈ pre) (hxm : x ∈ m.monsterCells)
    (huniq : ∀ y ∈ pre, y ∈ m.monsterCells → y = x) :
    p.firstMonster m = some x := by
  classical
  unfold firstMonster
  rw [hsplit, List.find?_append]
  cases h : pre.find? (fun y ↦ decide (y ∈ m.monsterCells)) with
  | none => exact absurd hxm (by simpa using List.find?_eq_none.1 h x hx)
  | some y =>
    have hy' := List.find?_some h
    simp only [decide_eq_true_eq] at hy'
    rw [huniq y (List.mem_of_find?_eq_some h) hy', Option.some_or]

lemma Path.not_mem_monsterCells_of_prefix {p : Path N} {m : MonsterData N}
    {pre : List (Cell N)} {x : Cell N}
    (hpre : pre <+: p.cells) (hfm : p.firstMonster m = some x) (hx : x ∉ pre) :
    ∀ y ∈ pre, y ∉ m.monsterCells := by
  classical
  obtain ⟨rest, hcells⟩ := hpre
  unfold firstMonster at hfm
  rw [← hcells, List.find?_append] at hfm
  cases h : pre.find? (fun z ↦ decide (z ∈ m.monsterCells)) with
  | none => intro y hy; simpa using List.find?_eq_none.1 h y hy
  | some z =>
    rw [h, Option.some_or, Option.some.injEq] at hfm
    exact absurd (hfm ▸ List.mem_of_find?_eq_some h) hx

/-- Reflecting a path horizontally across the board. -/
def Path.reflect (p : Path N) : Path N where
  cells := p.cells.map Cell.reflect
  nonempty := mt List.map_eq_nil_iff.1 p.nonempty
  head_first_row := by rw [List.head_map]; exact p.head_first_row
  last_last_row := by rw [List.getLast_map]; exact p.last_last_row
  valid_move_seq := by
    refine List.isChain_map_of_isChain _ ?_ p.valid_move_seq
    intro x y h
    simp only [Adjacent, Nat.dist, Cell.reflect, Fin.val_rev] at h ⊢
    omega

lemma Path.firstMonster_reflect (p : Path N) (m : MonsterData N) :
    p.reflect.firstMonster m = (p.firstMonster m.reflect).map Cell.reflect := by
  simp only [firstMonster, reflect, List.find?_map]
  congr 1
  refine congrArg (fun q ↦ List.find? q p.cells) (funext fun x ↦ ?_)
  simp [MonsterData.reflect_mem_iff]

lemma Strategy.winsIn_zero (s : Strategy N) (m : MonsterData N) : ¬ s.WinsIn m 0 := by
  simp [WinsIn]

lemma Strategy.winsIn_succ (s : Strategy N) (m : MonsterData N) (k : ℕ) :
    s.WinsIn m (k + 1) ↔ s.WinsIn m k ∨ (s (s.play m k)).firstMonster m = none := by
  simp [WinsIn, play, or_comm, eq_comm]

lemma Strategy.WinsIn.mono {s : Strategy N} {m : MonsterData N} {k₁ k₂ : ℕ} (h : s.WinsIn m k₁)
    (hk : k₁ ≤ k₂) : s.WinsIn m k₂ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact (s.winsIn_succ m _).2 (.inl ih)

lemma Strategy.ForcesWinIn.mono {s : Strategy N} {k₁ k₂ : ℕ} (h : s.ForcesWinIn k₁)
    (hk : k₁ ≤ k₂) : s.ForcesWinIn k₂ :=
  fun m ↦ (h m).mono hk

/-! ### Proof of the lower bound -/

private lemma exists_split_row_aux {r : Fin (N + 2)} :
    ∀ {l : List (Cell N)} (hne : l ≠ []),
      (l.head hne).1 < r → r ≤ (l.getLast hne).1 → l.IsChain Adjacent →
      ∃ l₁ c l₂, l = l₁ ++ c :: l₂ ∧ (∀ x ∈ l₁, x.1 < r) ∧
        c.1 = r ∧ (⟨(r : ℕ) - 1, by omega⟩, c.2) ∈ l₁
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, hhead, hlast, _ => absurd (hlast.trans_lt hhead) (lt_irrefl _)
  | a :: b :: t, _, hhead, hlast, hchain => by
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t)] at hhead hlast
    rw [List.isChain_cons_cons] at hchain
    by_cases hb : b.1 < r
    · obtain ⟨l₁, c, l₂, heq, hlt, hcr, hprev⟩ :=
        exists_split_row_aux (List.cons_ne_nil b t) hb hlast hchain.2
      exact ⟨a :: l₁, c, l₂, by simp [heq],
        fun x hx ↦ (List.mem_cons.1 hx).elim (· ▸ hhead) (hlt x),
        hcr, List.mem_cons_of_mem a hprev⟩
    · have hadj := hchain.1
      simp only [Adjacent, Nat.dist] at hadj
      refine ⟨[a], b, t, rfl, by simpa using hhead, ?_, ?_⟩
      · ext; simp only [Fin.lt_def, not_lt] at hhead hb; omega
      · simp only [List.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        simp only [Fin.lt_def, not_lt] at hhead hb
        omega

/-- Every path crosses each nonzero row `r` for the first time at some cell `c` in row `r`,
immediately after visiting `(r - 1, c.2)` and with all earlier cells strictly above row `r`. -/
lemma Path.exists_split_row (p : Path N) {r : Fin (N + 2)} (hr : r ≠ 0) :
    ∃ l₁ c l₂, p.cells = l₁ ++ c :: l₂ ∧
      (∀ x ∈ l₁, x.1 < r) ∧ c.1 = r ∧ (⟨(r : ℕ) - 1, by omega⟩, c.2) ∈ l₁ :=
  exists_split_row_aux p.nonempty
    (by rw [p.head_first_row]; exact Fin.pos_of_ne_zero hr)
    (by rw [p.last_last_row]; exact Fin.le_last r)
    p.valid_move_seq

/-- There exists valid monster data placing row 1's monster in column `c₁`, and (when `c₁ ≠ c₂`)
row 2's monster in column `c₂`. -/
lemma exists_monsterData_row1_row2 (hN : 2 ≤ N) (c₁ c₂ : Fin (N + 1)) :
    ∃ m : MonsterData N, (1, c₁) ∈ m.monsterCells ∧
      (c₁ ≠ c₂ → (⟨2, by omega⟩, c₂) ∈ m.monsterCells) := by
  let base : MonsterData N :=
    ⟨fun ⟨r, _, hrN⟩ ↦ ⟨r.1, Nat.lt_add_one_of_le (Fin.le_def.1 hrN)⟩,
      fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))⟩
  let r1 : InteriorRow N := ⟨1, le_refl _, Fin.le_def.2 (by simp; omega)⟩
  let r2 : InteriorRow N := ⟨⟨2, by omega⟩, Fin.le_def.2 (by simp), Fin.le_def.2 hN⟩
  let m : MonsterData N := (base.setValue r2 c₂).setValue r1 c₁
  refine ⟨m, ⟨r1, by simp [m, r1]⟩, fun hne ↦ ⟨r2, ?_⟩⟩
  have hr21 : r2 ≠ r1 := fun h ↦ by
    have := congrArg (fun x : InteriorRow N ↦ (x.1 : ℕ)) h
    simp [r1, r2] at this
  have hm2 : m r2 = c₂ := by
    rw [show m = (base.setValue r2 c₂).setValue r1 c₁ from rfl,
      Function.Embedding.setValue_eq_of_ne hr21]
    · exact Function.Embedding.setValue_eq _ _ _
    · rw [Function.Embedding.setValue_eq]
      exact hne.symm
  simp [r2, hm2]

lemma Strategy.not_forcesWinIn_two (s : Strategy N) (hN : 2 ≤ N) : ¬ s.ForcesWinIn 2 := by
  intro hf
  obtain ⟨l₁, m1, l₂, hp1, hl1, hm1_row, _⟩ :=
    (s Fin.elim0).exists_split_row (r := 1) (by simp)
  let hist1 : Fin 1 → Option (Cell N) := Fin.snoc Fin.elim0 (some m1)
  obtain ⟨l₁', m2, l₂', hp2, _, hm2_row, hprev⟩ :=
    (s hist1).exists_split_row (r := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
  obtain ⟨m, hm1, hm2⟩ := exists_monsterData_row1_row2 hN m1.2 m2.2
  have hm1' : m1 ∈ m.monsterCells := by
    convert hm1 using 1; exact Prod.ext hm1_row rfl
  have hplay0 : (s Fin.elim0).firstMonster m = some m1 :=
    Path.firstMonster_eq_some_of_split hp1 (fun y hy hym ↦ by
      have h1 := (m.row_bounds hym).1
      have hlt := Fin.lt_def.1 (hl1 y hy)
      simp only [Fin.val_one] at hlt; omega) hm1'
  have hwin := hf m
  simp only [winsIn_succ, winsIn_zero, false_or] at hwin
  rcases hwin with h0 | h1
  · exact Option.some_ne_none m1 (hplay0.symm.trans h0)
  · have hplay1 : s.play m 1 = hist1 := by simp [Strategy.play, hist1, hplay0]
    rw [hplay1, Path.firstMonster_eq_none] at h1
    by_cases hcol : m1.2 = m2.2
    · refine h1 m1 ?_ hm1'
      rw [hp2]
      refine List.mem_append_left _ ?_
      convert hprev using 1
      exact Prod.ext (by simp [hm1_row]) hcol
    · refine h1 m2 (by simp [hp2]) ?_
      convert hm2 hcol using 1
      exact Prod.ext hm2_row rfl

lemma Strategy.ForcesWinIn.three_le {s : Strategy N} {k : ℕ} (hf : s.ForcesWinIn k)
    (hN : 2 ≤ N) : 3 ≤ k := by
  by_contra hk
  exact s.not_forcesWinIn_two hN (hf.mono (by omega))

/-! ### Walks and path segments for the upper bound -/

/-- A valid nonempty sequence of adjacent cells from `u` to `v`. -/
structure Walk (u v : Cell N) where
  cells : List (Cell N)
  nonempty : cells ≠ []
  head_eq : cells.head nonempty = u
  last_eq : cells.getLast nonempty = v
  chain : cells.IsChain Adjacent

/-- A single-cell walk from `u` to `u`. -/
def Walk.single (u : Cell N) : Walk u u where
  cells := [u]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  chain := List.isChain_singleton u

/-- Prepend an adjacent cell to a walk. -/
def Walk.cons {v w : Cell N} (u : Cell N) (p : Walk v w) (hadj : Adjacent u v) : Walk u w where
  cells := u :: p.cells
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := by rw [List.getLast_cons p.nonempty, p.last_eq]
  chain := List.isChain_cons.2
    ⟨by simp [List.head?_eq_some_head p.nonempty, p.head_eq, hadj], p.chain⟩

/-- Concatenate two walks whose meeting endpoints are adjacent. -/
def Walk.append {u v v' w : Cell N} (p : Walk u v) (q : Walk v' w) (hadj : Adjacent v v') :
    Walk u w where
  cells := p.cells ++ q.cells
  nonempty := by simp [p.nonempty]
  head_eq := by rw [List.head_append_of_ne_nil p.nonempty, p.head_eq]
  last_eq := by rw [List.getLast_append_of_ne_nil _ q.nonempty, q.last_eq]
  chain := List.isChain_append.2 ⟨p.chain, q.chain, by
    simp [List.getLast?_eq_some_getLast p.nonempty, List.head?_eq_some_head q.nonempty,
      p.last_eq, q.head_eq, hadj]⟩

/-- Construct a walk from a function on `Fin (n + 1)`. -/
def Walk.ofFn {n : ℕ} (f : Fin (n + 1) → Cell N)
    (ha : ∀ (i : ℕ) (hi : i + 1 < n + 1), Adjacent (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    Walk (f 0) (f (Fin.last n)) where
  cells := List.ofFn f
  nonempty := by simp
  head_eq := by simp
  last_eq := by simp only [List.getLast_ofFn]; rfl
  chain := List.isChain_ofFn.2 ha

/-- Promote a walk from row `0` to row `N + 1` to a `Path`. -/
def Walk.toPath {u v : Cell N} (w : Walk u v) (hu : u.1 = 0) (hv : v.1 = Fin.last (N + 1)) :
    Path N where
  cells := w.cells
  nonempty := w.nonempty
  head_first_row := by rw [w.head_eq, hu]
  last_last_row := by rw [w.last_eq, hv]
  valid_move_seq := w.chain

/-- Vertical walk going straight down column `c` from row `r` to row `N + 1`. -/
def Walk.colDown (c : Fin (N + 1)) (r : ℕ) (hr : r ≤ N + 1) :
    Walk (⟨r, by omega⟩, c) (⟨r + (N + 1 - r), by omega⟩, c) :=
  Walk.ofFn (n := N + 1 - r) (fun i ↦ (⟨r + i.1, by omega⟩, c)) fun i hi ↦ by
    simp only [Adjacent, Nat.dist]; omega

lemma mem_colDown {c : Fin (N + 1)} {r : ℕ} {hr : r ≤ N + 1} {x : Cell N}
    (hx : x ∈ (Walk.colDown c r hr).cells) : x.2 = c ∧ r ≤ (x.1 : ℕ) := by
  rcases List.mem_ofFn.1 hx with ⟨i, rfl⟩
  exact ⟨rfl, by simp⟩

/-- Horizontal walk sweeping all of row `r` from column `0` to column `N`. -/
def Walk.rowRight (r : Fin (N + 2)) : Walk (r, 0) (r, Fin.last N) :=
  Walk.ofFn (n := N) (fun c ↦ (r, c)) fun i hi ↦ by simp [Adjacent, Nat.dist]

/-- Horizontal walk going left along row `r` from column `k` down to column `0`. -/
def Walk.rowLeftToZero (r : Fin (N + 2)) (k : ℕ) (hk : k ≤ N) :
    Walk (r, ⟨k, by omega⟩) (r, ⟨k - k, by omega⟩) :=
  Walk.ofFn (n := k) (fun i ↦ (r, ⟨k - i.1, by omega⟩)) fun i hi ↦ by
    simp only [Adjacent, Nat.dist]; omega

lemma mem_rowLeftToZero {r : Fin (N + 2)} {k : ℕ} {hk : k ≤ N} {x : Cell N}
    (hx : x ∈ (Walk.rowLeftToZero r k hk).cells) : x.1 = r ∧ (x.2 : ℕ) ≤ k := by
  rcases List.mem_ofFn.1 hx with ⟨i, rfl⟩
  exact ⟨rfl, Nat.sub_le k i.1⟩

/-- Zigzag walk from `(0, 1)` to `(k + 1, k + 1)`:
`(0, 1), (1, 1), (1, 2), (2, 2), ..., (k, k + 1), (k + 1, k + 1)`. -/
def Walk.zigzag : (k : ℕ) → (hk : k + 1 ≤ N) →
    Walk (N := N) (0, ⟨1, by omega⟩) (⟨k + 1, by omega⟩, ⟨k + 1, by omega⟩)
  | 0, hk => (Walk.single (1, ⟨1, by omega⟩)).cons (0, ⟨1, by omega⟩) (by simp [Adjacent, Nat.dist])
  | k + 1, hk => (Walk.zigzag k (by omega)).append
      ((Walk.single (⟨k + 2, by omega⟩, ⟨k + 2, by omega⟩)).cons
        (⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩) (by simp [Adjacent, Nat.dist]))
      (by simp [Adjacent, Nat.dist])

lemma mem_zigzag : ∀ {k : ℕ} {hk : k + 1 ≤ N} {x : Cell N},
    x ∈ (Walk.zigzag k hk).cells → (x.1 : ℕ) ≤ k + 1 ∧ (x.1 : ℕ) ≤ (x.2 : ℕ) ∧ 1 ≤ (x.2 : ℕ)
  | 0, _, _, hx => by
    simp only [Walk.zigzag, Walk.cons, Walk.single, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | k + 1, hk, x, hx => by
    simp only [Walk.zigzag, Walk.append, Walk.cons, Walk.single, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · have ⟨h1, h2, h3⟩ := mem_zigzag hx
      exact ⟨by omega, h2, h3⟩
    · simp
    · simp

lemma zigzag_prefix {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hk₂ : k₂ + 1 ≤ N) :
    (Walk.zigzag k₁ (by omega)).cells <+: (Walk.zigzag k₂ hk₂).cells := by
  induction hle with
  | refl => exact List.prefix_refl _
  | step _ ih => exact (ih (by omega)).trans (List.prefix_append _ _)

/-! ### Winning strategy and proof of the upper bound -/

/-- Attempt 1: sweep row 1 from left to right, then go down the rightmost column. -/
def path0 (hN : 2 ≤ N) : Path N :=
  (((Walk.rowRight 1).cons (0, 0) (by simp [Adjacent, Nat.dist])).append
    (Walk.colDown (Fin.last N) 2 (by omega)) (by simp [Adjacent, Nat.dist])).toPath
    rfl (by ext; simp; omega)

/-- Attempts 2 and 3 when `0 < c₁ < N`: go down adjacent column `c'` to row 2, step into column
`c₁`, and go straight down column `c₁`. -/
def bypassPath (hN : 2 ≤ N) (c₁ c' : Fin (N + 1)) (hadj : Nat.dist c₁ c' = 1) : Path N :=
  ((((Walk.single (⟨2, by omega⟩, c')).cons (1, c') (by simp [Adjacent, Nat.dist])).cons
      (0, c') (by simp [Adjacent, Nat.dist])).append
    (Walk.colDown c₁ 2 (by omega)) (by simp only [Adjacent, Nat.dist] at hadj ⊢; omega)).toPath
    rfl (by ext; simp; omega)

/-- Attempt 2 when `c₁ = 0`: zigzag down-right to `(N, N)` and step into `(N + 1, N)`. -/
def path1Edge0 (hN : 2 ≤ N) : Path N :=
  ((Walk.zigzag (N - 1) (by omega)).append (Walk.single (Fin.last (N + 1), Fin.last N))
    (by simp only [Adjacent, Nat.dist, Fin.val_last]; omega)).toPath rfl rfl

/-- Attempt 3 when `c₁ = 0` and Attempt 2 hit a monster in row `r` (`2 ≤ r ≤ N`): follow the
zigzag to `(r - 1, r - 1)`, step down to `(r, r - 1)`, walk left to `(r, 0)`, and go down
column `0`. -/
def path2Edge0 {r : Fin (N + 2)} (hr2 : 2 ≤ (r : ℕ)) (hrN : (r : ℕ) ≤ N) : Path N :=
  (((Walk.zigzag (r.1 - 2) (by omega)).append
      (Walk.rowLeftToZero r (r.1 - 1) (by omega)) (by simp only [Adjacent, Nat.dist]; omega)).append
    (Walk.colDown 0 (r.1 + 1) (by omega)) (by simp [Adjacent, Nat.dist])).toPath
    rfl (by ext; simp; omega)

/-- Wrapper for `path2Edge0` accepting arbitrary `r` for defining the strategy. -/
def path2Edge0Def (hN : 2 ≤ N) (r : Fin (N + 2)) : Path N :=
  if hr : 2 ≤ (r : ℕ) ∧ (r : ℕ) ≤ N then path2Edge0 hr.1 hr.2 else path0 hN

/-- Attempt 2 given the column `c₁` of row 1's monster. -/
def path1 (hN : 2 ≤ N) (c₁ : Fin (N + 1)) : Path N :=
  if hc₀ : c₁ = 0 then path1Edge0 hN
  else if c₁ = Fin.last N then (path1Edge0 hN).reflect
  else bypassPath hN c₁ ⟨c₁.1 - 1, by omega⟩ (by
    simp only [Nat.dist]; have : 0 < c₁.1 := Fin.pos_of_ne_zero hc₀; omega)

/-- Attempt 3 given the column `c₁` of row 1's monster and the row `r` of Attempt 2's monster. -/
def path2 (hN : 2 ≤ N) (c₁ : Fin (N + 1)) (r : Fin (N + 2)) : Path N :=
  if c₁ = 0 then path2Edge0Def hN r
  else if hcN : c₁ = Fin.last N then (path2Edge0Def hN r).reflect
  else bypassPath hN c₁ ⟨c₁.1 + 1, by
    have : c₁.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ c₁.2) (fun h ↦ hcN (Fin.ext h))
    omega⟩ (by simp [Nat.dist])

/-- A strategy that guarantees winning within 3 attempts. -/
def winningStrategy (hN : 2 ≤ N) : Strategy N
  | 0 => fun _ ↦ path0 hN
  | 1 => fun r ↦ path1 hN ((r 0).getD 0).2
  | _ + 2 => fun r ↦ path2 hN ((r 0).getD 0).2 ((r 1).getD 0).1

lemma path0_firstMonster (hN : 2 ≤ N) {m : MonsterData N} {c₁ : Fin (N + 1)}
    (hc₁ : (1, c₁) ∈ m.monsterCells) :
    (path0 hN).firstMonster m = some (1, c₁) := by
  refine Path.firstMonster_eq_some_of_unique_prefix rfl
    (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨c₁, rfl⟩)) hc₁ ?_
  intro y hy hym
  rcases List.mem_cons.1 hy with rfl | hy
  · have := (m.row_bounds hym).1; simp at this
  · rcases List.mem_ofFn.1 hy with ⟨c, rfl⟩
    exact m.eq_of_fst_eq hym hc₁ rfl

lemma bypassPath_firstMonster_eq_none (hN : 2 ≤ N) {m : MonsterData N} {c₁ c' : Fin (N + 1)}
    (hadj : Nat.dist c₁ c' = 1) (hc₁ : (1, c₁) ∈ m.monsterCells)
    (hc₂ : (⟨2, by omega⟩, c') ∉ m.monsterCells) :
    (bypassPath hN c₁ c' hadj).firstMonster m = none := by
  rw [Path.firstMonster_eq_none]
  intro x hx hxm
  simp only [bypassPath, Walk.toPath, Walk.append, Walk.cons, Walk.single, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl) | hx
  · have := (m.row_bounds hxm).1; simp at this
  · have hcc : c' = c₁ := congrArg Prod.snd (m.eq_of_fst_eq hxm hc₁ rfl)
    subst hcc; simp [Nat.dist] at hadj
  · exact hc₂ hxm
  · obtain ⟨hcol, hrow⟩ := mem_colDown hx
    have := congrArg (fun p : Cell N ↦ (p.1 : ℕ)) (m.eq_of_snd_eq hxm hc₁ hcol)
    simp at this; omega

lemma edge0_win (hN : 2 ≤ N) {m : MonsterData N} (hc₀ : (1, 0) ∈ m.monsterCells) :
    (path1Edge0 hN).firstMonster m = none ∨
      (path2Edge0Def hN (((path1Edge0 hN).firstMonster m).getD 0).1).firstMonster m = none := by
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨hx_cells, hx_mon⟩ := Path.mem_of_firstMonster_eq_some hx
  have hx_bounds := m.row_bounds hx_mon
  have hx_zz : x ∈ (Walk.zigzag (N - 1) (by omega)).cells := by
    simp only [path1Edge0, Walk.toPath, Walk.append, Walk.single, List.mem_append,
      List.mem_singleton] at hx_cells
    refine hx_cells.resolve_right fun h ↦ ?_
    rw [h] at hx_bounds; simp at hx_bounds
  have ⟨_, hx_le, hx_col⟩ := mem_zigzag hx_zz
  have hr2 : 2 ≤ (x.1 : ℕ) := by
    by_contra hlt
    have hx1 : x.1 = 1 := Fin.ext (by simp; omega)
    have hcol0 : (x.2 : ℕ) = 0 := by
      simpa using congrArg (fun p : Cell N ↦ (p.2 : ℕ)) (m.eq_of_fst_eq hx_mon hc₀ hx1)
    omega
  have hr : 2 ≤ (x.1 : ℕ) ∧ (x.1 : ℕ) ≤ N := ⟨hr2, hx_bounds.2⟩
  rw [hx, Option.getD_some, path2Edge0Def, dite_eq_left hr, Path.firstMonster_eq_none]
  intro y hy hym
  simp only [path2Edge0, Walk.toPath, Walk.append, List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · refine Path.not_mem_monsterCells_of_prefix
      ((zigzag_prefix (k₁ := x.1.1 - 2) (k₂ := N - 1) (by omega) (by omega)).trans
        (List.prefix_append _ _)) hx (fun hxin ↦ ?_) y hy hym
    have ⟨hrow, _, _⟩ := mem_zigzag hxin
    omega
  · obtain ⟨hrow, hcol⟩ := mem_rowLeftToZero hy
    have := congrArg (fun p : Cell N ↦ (p.2 : ℕ)) (m.eq_of_fst_eq hym hx_mon hrow)
    omega
  · obtain ⟨hcol, hrow⟩ := mem_colDown hy
    have := congrArg (fun p : Cell N ↦ (p.1 : ℕ)) (m.eq_of_snd_eq hym hc₀ hcol)
    simp at this; omega

lemma winningStrategy_forcesWinIn_three (hN : 2 ≤ N) :
    (winningStrategy hN).ForcesWinIn 3 := by
  intro m
  obtain ⟨c₁, hc₁⟩ := m.exists_in_row (r := 1) (by simp) (by simp; omega)
  have hp0 : (path0 hN).firstMonster m = some (1, c₁) := path0_firstMonster hN hc₁
  have hplay1 : (winningStrategy hN).play m 1 0 = some ((1 : Fin (N + 2)), c₁) :=
    (Fin.snoc_last (α := fun _ ↦ Option (Cell N)) _ _).trans hp0
  have hplay2_0 : (winningStrategy hN).play m 2 0 = some ((1 : Fin (N + 2)), c₁) :=
    (Fin.snoc_castSucc (α := fun _ ↦ Option (Cell N)) _ _ 0).trans hplay1
  have hplay2_1 : (winningStrategy hN).play m 2 1 = (path1 hN c₁).firstMonster m := by
    refine (Fin.snoc_last (α := fun _ ↦ Option (Cell N)) _ _).trans ?_
    simp [winningStrategy, hplay1]
  rw [Strategy.winsIn_succ, Strategy.winsIn_succ]
  suffices h : (path1 hN c₁).firstMonster m = none ∨
      (path2 hN c₁ (((path1 hN c₁).firstMonster m).getD 0).1).firstMonster m = none by
    rcases h with h | h
    · exact .inl (.inr (by simpa [winningStrategy, hplay1] using h))
    · exact .inr (by simpa [winningStrategy, hplay2_0, hplay2_1] using h)
  by_cases hc₀ : c₁ = 0
  · subst hc₀
    simpa [path1, path2] using edge0_win hN hc₁
  · by_cases hcN : c₁ = Fin.last N
    · subst hcN
      have hr0 : (1, 0) ∈ m.reflect.monsterCells := by
        rw [← MonsterData.reflect_mem_iff]
        simpa [Cell.reflect] using hc₁
      have hfst : ∀ o : Option (Cell N), ((o.map Cell.reflect).getD 0).1 = (o.getD 0).1 := by
        rintro (_ | ⟨a, b⟩) <;> rfl
      simpa [path1, path2, hc₀, Path.firstMonster_reflect, hfst] using edge0_win hN hr0
    · simp only [path1, path2, hc₀, hcN, ↓reduceDIte, ↓reduceIte]
      by_cases hL : (⟨2, by omega⟩, ⟨c₁.1 - 1, by omega⟩) ∈ m.monsterCells
      · right
        refine bypassPath_firstMonster_eq_none hN _ hc₁ fun hR ↦ ?_
        have hEq : c₁.1 - 1 = c₁.1 + 1 := by
          simpa using congrArg (fun p : Cell N ↦ (p.2 : ℕ)) (m.eq_of_fst_eq hL hR rfl)
        omega
      · left
        exact bypassPath_firstMonster_eq_none hN _ hc₁ hL

snip end

determine answer : ℕ := 3

problem imo2024_p5 : IsLeast {k | ∃ s : Strategy 2022, s.ForcesWinIn k} answer := by
  simp_rw [IsLeast, mem_lowerBounds, Set.mem_ofPred, forall_exists_index]
  exact ⟨⟨winningStrategy (by norm_num), winningStrategy_forcesWinIn_three (by norm_num)⟩,
    fun k s h ↦ h.three_le (by norm_num)⟩

end Imo2024P5
