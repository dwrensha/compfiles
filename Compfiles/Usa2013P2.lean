/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# USA Mathematical Olympiad 2013, Problem 2

For a positive integer $n \ge 3$ plot $n$ equally spaced points around a circle.
Label one of them $A$, and place a marker at $A$. One may move the marker forward
in a clockwise direction to either the next point or the point after that. Hence
there are a total of $2n$ distinct moves available; two from each point. Let $a_n$
count the number of ways to advance around the circle exactly twice, beginning and
ending at $A$, without repeating a move. Prove that $a_{n-1} + a_n = 2^n$ for all
$n \ge 4$.
-/

namespace Usa2013P2

/-- Unroll the two laps and record the positions visited. Since the marker
always advances, these positions determine the walk in order. A move of
length two skips the intermediate position. -/
def Move (p : ℕ → Bool) (i d : ℕ) : Prop :=
  p i = true ∧ p (i + d) = true ∧ (d = 1 ∨ d = 2 ∧ p (i + 1) = false)

/-- The walk starts at zero, ends at 2n, and takes steps of one or two.
A move is identified by its starting point on the circle and its length. -/
def ValidWalk (n : ℕ) (p : ℕ → Bool) : Prop :=
  p 0 = true ∧ p (2*n) = true ∧ (∀ i, 2*n < i → p i = false) ∧
  (∀ i < 2*n, p i = true → ∃ d, Move p i d) ∧
  ∀ i j d, i < j → i % n = j % n → Move p i d → ¬ Move p j d

noncomputable def a (n : ℕ) : ℕ := Nat.card {p // ValidWalk n p}

snip begin

/-!
## From walks to columns

We unroll the two trips around the circle into the integer interval
`{0, 1, …, 2n}`: a path becomes a walk from `0` to `2n` in steps of size `1` or
`2`, and a *move* is a pair (starting point mod `n`, step length). Recording, for
each `i ∈ {0, …, 2n}`, whether the walk visits `i` yields a `2 × (n+1)` zero-one
matrix

```
[ p₀   p₁   …  p_{n-1}  p_n   ]
[ p_n  p_{n+1} … p_{2n-1} p_{2n} ]
```

with `p₀ = p_{2n} = 1`. The conditions of the problem translate as follows:
* steps have size at most `2` iff no two horizontally adjacent entries are both `0`;
* no repeated move of length `2` iff no column is `(0,0)` (points `i` and `i+n`
  are both skipped exactly when the same length-2 move is used twice);
* no repeated move of length `1` iff no two adjacent columns are both `(1,1)`
  (points `i, i+1, i+n, i+n+1` are all visited exactly when the same length-1
  move is used twice).
-/

abbrev Visits (n : ℕ) := Fin (n + 1) → Bool × Bool

def ValidColumns {n : ℕ} (p : Visits n) : Prop :=
  (p 0).1 = true ∧ (p (Fin.last n)).2 = true ∧ (p 0).2 = (p (Fin.last n)).1 ∧
  (∀ i : Fin n,
    ((p i.castSucc).1 = true ∨ (p i.succ).1 = true) ∧
    ((p i.castSucc).2 = true ∨ (p i.succ).2 = true) ∧
    ¬ ((p i.castSucc).1 = true ∧ (p i.succ).1 = true ∧
       (p i.castSucc).2 = true ∧ (p i.succ).2 = true)) ∧
  ∀ i, ¬ ((p i).1 = false ∧ (p i).2 = false)

def columns (n : ℕ) (p : ℕ → Bool) : Visits n := fun i ↦ (p i, p (i.val + n))

/-- Within two laps, two different starts at the same point are one lap apart. -/
lemma lap_gap {i j n : ℕ} (hij : i < j) (hj : j < 2*n) (h : i % n = j % n) :
    i < n ∧ j = i + n := by
  have rem (k : ℕ) (hk : k < 2*n) : (k < n ∧ k % n = k) ∨ (n ≤ k ∧ k % n = k - n) := by
    by_cases hkn : k < n
    · exact Or.inl ⟨hkn, Nat.mod_eq_of_lt hkn⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi' := rem i (by omega)
  have hj' := rem j hj
  omega

/-- Every skipped position lies inside a jump, even when a jump crosses
the boundary between the two laps. -/
lemma no_gaps {n : ℕ} {p : ℕ → Bool} (h : ValidWalk n p) (i : ℕ) (hi : i < 2*n) :
    p i = true ∨ p (i+1) = true := by
  induction i with
  | zero => exact Or.inl h.1
  | succ i ih =>
    rcases ih (by omega) with hp | hp
    · obtain ⟨d, _, hd, rfl | ⟨rfl, _⟩⟩ := h.2.2.2.1 i (by omega) hp
      · exact Or.inl hd
      · exact Or.inr hd
    · exact Or.inl hp

lemma valid_iff (n : ℕ) (p : ℕ → Bool) (endAt : ∀ i, 2*n < i → p i = false) :
    ValidWalk n p ↔ ValidColumns (columns n p) := by
  simp only [ValidColumns, columns, Fin.val_zero, Fin.val_last, Fin.val_castSucc,
    Fin.val_succ, zero_add, ← two_mul, add_right_comm _ 1 n]
  constructor
  · intro h
    refine ⟨h.1, h.2.1, trivial, fun i ↦ ⟨no_gaps h _ (by omega),
      no_gaps h _ (by omega), ?_⟩, ?_⟩
    · rintro ⟨ha, hb, hc, hd⟩
      exact h.2.2.2.2 i (i.val+n) 1 (by omega) (Nat.add_mod_right ..).symm
        ⟨ha, hb, Or.inl rfl⟩ ⟨hc, hd, Or.inl rfl⟩
    · rintro i ⟨hi, hj⟩
      have hi₀ : 0 < i.val := by
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, h.1] at hi
        contradiction
      have hin : i.val < n := by
        by_contra! he
        rw [show i.val + n = 2*n by omega, h.2.1] at hj
        contradiction
      have jump (k : ℕ) (hk : k+1 < 2*n) (hp : p (k+1) = false) : Move p k 2 := by
        have h₁ := no_gaps h k (by omega)
        have h₂ := no_gaps h (k+1) hk
        simp [hp] at h₁ h₂
        exact ⟨h₁, h₂, Or.inr ⟨rfl, hp⟩⟩
      exact h.2.2.2.2 (i.val-1) (i.val-1+n) 2 (by omega) (Nat.add_mod_right ..).symm
        (jump _ (by omega) (by rwa [show i.val - 1 + 1 = i.val by omega]))
        (jump _ (by omega) (by rwa [show i.val - 1 + n + 1 = i.val + n by omega]))
  · rintro ⟨h₀, he, _, hs, ht⟩
    refine ⟨h₀, he, endAt, ?_, ?_⟩
    · intro i hi hp
      cases h : p (i+1) with
      | true => exact ⟨1, hp, h, Or.inl rfl⟩
      | false =>
        have hi' : i+1 < 2*n := by
          by_contra! h'
          rw [show i+1 = 2*n by omega, he] at h
          contradiction
        refine ⟨2, hp, ?_, Or.inr ⟨rfl, h⟩⟩
        by_cases hl : i+1 < n
        · exact (hs ⟨i+1,hl⟩).1.resolve_left (by simp [h])
        · have hh := (hs ⟨i+1-n, by omega⟩).2.1
          simp only [show i+1-n+n = i+1 by omega, h, Bool.false_eq_true, false_or] at hh
          exact hh
    · rintro i j d hij hm ⟨hi, hi', hd⟩ ⟨hj, hj', hd'⟩
      have hjlt : j < 2*n := by
        by_contra! hge
        rw [endAt _ (by rcases hd with rfl | ⟨rfl,_⟩ <;> omega)] at hj'
        contradiction
      obtain ⟨hin, rfl⟩ := lap_gap hij hjlt hm
      rcases hd with rfl | ⟨rfl,h⟩
      · exact (hs ⟨i, hin⟩).2.2 ⟨hi, hi', hj, hj'⟩
      · exact ht ⟨i+1,by omega⟩ ⟨h, by
          rw [add_right_comm i 1 n]
          exact (hd'.resolve_left (by decide)).2⟩

def glue {n : ℕ} (q : Visits n) (i : ℕ) : Bool :=
  if h : i ≤ n then (q ⟨i, by omega⟩).1
  else if h' : i ≤ 2*n then (q ⟨i-n, by omega⟩).2 else false

lemma columns_glue {n : ℕ} {q : Visits n} (hq : ValidColumns q) :
    columns n (glue q) = q := by
  funext i
  apply Prod.ext
  · simp [columns, glue, show i.val ≤ n by omega]
  · by_cases hi : i.val = 0
    · have h : i = 0 := Fin.ext hi
      subst i
      simpa [columns, glue, Fin.last] using hq.2.2.1.symm
    · simp [columns, glue, show ¬ i.val+n ≤ n by omega, show i.val+n ≤ 2*n by omega]

/-- Split the walk at distance n. The two rows agree at their shared endpoint. -/
def columnEquiv (n : ℕ) : {p // ValidWalk n p} ≃ {q : Visits n // ValidColumns q} where
  toFun p := ⟨columns n p.val, (valid_iff n _ p.property.2.2.1).mp p.property⟩
  invFun q := ⟨glue q.val, by
    rw [valid_iff, columns_glue q.property]
    · exact q.property
    · intro i hi
      simp [glue, show ¬ i ≤ n by omega, hi.not_ge]⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    dsimp [glue, columns]
    split
    · rfl
    · split
      · rw [Nat.sub_add_cancel (by omega)]
      · exact (p.property.2.2.1 i (by omega)).symm
  right_inv q := Subtype.ext (columns_glue q.property)

/-!
## Counting column sequences

By `columnEquiv`, each such matrix determines a unique valid path. Each column is one of `u = (1,0)`, `v = (0,1)`, `w = (1,1)`
(encoded as `0, 1, 2 : Fin 3`), and the conditions say exactly that adjacent
columns are distinct, the first column is `u` or `w`, the last column is `v` or
`w`, and the first column is `w` iff the last one is. Sequences starting with
`u` must end in `v`, and sequences starting with `w` must end in `w`, giving
`a_n = x_n + y_n` below. We then follow the first solution in Evan Chen's
*USAMO 2013 Solution Notes*: by symmetry (`Fin 3` column relabeling) and the
"delete the last column" bijection one gets `x_{n+1} = x_n + y_n`,
`y_{n+1} = 2 * x_n` and `2 * x_n + y_n = 2^n`, hence
`a_{n+1} + a_n = 2 ^ (n+1)`.
-/

/-- A sequence of `n+1` columns, each column one of the three symbols of `Fin 3`
(`0 = u`, `1 = v`, `2 = w`). -/
abbrev ColSeq (n : ℕ) := Fin (n + 1) → Fin 3

/-- Adjacent columns are distinct. -/
abbrev AdjDistinct {n : ℕ} (c : ColSeq n) : Prop := ∀ i : Fin n, c i.castSucc ≠ c i.succ

/-- The number of column sequences of length `n+1` with distinct adjacent columns
starting with `s` and ending with `t`. -/
noncomputable def countCol (n : ℕ) (s t : Fin 3) : ℕ :=
  Nat.card {c : ColSeq n // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = t}

def encode (p : Bool × Bool) : Fin 3 :=
  if p.1 then (if p.2 then 2 else 0) else 1

def decode (i : Fin 3) : Bool × Bool := (decide (i ≠ 1), decide (i ≠ 0))

def Ends {n : ℕ} (s t : Fin 3) (c : ColSeq n) : Prop :=
  AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = t

def Allowed {n : ℕ} (c : ColSeq n) : Prop := Ends 0 1 c ∨ Ends 2 2 c

lemma decode_valid {n : ℕ} (c : ColSeq n) : ValidColumns (decode ∘ c) ↔ Allowed c := by
  have endpoints : ∀ i j : Fin 3,
      ((decode i).1 = true ∧ (decode j).2 = true ∧ (decode i).2 = (decode j).1) ↔
        (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := by decide
  have step : ∀ i j : Fin 3,
      (((decode i).1 = true ∨ (decode j).1 = true) ∧
       ((decode i).2 = true ∨ (decode j).2 = true) ∧
       ¬ ((decode i).1 = true ∧ (decode j).1 = true ∧
          (decode i).2 = true ∧ (decode j).2 = true)) ↔ i ≠ j := by decide
  have skip : ∀ i : Fin 3, ¬ ((decode i).1 = false ∧ (decode i).2 = false) := by decide
  simp only [ValidColumns, Function.comp_apply, step, skip,
    Allowed, Ends, AdjDistinct]
  specialize endpoints (c 0) (c (Fin.last n))
  tauto

lemma decode_encode : ∀ x : Bool × Bool, ¬ (x.1 = false ∧ x.2 = false) →
    decode (encode x) = x := by decide

def walkEquiv (n : ℕ) :
    {p : Visits n // ValidColumns p} ≃ {c : ColSeq n // Allowed c} where
  toFun p := ⟨encode ∘ p.val, by
    rw [← decode_valid]
    rw [show decode ∘ (encode ∘ p.val) = p.val from
      funext fun i ↦ decode_encode _ (p.property.2.2.2.2 i)]
    exact p.property⟩
  invFun c := ⟨decode ∘ c.val, (decode_valid c.val).mpr c.property⟩
  left_inv p := by
    exact Subtype.ext (funext fun i ↦ decode_encode _ (p.property.2.2.2.2 i))
  right_inv c := by
    have he : ∀ i : Fin 3, encode (decode i) = i := by decide
    exact Subtype.ext (funext fun i ↦ he _)

lemma walk_count (n : ℕ) : a n = countCol n 0 1 + countCol n 2 2 := by
  classical
  rw [a, Nat.card_congr (columnEquiv n), Nat.card_congr (walkEquiv n)]
  change Nat.card {c : ColSeq n // Ends 0 1 c ∨ Ends 2 2 c} =
    Nat.card {c : ColSeq n // Ends 0 1 c} + Nat.card {c : ColSeq n // Ends 2 2 c}
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_subtype_or_disjoint
  intro r h₁ h₂ c hc
  exact absurd ((h₁ c hc).2.1.symm.trans (h₂ c hc).2.1) (by decide)

/-- Relabeling columns by a permutation of `Fin 3` does not change the counts. -/
def permEquiv {n : ℕ} (σ : Equiv.Perm (Fin 3)) (s t : Fin 3) :
    {c : ColSeq n // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = t} ≃
    {c : ColSeq n // AdjDistinct c ∧ c 0 = σ s ∧ c (Fin.last n) = σ t} where
  toFun c := ⟨σ ∘ c,
    fun i h => c.2.1 i (σ.injective h),
    by simp [Function.comp_apply, c.2.2.1],
    by simp [Function.comp_apply, c.2.2.2]⟩
  invFun c := ⟨σ.symm ∘ c,
    fun i h => c.2.1 i (σ.symm.injective h),
    by simp [Function.comp_apply, c.2.2.1],
    by simp [Function.comp_apply, c.2.2.2]⟩
  left_inv c := by
    ext i
    simp [Function.comp_apply]
  right_inv c := by
    ext i
    simp [Function.comp_apply]

/-- Swapping two column symbols does not change the counts. -/
theorem card_eq_swap {n : ℕ} (s t s' t' p q : Fin 3)
    (hs : Equiv.swap p q s = s') (ht : Equiv.swap p q t = t') :
    countCol n s t = countCol n s' t' := by
  unfold countCol
  rw [← hs, ← ht]
  exact Nat.card_congr (permEquiv (Equiv.swap p q) s t)

/-- Deleting the last column: sequences of length `n+2` ending in `t` correspond
to sequences of length `n+1` ending in some `r ≠ t`. -/
def dropLastEquiv {n : ℕ} (s t : Fin 3) :
    {c : ColSeq (n + 1) // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last (n + 1)) = t} ≃
    Σ r : Fin 3,
      {c : ColSeq n // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = r ∧ r ≠ t} where
  toFun c :=
    ⟨c.1 (Fin.castSucc (Fin.last n)), Fin.init c.1,
      fun i => by
        have h := c.2.1 (Fin.castSucc i)
        have h2 : Fin.castSucc i.succ = (Fin.castSucc i).succ := Fin.ext rfl
        show c.1 (Fin.castSucc (Fin.castSucc i)) ≠ c.1 (Fin.castSucc i.succ)
        rw [h2]; exact h,
      by
        have hcs : Fin.castSucc (0 : Fin (n + 1)) = 0 := Fin.ext rfl
        show c.1 (Fin.castSucc 0) = s
        rw [hcs]; exact c.2.2.1,
      rfl,
      by
        have h1 := c.2.1 (Fin.last n)
        have h2 : Fin.succ (Fin.last n) = Fin.last (n + 1) := Fin.ext rfl
        rw [h2, c.2.2.2] at h1
        exact h1⟩
  invFun x :=
    ⟨Fin.snoc x.2.1 t,
      fun i => by
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have h2 : Fin.succ (Fin.castSucc j) = Fin.castSucc (Fin.succ j) := Fin.ext rfl
          rw [Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
          exact x.2.2.1 j
        · have h2 : Fin.succ (Fin.last n) = Fin.last (n + 1) := Fin.ext rfl
          rw [Fin.snoc_castSucc, h2, Fin.snoc_last, x.2.2.2.2.1]
          exact x.2.2.2.2.2,
      by
        have hcs : Fin.castSucc (0 : Fin (n + 1)) = 0 := Fin.ext rfl
        rw [← hcs, Fin.snoc_castSucc]
        exact x.2.2.2.1,
      Fin.snoc_last _ _⟩
  left_inv c := by
    refine Subtype.ext (funext fun i => ?_)
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · show Fin.snoc (Fin.init c.1) t (Fin.castSucc j) = c.1 (Fin.castSucc j)
      rw [Fin.snoc_castSucc]
      rfl
    · show Fin.snoc (Fin.init c.1) t (Fin.last (n + 1)) = c.1 (Fin.last (n + 1))
      rw [Fin.snoc_last]
      exact c.2.2.2.symm
  right_inv x := by
    obtain ⟨r, c', hadj, h0, hlast, hrt⟩ := x
    have h1 : (Fin.snoc c' t : Fin (n + 2) → Fin 3) (Fin.castSucc (Fin.last n)) = r := by
      rw [Fin.snoc_castSucc, hlast]
    have h2 : Fin.init (Fin.snoc c' t : Fin (n + 2) → Fin 3) = c' := Fin.init_snoc _ _
    exact Sigma.subtype_ext h1 h2

/-- The count recurrence obtained from `dropLastEquiv`. -/
theorem countCol_succ {n : ℕ} (s t : Fin 3) :
    countCol (n + 1) s t =
      ∑ r : Fin 3, Nat.card
        {c : ColSeq n // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = r ∧ r ≠ t} := by
  unfold countCol
  rw [Nat.card_congr (dropLastEquiv s t), Nat.card_sigma]

/-- Dropping a decidable side condition from a column count. -/
theorem card_drop_ne {n : ℕ} (s r t : Fin 3) (h : r ≠ t) :
    Nat.card {c : ColSeq n // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = r ∧ r ≠ t} =
      countCol n s r :=
  Nat.card_congr (Equiv.subtypeEquivRight
    (fun _ => ⟨fun h' => ⟨h'.1, h'.2.1, h'.2.2.1⟩, fun h' => ⟨h'.1, h'.2.1, h'.2.2, h⟩⟩))

/-- A column count with contradictory side conditions is zero. -/
theorem card_eq_zero_of_ne {n : ℕ} (s r t : Fin 3) (h : r = t) :
    Nat.card {c : ColSeq n // AdjDistinct c ∧ c 0 = s ∧ c (Fin.last n) = r ∧ r ≠ t} = 0 := by
  subst h
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  exact ⟨fun c => c.2.2.2.2 rfl⟩

/-- First recursion: `x_{n+1} = y_n + x_n`. -/
theorem x_succ (n : ℕ) : countCol (n + 1) 0 1 = countCol n 2 2 + countCol n 0 1 := by
  simp only [countCol_succ, Fin.sum_univ_three,
    card_drop_ne 0 0 1 (by decide), card_eq_zero_of_ne 0 1 1 rfl,
    card_drop_ne 0 2 1 (by decide),
    card_eq_swap 0 0 2 2 0 2 (by decide) (by decide),
    card_eq_swap 0 2 0 1 1 2 (by decide) (by decide)]
  ring

/-- Second recursion: `y_{n+1} = 2 * x_n`. -/
theorem y_succ (n : ℕ) : countCol (n + 1) 2 2 = 2 * countCol n 0 1 := by
  simp only [countCol_succ, Fin.sum_univ_three,
    card_drop_ne 2 0 2 (by decide), card_drop_ne 2 1 2 (by decide),
    card_eq_zero_of_ne 2 2 2 rfl,
    card_eq_swap 2 0 0 2 0 2 (by decide) (by decide),
    card_eq_swap 0 2 0 1 1 2 (by decide) (by decide),
    card_eq_swap 2 1 0 1 0 2 (by decide) (by decide)]
  ring

/-- Base value: there is no sequence starting with `u` and ending with `v` when
`n = 0`. -/
theorem x_zero : countCol 0 0 1 = 0 := by
  unfold countCol
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
  exact ⟨fun c => by
    have h1 := c.2.2.1
    have h2 := c.2.2.2
    exact absurd (h1 ▸ (show c.1 0 = 1 from h2)) (by decide)⟩

/-- Base value: exactly one sequence starts and ends with `w` when `n = 0`. -/
theorem y_zero : countCol 0 2 2 = 1 := by
  have : Unique {c : ColSeq 0 // AdjDistinct c ∧ c 0 = 2 ∧ c (Fin.last 0) = 2} :=
    { default := ⟨fun _ => 2, fun i => i.elim0, rfl, rfl⟩
      uniq := fun c => by
        apply Subtype.ext
        funext i
        rw [Fin.eq_zero i]
        exact c.2.2.1 }
  unfold countCol
  exact Nat.card_unique

/-- The total number of sequences with fixed first column: `2 * x_n + y_n = 2^n`. -/
theorem two_x_add_y (n : ℕ) : 2 * countCol n 0 1 + countCol n 2 2 = 2 ^ n := by
  induction n with
  | zero => rw [x_zero, y_zero]; rfl
  | succ n ih =>
    rw [x_succ, y_succ, pow_succ]
    lia

/-- The key identity: `a_{n+1} + a_n = 2 ^ (n+1)`. -/
theorem key (n : ℕ) : a (n + 1) + a n = 2 ^ (n + 1) := by
  have h := two_x_add_y n
  rw [walk_count, walk_count, x_succ, y_succ, pow_succ]
  lia

snip end

problem usa2013_p2 (n : ℕ) (hn : 4 ≤ n) : a (n - 1) + a n = 2 ^ n := by
  have h := key (n - 1)
  have e : n - 1 + 1 = n := by lia
  rw [e] at h
  lia

end Usa2013P2
