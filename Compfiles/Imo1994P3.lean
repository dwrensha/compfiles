/-
Copyright (c) 2026 The Compfiles Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 1994, Problem 3

For any positive integer k, let f(k) be the number of elements in the set
{k+1, k+2, ... , 2k} which have exactly three 1s when written in base 2.
Prove that for each positive integer m, there is at least one k with f(k) = m,
and determine all m for which there is exactly one k.
-/

namespace Imo1994P3

/-- The number of `1`s in the binary representation of `n`. -/
def ones (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The function `f` of the problem: the number of elements of `{k+1, ..., 2k}`
whose binary representation has exactly three `1`s. -/
def f (k : ℕ) : ℕ := ((Finset.Icc (k + 1) (2 * k)).filter fun n => ones n = 3).card

determine answer : Set ℕ := {m | ∃ n : ℕ, 2 ≤ n ∧ m = Nat.choose n 2 + 1}

snip begin

/-!
Let `c r N` be the number of `j < N` with exactly `r` ones. Splitting `{0, ..., 2N - 1}`
into even and odd numbers gives `c (r + 1) (2N) = c (r + 1) N + c r N`. This has
two consequences:

* `f k = c 3 (2k) - c 3 k = c 2 k`, where the first step holds because `k` and `2k` have
  the same number of ones. So `f` simply counts the numbers below `k` that have
  exactly two ones. There are infinitely many such numbers, so `f` is surjective, and
  `m = f k` is attained only once iff both `k - 1` and `k` have exactly two ones, which
  happens iff `k = 2 ^ n + 2` with `n ≥ 2`.
* `c r (2 ^ n) = n.choose r`, by Pascal's rule, so `f (2 ^ n + 2) = n.choose 2 + 1`.
-/

lemma ones_two_mul (n : ℕ) : ones (2 * n) = ones n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · simp [ones, Nat.digits_def' one_lt_two (Nat.mul_pos two_pos hn)]

lemma ones_two_mul_add_one (n : ℕ) : ones (2 * n + 1) = ones n + 1 := by
  have h : (2 * n + 1) / 2 = n := by lia
  simp [ones, h, Nat.add_comm 1]

lemma ones_two_pow (n : ℕ) : ones (2 ^ n) = 1 := by
  induction n with
  | zero => simp [ones]
  | succ n ih => rw [pow_succ', ones_two_mul, ih]

lemma ones_two_pow_add_one (n : ℕ) : ones (2 ^ (n + 1) + 1) = 2 := by
  rw [pow_succ', ones_two_mul_add_one, ones_two_pow]

lemma ones_eq_zero {m : ℕ} (h : ones m = 0) : m = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [ones_two_mul] at h
      by_contra hj
      exact hj (by rw [ih j (by lia) h])
    · rw [ones_two_mul_add_one] at h
      lia

lemma ones_eq_one {m : ℕ} (h : ones m = 1) : ∃ a, m = 2 ^ a := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [ones_two_mul] at h
      have hj : j ≠ 0 := by rintro rfl; simp [ones] at h
      obtain ⟨a, rfl⟩ := ih j (by lia) h
      exact ⟨a + 1, (pow_succ' 2 a).symm⟩
    · rw [ones_two_mul_add_one] at h
      exact ⟨0, by rw [ones_eq_zero (Nat.succ_injective h)]; rfl⟩

/-- Among the numbers below `2N`, the even ones `2j` and the odd ones `2j + 1` are both
indexed by `j < N`. -/
lemma count_two_mul (r N : ℕ) :
    Nat.count (ones · = r + 1) (2 * N) =
      Nat.count (ones · = r + 1) N + Nat.count (ones · = r) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [Nat.mul_succ, Nat.count_succ, ih, ones_two_mul, ones_two_mul_add_one,
      Nat.add_right_cancel_iff]
    lia

lemma count_two_pow (r n : ℕ) : Nat.count (ones · = r) (2 ^ n) = n.choose r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero =>
      rw [Nat.choose_zero_right, Nat.count_eq_card_filter_range, Finset.card_eq_one]
      refine ⟨0, Finset.ext fun j => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h => ones_eq_zero h.2, by rintro rfl; simp [ones]⟩
    | succ r => rw [pow_succ', count_two_mul, ih, ih, Nat.choose_succ_succ', add_comm]

/-- The key fact: `f k` is the number of `j < k` with exactly two ones. -/
lemma f_eq_count (k : ℕ) : f k = Nat.count (ones · = 2) k := by
  have h1 : Nat.count (ones · = 3) (k + 1) + f k = Nat.count (ones · = 3) (2 * k + 1) := by
    simp only [f, Nat.count_eq_card_filter_range, Finset.card_filter]
    exact Finset.sum_range_add_sum_Ico _ (by lia)
  have h2 := count_two_mul 2 k
  simp only [Nat.count_succ, ones_two_mul] at h1
  lia

lemma infinite_ones_eq_two : {j | ones j = 2}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n => 2 ^ (n + 1) + 1)
    (fun a b h => by simpa using h) ones_two_pow_add_one

/-- The pairs of consecutive numbers that both have exactly two ones are those of the form
`2 ^ n + 1`, `2 ^ n + 2` with `n ≥ 2`. -/
lemma consecutive_iff (k : ℕ) :
    ones k = 2 ∧ ones (k + 1) = 2 ↔ ∃ n, 2 ≤ n ∧ k = 2 ^ n + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [ones_two_mul_add_one, ← ones_two_mul] at h2
      lia
    · rw [ones_two_mul_add_one] at h1
      obtain ⟨a, rfl⟩ := ones_eq_one (Nat.succ_injective h1)
      refine ⟨a + 1, ?_, by rw [pow_succ']⟩
      by_contra ha
      obtain rfl : a = 0 := by lia
      simp [ones] at h2
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨ones_two_pow_add_one _, ?_⟩
    rw [show 2 ^ (n + 2) + 1 + 1 = 2 * (2 ^ (n + 1) + 1) by ring, ones_two_mul,
      ones_two_pow_add_one]

lemma f_two_pow_add_two {n : ℕ} (hn : 2 ≤ n) : f (2 ^ n + 1 + 1) = n.choose 2 + 1 := by
  have h := ((consecutive_iff _).mpr ⟨n, hn, rfl⟩).1
  simp [f_eq_count, Nat.count_succ, count_two_pow, ones_two_pow, h]

snip end

problem imo1994_p3a : ∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧ f k = m := by
  intro m hm
  have h : f (Nat.nth (ones · = 2) m) = m := by
    rw [f_eq_count, Nat.count_nth_of_infinite infinite_ones_eq_two]
  refine ⟨_, Nat.pos_of_ne_zero fun h0 => ?_, h⟩
  rw [h0, f_eq_count, Nat.count_zero] at h
  lia

problem imo1994_p3b : {m : ℕ | 0 < m ∧ ∃! k : ℕ, 0 < k ∧ f k = m} = answer := by
  ext m
  constructor
  · rintro ⟨hm, k, ⟨hk0, rfl⟩, huniq⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    -- If `k` or `k + 1` did not have two ones, then `f` would take the same value
    -- at `k` or at `k + 2`, respectively, as at `k + 1`.
    have h1 : ones k = 2 := by
      by_contra h
      have hf : f k = f (k + 1) := by simp [f_eq_count, Nat.count_succ, h]
      have hk : k ≠ 0 := by
        rintro rfl
        rw [← hf] at hm
        exact hm.ne rfl
      have := huniq k ⟨Nat.pos_of_ne_zero hk, hf⟩
      lia
    have h2 : ones (k + 1) = 2 := by
      by_contra h
      have := huniq (k + 2) ⟨by lia, by simp [f_eq_count, Nat.count_succ, h]⟩
      lia
    obtain ⟨n, hn, rfl⟩ := (consecutive_iff k).mp ⟨h1, h2⟩
    exact ⟨n, hn, f_two_pow_add_two hn⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨h1, h2⟩ := (consecutive_iff _).mpr ⟨n, hn, rfl⟩
    refine ⟨by lia, 2 ^ n + 1 + 1, ⟨by lia, f_two_pow_add_two hn⟩, ?_⟩
    rintro y ⟨-, hy⟩
    rw [← f_two_pow_add_two hn, f_eq_count, f_eq_count] at hy
    -- `f` increases strictly just before and just after `2 ^ n + 2`.
    rcases lt_trichotomy y (2 ^ n + 1 + 1) with h | h | h
    · have := Nat.count_monotone (ones · = 2) (Nat.le_of_lt_succ h)
      have := Nat.count_strict_mono (p := (ones · = 2)) h1 (Nat.lt_succ_self _)
      lia
    · exact h
    · have := Nat.count_strict_mono (p := (ones · = 2)) h2 h
      lia

end Imo1994P3
