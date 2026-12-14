/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Liao, Egbertjing
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra] }

/-!
# USA Mathematical Olympiad 2026, Problem 1

Fix an integer n ≥ 2. For which real numbers x is
  ⌊nx⌋ - ∑_{k=1}^n ⌊kx⌋/k
maximal, and what is the maximal value that this expression can take?
-/

namespace Usa2026P1

open Finset

noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  (⌊(n : ℝ) * x⌋ : ℝ) - ∑ k ∈ Icc 1 n, (⌊(k : ℝ) * x⌋ : ℝ) / (k : ℝ)

noncomputable determine solution_value : ℕ → ℝ := fun n ↦
  ∑ k ∈ Icc 2 n, (1 : ℝ) / (k : ℝ)

noncomputable determine solution_set (n : ℕ) : Set ℝ :=
  {x | 1 - 1 / (n : ℝ) ≤ Int.fract x}

snip begin

-- For a subadditive sequence, let S n be the sum of a k / k for 1 ≤ k ≤ n.
-- Average over all splits n = k + (n-k). Equality forces every split
-- to be tight, including the split peeling off just one term.
lemma harmonic_bound (a : ℕ → ℝ) (sub : ∀ i j, a (i + j) ≤ a i + a j)
    (n : ℕ) (hn : 1 ≤ n) :
    let S := fun m => ∑ i ∈ Icc 1 m, a i / i
    a n ≤ S n ∧ (S n = a n ↔ a n = n * a 1) := by
  intro S
  have step (k : ℕ) : S (k + 1) = S k + a (k + 1) / ((k : ℝ) + 1) := by
    simp [S, sum_Icc_succ_top (Nat.le_add_left 1 k)]
  have telescopes (m : ℕ) (hm : 1 ≤ m) : ∑ k ∈ Ico 1 m, (S k + a k) = m * S m - a m := by
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ih, step, Nat.cast_succ]
      field_simp
      ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have pair : ∀ k ∈ Ico 1 n, a n ≤ S k + a (n - k) := by
      intro k hk
      obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
      have h := sub k (n - k)
      rw [Nat.add_sub_of_le hk₂.le] at h
      exact h.trans (add_le_add_left (ih k hk₂ hk₁).1 _)
    have total : ∑ k ∈ Ico 1 n, (S k + a (n - k)) = n * S n - a n := by
      rw [sum_add_distrib, sum_Ico_reflect a 1 (Nat.le_succ n)]
      simpa using (show ∑ k ∈ Ico 1 n, S k + ∑ k ∈ Ico 1 n, a k = n * S n - a n by
        rw [← sum_add_distrib, telescopes n hn])
    have constant : ∑ _k ∈ Ico 1 n, a n = (n - 1 : ℝ) * a n := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hn, Nat.cast_one]
    have lower : a n ≤ S n := by
      have h := sum_le_sum pair
      rw [total, constant] at h
      apply le_of_mul_le_mul_left _ hn'
      linarith
    refine ⟨lower, ?_, ?_⟩
    · intro eq
      by_cases h : n = 1
      · simp [h]
      have tight := (sum_eq_sum_iff_of_le pair).mp (by rw [constant, total, eq]; ring)
      have last := tight (n - 1) (mem_Ico.mpr (by omega))
      rw [show n - (n - 1) = 1 by omega] at last
      have prev := ih (n - 1) (by omega) (by omega)
      have bound := sub (n - 1) 1
      rw [Nat.sub_add_cancel hn] at bound
      have heq : S (n - 1) = a (n - 1) := by linarith [prev.1]
      have hprev := prev.2.mp heq
      rw [Nat.cast_sub hn, Nat.cast_one] at hprev
      linarith
    · intro eq
      have upper (i : ℕ) (hi : 1 ≤ i) : a i ≤ i * a 1 := by
        induction i, hi using Nat.le_induction with
        | base => simp
        | succ i _ ih => rw [Nat.cast_succ]; linarith [sub i 1]
      refine le_antisymm ?_ lower
      calc
        S n ≤ ∑ _i ∈ Icc 1 n, a 1 := by
          apply sum_le_sum
          intro i hi
          have hi' := (mem_Icc.mp hi).1
          rw [div_le_iff₀ (Nat.cast_pos.mpr hi' : (0 : ℝ) < i), mul_comm]
          exact upper i hi'
        _ = a n := by simp [eq]

-- For a k = 1 - {kx}, the gap between S n and a n is exactly the
-- gap between the proposed maximum and f n x.
lemma bound_and_equality (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    f n x ≤ solution_value n ∧ (f n x = solution_value n ↔ x ∈ solution_set n) := by
  let a (i : ℕ) := 1 - Int.fract (i * x)
  have sub (i j : ℕ) : a (i + j) ≤ a i + a j := by
    simp only [a, Nat.cast_add, add_mul]
    linarith [Int.fract_add_fract_le ((i : ℝ) * x) ((j : ℝ) * x)]
  have h := harmonic_bound a sub n (by omega)
  have terms : ∀ i ∈ Icc 1 n, a i / i = 1 / (i : ℝ) - x + ⌊(i : ℝ) * x⌋ / i := by
    intro i hi
    have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr (mem_Icc.mp hi).1
    unfold a Int.fract
    field_simp
    ring
  have identity : ∑ i ∈ Icc 1 n, a i / i = a n + (solution_value n - f n x) := by
    have split : Icc 1 n = insert 1 (Icc 2 n) := by ext i; simp; omega
    rw [sum_congr rfl terms, sum_add_distrib, sum_sub_distrib, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    unfold solution_value f a Int.fract
    rw [split, sum_insert (by simp)]
    ring
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨by linarith [h.1], ?_⟩
  have gap : f n x = solution_value n ↔ ∑ i ∈ Icc 1 n, a i / i = a n := by
    rw [identity, add_eq_left, sub_eq_zero, eq_comm]
  rw [gap, h.2]
  change a n = n * a 1 ↔ 1 - 1 / (n : ℝ) ≤ Int.fract x
  simp only [a, Nat.cast_one, one_mul]
  constructor
  · intro he
    rw [sub_le_comm, le_div_iff₀ hn', mul_comm]
    linarith [Int.fract_nonneg ((n : ℝ) * x)]
  · intro hx
    rw [sub_le_comm, le_div_iff₀ hn'] at hx
    have key : Int.fract (n * x) = 1 - n * (1 - Int.fract x) := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, sub_lt_self _ (mul_pos hn' (sub_pos.mpr (Int.fract_lt_one x))),
        (n : ℤ) * ⌊x⌋ + n - 1, ?_⟩
      unfold Int.fract
      push_cast
      ring
    linarith

snip end

problem usa2026_p1 (n : ℕ) (hn : 2 ≤ n) :
    (∀ x : ℝ, f n x ≤ solution_value n) ∧
    (∃ x : ℝ, f n x = solution_value n) ∧
    (∀ x : ℝ, f n x = solution_value n ↔ x ∈ solution_set n) := by
  refine ⟨fun x => (bound_and_equality n hn x).1, ?_, fun x => (bound_and_equality n hn x).2⟩
  refine ⟨1 - 1 / (n : ℝ), (bound_and_equality n hn _).2.mpr ?_⟩
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h' : (0 : ℝ) < n := by linarith
  change 1 - 1 / (n : ℝ) ≤ Int.fract _
  rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr ((div_le_iff₀ h').mpr (by linarith)),
    sub_lt_self _ (one_div_pos.mpr h')⟩]

end Usa2026P1
