/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benpigchu
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 1976, Problem 4

Determine, with proof, the largest number which is the product
of positive integers whose sum is 1976.
-/

namespace Imo1976P4

snip begin

/-
We prove that the largest product for sum `n` is `maxProd n`, where
`maxProd n = 3^k, 4 * 3^(k-1), 2 * 3^k` for `n = 3k, 3k+1, 3k+2` (and `n ≥ 2`).

The only thing we need to know about `maxProd` is the inequality
`x * maxProd m ≤ maxProd (m + x)`. Given that, the bound `s.prod ≤ maxProd s.sum`
follows immediately by induction on `s`, adding one element at a time.
There is no need to argue about the existence or the shape of a maximizer.
-/

def maxProd : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 5 => 3 * maxProd (n + 2)

lemma maxProd_steps (m : ℕ) :
    maxProd m ≤ maxProd (m + 1) ∧ 2 * maxProd m ≤ maxProd (m + 2) ∧
      3 * maxProd m ≤ maxProd (m + 3) := by
  fun_induction maxProd m with
  | case1 | case2 | case3 | case4 | case5 => decide
  | case6 n ih =>
    have e1 : maxProd (n + 5 + 1) = 3 * maxProd (n + 2 + 1) := rfl
    have e2 : maxProd (n + 5 + 2) = 3 * maxProd (n + 2 + 2) := rfl
    have e3 : maxProd (n + 5 + 3) = 3 * maxProd (n + 2 + 3) := rfl
    lia

lemma mul_maxProd_le (x m : ℕ) : x * maxProd m ≤ maxProd (m + x) := by
  induction x using Nat.strong_induction_on generalizing m with | _ x ih =>
  obtain ⟨h1, h2, h3⟩ := maxProd_steps m
  rcases x with _ | _ | _ | _ | _ | y
  · simp
  · lia
  · lia
  · lia
  · -- 4 = 2 * 2
    have h4 : 2 * maxProd (m + 2) ≤ maxProd (m + 4) := (maxProd_steps (m + 2)).2.1
    lia
  · -- y + 5 ≤ 3 * (y + 2), so it is at least as good to split off a 3
    have h5 := ih (y + 2) (by lia) m
    have h6 : 3 * maxProd (m + (y + 2)) ≤ maxProd (m + (y + 5)) := (maxProd_steps _).2.2
    have h7 : (y + 5) * maxProd m ≤ 3 * ((y + 2) * maxProd m) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by lia)
    lia

lemma prod_le_maxProd (s : Multiset ℕ) : s.prod ≤ maxProd s.sum := by
  induction s using Multiset.induction with
  | empty => simp [maxProd]
  | cons x s ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons, add_comm]
    exact (Nat.mul_le_mul_left x ih).trans (mul_maxProd_le x _)

lemma maxProd_three_mul_add_two (k : ℕ) : maxProd (3 * k + 2) = 2 * 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) + 2 = 3 * k + 5 by ring, maxProd, ih]
    ring

snip end

determine solution : ℕ := 2 * 3 ^ 658

problem imo1976_p4 :
    IsGreatest
      { n | ∃ s : Multiset ℕ, s.sum = 1976 ∧ s.prod = n }
      solution := by
  constructor
  · refine ⟨Multiset.replicate 658 3 + {2}, ?_, ?_⟩
    · rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    · rw [Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_singleton, solution,
        mul_comm]
  · rintro _ ⟨s, hs, rfl⟩
    have h := prod_le_maxProd s
    rwa [hs, show 1976 = 3 * 658 + 2 by norm_num, maxProd_three_mul_add_two] at h

end Imo1976P4
