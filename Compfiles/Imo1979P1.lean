/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 1979, Problem 1

Suppose that p and q are positive integers such that

  p / q = 1 - 1/2 + 1/3 - 1/4 + ... - 1/1318 + 1/1319.

Prove that p is divisible by 1979.
-/

namespace Imo1979P1

snip begin

/-
The alternating sum equals `1/660 + 1/661 + ... + 1/1319`. Pairing each term `1/k`
with `1/(1979 - k)` shows that twice the sum is `1979 * T`, where `T` is a sum of
fractions `1 / (k * (1979 - k))` whose denominators are not divisible by `1979`.

Rather than clearing denominators, we finish with the `1979`-adic norm: every
term of `T` has norm `1`, so `T` has norm at most `1`, so `p = 1979 * T * q / 2`
has norm less than `1`, which says exactly that `1979 ∣ p`.
-/

open Finset

lemma alternating_sum (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), (-1 : ℚ) ^ i / (i + 1) =
      ∑ i ∈ Ico n (2 * n + 1), (1 : ℚ) / (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
    rw [e, sum_range_succ, sum_range_succ, ih,
      sum_eq_sum_Ico_succ_bot (by lia : n < 2 * n + 1),
      sum_Ico_succ_top (by lia : n + 1 ≤ 2 * n + 1 + 1),
      sum_Ico_succ_top (by lia : n + 1 ≤ 2 * n + 1)]
    have e1 : (-1 : ℚ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
    have e2 : (-1 : ℚ) ^ (2 * n + 1 + 1) = 1 := by simp [pow_succ, pow_mul]
    rw [e1, e2]
    push_cast
    field_simp
    ring

snip end

problem imo1979_p1 (p q : ℤ) (_hp : 0 < p) (hq : 0 < q)
    (h : (p : ℚ) / q = ∑ i ∈ Finset.range 1319, (-1 : ℚ)^i / (i + 1)) :
    1979 ∣ p := by
  have : Fact (Nat.Prime 1979) := ⟨by norm_num⟩
  have hq0 : (q : ℚ) ≠ 0 := mod_cast hq.ne'
  -- The sum is 1/660 + ... + 1/1319.
  replace h : (p : ℚ) / q = ∑ i ∈ Ico (659 : ℕ) 1319, (1 : ℚ) / ((i : ℚ) + 1) :=
    h.trans (alternating_sum 659)
  -- The same sum, written in the opposite order.
  have hr : ∑ i ∈ Ico (659 : ℕ) 1319, (1 : ℚ) / ((i : ℚ) + 1) =
      ∑ i ∈ Ico (659 : ℕ) 1319, (1 : ℚ) / (1978 - (i : ℚ)) := by
    rw [← sum_Ico_reflect (fun i : ℕ ↦ (1 : ℚ) / ((i : ℚ) + 1)) 659
      (by norm_num : 1319 ≤ 1977 + 1)]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_Ico] at hi
    rw [Nat.cast_sub (by lia)]
    norm_num
    ring
  -- Add the two copies of the sum.
  set T : ℚ := ∑ i ∈ Ico (659 : ℕ) 1319, (1 : ℚ) / (((i + 1) * (1978 - i) : ℕ) : ℚ) with hT
  have h2 : 2 * ((p : ℚ) / q) = 1979 * T := by
    rw [two_mul, h]
    nth_rw 2 [hr]
    rw [← sum_add_distrib, hT, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_Ico] at hi
    have h3 : (1978 : ℚ) - i ≠ 0 := by
      have : (i : ℚ) < 1319 := mod_cast hi.2
      linarith
    rw [Nat.cast_mul, Nat.cast_sub (by lia)]
    push_cast
    field_simp
    ring
  -- `T` is a `1979`-adic integer.
  have hT1 : padicNorm 1979 T ≤ 1 := by
    refine padicNorm.sum_le' (fun i hi ↦ ?_) zero_le_one
    rw [mem_Ico] at hi
    rw [padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff _).mpr]
    · norm_num
    · rw [Nat.Prime.dvd_mul (by norm_num)]
      rintro (h3 | h3) <;> have := Nat.le_of_dvd (by lia) h3 <;> lia
  have hp' : (p : ℚ) = (1979 : ℕ) * T * q / (2 : ℕ) := by
    push_cast
    field_simp at h2 ⊢
    linarith
  have h4 : padicNorm 1979 p < 1 := by
    rw [hp', padicNorm.div, padicNorm.mul, padicNorm.mul, padicNorm.padicNorm_p_of_prime,
      (padicNorm.nat_eq_one_iff 2).mpr (by norm_num), div_one]
    have h5 := padicNorm.of_int (p := 1979) q
    have h6 := padicNorm.nonneg (p := 1979) T
    have h7 := padicNorm.nonneg (p := 1979) (q : ℚ)
    calc ((1979 : ℕ) : ℚ)⁻¹ * padicNorm 1979 T * padicNorm 1979 q
        ≤ ((1979 : ℕ) : ℚ)⁻¹ * 1 * 1 := by gcongr
      _ < 1 := by norm_num
  exact mod_cast (padicNorm.int_lt_one_iff p).mp h4

end Imo1979P1
