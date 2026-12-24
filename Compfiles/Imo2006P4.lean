/-
Copyright (c) 2025 Project Numina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Numina Contributors
-/
module

public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.NumberTheory],
  solutionImportedFrom :=
    "https://huggingface.co/datasets/AI-MO/NuminaMath-LEAN",
}

/-!
# International Mathematical Olympiad 2006, Problem 4

Determine all pairs $(x, y)$ of integers satisfying the equation  $$ 1+2^{x}+2^{2 x+1}=y^{2} . $$
-/

namespace Imo2006P4

snip begin

/-- For x = n + 1, write t = 2ⁿ. We can choose the sign of y so that
y = 4a + 1. Then (y + 1)/2 is odd, so t divides y - 1. -/
private lemma pred_exponent_eq_three (n : ℕ) (y : ℤ)
    (h : y ^ 2 = 8 * ((2 : ℤ) ^ n) ^ 2 + 2 * 2 ^ n + 1) : n = 3 := by
  let t := (2 : ℤ) ^ n
  change y ^ 2 = 8 * t ^ 2 + 2 * t + 1 at h
  have hy : Odd y := by
    have : Odd (y ^ 2) := ⟨4 * t ^ 2 + t, by linarith⟩
    exact (Int.odd_pow.mp this).resolve_right (by decide)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (4 * a + 1) ^ 2 = 8 * t ^ 2 + 2 * t + 1 := by
    rw [← h]
    rw [Int.odd_iff] at hy
    obtain ⟨a, ha⟩ | ⟨a, ha⟩ : 4 ∣ y - 1 ∨ 4 ∣ -y - 1 := by omega
    all_goals exact ⟨a, sq_eq_sq_iff_eq_or_eq_neg.mpr (by omega)⟩
  have hf : (2 * a + 1) * (4 * a) = t * (4 * t + 1) := by linarith only [ha]
  obtain ⟨m, hm⟩ : t ∣ 4 * a :=
    Int.prime_two.pow_dvd_of_dvd_mul_left n (a := 2 * a + 1) (by omega) ⟨_, hf⟩
  -- If t = 1 the factorization would give 4 ∣ 5.
  have ht : 2 ≤ t := by
    have : 1 ≤ t := one_le_pow₀ (by decide)
    by_contra! hlt
    rw [show t = 1 by omega, mul_left_comm] at hf
    omega
  -- The equation puts |4a + 1| strictly between 2t + 1 and 4t - 1.
  -- Thus |4a| is a multiple of t strictly between 2t and 4t.
  have hlo : 2 * t + 1 < |4 * a + 1| := by
    apply (sq_lt_sq₀ (by omega) (abs_nonneg _)).mp
    rw [sq_abs, ha]
    nlinarith only [ht]
  have hhi : |4 * a + 1| < 4 * t - 1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by omega)).mp
    rw [sq_abs, ha]
    nlinarith only [ht]
  have hmabs : |4 * a| = t * |m| := by rw [hm, abs_mul, abs_of_pos (show 0 < t by omega)]
  rw [Int.abs_eq_natAbs] at hlo hhi hmabs
  have hmlo : 2 < |m| := Int.lt_of_mul_lt_mul_left (a := t) (by omega) (by omega)
  have hmhi : |m| < 4 := Int.lt_of_mul_lt_mul_left (a := t) (by omega) (by omega)
  have hm3 : |m| = 3 := by omega
  -- Substituting 4a = ±3t gives t = -4 or t = 8, since t is positive.
  have ht8 : t = 8 := by
    rw [hm] at ha
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 3)).mp hm3 with rfl | rfl <;> nlinarith only [ht, ha]
  exact (pow_right_strictMono₀ (show (1 : ℤ) < 2 by decide)).injective ht8

snip end

determine solution : Set (ℤ × ℤ) := {(0, 2), (0, -2), (4, 23), (4, -23)}

problem imo2006_p4 :
    {(x, y) : ℤ × ℤ | 1 + (2 : ℝ) ^ x + 2 ^ (2 * x + 1) = y ^ 2} =
    solution := by
  ext ⟨x, y⟩
  simp [solution]
  constructor
  · intro h
    have hx : 0 ≤ x := by
      by_contra! hx
      -- A negative exponent would put |y| strictly between 1 and 2.
      have hlo : (1 : ℝ) ^ 2 < (y : ℝ) ^ 2 := by
        rw [← h, one_pow, add_assoc, lt_add_iff_pos_right]
        exact add_pos (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)
      have hhi : (y : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
        linarith [zpow_lt_one_of_neg₀ (show (1 : ℝ) < 2 by norm_num) hx,
          zpow_lt_one_of_neg₀ (show (1 : ℝ) < 2 by norm_num) (show 2 * x + 1 < 0 by omega)]
      rw [sq_lt_sq, abs_one] at hlo
      rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hhi
      norm_cast at hlo hhi
      omega
    lift x to ℕ using hx
    norm_cast at h
    push_cast at h
    cases x with
    | zero =>
      have hy : y ^ 2 = 2 ^ 2 := h.symm
      simp [sq_eq_sq_iff_eq_or_eq_neg.mp hy]
    | succ n =>
      have hn : n = 3 := by
        apply pred_exponent_eq_three n y
        rw [← h, pow_succ, pow_succ, mul_comm 2 (n + 1), pow_mul, pow_succ]
        ring
      subst n
      have hy : y ^ 2 = 23 ^ 2 := h.symm
      norm_num [sq_eq_sq_iff_eq_or_eq_neg.mp hy]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Imo2006P4
