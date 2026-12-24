/-
Copyright (c) 2023 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roozbeh Yousefzadeh
-/

module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Algebra]
  solutionImportedFrom :=
    "https://github.com/roozbeh-yz/IMO-Steps/blob/main/imo_proofs/imo_1969_p2.lean"
}

/-!
# International Mathematical Olympiad 1969, Problem 2

Let a₁, a₂, ..., aₙ be real constants, x be a real variable, and

  f(x) = cos(a₁ + x) + (1/2)cos(a₂ + x) + (1/4)cos(a₃ + x) + ...
         + (1/2ⁿ⁻¹)cos(aₙ + x).

Given that f(x₁) = f(x₂) = 0 for some x₁, x₂, prove that
x₂ - x₁ = mπ for some integer m.
-/

namespace Imo1969P2

open scoped Real

problem imo1969_p2
    (x₁ x₂ : ℝ)
    (n : ℕ)
    (a : ℕ → ℝ)
    (f : ℝ → ℝ)
    (h₁ : ∀ x, f x = ∑ i ∈ Finset.range n, (Real.cos (a i + x)) / (2^i))
    (h₂ : f x₂ = 0)
    (h₃ : f x₁ = 0)
    (hn : 0 < n) :
    ∃ m : ℤ, x₂ - x₁ = m * π := by
  let Ccos := ∑ i ∈ Finset.range n, (Real.cos (a i) / (2 ^ i))
  let Csin := ∑ i ∈ Finset.range n, (Real.sin (a i) / (2 ^ i))
  have expand (x : ℝ) : f x = Ccos * Real.cos x - Csin * Real.sin x := by
    unfold Ccos Csin
    rw [h₁, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.cos_add]
    ring
  -- Align the first cosine with its maximum. The remaining terms cannot cancel it.
  have hpos : 0 < f (-a 0) := by
    have tail (m : ℕ) : ∑ i ∈ Finset.range m, 1 / (2 : ℝ) ^ (i + 1) =
        1 - 1 / 2 ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [h₁, Finset.sum_range_succ']
    simp only [add_neg_cancel, Real.cos_zero, pow_zero, div_one]
    have hle : ∑ i ∈ Finset.range m, -(1 / (2 : ℝ) ^ (i + 1)) ≤
        ∑ i ∈ Finset.range m, Real.cos (a (i+1) + -a 0) / 2 ^ (i+1) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (Real.neg_one_le_cos _) (by positivity)
    rw [Finset.sum_neg_distrib, tail] at hle
    linarith [show 0 < 1 / (2 : ℝ) ^ m by positivity]
  rw [expand] at hpos h₂ h₃
  suffices h : Real.sin (x₂ - x₁) = 0 by
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
    exact ⟨m, hm.symm⟩
  rw [Real.sin_sub]
  by_cases hc : Ccos = 0
  · have hs : Csin ≠ 0 := by
      intro he
      simp [hc, he] at hpos
    apply mul_left_cancel₀ hs
    linear_combination Real.cos x₂ * h₃ - Real.cos x₁ * h₂
  · apply mul_left_cancel₀ hc
    linear_combination Real.sin x₂ * h₃ - Real.sin x₁ * h₂

end Imo1969P2
