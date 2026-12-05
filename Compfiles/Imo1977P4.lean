/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InternLM-MATH LEAN Formalizer v0.1, Goedel-Prover-V2
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra] }

/-!
# International Mathematical Olympiad 1977, Problem 4

Define f(x) = 1 - a cos x - b sin x - A cos 2x - B sin 2x,
where a, b, A, B are real constants.
Suppose that f(x) ≥ 0 for all real x.
Prove that a^2 + b^2 ≤ 2 and A^2 + B^2 ≤ 1.
-/

namespace Imo1977P4

open Real

snip begin

/-
Adding two shifted copies of `f` isolates one frequency at a time:

  f(t/2) + f(t/2 + π)     = 2 - 2 (A cos t + B sin t),
  f(t + π/4) + f(t - π/4) = 2 - √2 (a cos t + b sin t).

So `A cos t + B sin t ≤ 1` and `a cos t + b sin t ≤ √2` for all `t`.
The result then follows from the fact that the maximum of `p cos t + q sin t`
is `√(p² + q²)`, attained when `t` is the argument of `p + q i`.
-/

/-- If `p cos t + q sin t ≤ c` for all `t`, then `p² + q² ≤ c²`. -/
lemma sq_add_sq_le {p q c : ℝ} (h : ∀ t, p * cos t + q * sin t ≤ c) :
    p ^ 2 + q ^ 2 ≤ c ^ 2 := by
  -- Write (p, q) in polar coordinates.
  obtain ⟨r, θ, hr, rfl, rfl⟩ : ∃ r θ, 0 ≤ r ∧ r * cos θ = p ∧ r * sin θ = q :=
    ⟨‖(⟨p, q⟩ : ℂ)‖, Complex.arg ⟨p, q⟩, norm_nonneg _,
      Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩
  have hθ := cos_sq_add_sin_sq θ
  have h1 : r * cos θ * cos θ + r * sin θ * sin θ = r := by linear_combination r * hθ
  have h2 : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hθ
  rw [h2]
  exact pow_le_pow_left₀ hr (h1 ▸ h θ) 2

snip end

problem imo1977_p4 (f : ℝ → ℝ) (a b A B : ℝ)
    (h₀ : ∀ x, f x = 1 - a * Real.cos x - b * Real.sin x -
                     A * Real.cos (2 * x) - B * Real.sin (2 * x))
    (h₁ : ∀ x, f x ≥ 0) :
    a ^ 2 + b ^ 2 ≤ 2 ∧ A ^ 2 + B ^ 2 ≤ 1 := by
  constructor
  · have h : ∀ t, a * cos t + b * sin t ≤ √2 := by
      intro t
      have h2 := add_nonneg (h₁ (t + π / 4)) (h₁ (t - π / 4))
      rw [h₀, h₀, show 2 * (t + π / 4) = 2 * t + π / 2 by ring,
        show 2 * (t - π / 4) = 2 * t - π / 2 by ring] at h2
      simp only [cos_add, cos_sub, sin_add, sin_sub, cos_pi_div_four, sin_pi_div_four,
        cos_pi_div_two, sin_pi_div_two] at h2
      have h3 : √2 * (a * cos t + b * sin t) ≤ √2 * √2 := by
        rw [mul_self_sqrt (by norm_num)]
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have h4 := sq_add_sq_le h
    rwa [sq_sqrt (by norm_num)] at h4
  · have h : ∀ t, A * cos t + B * sin t ≤ 1 := by
      intro t
      have h2 := add_nonneg (h₁ (t / 2)) (h₁ (t / 2 + π))
      rw [h₀, h₀, show 2 * (t / 2) = t by ring,
        show 2 * (t / 2 + π) = t + 2 * π by ring] at h2
      simp only [cos_add_pi, sin_add_pi, cos_add_two_pi, sin_add_two_pi] at h2
      linarith
    simpa using sq_add_sq_le h

end Imo1977P4
