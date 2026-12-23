/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Goedel-Prover-V2
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra, .Inequality] }

/-!
# USA Mathematical Olympiad 1980, Problem 5

Let x,y,z be real numbers in the closed interval [0,1]. Show that

 x/(y + z + 1) + y/(z + x + 1) + z/(x + y + 1) ≤ 1 - (1 - x)(1 - y)(1 - z).
-/

namespace Usa1980P5

snip begin

/-- The inequality when `c` is the largest variable: replace every denominator by the
smallest one, `a + b + 1`, and use `(1 - a) * (1 - b) * (a + b + 1) ≤ 1`. -/
lemma bound_of_le {a b c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) :
    a / (b + c + 1) + b / (c + a + 1) + c / (a + b + 1) ≤
      1 - (1 - a) * (1 - b) * (1 - c) := by
  have h0 : 0 < a + b + 1 := by linarith
  have h1 : a / (b + c + 1) ≤ a / (a + b + 1) :=
    div_le_div_of_nonneg_left ha h0 (by linarith)
  have h2 : b / (c + a + 1) ≤ b / (a + b + 1) :=
    div_le_div_of_nonneg_left hb h0 (by linarith)
  have h3 : (1 - a) * (1 - b) * (a + b + 1) ≤ 1 := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha ha, mul_nonneg hb hb,
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 (hac.trans hc)),
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 (hbc.trans hc))]
  have h4 : a / (a + b + 1) + b / (a + b + 1) + c / (a + b + 1) ≤
      1 - (1 - a) * (1 - b) * (1 - c) := by
    rw [← add_div, ← add_div, div_le_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hc)]
  linarith

snip end

problem usa1980_p5 (x y z : ℝ)
    (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) :
    x / (y + z + 1) + y / (z + x + 1) + z / (x + y + 1) ≤
    1 - (1 - x) * (1 - y) * (1 - z) := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  obtain ⟨hz₀, hz₁⟩ := hz
  rcases le_total x y with hxy | hxy
  · rcases le_total y z with hyz | hyz
    · linarith [bound_of_le hx₀ (hxy.trans hyz) hy₀ hyz hz₁]
    · linarith [bound_of_le hz₀ hyz hx₀ hxy hy₁]
  · rcases le_total x z with hxz | hxz
    · linarith [bound_of_le hx₀ hxz hy₀ (hxy.trans hxz) hz₁]
    · linarith [bound_of_le hy₀ hxy hz₀ hxz hx₁]

end Usa1980P5
