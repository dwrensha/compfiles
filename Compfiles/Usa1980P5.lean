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

/-- Interpolate the reciprocal at the four corners of the unit square.
After clearing the denominator, six times the error is the sum of
y(1 − y)(3 − 2z) and z(1 − z)(3 − 2y). -/
lemma term_le {x y z : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    x / (y + z + 1) ≤ x * (1 - (y + z) / 2 + y * z / 3) := by
  have gap {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
      0 ≤ a * (1 - a) * (3 - 2 * b) :=
    mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (by linarith [hb.2])
  rw [div_le_iff₀ (by linarith [hy.1, hz.1]), mul_assoc]
  refine le_mul_of_one_le_right hx ?_
  linear_combination (gap hy hz + gap hz hy) / 6

snip end

problem usa1980_p5 (x y z : ℝ)
    (hx : x ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) :
    x / (y + z + 1) + y / (z + x + 1) + z / (x + y + 1) ≤
    1 - (1 - x) * (1 - y) * (1 - z) := by
  calc
    _ ≤ x * (1 - (y + z) / 2 + y * z / 3) + y * (1 - (z + x) / 2 + z * x / 3) +
        z * (1 - (x + y) / 2 + x * y / 3) :=
      add_le_add (add_le_add (term_le hx.1 hy hz) (term_le hy.1 hz hx)) (term_le hz.1 hx hy)
    _ = _ := by ring

end Usa1980P5
