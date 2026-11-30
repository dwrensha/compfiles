/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: spertuzz
-/


module


-- Imports
public import Mathlib.Tactic
public import Mathlib.NumberTheory.Real.Irrational  -- For swapping √a being irrational to (a : ℕ) not being a square

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .NumberTheory] }


/-!
# International Mathematical Olympiad 1987, Problem 5

Let n be an integer greater than or equal to 3. Prove that there is a set of n points in
the plane such that the distance between any two points is irrational and each set of three
points determines a non-degenerate triangle with rational area.
-/


namespace Imo1987P5


-- Definition of the area of a triangle using the shoelace formula
noncomputable def triangle_area (a b c : ℂ) : ℝ :=
  |a.re * (b.im - c.im) + b.re * (c.im - a.im) + c.re * (a.im - b.im)| / 2


snip begin


-- Lemma used for splitting the norm ‖z‖ into its Pythagorean form
lemma split_norm (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]  -- First rewrite used to swap out old definition of the norm
  ring_nf


-- Critical lemma proving 1 + a square is not a square (if that square is not 0)
lemma one_plus_sq_ne_sq (a : ℕ) (h : 1 ≤ a) : Irrational √((1 + a ^ 2 : ℕ) : ℝ) := by
  rw [irrational_sqrt_natCast_iff]  -- Swap the goal for ¬IsSquare (1 + a ^ 2)
  -- Introduce q as the supposed natural number such that q ^ 2 = 1 + a ^ 2
  rintro ⟨q, hq⟩
  ring_nf at hq

  -- Show impossible bounds for a natural number q
  have h_lower : a ^ 2 < q ^ 2 := by nlinarith
  replace h_lower : a < q := by nlinarith
  have h_upper : q ^ 2 < (a + 1) ^ 2 := by nlinarith
  replace h_upper : q < a + 1 := by nlinarith
  linarith  -- Trivial (∄ a q ∈ ℕ, a < q < a + 1)


-- The first condition of the problem (the distance between any 2 points in the solution set is irrational)
theorem dist_irr (a b : ℕ) (h : a < b) : Irrational ‖(⟨b, b ^ 2⟩ : ℂ) - (⟨a, a ^ 2⟩ : ℂ)‖ := by
  rintro ⟨q, hq⟩
  rw [split_norm, Complex.sub_re, Complex.sub_im] at hq  -- Open expression up a bit
  dsimp at hq  -- Simplify all the complex term stuff into just a's and b's

  -- Trivial cast-based conclusion to justify a step in the upcoming calc block
  have h_obvious : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have h_temp : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
    linarith
  replace hq : q = (b - a) * √((1 + (b + a) ^ 2 : ℕ) : ℝ) := by
    calc
      q = √((b - a) ^ 2 + (b ^ 2 - a ^ 2) ^ 2) := by exact hq
      _ = √((b - a) ^ 2 + ((b - a) * (b + a)) ^ 2) := by rw [sq_sub_sq]; ac_rfl
      _ = √((b - a) ^ 2 + (b - a) ^ 2 * (b + a) ^ 2) := by rw [mul_pow]
      _ = √((b - a) ^ 2 * (1 + (b + a) ^ 2)) := by congr 1; ring
      _ = (b - a) * √(1 + (b + a) ^ 2) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by exact h_obvious)]
      _ = (b - a) * √((1 + (b + a) ^ 2 : ℕ) : ℝ) := by norm_cast

  -- Another trivial conclusion used to justify the following step
  have h_ab : 1 ≤ b + a := by
      linarith
  -- Show that the root term is irrational as there are no two consecutive squares (other than 0 and 1)
  have h_nsq : Irrational √((1 + (b + a) ^ 2 : ℕ) : ℝ) := by
    exact one_plus_sq_ne_sq (b + a) h_ab

  /-
  Applying the previous hypothesis swaps our goal to proving some rational equals our irrational square root, thus
  finding a contradiction.
  -/

  apply h_nsq
  use q / (b - a)  -- Substitute the obvious example

  -- Rearrange the equation in hq to match the desired conclusion
  push_cast
  have h_ne_zero : (b : ℝ) - (a : ℝ) ≠ 0 := by  -- Trivial fact to justify division
    have h_temp : (a : ℝ) < (b : ℝ) := by exact_mod_cast h
    linarith
  rw [mul_comm, ← div_eq_iff (by exact h_ne_zero)] at hq
  have h_cast : √((1 + (b + a) ^ 2 : ℕ) : ℝ) = √(1 + (b + a) ^ 2) := by
    norm_cast
  rw [h_cast] at hq

  exact hq  -- Trivial


-- The second condition of the problem (the area within any 3 points of the solution set is rational)
theorem area_rat (a b c : ℕ) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) : (0 < triangle_area ⟨a, a ^ 2⟩ ⟨b, b ^ 2⟩ ⟨c, c ^ 2⟩) ∧ (∃ q : ℚ, q = triangle_area ⟨a, a ^ 2⟩ ⟨b, b ^ 2⟩ ⟨c, c ^ 2⟩) := by
  rw [triangle_area]  -- Substitute our definition for area for its shoelace formula equivalent
  dsimp  -- Remove the weird complex number notation and simplify into a's, b's, and c's

  -- Cast known inequalities into ℝ so linarith can use them
  have h1_R : (a : ℝ) ≠ b := by exact_mod_cast h1
  have h2_R : (b : ℝ) ≠ c := by exact_mod_cast h2
  have h3_R : (c : ℝ) ≠ a := by exact_mod_cast h3

  -- Split the ∧ goal into two conditions
  constructor
  · -- Goal 1: Proving the area is greater than zero
    rw [div_pos_iff_of_pos_right (by positivity), abs_pos]  -- Simplify the absolute value condition (remove the abs)
    symm  -- I prefer 0 ≠ n over n ≠ 0
    have h_f : (a : ℝ) * (b ^ 2 - c ^ 2) + b * (c ^ 2 - a ^ 2) + c * (a ^ 2 - b ^ 2) = ((b : ℝ) - a) * (c - b) * (c - a) := by ring  -- Clever factorization
    rw [h_f]

    -- Show the product is nonzero by showing each factor is nonzero
    have hab : 0 ≠ (b : ℝ) - a := by intro h0; apply h1_R; linarith
    have hbc : 0 ≠ (c : ℝ) - b := by intro h0; apply h2_R; linarith
    have hca : 0 ≠ (c : ℝ) - a := by intro h0; apply h3_R; linarith
    have habc : 0 ≠ ((b : ℝ) - a) * (c - b) * (c - a) := by positivity
    exact habc  -- Trivial

  · -- Goal 2 : Proving the area is rational (trivial with the shoelace formula representation)
    use |(a : ℚ) * (b ^ 2 - c ^ 2) + b * (c ^ 2 - a ^ 2) + c * (a ^ 2 - b ^ 2)| / 2  -- Substitute the obvious example
    norm_cast  -- Rearrange casts so they're equal


snip end


problem imo1987_p5 (n : ℕ) (_hn : 3 ≤ n) : ∃ V : Fin n → ℂ, (∀ a b : Fin n, a ≠ b → Irrational ‖V b - V a‖) ∧ (∀ a b c : Fin n, a ≠ b → b ≠ c → c ≠ a → (0 < triangle_area (V a) (V b) (V c)) ∧ (∃ q : ℚ, q = triangle_area (V a) (V b) (V c))) := by
  -- Substitute the known solution set (V k = ⟨k, k ^ 2⟩)
  use fun (k : Fin n) => ⟨k, k ^ 2⟩

  -- Split the ∧ goal into two conditions and apply our pre-made theorems
  constructor
  · -- Goal 1: Proving the first part of the problem (irrational distances)
    intro a b h

    -- Assume a < b WLOG
    wlog hab : a < b generalizing a b
    · -- Proving the WLOG is valid
      rw [norm_sub_rev]  -- Swap the order of subtraction in the goal
      exact this b a h.symm (h.lt_or_gt.resolve_left hab)

    -- Apply known result
    apply dist_irr a b hab

  · -- Goal 2: Proving the second part of the problem (rational areas)
    intro a b c h1 h2 h3

    -- Cast the non-equalities in Fin n to ℕ
    have h1_N := Fin.val_ne_of_ne h1
    have h2_N := Fin.val_ne_of_ne h2
    have h3_N := Fin.val_ne_of_ne h3

    -- Apply known result
    apply area_rat a.val b.val c.val h1_N h2_N h3_N

  -- The solution set has been shown to satisfy both conditions and thus the problem is solved. ∎


end Imo1987P5
