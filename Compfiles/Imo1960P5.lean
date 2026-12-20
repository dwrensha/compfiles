/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1960, Problem 5

In a cube ABCDA'B'C'D', let X and Y vary independently on the face
diagonals AC and B'D'. Determine the loci of
(a) the midpoint of XY and
(b) the point Z on XY such that ZY = 2 XZ.
-/

namespace Imo1960P5

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

open EuclideanGeometry
open scoped Real

/-- Three mutually perpendicular edges of equal positive length at A,
with the opposite face a translate of ABCD. -/
def IsCube (A B C D A' B' C' D' : P) : Prop :=
  A ≠ B ∧ dist A B = dist A D ∧ dist A B = dist A A' ∧
  ∠ B A D = π / 2 ∧ ∠ B A A' = π / 2 ∧ ∠ D A A' = π / 2 ∧
  C -ᵥ D = B -ᵥ A ∧ B' -ᵥ B = A' -ᵥ A ∧ C' -ᵥ C = A' -ᵥ A ∧ D' -ᵥ D = A' -ᵥ A

open AffineMap

noncomputable section

determine midpoints {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (A C B' D' : P) : Set P :=
  convexHull ℝ {midpoint ℝ A B', midpoint ℝ C B', midpoint ℝ C D', midpoint ℝ A D'}

determine trisections {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (A C B' D' : P) : Set P :=
  convexHull ℝ {lineMap A B' (1/3 : ℝ), lineMap C B' (1/3 : ℝ),
    lineMap C D' (1/3 : ℝ), lineMap A D' (1/3 : ℝ)}

snip begin

open scoped Pointwise

/-- The locus for any fixed ratio is the convex hull of the four
positions obtained when X and Y are endpoints. -/
lemma interpolate (a b c d : P) (t : ℝ) :
    {z : P | ∃ x y, Wbtw ℝ a x c ∧ Wbtw ℝ b y d ∧ z = lineMap x y t} =
      convexHull ℝ {lineMap a b t, lineMap c b t, lineMap c d t, lineMap a d t} := by
  have corners : {lineMap a b t, lineMap c b t, lineMap c d t, lineMap a d t} =
      (1 - t) • ({a, c} : Set P) + t • ({b, d} : Set P) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_add, Set.mem_smul_set,
      lineMap_apply_module]
    aesop
  rw [corners, convexHull_add, convexHull_smul, convexHull_smul, convexHull_pair,
    convexHull_pair, segment_eq_image_lineMap, segment_eq_image_lineMap]
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨_, Set.mem_smul_set.mpr ⟨x, hx, rfl⟩, _, Set.mem_smul_set.mpr ⟨y, hy, rfl⟩,
      (lineMap_apply_module x y t).symm⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hv
    exact ⟨x, y, hx, hy, (lineMap_apply_module x y t).symm⟩

lemma third (x y z : P) :
    Wbtw ℝ x z y ∧ dist z y = 2 * dist x z ↔ z = lineMap x y (1/3 : ℝ) := by
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [dist_lineMap_right, dist_left_lineMap, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] at h
    by_cases he : x = y
    · simp [he]
    have ht' : t = 1/3 := by
      apply mul_right_cancel₀ (dist_ne_zero.mpr he)
      linarith
    rw [ht']
  · rintro rfl
    refine ⟨⟨1/3, by norm_num, rfl⟩, ?_⟩
    rw [dist_lineMap_right, dist_left_lineMap]
    norm_num
    ring

snip end

problem imo1960_p5 (A B C D A' B' C' D' : P) (_hc : IsCube A B C D A' B' C' D') :
    {M : P | ∃ X Y, Wbtw ℝ A X C ∧ Wbtw ℝ B' Y D' ∧ M = midpoint ℝ X Y} =
      midpoints A C B' D' ∧
    {Z : P | ∃ X Y, Wbtw ℝ A X C ∧ Wbtw ℝ B' Y D' ∧ Wbtw ℝ X Z Y ∧
      dist Z Y = 2 * dist X Z} = trisections A C B' D' := by
  constructor
  · exact interpolate A B' C D' (⅟(2 : ℝ))
  · simp only [third]
    exact interpolate A B' C D' (1/3)

end

end Imo1960P5
