/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1963, Problem 2

Given a point A and a segment BC, find all points in space that can be the
vertex of a right angle with one side passing through A and the other
meeting BC.

Both rays include their vertex. We specify each ray by a nonzero direction,
so the angle remains well-defined even if the vertex is A or lies on BC.
-/

namespace Imo1963P2

open scoped Real

noncomputable section

determine locus {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A B C : P) : Set P :=
  (Metric.closedBall (midpoint ℝ A B) (dist A B / 2) \
    Metric.ball (midpoint ℝ A C) (dist A C / 2)) ∪
  (Metric.closedBall (midpoint ℝ A C) (dist A C / 2) \
    Metric.ball (midpoint ℝ A B) (dist A B / 2))

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open scoped RealInnerProductSpace

/-- If the point on a ray is its vertex, we are free to choose a direction
perpendicular to the other ray. -/
lemma direction (hd : Module.finrank ℝ V = 3) {x y : V} (h : ⟪x, y⟫ = 0) :
    ∃ u : V, u ≠ 0 ∧ SameRay ℝ u x ∧ ⟪u, y⟫ = 0 := by
  by_cases hx : x = 0
  · have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
    have hdim := (ℝ ∙ y).finrank_add_finrank_orthogonal
    have hle : Module.finrank ℝ (ℝ ∙ y) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({y} : Set V)
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (ℝ ∙ y)ᗮ by omega)
    rw [hx]
    exact ⟨u, fun h => hu (Subtype.ext h), SameRay.zero_right _,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property⟩
  exact ⟨x, hx, SameRay.refl _, h⟩

lemma rays_iff (hd : Module.finrank ℝ V = 3) (x y : V) :
    (∃ u v : V, u ≠ 0 ∧ v ≠ 0 ∧ InnerProductGeometry.angle u v = π / 2 ∧
      SameRay ℝ u x ∧ SameRay ℝ v y) ↔ ⟪x, y⟫ = 0 := by
  simp only [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  constructor
  · rintro ⟨u, v, hu, hv, h, hx, hy⟩
    obtain ⟨a, -, rfl⟩ := hx.exists_nonneg_left hu
    obtain ⟨b, -, rfl⟩ := hy.exists_nonneg_left hv
    rw [real_inner_smul_left, real_inner_smul_right, h, mul_zero, mul_zero]
  · intro h
    obtain ⟨u, hu, hx, h'⟩ := direction hd h
    rw [real_inner_comm] at h'
    obtain ⟨v, hv, hy, h''⟩ := direction hd h'
    exact ⟨u, v, hu, hv, (real_inner_comm _ _).trans h'', hx, hy⟩

/-- The inner products attained on BC form the interval between the
values at B and C. -/
lemma segment_iff (p B C : P) (u : V) :
    (∃ z : P, Wbtw ℝ B z C ∧ ⟪u, z -ᵥ p⟫ = 0) ↔
      0 ∈ Set.uIcc ⟪u, B -ᵥ p⟫ ⟪u, C -ᵥ p⟫ := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  have he (t : ℝ) : ⟪u, AffineMap.lineMap B C t -ᵥ p⟫ =
      AffineMap.lineMap ⟪u, B -ᵥ p⟫ ⟪u, C -ᵥ p⟫ t := by
    rw [AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, (he t).symm.trans h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨_, ⟨t, ht, rfl⟩, (he t).trans h⟩

/-- The sign of the inner product tests which side of the sphere with
diameter AB contains p. -/
lemma diameter (p A B : P) :
    ⟪A -ᵥ p, B -ᵥ p⟫ = dist p (midpoint ℝ A B) ^ 2 - (dist A B / 2) ^ 2 := by
  rw [dist_comm p, dist_eq_norm_vsub V, midpoint_vsub, ← smul_add,
    norm_smul, invOf_eq_inv, Real.norm_eq_abs, abs_of_pos (by norm_num),
    mul_pow, norm_add_sq_real, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right A B p,
    div_pow, norm_sub_sq_real]
  ring

snip end

problem imo1963_p2 (hd : Module.finrank ℝ V = 3) (A B C : P) :
    {p : P | ∃ z : P, Wbtw ℝ B z C ∧
      ∃ u v : V, u ≠ 0 ∧ v ≠ 0 ∧ InnerProductGeometry.angle u v = π / 2 ∧
        SameRay ℝ u (A -ᵥ p) ∧ SameRay ℝ v (z -ᵥ p)} = locus A B C := by
  ext p
  simp only [Set.mem_ofPred_eq, rays_iff hd, segment_iff]
  simp only [Set.mem_uIcc, diameter,
    sub_nonpos, sub_nonneg, sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two),
    sq_le_sq₀ (div_nonneg dist_nonneg zero_le_two) dist_nonneg,
    locus, Set.mem_union, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]

end

end Imo1963P2
