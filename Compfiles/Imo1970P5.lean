/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1970, Problem 5

In tetrahedron ABCD, angle BDC is right. The perpendicular from D to
the plane ABC meets it at the orthocenter of ABC. Prove that
(AB + BC + CA)² ≤ 6(AD² + BD² + CD²) and determine when equality holds.
-/

namespace Imo1970P5

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry
open scoped Real

determine equalityCondition : Affine.Triangle ℝ P → P → Prop :=
  fun T _ => T.Equilateral

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open scoped RealInnerProductSpace

/-- Each edge from D is perpendicular to the opposite edge. -/
lemma opposite (T : Affine.Triangle ℝ P) (D : P)
    (hh : (T.orthogonalProjectionSpan D : P) = T.orthocenter)
    {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i) :
    ⟪T.points i -ᵥ D, T.points j -ᵥ D⟫ = ⟪T.points i -ᵥ D, T.points k -ᵥ D⟫ := by
  have hp := T.orthocenter_mem_altitude (i₁ := i)
  rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk'] at hp
  have h₁ : ⟪T.orthocenter -ᵥ T.points i, T.points j -ᵥ T.points k⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_image_of_mem _ hj))
        (mem_affineSpan ℝ (Set.mem_image_of_mem _ hk))) hp.1
  have h₂ : ⟪D -ᵥ T.orthocenter, T.points j -ᵥ T.points k⟫ = 0 := by
    rw [← hh]
    exact Submodule.inner_left_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_range_self j))
        (mem_affineSpan ℝ (Set.mem_range_self k)))
      (vsub_orthogonalProjection_mem_direction_orthogonal _ D)
  rw [← sub_eq_zero, ← inner_sub_right, vsub_sub_vsub_cancel_right,
    ← neg_vsub_eq_vsub_rev, inner_neg_left,
    ← vsub_add_vsub_cancel D T.orthocenter (T.points i), inner_add_left, h₂, h₁]
  simp

lemma pythagoras {A B D : P} (h : ⟪A -ᵥ D, B -ᵥ D⟫ = 0) :
    dist A B ^ 2 = dist A D ^ 2 + dist B D ^ 2 := by
  simp only [dist_eq_norm_vsub V]
  rw [← vsub_sub_vsub_cancel_right A B D, norm_sub_sq_real, h]
  ring

snip end

problem imo1970_p5 (T : Affine.Triangle ℝ P) (D : P)
    (_ht : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2, D])
    (hr : ∠ (T.points 1) D (T.points 2) = π / 2)
    (hh : (T.orthogonalProjectionSpan D : P) = T.orthocenter) :
    let A := T.points 0
    let B := T.points 1
    let C := T.points 2
    let lhs := (dist A B + dist B C + dist C A) ^ 2
    let rhs := 6 * (dist A D ^ 2 + dist B D ^ 2 + dist C D ^ 2)
    lhs ≤ rhs ∧ (lhs = rhs ↔ equalityCondition T D) := by
  intro A B C lhs rhs
  have hbc : ⟪B -ᵥ D, C -ᵥ D⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hr
  have hab : ⟪A -ᵥ D, B -ᵥ D⟫ = 0 := by
    rw [real_inner_comm]
    exact (opposite T D hh (i := 1) (j := 0) (k := 2) (by decide) (by decide)).trans hbc
  have hac : ⟪A -ᵥ D, C -ᵥ D⟫ = 0 :=
    (opposite T D hh (i := 0) (j := 2) (k := 1) (by decide) (by decide)).trans hab
  have hid : rhs - lhs = (dist A B - dist A C) ^ 2 + (dist A B - dist B C) ^ 2 +
      (dist A C - dist B C) ^ 2 := by
    unfold lhs rhs
    rw [dist_comm C A]
    linear_combination -3 * pythagoras hab - 3 * pythagoras hac - 3 * pythagoras hbc
  have h₁ := sq_nonneg (dist A B - dist A C)
  have h₂ := sq_nonneg (dist A B - dist B C)
  have h₃ := sq_nonneg (dist A C - dist B C)
  refine ⟨by linarith, ?_⟩
  rw [equalityCondition, Affine.Triangle.equilateral_iff_dist_eq_and_dist_eq
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)]
  change lhs = rhs ↔ dist A B = dist A C ∧ dist A B = dist B C
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h, h'⟩
    rw [← h, ← h'] at hid
    linarith

end Imo1970P5
