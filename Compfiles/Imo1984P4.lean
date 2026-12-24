/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1984, Problem 4

In a convex quadrilateral ABCD the line CD touches the circle with diameter AB.
Prove that AB touches the circle with diameter CD exactly when BC and AD
are parallel.
-/

namespace Imo1984P4

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A convex quadrilateral has diagonals on distinct intersecting lines,
with the intersection strictly inside both diagonals. -/
def ConvexQuadrilateral (A B C D : P) : Prop :=
  ¬ line[ℝ, A, C] ∥ line[ℝ, B, D] ∧ ∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D

variable [Fact (finrank ℝ V = 2)]

snip begin

open scoped RealInnerProductSpace

variable (o : Orientation ℝ V (Fin 2)) {A B C D : P}

/-- Vanishing of the signed area detects parallel lines. -/
lemma parallel_iff (hab : A ≠ B) (hcd : C ≠ D) :
    line[ℝ, A, B] ∥ line[ℝ, C, D] ↔ o.areaForm (B -ᵥ A) (D -ᵥ C) = 0 := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul']
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr, Units.smul_def, map_smul, o.areaForm_apply_self, smul_zero]
  intro h
  let r := ⟪B -ᵥ A, D -ᵥ C⟫ / ‖B -ᵥ A‖ ^ 2
  have hn : ‖B -ᵥ A‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hab.symm)
  have he : r • (B -ᵥ A) = D -ᵥ C := by
    apply ext_inner_right ℝ
    intro v
    unfold r
    rw [real_inner_smul_left, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    have hi := o.inner_mul_inner_add_areaForm_mul_areaForm (B -ᵥ A) (D -ᵥ C) v
    rw [h, zero_mul, add_zero, mul_comm (‖_‖ ^ 2)] at hi
    exact hi
  have hr : r ≠ 0 := by
    rintro hr
    rw [hr, zero_smul] at he
    exact vsub_ne_zero.mpr hcd.symm he.symm
  exact ⟨Units.mk0 r hr, he⟩

/-- The area of the parallelogram on CD and CM is CD times the distance
from M to the line CD. -/
lemma height_sq (C D M : P) :
    o.areaForm (D -ᵥ C) (M -ᵥ C) ^ 2 =
      dist C D ^ 2 * dist M (orthogonalProjection line[ℝ, C, D] M) ^ 2 := by
  let X : P := orthogonalProjection line[ℝ, C, D] M
  have hp : ⟪D -ᵥ C, M -ᵥ X⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ C D)
        (left_mem_affineSpan_pair ℝ C D))
      (vsub_orthogonalProjection_mem_direction_orthogonal _ M)
  have hx : o.areaForm (D -ᵥ C) (X -ᵥ C) = 0 := by
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (show X ∈ line[ℝ, C, D] from orthogonalProjection_mem _)
    rw [← hr, AffineMap.lineMap_vsub_left, map_smul, o.areaForm_apply_self, smul_zero]
  rw [← vsub_add_vsub_cancel M X C, map_add, hx, add_zero, dist_comm C D,
    dist_eq_norm_vsub V D, dist_eq_norm_vsub V M, ← o.inner_sq_add_areaForm_sq, hp]
  ring

/-- Clear the denominators so both tangency conditions have the same right side. -/
lemma tangent_iff (hcd : C ≠ D) :
    (Sphere.ofDiameter A B).IsTangent line[ℝ, C, D] ↔
      (2 * o.areaForm (D -ᵥ C) (midpoint ℝ A B -ᵥ C)) ^ 2 = (dist A B * dist C D) ^ 2 := by
  rw [← Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent, mul_pow, height_sq, mul_pow]
  dsimp only [Sphere.ofDiameter]
  rw [← sq_eq_sq₀ dist_nonneg (by positivity)]
  have hn := (dist_pos.mpr hcd).ne'
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination h / 4

snip end

problem imo1984_p4 (A B C D : P) (h : ConvexQuadrilateral A B C D)
    (hab : A ≠ B) (hbc : B ≠ C) (hcd : C ≠ D) (had : A ≠ D)
    (ht : (Sphere.ofDiameter A B).IsTangent line[ℝ, C, D]) :
    (Sphere.ofDiameter C D).IsTangent line[ℝ, A, B] ↔ line[ℝ, B, C] ∥ line[ℝ, A, D] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  obtain ⟨hn, X, hac, hbd⟩ := h
  rw [parallel_iff o hac.left_ne_right hbd.left_ne_right] at hn
  rw [tangent_iff o hcd] at ht
  rw [tangent_iff o hab, mul_comm (dist C D), ← ht, parallel_iff o hbc had]
  -- Taking the difference of the squares leaves two factors. One tests
  -- parallelism of the sides and the other parallelism of the diagonals.
  rw [← vsub_sub_vsub_cancel_right D C A, ← vsub_sub_vsub_cancel_right C B A,
    ← vsub_sub_vsub_cancel_right (midpoint ℝ A B) C A, midpoint_vsub_left, midpoint_vsub]
  rw [← vsub_sub_vsub_cancel_right D B A] at hn
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
    smul_eq_mul, invOf_eq_inv, Orientation.areaForm_apply_self,
    o.areaForm_swap (D -ᵥ A) (C -ᵥ A), o.areaForm_swap (D -ᵥ A) (B -ᵥ A),
    o.areaForm_swap (C -ᵥ A) (B -ᵥ A)] at hn ⊢
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (he | he)
    · linarith
    · exact (hn (by linarith)).elim
  · intro he
    left
    linarith

end Imo1984P4
