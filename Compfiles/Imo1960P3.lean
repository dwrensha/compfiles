/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1960, Problem 3

Divide the hypotenuse BC of a right triangle ABC into an odd number n > 1
of equal parts. Let α be the angle subtended at A by the middle part.
If BC has length a and the altitude from A has length h, prove that
tan α = 4nh / ((n² − 1)a).
-/

namespace Imo1960P3

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry AffineMap
open scoped Real Affine

snip begin

open scoped RealInnerProductSpace

/-- Twice the area of AXY, using either the altitude to BC or the angle at A. -/
lemma area (A B C X Y : P) (hx : X ∈ line[ℝ, B, C]) (hy : Y ∈ line[ℝ, B, C])
    (hne : X ≠ Y) :
    Real.sin (∠ X A Y) * (dist X A * dist Y A) =
      dist A (orthogonalProjection line[ℝ, B, C] A) * dist X Y := by
  have hh := dist_orthogonalProjection_eq_sin_mul_dist_of_collinear A hx hy
    (collinear_triple_of_mem_affineSpan_pair (orthogonalProjection_mem _) hx hy) hne
  have hs := law_sin X A Y
  rw [angle_comm Y X A, dist_comm A Y, dist_comm Y X] at hs
  rw [hh, dist_comm A X]
  linear_combination dist X A * hs

/-- For points at complementary fractions of BC, the cosine term
depends only on the length of the hypotenuse. -/
lemma cosine (A B C : P) (h : ∠ B A C = π / 2) (t : ℝ) :
    let X := lineMap B C t
    let Y := lineMap B C (1 - t)
    Real.cos (∠ X A Y) * (dist X A * dist Y A) = t * (1 - t) * dist B C ^ 2 := by
  intro X Y
  have hz : ⟪B -ᵥ A, C -ᵥ A⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr h
  have hz' : ⟪C -ᵥ A, B -ᵥ A⟫ = 0 := (real_inner_comm _ _).trans hz
  rw [angle, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right B C A, norm_sub_sq_real, hz]
  unfold X Y
  simp only [lineMap_vsub, lineMap_apply_module, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hz, hz']
  ring

snip end

problem imo1960_p3 (A B C : P) (hi : AffineIndependent ℝ ![A, B, C])
    (hr : ∠ B A C = π / 2) (n : ℕ) (_hodd : Odd n) (hn : 1 < n) :
    let a := dist B C
    let h := dist A (orthogonalProjection line[ℝ, B, C] A)
    let X := lineMap B C (((n : ℝ) - 1) / (2 * n))
    let Y := lineMap B C (((n : ℝ) + 1) / (2 * n))
    Real.tan (∠ X A Y) = 4 * n * h / (((n : ℝ) ^ 2 - 1) * a) := by
  intro a height X Y
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hbc : B ≠ C := hi.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have ha : 0 < a := dist_pos.mpr hbc
  let t := ((n : ℝ) - 1) / (2 * n)
  have ht : 1 - t = ((n : ℝ) + 1) / (2 * n) := by
    unfold t
    field_simp
    ring
  have hxy : dist X Y = a / n := by
    unfold X Y
    rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_neg (by apply sub_neg.mpr; gcongr; linarith)]
    unfold a
    field_simp
    ring
  have hs := area A B C X Y (lineMap_mem_affineSpan_pair _ _ _)
    (lineMap_mem_affineSpan_pair _ _ _) (dist_pos.mp (by rw [hxy]; positivity))
  rw [hxy] at hs
  have hc := cosine A B C hr t
  dsimp only at hc
  rw [ht] at hc
  change Real.cos (∠ X A Y) * (dist X A * dist Y A) = t * _ * a ^ 2 at hc
  have hp : 0 < t := div_pos (by linarith) (by positivity)
  have hpos : 0 < Real.cos (∠ X A Y) * (dist X A * dist Y A) := by
    rw [hc]
    positivity
  rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_right _ _ (right_ne_zero_of_mul hpos.ne'), hs, hc]
  have hden : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  unfold t height
  field_simp
  ring

end Imo1960P3
