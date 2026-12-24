/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1962, Problem 6

An isosceles triangle has circumradius R and inradius r. Show that its
circumcenter and incenter are at distance √(R(R − 2r)).
-/

namespace Imo1962P6

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

snip begin

/-- Combine the sine rule with the two area formulas to get abc = 2Rr(a+b+c). -/
lemma side_product (t : Triangle ℝ P) :
    dist (t.points 1) (t.points 2) * dist (t.points 0) (t.points 2) *
      dist (t.points 0) (t.points 1) =
    2 * t.circumradius * t.inradius * ∑ i, (t.faceOpposite i).volume := by
  have hs := t.dist_div_sin_angle_eq_two_mul_circumradius
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have hn : Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) ≠ 0 := by
    intro h
    rw [h, div_zero] at hs
    linarith [t.circumradius_pos]
  rw [(div_eq_iff hn).mp hs]
  have hv := t.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [t.volume_eq_inradius_mul] at hv
  norm_num only [Nat.cast_ofNat] at hv
  linear_combination -4 * t.circumradius * hv

/-- Euler's formula. Expand OI² using the barycentric coordinates of I and
the inner products of the three radius vectors based at O. -/
lemma euler (t : Triangle ℝ P) :
    dist t.incenter t.circumcenter ^ 2 =
      t.circumradius * (t.circumradius - 2 * t.inradius) := by
  let a := dist (t.points 1) (t.points 2)
  let b := dist (t.points 0) (t.points 2)
  let c := dist (t.points 0) (t.points 1)
  have ha : (t.faceOpposite 0).volume = a := by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have hb : (t.faceOpposite 1).volume = b := by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have hc : (t.faceOpposite 2).volume = c := by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have hp : 0 < a + b + c := by
    rw [← ha, ← hb, ← hc]
    positivity
  have hsum : ∑ i, (t.faceOpposite i).volume = a + b + c := by
    rw [Fin.sum_univ_three, ha, hb, hc]
  have habc := side_product t
  rw [hsum] at habc
  change a * b * c = _ at habc
  have hw := t.excenterExists_empty.sum_excenterWeights_eq_one
  rw [dist_eq_norm_vsub V, ← real_inner_self_eq_norm_sq, t.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw t.circumcenter,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Simplex.excenterWeights_eq_excenterWeightsFace_div, Simplex.excenterWeightsFace_empty,
    hsum, ha, hb, hc, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, Simplex.inner_vsub_circumcenter_vsub_circumcenter, dist_self,
    dist_comm (t.points 2) (t.points 1), dist_comm (t.points 2) (t.points 0),
    dist_comm (t.points 1) (t.points 0)]
  field_simp
  linear_combination -2 * (a + b + c) * habc

snip end

problem imo1962_p6 [Fact (finrank ℝ V = 2)] (t : Triangle ℝ P)
    (_hiso : dist (t.points 0) (t.points 1) = dist (t.points 0) (t.points 2) ∨
      dist (t.points 1) (t.points 0) = dist (t.points 1) (t.points 2) ∨
      dist (t.points 2) (t.points 0) = dist (t.points 2) (t.points 1)) :
    dist t.incenter t.circumcenter =
      √(t.circumradius * (t.circumradius - 2 * t.inradius)) := by
  rw [← euler t, Real.sqrt_sq dist_nonneg]

end Imo1962P6
