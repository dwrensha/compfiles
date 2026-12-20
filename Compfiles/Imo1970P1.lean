/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1970, Problem 1

Let M lie on side AB of triangle ABC. For triangles AMC, BMC and ABC,
let r₁, r₂, r be their inradii and q₁, q₂, q the radii of their excircles
in angle ACB. Prove that (r₁/q₁)(r₂/q₂) = r/q.

In each triangle the excircle in question is opposite C, vertex 2.
-/

namespace Imo1970P1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open Affine EuclideanGeometry

snip begin

/-- Compute the same area using the incircle and the excircle. -/
lemma ratio {A B C : P} (hi : AffineIndependent ℝ ![A, B, C]) :
    let T : Triangle ℝ P := ⟨![A, B, C], hi⟩
    T.inradius / T.exradius {2} =
      (dist C A + dist C B - dist A B) / (dist C A + dist C B + dist A B) := by
  intro T
  have h₀ : (T.faceOpposite 0).volume = dist C B := by
    rw [Simplex.volume_eq_dist, dist_comm C B]
    rw [Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h₁ : (T.faceOpposite 1).volume = dist C A := by
    rw [Simplex.volume_eq_dist, dist_comm C A]
    rw [Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h₂ : (T.faceOpposite 2).volume = dist A B := by
    rw [Simplex.volume_eq_dist]
    rw [Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have hlt : dist A B < dist C A + dist C B := by
    rw [dist_comm C A, dist_lt_dist_add_dist_iff]
    intro h
    apply affineIndependent_iff_not_collinear_set.mp hi
    rw [Set.pair_comm B C]
    exact h.collinear
  have h := T.volume_eq_inradius_mul.symm.trans
    (T.excenterExists_singleton 2).volume_eq_exradius_mul
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  simp only [Simplex.excenterWeightsFace, h₀, h₁, h₂] at h
  norm_num at h
  rw [abs_of_pos (by linarith)] at h
  apply (div_eq_div_iff (T.exradius_singleton_pos 2).ne'
    (by linarith [dist_nonneg (x := A) (y := B)])).mpr
  linarith

snip end

problem imo1970_p1 (A B C M : P) (h : AffineIndependent ℝ ![A, B, C])
    (hm : Sbtw ℝ A M B) (h₁ : AffineIndependent ℝ ![A, M, C])
    (h₂ : AffineIndependent ℝ ![B, M, C]) :
    let T : Triangle ℝ P := ⟨![A, B, C], h⟩
    let T₁ : Triangle ℝ P := ⟨![A, M, C], h₁⟩
    let T₂ : Triangle ℝ P := ⟨![B, M, C], h₂⟩
    T₁.inradius / T₁.exradius {2} * (T₂.inradius / T₂.exradius {2}) =
      T.inradius / T.exradius {2} := by
  dsimp only
  have hr := ratio h
  have hr₁ := ratio h₁
  have hr₂ := ratio h₂
  dsimp only at hr hr₁ hr₂
  rw [hr₁, hr₂, hr, div_mul_div_comm]
  -- After clearing denominators, this is Stewart's theorem for CM.
  have hst := dist_sq_mul_dist_add_dist_sq_mul_dist C A B M (angle_eq_pi_iff_sbtw.mpr hm)
  have hab := (dist_eq_add_dist_of_angle_eq_pi (angle_eq_pi_iff_sbtw.mpr hm)).symm
  rw [← hab] at hst ⊢
  have ha := dist_pos.mpr hm.ne_left.symm
  have hb := dist_pos.mpr hm.ne_right.symm
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination -2 * hst

end Imo1970P1
