/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1979, Problem 3

Two circles in a plane intersect at A. Two points start simultaneously at A
and move at constant speeds around their respective circles in the same sense.
They return to A simultaneously after one revolution. Prove that a fixed
point in the plane is always equidistant from the two moving points.
-/

namespace Imo1979P3

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry

variable [Fact (Module.finrank ℝ V = 2)]

/-- Constant speeds and equal periods give the same signed angle of rotation
on both circles. We use this common angle as the time parameter. -/
noncomputable def position (o : Orientation ℝ V (Fin 2)) (s : Sphere P) (A : P)
    (θ : Real.Angle) : P :=
  o.rotation θ (A -ᵥ s.center) +ᵥ s.center

snip begin

-- The choice of fixed point is from John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open scoped RealInnerProductSpace

lemma chord (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (x : V) :
    ⟪o.rotation θ x - x, x⟫ = (θ.cos - 1) * ‖x‖ ^ 2 := by
  rw [inner_sub_left, o.rotation_apply, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, o.inner_rightAngleRotation_self, real_inner_self_eq_norm_sq]
  ring

lemma chord_sq (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (x : V) :
    ‖o.rotation θ x - x‖ ^ 2 = 2 * (1 - θ.cos) * ‖x‖ ^ 2 := by
  have h := chord o θ x
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, (o.rotation θ).norm_map]
  linarith

lemma displacement (o : Orientation ℝ V (Fin 2)) (s : Sphere P) (A : P) (θ : Real.Angle) :
    position o s A θ -ᵥ A = o.rotation θ (A -ᵥ s.center) - (A -ᵥ s.center) := by
  rw [position, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev A, sub_eq_add_neg]

snip end

problem imo1979_p3 (o : Orientation ℝ V (Fin 2)) (s₁ s₂ : Sphere P)
    (_hr₁ : 0 < s₁.radius) (_hr₂ : 0 < s₂.radius) (A : P) (h₁ : A ∈ s₁) (h₂ : A ∈ s₂) :
    ∃ X : P, ∀ θ : Real.Angle, dist (position o s₁ A θ) X = dist (position o s₂ A θ) X := by
  -- Reflect A across the perpendicular bisector of the centers. If they
  -- coincide, the formula below simply gives A.
  let a := A -ᵥ s₁.center
  let b := A -ᵥ s₂.center
  let t := (s₂.radius ^ 2 - s₁.radius ^ 2) / ‖a - b‖ ^ 2
  have ht : t * ‖a - b‖ ^ 2 = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    have ha : ‖a‖ = s₁.radius := (dist_eq_norm_vsub V _ _).symm.trans (mem_sphere.mp h₁)
    have hb : ‖b‖ = s₂.radius := (dist_eq_norm_vsub V _ _).symm.trans (mem_sphere.mp h₂)
    by_cases h : a = b
    · simp [h]
    rw [ha, hb]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  refine ⟨t • (a - b) +ᵥ A, fun θ => ?_⟩
  have hd := chord o θ (a - b)
  rw [map_sub, show o.rotation θ a - o.rotation θ b - (a - b) =
    (o.rotation θ a - a) - (o.rotation θ b - b) by abel, inner_sub_left] at hd
  apply (sq_eq_sq₀ (dist_nonneg) (dist_nonneg)).mp
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, vsub_vadd_eq_vsub_sub,
    vsub_vadd_eq_vsub_sub, displacement, displacement]
  change ‖o.rotation θ a - a - t • (a - b)‖ ^ 2 = ‖o.rotation θ b - b - t • (a - b)‖ ^ 2
  rw [norm_sub_sq_real, norm_sub_sq_real (o.rotation θ b - b), real_inner_smul_right,
    real_inner_smul_right, chord_sq, chord_sq]
  linear_combination -2 * t * hd + 2 * (1 - θ.cos) * ht

end Imo1979P3
