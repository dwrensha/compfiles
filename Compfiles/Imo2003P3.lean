/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2003, Problem 3

In a convex hexagon the distance between the midpoints of each pair of
opposite sides is √3/2 times the sum of their lengths. Prove that all
six angles are equal.
-/

namespace Imo2003P3

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Every edge is a supporting line, with all remaining vertices strictly on one side. -/
def IsConvexPolygon {n : ℕ} (p : Polygon Pt n) : Prop :=
  Function.Injective p.vertices ∧ ∀ i j k, j ≠ i → j ≠ finRotate n i → k ≠ i →
    k ≠ finRotate n i → line[ℝ, p i, p (finRotate n i)].SSameSide (p j) (p k)

snip begin

/-- Subtracting opposite edge vectors gives p, q, r. The three
midpoint conditions force equality in all three triangle inequalities. -/
lemma equality {p q r : V} {a b c : ℝ} (hp : ‖p‖ ≤ a) (hq : ‖q‖ ≤ b) (hr : ‖r‖ ≤ c)
    (h₀ : ‖q + r‖ ^ 2 = 3 * a ^ 2) (h₁ : ‖r - p‖ ^ 2 = 3 * b ^ 2)
    (h₂ : ‖p + q‖ ^ 2 = 3 * c ^ 2) :
    ‖p‖ = a ∧ ‖q‖ = b ∧ ‖p‖ = ‖q‖ ∧ 2 * ⟪p, q⟫ = ‖p‖ ^ 2 := by
  have sum : ‖q + r‖^2 + ‖r - p‖^2 + ‖p + q‖^2 + ‖p + r - q‖^2 =
      3 * (‖p‖^2 + ‖q‖^2 + ‖r‖^2) := by
    simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, real_inner_comm p r,
      real_inner_comm q r]
    ring
  have hle := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hle' := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hle'' := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hn := sq_nonneg ‖p + r - q‖
  have ha : ‖p‖ ^ 2 = a ^ 2 := by linarith
  have hb : ‖q‖ ^ 2 = b ^ 2 := by linarith
  have hc : ‖r‖ ^ 2 = c ^ 2 := by linarith
  have he : p + r = q := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (by linarith : ‖p + r - q‖^2 = 0)))
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hp)).mp ha,
    (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hq)).mp hb, ?_⟩
  rw [← ha] at h₀
  rw [← hb] at h₁
  rw [← hc] at h₂
  subst q
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
    real_inner_comm p r, real_inner_self_eq_norm_sq] at h₀ h₁ h₂ ⊢
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [norm_add_sq_real]; linarith), by linarith⟩

lemma direction {x y : V} (hx : x ≠ 0) (h : ‖x - y‖ = ‖x‖ + ‖y‖) :
    ∃ t : ℝ, 0 < t ∧ x - y = t • x := by
  have hr : SameRay ℝ x (-y) := sameRay_iff_norm_add.mpr (by rw [norm_neg, ← sub_eq_add_neg, h])
  obtain ⟨a, ha, he⟩ := hr.symm.exists_nonneg_right hx
  exact ⟨1 + a, by positivity, by rw [sub_eq_add_neg, he, add_smul, one_smul]⟩

lemma turn {x y z u v w : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (h₀ : ‖(y - v) + (z - w)‖^2 = 3 * (‖x‖ + ‖u‖)^2)
    (h₁ : ‖(z - w) + (u - x)‖^2 = 3 * (‖y‖ + ‖v‖)^2)
    (h₂ : ‖(u - x) + (v - y)‖^2 = 3 * (‖z‖ + ‖w‖)^2) :
    InnerProductGeometry.angle (-x) y = Real.arccos (-1/2) := by
  rw [← neg_sub x u, ← sub_eq_add_neg] at h₁
  rw [← neg_sub x u, ← neg_sub y v, ← neg_add, norm_neg] at h₂
  obtain ⟨hp, hq, he, hd⟩ := equality (norm_sub_le x u) (norm_sub_le y v)
    (norm_sub_le z w) h₀ h₁ h₂
  obtain ⟨a, ha, ha'⟩ := direction hx hp
  obtain ⟨b, hb, hb'⟩ := direction hy hq
  rw [← InnerProductGeometry.angle_smul_smul ha.ne', smul_neg, ← ha',
    InnerProductGeometry.angle_smul_right_of_pos _ _ ha,
    ← InnerProductGeometry.angle_smul_right_of_pos _ _ hb, ← hb',
    InnerProductGeometry.angle, norm_neg, inner_neg_left, ← he]
  have hpos : 0 < ‖x - u‖ := by
    rw [hp]
    exact add_pos_of_pos_of_nonneg
      (norm_pos_iff.mpr hx) (norm_nonneg _)
  congr 1
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linarith

snip end

problem imo2003_p3 [Fact (finrank ℝ V = 2)] (p : Polygon Pt 6) (hc : IsConvexPolygon p)
    (hm : ∀ i : Fin 6,
      dist (midpoint ℝ (p i) (p (i+1))) (midpoint ℝ (p (i+3)) (p (i+4))) =
        √3 / 2 * (dist (p i) (p (i+1)) + dist (p (i+3)) (p (i+4)))) :
    ∀ i j : Fin 6, ∠ (p i) (p (i+1)) (p (i+2)) = ∠ (p j) (p (j+1)) (p (j+2)) := by
  let e (i : Fin 6) := p (i+1) -ᵥ p i
  have h (i : Fin 6) :
      ‖(e (i+1) - e (i+4)) + (e (i+2) - e (i+5))‖^2 = 3 * (‖e i‖ + ‖e (i+3)‖)^2 := by
    have mid : (e (i+1) - e (i+4)) + (e (i+2) - e (i+5)) =
        (2 : ℝ) • (midpoint ℝ (p (i+3)) (p (i+4)) -ᵥ midpoint ℝ (p i) (p (i+1))) := by
      unfold e
      rw [show i+1+1 = i+2 by rw [add_assoc]; rfl,
        show i+4+1 = i+5 by rw [add_assoc]; rfl,
        show i+2+1 = i+3 by rw [add_assoc]; rfl,
        show i+5+1 = i by rw [add_assoc, show (5 : Fin 6)+1 = 0 by rfl, add_zero],
        ← vsub_sub_vsub_cancel_right (midpoint ℝ _ _) (midpoint ℝ _ _) (p i),
        midpoint_vsub, midpoint_vsub, invOf_eq_inv,
        ← vsub_sub_vsub_cancel_right (p (i+2)) (p (i+1)) (p i),
        ← vsub_sub_vsub_cancel_right (p (i+5)) (p (i+4)) (p i),
        ← vsub_sub_vsub_cancel_right (p (i+3)) (p (i+2)) (p i),
        ← vsub_sub_vsub_cancel_right (p i) (p (i+5)) (p i)]
      module
    rw [mid, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      ← dist_eq_norm_vsub, dist_comm, hm, show e (i+3) = p (i+4) -ᵥ p (i+3) by
        unfold e; rw [add_assoc]; rfl, ← dist_eq_norm_vsub V (p (i+4)), dist_comm (p (i+4)),
      ← dist_eq_norm_vsub, dist_comm (p (i+1))]
    linear_combination (dist (p i) (p (i+1)) + dist (p (i+3)) (p (i+4)))^2 *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn (i : Fin 6) : e i ≠ 0 :=
    vsub_ne_zero.mpr (hc.1.ne (show i+1 ≠ i by simp))
  have hall (i : Fin 6) : ∠ (p i) (p (i+1)) (p (i+2)) = Real.arccos (-1/2) := by
    rw [angle, ← neg_vsub_eq_vsub_rev (p (i+1)) (p i)]
    have hi := turn (hn i) (hn (i+1)) (h i)
      (by convert h (i+1) using 2 <;> fin_cases i <;> rfl)
      (by convert h (i+2) using 2 <;> fin_cases i <;> rfl)
    unfold e at hi
    rw [add_assoc] at hi
    exact hi
  exact fun i j ↦ (hall i).trans (hall j).symm

end Imo2003P3
