/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Hirtz, Farzad Jafarrahmani, Abdelmouksit Sagueni
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1974, Problem 2

In the triangle `ABC`, prove that there is a point `D` on side `AB` such that
`CD` is the geometric mean of `AD` and `DB` if and only if
`sin A * sin B ≤ sin² (C / 2)`.
-/

open Affine EuclideanGeometry Module
open scoped Real

namespace Imo1974P2

variable {V Pt : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt]

snip begin

/-
The raw formalization of the problem statement was produced by SAGE; the variables and
notation were then adapted to comply with Compfiles and Mathlib conventions.
Paper: https://arxiv.org/abs/2609.35790

# Solution

Let `a = BC`, `b = CA`, `c = AB`.

By the laws of sines and cosines, `sin A * sin B ≤ sin² (C / 2)` is equivalent to
`(a + b)² ≤ 2c²`.

For `D = A + r (B - A)` with `0 ≤ r ≤ 1` we have `AD * DB = r (1 - r) c²` and, by
Stewart's theorem, `CD² = (1 - r) b² + r a² - r (1 - r) c²`. So `D` has the required
property if and only if `g(r) = 0`, where `g(r) = (1 - r) b² + r a² - 2 r (1 - r) c²`.
Now `g(r) = ((1 - r) b - r a)² + r (1 - r) ((a + b)² - 2c²)`.

If `g(r) = 0`, then `r ≠ 0, 1`, so this identity gives `(a + b)² ≤ 2c²`.
Conversely, if `(a + b)² ≤ 2c²` then `g(b / (a + b)) ≤ 0 < g(0)`, so `g` has a zero
by the intermediate value theorem.
-/

/-- Stewart's theorem. -/
lemma dist_sq_lineMap (A B C : Pt) (r : ℝ) :
    dist C (AffineMap.lineMap A B r) ^ 2 =
      (1 - r) * dist A C ^ 2 + r * dist B C ^ 2 - r * (1 - r) * dist A B ^ 2 := by
  rw [dist_comm C, dist_eq_norm_vsub V _ C, dist_eq_norm_vsub V A C, dist_eq_norm_vsub V B C,
    dist_comm A B, dist_eq_norm_vsub V B A, AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right B A C]
  generalize A -ᵥ C = u
  generalize B -ᵥ C = v
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
  ring

/-- The condition on `D = A + r (B - A)`, in terms of `r` and the side lengths. -/
lemma dist_eq_sqrt_iff (A B C : Pt) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    dist C (AffineMap.lineMap A B r) =
        √(dist A (AffineMap.lineMap A B r) * dist (AffineMap.lineMap A B r) B) ↔
      (1 - r) * dist A C ^ 2 + r * dist B C ^ 2 - 2 * r * (1 - r) * dist A B ^ 2 = 0 := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg, dist_sq_lineMap,
    dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg hr0,
    Real.norm_of_nonneg (sub_nonneg.2 hr1)]
  constructor <;> intro h <;> linear_combination -h

/-- The trigonometric condition in terms of the side lengths. -/
lemma sin_iff (A B C : Pt) (h : ¬ Collinear ℝ {A, B, C}) :
    Real.sin (∠ B A C) * Real.sin (∠ A B C) ≤ Real.sin (∠ A C B / 2) ^ 2 ↔
      (dist B C + dist A C) ^ 2 ≤ 2 * dist A B ^ 2 := by
  have hc : 0 < dist A B := dist_pos.2 (ne₁₂_of_not_collinear h)
  have hC : 0 < Real.sin (∠ A C B) :=
    sin_pos_of_not_collinear (by rwa [Set.pair_comm])
  -- The laws of cosines and sines, and the half-angle formula.
  have hcos := law_cos A C B
  have hsA := law_sin C A B
  have hsB := law_sin C B A
  rw [angle_comm C A B, angle_comm B C A] at hsA
  rw [angle_comm C B A, dist_comm B A] at hsB
  have hsC := Real.sin_sq_add_cos_sq (∠ A C B)
  have hhalf := Real.sin_sq_eq_half_sub (∠ A C B / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hhalf
  generalize Real.sin (∠ B A C) = sA at *
  generalize Real.sin (∠ A B C) = sB at *
  generalize Real.sin (∠ A C B) = sC at *
  generalize Real.cos (∠ A C B) = x at *
  generalize Real.sin (∠ A C B / 2) = t at *
  generalize dist B C = a at *
  generalize dist A C = b at *
  generalize dist A B = c at *
  have hx : 0 < 1 - x := by nlinarith
  have key : 2 * c ^ 2 * (t ^ 2 - sA * sB) = (1 - x) * (2 * c ^ 2 - (a + b) ^ 2) := by
    linear_combination 2 * c ^ 2 * hhalf - 2 * sB * c * hsA - 2 * sC * a * hsB -
      2 * a * b * hsC - (1 - x) * hcos
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * c ^ 2), key,
    mul_nonneg_iff_of_pos_left hx, sub_nonneg]

snip end

problem imo1974_p2
    (A B C : Pt)
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) :
    (∃ D : Pt,
        Wbtw ℝ A D B ∧
          dist C D = Real.sqrt (dist A D * dist D B)) ↔
      Real.sin (∠ B A C) * Real.sin (∠ A B C) ≤
        Real.sin (∠ A C B / 2) ^ 2 := by
  have hcol : ¬ Collinear ℝ {A, B, C} :=
    affineIndependent_iff_not_collinear_set.1 affineIndependent_ABC
  rw [sin_iff A B C hcol]
  have ha : 0 < dist B C := dist_pos.2 (ne₂₃_of_not_collinear hcol)
  have hb : 0 < dist A C := dist_pos.2 (ne₁₃_of_not_collinear hcol)
  constructor
  · rintro ⟨D, ⟨r, ⟨hr0, hr1⟩, rfl⟩, hCD⟩
    rw [dist_eq_sqrt_iff A B C hr0 hr1] at hCD
    have hr0' : 0 < r := hr0.lt_of_ne (by rintro rfl; nlinarith)
    have hr1' : r < 1 := hr1.lt_of_ne (by rintro rfl; nlinarith)
    have h : 0 ≤ r * (1 - r) * (2 * dist A B ^ 2 - (dist B C + dist A C) ^ 2) := by
      linear_combination sq_nonneg ((1 - r) * dist A C - r * dist B C) + hCD
    linarith [(mul_nonneg_iff_of_pos_left (mul_pos hr0' (sub_pos.2 hr1'))).1 h]
  · intro hle
    let g : ℝ → ℝ := fun r ↦
      (1 - r) * dist A C ^ 2 + r * dist B C ^ 2 - 2 * r * (1 - r) * dist A B ^ 2
    have hg : Continuous g := by fun_prop
    have hr₀ : 0 ≤ dist A C / (dist B C + dist A C) := by positivity
    have hr₀' : dist A C / (dist B C + dist A C) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hg₀ : g (dist A C / (dist B C + dist A C)) ≤ 0 := by
      have : g (dist A C / (dist B C + dist A C)) = dist B C * dist A C *
          ((dist B C + dist A C) ^ 2 - 2 * dist A B ^ 2) / (dist B C + dist A C) ^ 2 := by
        simp only [g]
        field_simp
        ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
    have hg0 : 0 ≤ g 0 := by simp only [g]; nlinarith
    obtain ⟨r, ⟨hr0, hr1⟩, hgr⟩ := intermediate_value_Icc' hr₀ hg.continuousOn ⟨hg₀, hg0⟩
    exact ⟨_, ⟨r, ⟨hr0, hr1.trans hr₀'⟩, rfl⟩, (dist_eq_sqrt_iff A B C hr0 (hr1.trans hr₀')).2 hgr⟩

end Imo1974P2
