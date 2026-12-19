/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1966, Problem 2

Let a, b, c be the lengths of the sides of a triangle, and α, β, γ,
respectively, the angles opposite these sides. Prove that if

  a + b = tan(γ/2) (a tan α + b tan β),

then the triangle is isosceles.
-/

namespace Imo1966P2

open scoped EuclideanGeometry Real

snip begin

/-- In a non-degenerate triangle, the equation `a + b = tan(γ/2) * (a * tan α + b * tan β)`
cannot hold when `α = π / 2` (even with Lean's convention `tan (π / 2) = 0`). -/
lemma not_eq_pi_div_two {a b α β γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = π)
    (h : a + b = Real.tan (γ / 2) * (a * Real.tan α + b * Real.tan β)) :
    α ≠ π / 2 := by
  intro hα
  rw [hα, Real.tan_pi_div_two, mul_zero, zero_add] at h
  have hβγ : β + γ = π / 2 := by linarith
  have hγ_lt : γ < π / 2 := by linarith
  have hsin_γ2_pos : 0 < Real.sin (γ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_γ2_pos : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_γ_pos : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hγ_lt⟩
  have hcos_β : Real.cos β = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    rw [show β = π / 2 - γ by linarith, Real.cos_pi_div_two_sub, ← Real.sin_two_mul]
    congr 1; ring
  have h2cos : 2 * Real.cos (γ / 2) ^ 2 = 1 + Real.cos γ := by
    have h1 := Real.cos_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at h1
    linarith
  have hprod : Real.tan (γ / 2) * Real.tan β = Real.sin β / (1 + Real.cos γ) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hcos_β]
    have hne1 : Real.sin (γ / 2) ≠ 0 := ne_of_gt hsin_γ2_pos
    have hne2 : Real.cos (γ / 2) ≠ 0 := ne_of_gt hcos_γ2_pos
    have hne3 : 1 + Real.cos γ ≠ 0 := by linarith
    field_simp
    linear_combination -Real.sin β * h2cos
  have hlt : Real.tan (γ / 2) * Real.tan β < 1 := by
    rw [hprod, div_lt_one (by linarith)]
    have hsin_le : Real.sin β ≤ 1 := Real.sin_le_one β
    linarith
  have hmul : Real.tan (γ / 2) * (b * Real.tan β) = b * (Real.tan (γ / 2) * Real.tan β) := by ring
  rw [hmul] at h
  nlinarith

/-- Trigonometric core: if `a, b > 0`, `α, β, γ ∈ (0, π)`, `α + β + γ = π`,
`a * sin β = b * sin α` (Law of Sines), and `a + b = tan(γ/2) * (a * tan α + b * tan β)`,
then `a = b`. -/
lemma eq_of_trig {a b α β γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hsum : α + β + γ = π)
    (hsine : a * Real.sin β = b * Real.sin α)
    (h : a + b = Real.tan (γ / 2) * (a * Real.tan α + b * Real.tan β)) :
    a = b := by
  have hα_ne : α ≠ π / 2 := not_eq_pi_div_two ha hb hβ hγ hsum h
  have hβ_ne : β ≠ π / 2 := not_eq_pi_div_two hb ha hα hγ (by linarith) (by linarith)
  have hα_lt : α < π := by linarith
  have hβ_lt : β < π := by linarith
  have hγ_lt : γ < π := by linarith
  have cos_ne_zero_of_Ioo : ∀ {θ : ℝ}, 0 < θ → θ < π → θ ≠ π / 2 → Real.cos θ ≠ 0 := by
    intro θ h0 hpi hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩)
    · have hpos : 0 < Real.cos (π - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.cos_pi_sub] at hpos
      linarith
  have hcos_α : Real.cos α ≠ 0 := cos_ne_zero_of_Ioo hα hα_lt hα_ne
  have hcos_β : Real.cos β ≠ 0 := cos_ne_zero_of_Ioo hβ hβ_lt hβ_ne
  have hcos_γ2 : Real.cos (γ / 2) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  -- Clear denominators in `a + b = tan(γ/2) * (a * tan α + b * tan β)`.
  have hclear : (a + b) * Real.cos (γ / 2) * Real.cos α * Real.cos β =
      Real.sin (γ / 2) * (a * Real.sin α * Real.cos β + b * Real.cos α * Real.sin β) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at h
    have h' := congr_arg (· * (Real.cos (γ / 2) * Real.cos α * Real.cos β)) h
    field_simp at h'
    linarith
  -- Rewrite using `cos(α + γ/2) = -sin((α - β)/2)` and `cos(β + γ/2) = sin((α - β)/2)`.
  have hc1 : Real.cos α * Real.cos (γ / 2) - Real.sin α * Real.sin (γ / 2) =
      -Real.sin ((α - β) / 2) := by
    rw [← Real.cos_add, show α + γ / 2 = π / 2 + (α - β) / 2 by linarith,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hc2 : Real.cos β * Real.cos (γ / 2) - Real.sin β * Real.sin (γ / 2) =
      Real.sin ((α - β) / 2) := by
    rw [← Real.cos_add, show β + γ / 2 = π / 2 - (α - β) / 2 by linarith,
      Real.cos_pi_div_two_sub]
  have hfac : Real.sin ((α - β) / 2) * (b * Real.cos α - a * Real.cos β) = 0 := by
    linear_combination hclear - a * Real.cos β * hc1 - b * Real.cos α * hc2
  rcases mul_eq_zero.mp hfac with hsin0 | hcos_eq
  · -- Case 1: `sin((α - β) / 2) = 0`, so `α = β` and hence `a = b`.
    have hαβ : α = β := by
      have hlo : -(π / 2) < (α - β) / 2 := by linarith
      have hhi : (α - β) / 2 < π / 2 := by linarith
      rcases lt_trichotomy α β with hlt | heq | hgt
      · exfalso
        have : Real.sin ((α - β) / 2) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < (β - α) / 2 by linarith) (by linarith)
          rw [show (β - α) / 2 = -((α - β) / 2) by ring, Real.sin_neg] at this
          linarith
        linarith
      · exact heq
      · exfalso
        have := Real.sin_pos_of_pos_of_lt_pi (show 0 < (α - β) / 2 by linarith) (by linarith)
        linarith
    rw [hαβ] at hsine
    have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ hβ_lt
    exact mul_right_cancel₀ (ne_of_gt hsinβ_pos) hsine
  · -- Case 2: `b * cos α = a * cos β`. Combine with `a * sin β = b * sin α` via `sin² + cos² = 1`.
    have hsq : a ^ 2 = b ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq α
      have h2 := Real.sin_sq_add_cos_sq β
      have hcos_eq' : a * Real.cos β = b * Real.cos α := by linarith
      calc a ^ 2 = a ^ 2 * (Real.sin β ^ 2 + Real.cos β ^ 2) := by rw [h2, mul_one]
        _ = (a * Real.sin β) ^ 2 + (a * Real.cos β) ^ 2 := by ring
        _ = (b * Real.sin α) ^ 2 + (b * Real.cos α) ^ 2 := by rw [hsine, hcos_eq']
        _ = b ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
        _ = b ^ 2 := by rw [h1, mul_one]
    nlinarith

snip end

problem imo1966_p2
    (A B C : EuclideanSpace ℝ (Fin 2))
    (hABC : AffineIndependent ℝ ![A, B, C])
    (a b c α β γ : ℝ)
    (ha : a = dist B C) (hb : b = dist C A) (_hc : c = dist A B)
    (hα : α = ∠ B A C) (hβ : β = ∠ C B A) (hγ : γ = ∠ A C B)
    (h : a + b = Real.tan (γ / 2) * (a * Real.tan α + b * Real.tan β)) :
    a = b ∨ b = c ∨ c = a := by
  have hBC : B ≠ C := fun heq => by
    have := hABC.injective (show (![A, B, C] : Fin 3 → _) 1 = ![A, B, C] 2 from heq)
    norm_num at this
  have hCA : C ≠ A := fun heq => by
    have := hABC.injective (show (![A, B, C] : Fin 3 → _) 2 = ![A, B, C] 0 from heq)
    norm_num at this
  have ha_pos : 0 < a := ha ▸ dist_pos.mpr hBC
  have hb_pos : 0 < b := hb ▸ dist_pos.mpr hCA
  have hsum : α + β + γ = π := by
    rw [hα, hβ, hγ]
    linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hBC]
  have hnot_col : ¬ Collinear ℝ ({A, B, C} : Set _) :=
    affineIndependent_iff_not_collinear_set.1 hABC
  have hα_pos : 0 < α := by
    rw [hα]
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h0 => hnot_col ?_
    have hc' := EuclideanGeometry.collinear_of_angle_eq_zero h0.symm
    rwa [Set.insert_comm] at hc'
  have hβ_pos : 0 < β := by
    rw [hβ]
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h0 => hnot_col ?_
    have hc' := EuclideanGeometry.collinear_of_angle_eq_zero h0.symm
    have heq : ({C, B, A} : Set _) = {A, B, C} := by ext x; simp; tauto
    rwa [heq] at hc'
  have hγ_pos : 0 < γ := by
    rw [hγ]
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h0 => hnot_col ?_
    have hc' := EuclideanGeometry.collinear_of_angle_eq_zero h0.symm
    have heq : ({A, C, B} : Set _) = {A, B, C} := by ext x; simp; tauto
    rwa [heq] at hc'
  have hsine : a * Real.sin β = b * Real.sin α := by
    rw [ha, hb, hα, hβ]
    have hlaw := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist A B C
    rw [EuclideanGeometry.angle_comm A B C, EuclideanGeometry.angle_comm C A B] at hlaw
    linarith
  exact Or.inl (eq_of_trig ha_pos hb_pos hα_pos hβ_pos hγ_pos hsum hsine h)

end Imo1966P2
