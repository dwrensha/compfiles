/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1975, Problem 3

On the outside of triangle ABC erect triangles ABR, BCP and CAQ with
∠CBP = ∠CAQ = 45°, ∠BCP = ∠ACQ = 30°, and ∠ABR = ∠BAR = 15°.
Show that ∠QRP = 90° and QR = RP.
-/

namespace Imo1975P3

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

snip begin

variable (o : Orientation ℝ V (Fin 2))

lemma cyclic (A B C : Pt) :
    o.areaForm (C -ᵥ B) (A -ᵥ B) = o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  rw [← vsub_sub_vsub_cancel_right C B A, ← neg_vsub_eq_vsub_rev B A,
    map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self,
    o.areaForm_swap (C -ᵥ A)]
  ring

-- As in Imo2018P1, project the opposite-side relation onto the normal to AB.
lemma exterior {A B C X : Pt} (h : line[ℝ, A, B].SOppSide X C)
    (hc : 0 ≤ o.areaForm (B -ᵥ A) (C -ᵥ A)) : o.areaForm (B -ᵥ A) (X -ᵥ A) ≤ 0 := by
  have ha := left_mem_affineSpan_pair ℝ A B
  obtain ⟨hx, hy, Q, hq, he⟩ := (AffineSubspace.sOppSide_iff_exists_left ha).mp h
  obtain ⟨r, hr, hr'⟩ := he.exists_pos_right
    (vsub_ne_zero.mpr (fun e ↦ hx (e.symm ▸ ha)))
    (vsub_ne_zero.mpr (fun e ↦ hy (e ▸ hq)))
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  rw [hr', ← vsub_sub_vsub_cancel_right Q C A, ← hs, AffineMap.lineMap_vsub_left,
    map_smul, map_sub, map_smul, o.areaForm_apply_self, smul_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hc)

lemma cotangent (x y : V) (a : ℝ)
    (h : Real.cos (InnerProductGeometry.angle x y) =
      a * Real.sin (InnerProductGeometry.angle x y)) :
    ⟪x, y⟫ = a * |o.areaForm x y| := by
  have hs := InnerProductGeometry.sin_angle_nonneg x y
  have he : |o.areaForm x y| = Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) := by
    apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    have hi := o.inner_sq_add_areaForm_sq x y
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm] at hi
    rw [sq_abs]
    linear_combination hi - (‖x‖ * ‖y‖)^2 *
      Real.sin_sq_add_cos_sq (InnerProductGeometry.angle x y)
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, he, h, mul_assoc]

/-- Resolve the third vertex in the frame given by the base and its quarter-turn.
Here a and b are the cotangents of the base angles and u is height / base. -/
lemma resolve {A B X : Pt} (hab : A ≠ B) (hs : o.areaForm (B -ᵥ A) (X -ᵥ A) ≤ 0)
    (a b u : ℝ) (ha : Real.cos (∠ B A X) = a * Real.sin (∠ B A X))
    (hb : Real.cos (∠ A B X) = b * Real.sin (∠ A B X)) (hu : (a + b) * u = 1) :
    X -ᵥ A = (a * u) • (B -ᵥ A) - u • o.rightAngleRotation (B -ᵥ A) := by
  have p := cotangent o _ _ a ha
  have q := cotangent o _ _ b hb
  rw [abs_of_nonpos hs] at p
  rw [← neg_vsub_eq_vsub_rev B A, ← vsub_sub_vsub_cancel_right X B A,
    inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, map_neg, LinearMap.neg_apply,
    map_sub, o.areaForm_apply_self, sub_zero, abs_neg, abs_of_nonpos hs] at q
  have hv : o.areaForm (B -ᵥ A) (X -ᵥ A) = -u * ‖B -ᵥ A‖ ^ 2 := by
    linear_combination u * q + u * p - o.areaForm (B -ᵥ A) (X -ᵥ A) * hu
  apply ext_inner_right ℝ
  intro v
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hab.symm)))
  rw [← o.inner_mul_inner_add_areaForm_mul_areaForm, p, hv, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, o.inner_rightAngleRotation_left]
  ring

snip end

problem imo1975_p3 (A B C P Q R : Pt) (ht : AffineIndependent ℝ ![A, B, C])
    (hr : line[ℝ, A, B].SOppSide R C) (hp : line[ℝ, B, C].SOppSide P A)
    (hq : line[ℝ, C, A].SOppSide Q B)
    (hbp : ∠ C B P = π / 4) (haq : ∠ C A Q = π / 4)
    (hcp : ∠ B C P = π / 6) (hcq : ∠ A C Q = π / 6)
    (hbr : ∠ A B R = π / 12) (har : ∠ B A R = π / 12) :
    Q ≠ R ∧ P ≠ R ∧ ∠ Q R P = π / 2 ∧ dist Q R = dist R P := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  obtain ⟨o, ho⟩ : ∃ o : Orientation ℝ V (Fin 2), 0 ≤ o.areaForm (B -ᵥ A) (C -ᵥ A) := by
    let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
    rcases le_total 0 (o.areaForm (B -ᵥ A) (C -ᵥ A)) with h | h
    · exact ⟨o, h⟩
    exact ⟨-o, by rw [o.areaForm_neg_orientation]; exact neg_nonneg.mpr h⟩
  have hab : A ≠ B := ht.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hbc : B ≠ C := ht.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hca : C ≠ A := ht.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  let t := (√3 - 1) / 2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h45 : Real.cos (π / 4) = 1 * Real.sin (π / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, one_mul]
  have h30 : Real.cos (π / 6) = √3 * Real.sin (π / 6) := by
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have h15 : Real.cos (π / 12) = (2 + √3) * Real.sin (π / 12) := by
    rw [show π / 12 = π / 4 - π / 6 by ring, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
    linear_combination -(√2 / 4) * h3
  have p := resolve o hbc (exterior o hp (by rw [cyclic]; exact ho)) 1 (√3) t
    (by rw [hbp]; exact h45) (by rw [hcp]; exact h30) (by unfold t; nlinarith)
  have q := resolve o hca (exterior o hq (by rw [cyclic, cyclic]; exact ho)) (√3) 1 t
    (by rw [hcq]; exact h30) (by rw [haq]; exact h45) (by unfold t; nlinarith)
  have r := resolve o hab (exterior o hr ho) (2 + √3) (2 + √3) (1/2 - t)
    (by rw [har]; exact h15) (by rw [hbr]; exact h15) (by unfold t; nlinarith)
  rw [one_mul, ← vsub_sub_vsub_cancel_right C B A, map_sub] at p
  rw [show √3 * t = 1 - t by unfold t; nlinarith, ← neg_vsub_eq_vsub_rev C A, map_neg] at q
  rw [show (2 + √3) * (1/2 - t) = 1/2 by unfold t; nlinarith] at r
  have turn : Q -ᵥ R = o.rightAngleRotation (P -ᵥ R) := by
    rw [← vsub_sub_vsub_cancel_right Q R A, ← vsub_sub_vsub_cancel_right P R A,
      ← vsub_add_vsub_cancel Q C A, ← vsub_add_vsub_cancel P B A, p, q, r]
    simp only [map_add, map_sub, map_smul, o.rightAngleRotation_rightAngleRotation]
    module
  have hpr : P ≠ R := by
    have he : ⟪B -ᵥ A, P -ᵥ R⟫ + o.areaForm (B -ᵥ A) (P -ᵥ R) =
        (1 - t) * ‖B -ᵥ A‖ ^ 2 + 2*t * o.areaForm (B -ᵥ A) (C -ᵥ A) := by
      rw [← vsub_sub_vsub_cancel_right P R A, ← vsub_add_vsub_cancel P B A, p, r]
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
        o.inner_rightAngleRotation_right, real_inner_self_eq_norm_sq, map_sub, map_add,
        map_smul, smul_eq_mul, o.areaForm_apply_self, o.areaForm_rightAngleRotation_right]
      ring
    have ht' : 0 < t := by unfold t; nlinarith [Real.sqrt_nonneg 3]
    have ht'' : 0 < 1 - t := by unfold t; nlinarith
    have hb := norm_pos_iff.mpr (vsub_ne_zero.mpr hab.symm)
    intro h
    rw [h, vsub_self, inner_zero_right, map_zero, add_zero] at he
    exact (show 0 < (1 - t) * ‖B -ᵥ A‖ ^ 2 + 2*t * o.areaForm (B -ᵥ A) (C -ᵥ A)
      by positivity).ne he
  have hd : dist Q R = dist R P := by
    rw [dist_comm R P, dist_eq_norm_vsub V, dist_eq_norm_vsub V, turn,
      LinearIsometryEquiv.norm_map]
  refine ⟨dist_ne_zero.mp (by rw [hd]; exact dist_ne_zero.mpr hpr.symm), hpr, ?_, hd⟩
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, turn,
    o.inner_rightAngleRotation_self]

end Imo1975P3
