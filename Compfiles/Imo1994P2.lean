/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1994, Problem 2

Let ABC be an isosceles triangle with AB = AC and M the midpoint of BC.
Take O on the line AM with OB perpendicular to AB. Let Q lie strictly
between B and C. Points E on line AB and F on line AC are such that
E, Q and F are distinct and collinear. Prove that OQ is perpendicular
to EF if and only if QE = QF.
-/

namespace Imo1994P2

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry AffineMap
open scoped Real Affine

snip begin

open scoped RealInnerProductSpace

lemma coefficients {A B C : P} (hi : AffineIndependent ℝ ![A, B, C])
    {x y u v : ℝ} (h : x • (B -ᵥ A) + y • (C -ᵥ A) = u • (B -ᵥ A) + v • (C -ᵥ A)) :
    x = u ∧ y = v := by
  have hl : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at hi
    convert hi using 1
    funext i
    fin_cases i <;> rfl
  have he := Fintype.linearIndependent_iffₛ.mp hl ![x, y] ![u, v]
    (by simpa [Fin.sum_univ_two] using h)
  exact ⟨he 0, he 1⟩

/-- The projections of AO onto AB and AC end at B and C respectively. -/
lemma projections {A B C O : P} (h : dist A B = dist A C)
    (ho : O ∈ line[ℝ, A, midpoint ℝ B C]) (hb : ∠ O B A = π / 2) :
    ⟪O -ᵥ A, B -ᵥ A⟫ = ‖B -ᵥ A‖ ^ 2 ∧ ⟪O -ᵥ A, C -ᵥ A⟫ = ‖C -ᵥ A‖ ^ 2 := by
  have he : ‖B -ᵥ A‖ = ‖C -ᵥ A‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm B, dist_comm C, h]
  have hz : ⟪O -ᵥ B, A -ᵥ B⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hb
  rw [← vsub_sub_vsub_cancel_right O B A, ← neg_vsub_eq_vsub_rev B A,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hz
  refine ⟨by linarith, ?_⟩
  suffices ⟪O -ᵥ A, B -ᵥ A⟫ = ⟪O -ᵥ A, C -ᵥ A⟫ by rw [← this, ← he]; linarith
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ho
  simp only [lineMap_vsub_left, midpoint_vsub, real_inner_smul_left, inner_add_left,
    real_inner_self_eq_norm_sq, he, real_inner_comm (B -ᵥ A) (C -ᵥ A)]
  ring

lemma equidistant (E F : P) (hne : E ≠ F) (r : ℝ) :
    dist (lineMap E F r) E = dist (lineMap E F r) F ↔ 1 - 2 * r = 0 := by
  rw [dist_lineMap_left, dist_lineMap_right, mul_left_inj' (dist_ne_zero.mpr hne),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    left
    linarith

snip end

problem imo1994_p2 (A B C M O Q E F : P) (hi : AffineIndependent ℝ ![A, B, C])
    (h : dist A B = dist A C) (hm : M = midpoint ℝ B C)
    (ho : O ∈ line[ℝ, A, M]) (_hob : O ≠ B) (hb : ∠ O B A = π / 2)
    (hq : Sbtw ℝ B Q C) (he : E ∈ line[ℝ, A, B]) (hf : F ∈ line[ℝ, A, C])
    (_heq : E ≠ Q) (hef : E ≠ F) (_hqf : Q ≠ F) (hc : Collinear ℝ {E, Q, F})
    (_hoq : O ≠ Q) :
    ∠ O Q F = π / 2 ↔ dist Q E = dist Q F := by
  subst M
  obtain ⟨hob, hoc⟩ := projections h ho hb
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp he
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hf
  obtain ⟨s, hs, hsq⟩ := hq.mem_image_Ioo
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp : Q ∈ _) hef)
  have eu : E -ᵥ A = u • (B -ᵥ A) := by rw [← hu, lineMap_vsub_left]
  have fv : F -ᵥ A = v • (C -ᵥ A) := by rw [← hv, lineMap_vsub_left]
  have qs : Q -ᵥ A = (1 - s) • (B -ᵥ A) + s • (C -ᵥ A) := by
    rw [← hsq, lineMap_vsub, lineMap_apply_module]
  -- Compare the expressions for Q on the two lines.
  have qr := congrArg (fun X => X -ᵥ A) hr
  change lineMap E F r -ᵥ A = Q -ᵥ A at qr
  rw [lineMap_vsub, lineMap_apply_module, eu, fv, smul_smul, smul_smul, qs] at qr
  obtain ⟨h₁, h₂⟩ := coefficients hi qr
  have hbc : ‖B -ᵥ A‖ = ‖C -ᵥ A‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm B, dist_comm C, h]
  let d := ‖B -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫
  have hd : 0 < d := by
    have hne : B ≠ C := hq.left_ne_right
    have hn := norm_pos_iff.mpr (vsub_ne_zero.mpr hne)
    have hh := norm_sub_sq_real (B -ᵥ A) (C -ᵥ A)
    rw [vsub_sub_vsub_cancel_right, ← hbc] at hh
    unfold d
    nlinarith
  have hd₁ : ⟪O -ᵥ Q, B -ᵥ A⟫ = s * d := by
    rw [← vsub_sub_vsub_cancel_right O Q A, qs, inner_sub_left, hob, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    unfold d
    ring
  have hd₂ : ⟪O -ᵥ Q, C -ᵥ A⟫ = (1 - s) * d := by
    rw [← vsub_sub_vsub_cancel_right O Q A, qs, inner_sub_left, hoc, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hbc]
    unfold d
    ring
  have hid : ⟪O -ᵥ Q, F -ᵥ Q⟫ = (1 - r) * u * v * d * (1 - 2 * r) := by
    have hF : F -ᵥ Q = (1 - r) • (F -ᵥ E) := by rw [← hr, right_vsub_lineMap]
    rw [hF, ← vsub_sub_vsub_cancel_right F E A, fv, eu, real_inner_smul_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, hd₁, hd₂, ← h₁, ← h₂]
    ring
  have hn : (1 - r) * u * v * d ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (h₁.trans_ne (sub_pos.mpr hs.2).ne')
      (right_ne_zero_of_mul (h₂.trans_ne hs.1.ne'))) hd.ne'
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    hid, mul_eq_zero, or_iff_right hn, ← hr, equidistant E F hef]

end Imo1994P2
