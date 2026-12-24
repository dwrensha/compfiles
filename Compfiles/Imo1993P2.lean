/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1993, Problem 2

Let D lie inside the acute triangle ABC. Suppose that ∠ADB = ∠ACB + 90°
and AC · BD = AD · BC. Find AB · CD / (AC · BD) and prove that the
tangents at C to the circumcircles of ACD and BCD are perpendicular.
-/

namespace Imo1993P2

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

section

variable {A B C D : Pt}

/-- The weighted combination defining an interior point has all positive weights. -/
lemma side (t : Triangle ℝ Pt) (hd : D ∈ t.interior) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    line[ℝ, t.points j, t.points k].SSameSide (t.points i) D := by
  obtain ⟨w, hw, hw', rfl⟩ := hd
  convert (t.sSameSide_affineSpan_faceOpposite_point_left_iff hw).mpr (hw' i).1
  simp
  grind

lemma independent (hab : A ≠ B) (h : C ∉ line[ℝ, A, B]) :
    AffineIndependent ℝ ![A,B,C] := by
  rw [affineIndependent_iff_not_collinear_set]
  exact fun hc ↦ h (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)

variable [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

/-- The two inscribed angles differ by a right angle modulo π. -/
lemma right (hab : A ≠ B) (h : line[ℝ, A, B].SSameSide C D)
    (ha : ∠ A D B = ∠ A C B + π / 2) :
    Real.Angle.cos (∡ A C B - ∡ A D B) = 0 := by
  have hs := h.oangle_sign_eq (left_mem_affineSpan_pair ℝ A B)
    (right_mem_affineSpan_pair ℝ A B)
  have hn : (∡ A C B).sign ≠ 0 := by
    rw [ne_eq, oangle_sign_eq_zero_iff_collinear]
    exact fun hc ↦ h.left_notMem
      (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  have he : (∡ A C B).sign = 1 ∨ (∡ A C B).sign = -1 := by
    revert hn
    generalize (∡ A C B).sign = v
    cases v <;> decide
  rcases he with hp | hp
  · rw [oangle_eq_angle_of_sign_eq_one hp, oangle_eq_angle_of_sign_eq_one (hs.trans hp),
      ha, Real.Angle.coe_add, sub_add_cancel_left, Real.Angle.cos_neg, Real.Angle.cos_coe,
      Real.cos_pi_div_two]
  · rw [oangle_eq_neg_angle_of_sign_eq_neg_one hp,
      oangle_eq_neg_angle_of_sign_eq_neg_one (hs.trans hp), ha, neg_sub_neg,
      Real.Angle.coe_add, add_sub_cancel_left, Real.Angle.cos_coe, Real.cos_pi_div_two]

local notation "o" => Module.Oriented.positiveOrientation

lemma area_sin (x y : V) :
    o.areaForm x y = ‖x‖ * ‖y‖ * Real.Angle.sin (o.oangle x y) := by
  rw [Orientation.oangle, Real.Angle.sin_coe, ← o.norm_kahler, Complex.norm_mul_sin_arg]
  simp [Orientation.kahler_apply_apply]

/-- A right angle between the two pairs of rays makes the mixed term
in the squared Ptolemy identity vanish. -/
lemma ptolemy (hr : Real.Angle.cos (∡ A C B - ∡ A D B) = 0) :
    dist A B ^ 2 * dist C D ^ 2 =
      dist A C ^ 2 * dist B D ^ 2 + dist A D ^ 2 * dist B C ^ 2 := by
  have h : ⟪A -ᵥ C, B -ᵥ C⟫ * ⟪A -ᵥ D, B -ᵥ D⟫ +
      o.areaForm (A -ᵥ C) (B -ᵥ C) * o.areaForm (A -ᵥ D) (B -ᵥ D) = 0 := by
    rw [o.inner_eq_norm_mul_norm_mul_cos_oangle, o.inner_eq_norm_mul_norm_mul_cos_oangle,
      area_sin, area_sin]
    rw [oangle, oangle, sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg,
      Real.Angle.sin_neg] at hr
    linear_combination (‖A -ᵥ C‖ * ‖B -ᵥ C‖ * ‖A -ᵥ D‖ * ‖B -ᵥ D‖) * hr
  rw [← neg_vsub_eq_vsub_rev C A, ← neg_vsub_eq_vsub_rev D A,
    ← vsub_sub_vsub_cancel_right B C A, ← vsub_sub_vsub_cancel_right B D A,
    inner_neg_left, inner_neg_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (B -ᵥ A) (C -ᵥ A),
    real_inner_comm (B -ᵥ A) (D -ᵥ A), map_neg, map_neg, LinearMap.neg_apply,
    LinearMap.neg_apply, map_sub, map_sub, o.areaForm_apply_self, o.areaForm_apply_self,
    o.areaForm_swap (C -ᵥ A), o.areaForm_swap (D -ᵥ A)] at h
  rw [dist_comm A B, dist_comm A C, dist_comm A D]
  simp only [dist_eq_norm_vsub V]
  rw [← vsub_sub_vsub_cancel_right C D A, ← vsub_sub_vsub_cancel_right B D A,
    ← vsub_sub_vsub_cancel_right B C A, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linear_combination -2 * h + 2 *
    o.inner_mul_inner_add_areaForm_mul_areaForm (B -ᵥ A) (C -ᵥ A) (D -ᵥ A)

lemma perpendicular {P Q : Pt}
    (hac : A ≠ C) (had : A ≠ D) (hbc : B ≠ C) (hbd : B ≠ D) (hcd : C ≠ D)
    (hr : Real.Angle.cos (∡ A C B - ∡ A D B) = 0)
    (hp : P ≠ C) (hq : Q ≠ C)
    (hp' : (2 : ℤ) • ∡ P C D = (2 : ℤ) • ∡ C A D)
    (hq' : (2 : ℤ) • ∡ Q C D = (2 : ℤ) • ∡ C B D) : ∠ P C Q = π / 2 := by
  have h₁ := oangle_add_oangle_add_oangle_eq_pi hac had.symm hcd
  have h₂ := oangle_add_oangle_add_oangle_eq_pi hbc hbd.symm hcd
  have he : ∡ C A D - ∡ C B D = ∡ A C B - ∡ A D B := by
    rw [← oangle_sub_left hcd.symm hac hbc, ← oangle_sub_right had hbd hcd]
    rw [← add_right_inj (∡ C B D + ∡ A D C + ∡ D C A)]
    calc
      _ = ∡ C A D + ∡ A D C + ∡ D C A := by abel
      _ = ∡ C B D + ∡ B D C + ∡ D C B := h₁.trans h₂.symm
      _ = _ := by abel
  rw [angle_eq_abs_oangle_toReal hp hq, Real.Angle.abs_toReal_eq_pi_div_two_iff,
    ← Real.Angle.two_zsmul_eq_pi_iff, ← oangle_sub_right hp hq hcd.symm,
    smul_sub, hp', hq', ← smul_sub, he, Real.Angle.two_zsmul_eq_pi_iff,
    ← Real.Angle.cos_eq_zero_iff]
  exact hr

end

snip end

noncomputable determine answer : ℝ := √2

problem imo1993_p2 [Fact (finrank ℝ V = 2)] (A B C D : Pt) (h : AffineIndependent ℝ ![A,B,C])
    (_ha : ∠ B A C < π / 2) (_hb : ∠ C B A < π / 2) (_hc : ∠ A C B < π / 2)
    (hd : D ∈ (⟨_, h⟩ : Triangle ℝ Pt).interior)
    (ha : ∠ A D B = ∠ A C B + π / 2)
    (he : dist A C * dist B D = dist A D * dist B C) :
    dist A B * dist C D / (dist A C * dist B D) = answer ∧
    ∃ (h₁ : AffineIndependent ℝ ![A,C,D]) (h₂ : AffineIndependent ℝ ![B,C,D]),
      ∀ P Q : Pt, P ≠ C → Q ≠ C →
        (⟨_, h₁⟩ : Triangle ℝ Pt).circumsphere.IsTangentAt C line[ℝ, C, P] →
        (⟨_, h₂⟩ : Triangle ℝ Pt).circumsphere.IsTangentAt C line[ℝ, C, Q] →
        ∠ P C Q = π / 2 := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let : Module.Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  let t : Triangle ℝ Pt := ⟨_,h⟩
  have hab : A ≠ B := h.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hac : A ≠ C := h.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hbc : B ≠ C := h.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have had : A ≠ D := fun e ↦ t.point_notMem_interior 0 (by subst D; exact hd)
  have hbd : B ≠ D := fun e ↦ t.point_notMem_interior 1 (by subst D; exact hd)
  have hcd : C ≠ D := fun e ↦ t.point_notMem_interior 2 (by subst D; exact hd)
  have hr := right (C := C) hab
    (side t hd (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)) ha
  constructor
  · apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have hz := mul_ne_zero (dist_ne_zero.mpr hac) (dist_ne_zero.mpr hbd)
    rw [div_pow, Real.sq_sqrt (by norm_num), div_eq_iff (pow_ne_zero 2 hz),
      mul_pow, ptolemy hr, ← mul_pow, ← mul_pow, he]
    ring
  have h₁ := independent hac (side t hd (i := 1) (j := 0) (k := 2)
    (by decide) (by decide) (by decide)).right_notMem
  have h₂ := independent hbc (side t hd (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)).right_notMem
  let t₁ : Triangle ℝ Pt := ⟨_,h₁⟩
  let t₂ : Triangle ℝ Pt := ⟨_,h₂⟩
  refine ⟨h₁,h₂,fun P Q hp hq hp' hq' ↦ perpendicular hac had hbc hbd hcd hr hp hq ?_ ?_⟩
  · exact Sphere.two_zsmul_oangle_tangent_eq (t₁.mem_circumsphere 1) (t₁.mem_circumsphere 2)
      (t₁.mem_circumsphere 0) hp' hp hac had
  · exact Sphere.two_zsmul_oangle_tangent_eq (t₂.mem_circumsphere 1) (t₂.mem_circumsphere 2)
      (t₂.mem_circumsphere 0) hq' hq hbc hbd

end Imo1993P2
