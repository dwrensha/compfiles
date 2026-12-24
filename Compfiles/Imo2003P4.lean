/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2003, Problem 4

In cyclic quadrilateral ABCD, let P, Q and R be the orthogonal projections
of D onto AB, BC and CA respectively. Prove that the internal bisectors
at B and D meet on line AC if and only if RP = RQ.
-/

namespace Imo2003P4

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped RealInnerProductSpace

snip begin

-- The reduction to the angle bisector theorem and a pedal triangle identity
-- follows the solution by Li Yi recorded at https://prase.cz/kalva/imo/isoln/isoln034.html.

/-- The angle bisector theorem, with the crossing point parametrized on AC. -/
lemma bisector {A B C : Pt} (ht : AffineIndependent ℝ ![A, B, C]) (r : ℝ) :
    let X := AffineMap.lineMap A C r
    ∠ A B X = ∠ X B C ↔ (1 - r) * dist A B = r * dist C B := by
  intro X
  have hA : A ≠ B := ht.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hC : C ≠ B := ht.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have hX : X ≠ B := by
    intro h
    have hm : B ∈ line[ℝ, A, C] := h ▸ AffineMap.lineMap_mem_affineSpan_pair r A C
    apply affineIndependent_iff_not_collinear_set.mp ht
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair hm
  have ha := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hA)
  have hc := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hC)
  have hx := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hX)
  have hne : ‖A -ᵥ B‖ * ‖C -ᵥ B‖ - ⟪A -ᵥ B, C -ᵥ B⟫ ≠ 0 := by
    intro he
    apply angle_ne_zero_of_not_collinear (affineIndependent_iff_not_collinear_set.mp ht)
    rw [angle, ← InnerProductGeometry.cos_eq_one_iff_angle_eq_zero,
      InnerProductGeometry.cos_angle, ← sub_eq_zero.mp he, div_self (mul_ne_zero ha hc)]
  have hv : X -ᵥ B = (1 - r) • (A -ᵥ B) + r • (C -ᵥ B) := by
    rw [← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_vsub_lineMap,
      AffineMap.lineMap_same_apply]
  rw [← Real.strictAntiOn_cos.injOn.eq_iff
    (show ∠ A B X ∈ Set.Icc 0 Real.pi from ⟨angle_nonneg .., angle_le_pi ..⟩)
    (show ∠ X B C ∈ Set.Icc 0 Real.pi from ⟨angle_nonneg .., angle_le_pi ..⟩),
    angle, angle, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    div_eq_div_iff (mul_ne_zero ha hx) (mul_ne_zero hx hc),
    mul_comm ‖(X -ᵥ B)‖ ‖(C -ᵥ B)‖, dist_eq_norm_vsub V A, dist_eq_norm_vsub V C]
  rw [← mul_assoc, ← mul_assoc, mul_left_inj' hx]
  rw [hv, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_left hne]
  ring_nf

/-- The coordinates of the foot on the line through O in direction X. -/
lemma projection {O X D Y : Pt} (hy : Y = orthogonalProjection line[ℝ, O, X] D) :
    ∃ t : ℝ, Y -ᵥ O = t • (X -ᵥ O) ∧ t * ‖X -ᵥ O‖ ^ 2 = ⟪X -ᵥ O, D -ᵥ O⟫ := by
  have hm : Y ∈ line[ℝ, O, X] := hy ▸ orthogonalProjection_mem _
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have he : Y -ᵥ O = t • (X -ᵥ O) := by rw [← ht, AffineMap.lineMap_vsub_left]
  have hp : ⟪X -ᵥ O, D -ᵥ Y⟫ = 0 := by
    rw [hy]
    exact Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ O X)
        (left_mem_affineSpan_pair ℝ O X)) (vsub_orthogonalProjection_mem_direction_orthogonal _ D)
  rw [← vsub_sub_vsub_cancel_right D Y O, he, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hp
  exact ⟨t, he, (sub_eq_zero.mp hp).symm⟩

section

variable [Fact (finrank ℝ V = 2)]

/-- In the plane the Gram determinant of three vectors vanishes. -/
lemma gram (o : Orientation ℝ V (Fin 2)) (u v x : V) (hu : u ≠ 0) :
    ‖v‖ ^ 2 * ⟪u, x⟫ ^ 2 + ‖u‖ ^ 2 * ⟪v, x⟫ ^ 2 -
      2 * ⟪u, x⟫ * ⟪v, x⟫ * ⟪u, v⟫ = ‖x‖ ^ 2 * o.areaForm u v ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  have he := o.inner_mul_inner_add_areaForm_mul_areaForm u v x
  linear_combination -⟪u, x⟫ ^ 2 * o.inner_sq_add_areaForm_sq u v +
    (o.areaForm u v) ^ 2 * o.inner_sq_add_areaForm_sq u x -
    (‖u‖ ^ 2 * ⟪v, x⟫ - ⟪u, v⟫ * ⟪u, x⟫ + o.areaForm u v * o.areaForm u x) * he

/-- The distance between two feet is OD times the sine of the angle
between the lines. We clear the denominators and use the signed area. -/
lemma pedal (o : Orientation ℝ V (Fin 2)) {O X Y D F G : Pt} (hx : X ≠ O)
    (hf : F = orthogonalProjection line[ℝ, O, X] D)
    (hg : G = orthogonalProjection line[ℝ, O, Y] D) :
    dist F G ^ 2 * dist X O ^ 2 * dist Y O ^ 2 =
      dist D O ^ 2 * o.areaForm (X -ᵥ O) (Y -ᵥ O) ^ 2 := by
  obtain ⟨s, hs, hs'⟩ := projection hf
  obtain ⟨t, ht, ht'⟩ := projection hg
  simp only [dist_eq_norm_vsub V]
  rw [← vsub_sub_vsub_cancel_right F G O, hs, ht, norm_sub_sq_real, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right,
    ← gram o _ _ _ (vsub_ne_zero.mpr hx), ← hs', ← ht']
  ring

lemma area_ne (o : Orientation ℝ V (Fin 2)) {A B C : Pt}
    (ht : AffineIndependent ℝ ![B, A, C]) : o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
  have hs := sin_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.mp ht)
  have hb : B ≠ A := ht.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hc : C ≠ A := ht.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have h := Real.sin_sq_add_cos_sq (∠ B A C)
  rw [angle, InnerProductGeometry.cos_angle, div_pow, mul_pow] at h
  intro he
  have ha := o.inner_sq_add_areaForm_sq (B -ᵥ A) (C -ᵥ A)
  rw [he, zero_pow (by decide), add_zero] at ha
  rw [ha, div_self (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hb)))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hc))))] at h
  rw [angle] at hs
  linarith [sq_pos_of_pos hs]

end

snip end

problem imo2003_p4 [Fact (finrank ℝ V = 2)] (A B C D P Q R : Pt)
    (hcyc : Concyclic ({A, B, C, D} : Set Pt)) (hac : A ≠ C)
    (hside : line[ℝ, A, C].SOppSide B D)
    (hp : P = orthogonalProjection line[ℝ, A, B] D)
    (hq : Q = orthogonalProjection line[ℝ, B, C] D)
    (hr : R = orthogonalProjection line[ℝ, C, A] D) :
    (∃ T ∈ line[ℝ, A, C], ∠ A B T = ∠ T B C ∧ ∠ A D T = ∠ T D C) ↔
      dist R P = dist R Q := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have hab : A ≠ B := fun e ↦ hside.left_notMem (e ▸ left_mem_affineSpan_pair ℝ A C)
  have hcb : C ≠ B := fun e ↦ hside.left_notMem (e ▸ right_mem_affineSpan_pair ℝ A C)
  have had : A ≠ D := fun e ↦ hside.right_notMem (e ▸ left_mem_affineSpan_pair ℝ A C)
  have hcd : C ≠ D := fun e ↦ hside.right_notMem (e ▸ right_mem_affineSpan_pair ℝ A C)
  have ht := hcyc.Cospherical.affineIndependent_of_mem_of_ne
    (by simp) (by simp) (by simp) hab hac hcb.symm
  have hu := hcyc.Cospherical.affineIndependent_of_mem_of_ne
    (by simp) (by simp) (by simp) had hac hcd.symm
  have han := area_ne o (hcyc.Cospherical.affineIndependent_of_mem_of_ne
    (by simp) (by simp) (by simp) hab.symm hcb.symm hac)
  -- Both conditions are equivalent to AB / CB = AD / CD.
  have ha := dist_pos.mpr hab
  have hc := dist_pos.mpr hcb
  have hd := dist_pos.mpr hac
  trans dist A B * dist C D = dist C B * dist A D
  · constructor
    · rintro ⟨T, hm, hb, he⟩
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
      replace hb := (bisector ht r).mp hb
      replace he := (bisector hu r).mp he
      linear_combination (dist C D + dist A D) * hb - (dist A B + dist C B) * he
    · intro he
      let r := dist A B / (dist A B + dist C B)
      refine ⟨_, AffineMap.lineMap_mem_affineSpan_pair r A C,
        (bisector ht r).mpr ?_, (bisector hu r).mpr ?_⟩
      · unfold r
        field_simp
        ring
      · unfold r
        field_simp
        linear_combination -he
  replace hq : Q = orthogonalProjection line[ℝ, C, B] D :=
    hq.trans (orthogonalProjection_congr (by rw [Set.pair_comm B C]) rfl)
  have h₁ := pedal o hcb.symm hq hr
  replace hr : R = orthogonalProjection line[ℝ, A, C] D :=
    hr.trans (orthogonalProjection_congr (by rw [Set.pair_comm C A]) rfl)
  have h₂ := pedal o hab.symm hp hr
  have he : o.areaForm (B -ᵥ C) (A -ᵥ C) = -o.areaForm (B -ᵥ A) (C -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right B C A, ← neg_vsub_eq_vsub_rev C A, map_sub,
      LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self]
    ring
  rw [he, neg_sq, dist_comm B C, dist_comm D C, dist_comm Q R] at h₁
  rw [dist_comm B A, dist_comm C A, dist_comm D A, dist_comm P R] at h₂
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  constructor
  · intro h
    apply mul_right_cancel₀ (show (dist A B)^2 * (dist C B)^2 * (dist A C)^2 ≠ 0 by positivity)
    linear_combination (dist C B)^2 * h₂ - (dist A B)^2 * h₁ -
      (o.areaForm (B -ᵥ A) (C -ᵥ A))^2 * h
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 han)
    linear_combination (dist C B)^2 * h₂ - (dist A B)^2 * h₁ -
      (dist A B)^2 * (dist C B)^2 * (dist A C)^2 * h

end Imo2003P4
