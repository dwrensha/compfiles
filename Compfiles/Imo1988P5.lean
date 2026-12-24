/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1988, Problem 5

Triangle ABC has a right angle at A and altitude AD. The line through the
incenters of ABD and ACD meets AB and AC at K and L, respectively.
Show that the area of ABC is at least twice the area of AKL.
-/

namespace Imo1988P5

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

-- The line through the incenters has equation x + y = AD, in orthonormal
-- coordinates along AB and AC. See https://eulersolve.org/imo/1988/5/.

/-- The value of a linear functional at an incenter, by barycentric coordinates. -/
lemma incenter {A B D : Pt} (h : AffineIndependent ℝ ![A, B, D])
    (f : V →ₗ[ℝ] ℝ) (hf : f (B -ᵥ A) = dist B A)
    (hd : dist B A * f (D -ᵥ A) = dist A D * (dist B D + dist A D)) :
    f ((⟨_, h⟩ : Triangle ℝ Pt).incenter -ᵥ A) = dist A D := by
  let T : Triangle ℝ Pt := ⟨_, h⟩
  have hf' : ∀ i : Fin 3, (T.faceOpposite i).volume =
      dist (T.points (i.succAbove 0)) (T.points (i.succAbove 1)) := fun i ↦ by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h0 : (T.faceOpposite 0).volume = dist B D := hf' 0
  have h1 : (T.faceOpposite 1).volume = dist A D := hf' 1
  have h2 : (T.faceOpposite 2).volume = dist A B := hf' 2
  have hsum : ∑ i, (T.faceOpposite i).volume = dist B D + dist A D + dist A B :=
    (Fin.sum_univ_three _).trans (by rw [h0, h1, h2])
  change f (T.incenter -ᵥ A) = _
  rw [Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      T.excenterExists_empty.sum_excenterWeights_eq_one A, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Simplex.excenterWeights_eq_excenterWeightsFace_div,
    Simplex.excenterWeightsFace_empty, hsum, h0, h1, h2]
  change f (_ • (A -ᵥ A) + _ • (B -ᵥ A) + _ • (D -ᵥ A)) = _
  have hp := dist_pos.mpr (show B ≠ A from h.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  rw [vsub_self, smul_zero, zero_add, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, hf, dist_comm A B]
  field_simp
  linarith

lemma dot {A B D : Pt} (h : ∠ B D A = π/2) :
    ⟪B -ᵥ A, D -ᵥ A⟫ = dist A D ^ 2 := by
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← neg_vsub_eq_vsub_rev D A, inner_neg_right, neg_eq_zero] at h
  rw [← vsub_add_vsub_cancel B D A, inner_add_left, h, zero_add,
    real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, dist_comm]

lemma area {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) (ha : ∠ B A C = π/2) :
    (⟨_, h⟩ : Triangle ℝ Pt).volume = 2⁻¹ * dist B A * dist C A := by
  let T : Triangle ℝ Pt := ⟨_, h⟩
  rw [T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)]
  change 2⁻¹ * dist B A * dist A C * Real.sin (∠ B A C) = _
  rw [ha, Real.sin_pi_div_two, mul_one, dist_comm A C]

snip end

problem imo1988_p5 [Fact (finrank ℝ V = 2)] (A B C D I J K L : Pt)
    (ht : AffineIndependent ℝ ![A, B, C]) (ha : ∠ B A C = π/2)
    (hd : Sbtw ℝ B D C) (hd' : ∠ B D A = π/2)
    (ht₁ : AffineIndependent ℝ ![A, B, D]) (ht₂ : AffineIndependent ℝ ![A, C, D])
    (hi : I = (⟨_, ht₁⟩ : Triangle ℝ Pt).incenter)
    (hj : J = (⟨_, ht₂⟩ : Triangle ℝ Pt).incenter) (_hij : I ≠ J)
    (hk : Wbtw ℝ A K B) (hl : Wbtw ℝ A L C)
    (hk' : K ∈ line[ℝ, I, J]) (hl' : L ∈ line[ℝ, I, J])
    (ht' : AffineIndependent ℝ ![A, K, L]) :
    (⟨_, ht⟩ : Triangle ℝ Pt).volume ≥ 2 * (⟨_, ht'⟩ : Triangle ℝ Pt).volume := by
  have hb := dist_pos.mpr (show B ≠ A from ht.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hc := dist_pos.mpr (show C ≠ A from ht.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have h := dist_pos.mpr (show A ≠ D from ht₁.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have hbc := dist_pos.mpr hd.left_ne_right
  have hd'' : ∠ C D A = π/2 := by
    have h' := angle_add_angle_eq_pi_of_angle_eq_pi A hd.angle₁₂₃_eq_pi
    rw [angle_comm A D B, angle_comm A D C] at h'
    linarith
  have h₁ := dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two' hd hd' ha
  have h₂ := dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two' hd.symm hd''
    ((angle_comm _ _ _).trans ha)
  rw [dist_comm C B] at h₂
  have h₃ : dist A D * dist B C = dist B A * dist C A := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, h₁, h₂, dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two hd hd' ha]
    ring
  let f := (dist B A)⁻¹ • innerₗ V (B -ᵥ A) + (dist C A)⁻¹ • innerₗ V (C -ᵥ A)
  have hperp := ha
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hperp
  have fb : f (B -ᵥ A) = dist B A := by
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, real_inner_comm (B -ᵥ A) (C -ᵥ A), hperp]
    field_simp
    ring
  have fc : f (C -ᵥ A) = dist C A := by
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, hperp]
    field_simp
    ring
  have fd : dist B C * f (D -ᵥ A) = dist A D * (dist B A + dist C A) := by
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
      dot hd', dot hd'']
    field_simp
    nlinarith
  have fi : f (I -ᵥ A) = dist A D := by
    rw [hi]
    apply incenter ht₁ f fb
    apply mul_left_cancel₀ hbc.ne'
    linear_combination dist B A * fd + dist A D * h₁ - dist A D * h₃
  have fj : f (J -ᵥ A) = dist A D := by
    rw [hj]
    apply incenter ht₂ f fc
    apply mul_left_cancel₀ hbc.ne'
    linear_combination dist C A * fd + dist A D * h₂ - dist A D * h₃
  have leg {X Y : Pt} (hw : Wbtw ℝ A X Y) (hx : X ∈ line[ℝ, I, J])
      (fy : f (Y -ᵥ A) = dist Y A) : dist X A = dist A D := by
    have fx : f (X -ᵥ A) = dist A D := by
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right J I A,
        map_add, map_smul, map_sub, fi, fj, sub_self, smul_zero, zero_add]
    obtain ⟨t, ht, rfl⟩ := hw
    rw [AffineMap.lineMap_vsub_left, map_smul, fy, smul_eq_mul] at fx
    rw [dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_comm A, fx]
  have hka : K ≠ A := ht'.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hla : L ≠ A := ht'.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have ha' : ∠ K A L = π/2 := by rw [hk.angle_eq_left _ hka, hl.angle_eq_right _ hla, ha]
  rw [area ht ha, area ht' ha', leg hk hk' fb, leg hl hl' fc]
  have hpy := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).mpr ha
  have hle : 2 * dist A D ≤ dist B C := by
    apply le_of_mul_le_mul_right _ hbc
    nlinarith [sq_nonneg (dist B A - dist C A)]
  nlinarith [mul_le_mul_of_nonneg_left hle h.le]

end Imo1988P5
