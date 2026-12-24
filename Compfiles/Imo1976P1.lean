/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1976, Problem 1

In a convex quadrilateral of area 32, the lengths of two opposite sides
and one diagonal sum to 16. Determine all possible lengths of the other
diagonal.
-/

namespace Imo1976P1

open Affine Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- The area of a convex quadrilateral is half the absolute determinant
of its diagonals. -/
noncomputable def area (A B C D : Pt) : ℝ := |o.areaForm (C -ᵥ A) (D -ᵥ B)| / 2

def ConvexQuadrilateral (A B C D : Pt) : Prop :=
  ¬ line[ℝ, A, C] ∥ line[ℝ, B, D] ∧ ∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D

noncomputable determine answer : Set ℝ := {8 * √2}

snip begin

lemma forced {A B C D : Pt} (ha : area o A B C D = 32)
    (hs : dist A B + dist C D + dist A C = 16) : dist B D = 8 * √2 := by
  let e := C -ᵥ A
  let v := (D -ᵥ C) + (A -ᵥ B)
  have hd : D -ᵥ B = e + v := by
    unfold v e
    rw [← add_assoc, add_comm (C -ᵥ A), vsub_add_vsub_cancel, vsub_add_vsub_cancel]
  have hv : ‖e‖ + ‖v‖ ≤ 16 := by
    have h := norm_add_le (D -ᵥ C) (A -ᵥ B)
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm D C] at h
    have he : ‖e‖ = dist A C := by rw [dist_comm, dist_eq_norm_vsub V]
    unfold v; linarith
  have h : |o.areaForm e v| = 64 := by
    unfold area at ha
    rw [hd, map_add, o.areaForm_apply_self, zero_add] at ha
    change |o.areaForm (C -ᵥ A) v| = _
    linarith
  have he := o.abs_areaForm_le e v
  have h₁ : ‖e‖ = 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hv (norm_nonneg e), sq_nonneg (‖e‖ - 8)]
  have h₂ : ‖v‖ = 8 := by rw [h₁] at hv he; linarith
  have h₃ := o.inner_sq_add_areaForm_sq e v
  rw [h₁, h₂, ← sq_abs (o.areaForm e v), h] at h₃
  have h₄ : ⟪e, v⟫ = 0 := by nlinarith
  rw [dist_comm, dist_eq_norm_vsub V, hd]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_add_sq_real, h₁, h₂, h₄, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

snip end

problem imo1976_p1 :
    {x : ℝ | ∃ A B C D : Pt, ConvexQuadrilateral A B C D ∧ area o A B C D = 32 ∧
      dist A B + dist C D + dist A C = 16 ∧ dist B D = x} = answer := by
  ext x
  constructor
  · rintro ⟨A,B,C,D,_,ha,hs,rfl⟩
    exact forced o ha hs
  intro hx
  have hx' : x = 8 * √2 := hx
  -- Take AC of length eight and attach opposite perpendiculars of length four.
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  have : Nontrivial V := (Module.finrank_pos_iff (R := ℝ)).mp
    (by rw [show finrank ℝ V = 2 from Fact.out]; decide)
  obtain ⟨e, he⟩ := exists_norm_eq V (by norm_num : (0:ℝ) ≤ 8)
  let v := (1/2 : ℝ) • o.rightAngleRotation e
  have hv : ‖v‖ = 4 := by
    unfold v
    rw [norm_smul, LinearIsometryEquiv.norm_map, he, Real.norm_of_nonneg (by norm_num)]
    norm_num
  let A : Pt := Classical.arbitrary Pt
  let C := e +ᵥ A
  let B := -v +ᵥ A
  let D := v +ᵥ C
  have hc : C -ᵥ A = e := vadd_vsub _ _
  have hb : A -ᵥ B = v := by unfold B; rw [← neg_vsub_eq_vsub_rev, vadd_vsub, neg_neg]
  have hd : D -ᵥ C = v := vadd_vsub _ _
  have ha : area o A B C D = 32 := by
    unfold area
    rw [hc, ← vsub_add_vsub_cancel D C B, ← vsub_add_vsub_cancel C A B, hc, hb, hd]
    unfold v
    rw [map_add, map_add, o.areaForm_apply_self, map_smul, o.areaForm_rightAngleRotation_right,
      real_inner_self_eq_norm_sq, he]
    norm_num
  have hs : dist A B + dist C D + dist A C = 16 := by
    rw [dist_comm C D, dist_comm A C, dist_eq_norm_vsub V, dist_eq_norm_vsub V D,
      dist_eq_norm_vsub V C, hc, hb, hd, he, hv]
    norm_num
  have hne : A ≠ C := by
    intro h; rw [h, vsub_self] at hc; rw [← hc, norm_zero] at he; norm_num at he
  have hbd : B ≠ D := dist_ne_zero.mp (by rw [forced o ha hs]; positivity)
  refine ⟨A,B,C,D,⟨?_,midpoint ℝ A C, sbtw_midpoint_of_ne ℝ hne, ?_⟩,ha,hs,
    (forced o ha hs).trans hx'.symm⟩
  · intro h
    obtain ⟨r,hr⟩ := AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mp h
    unfold area at ha
    rw [← hr, Units.smul_def, map_smul, o.areaForm_apply_self, smul_zero] at ha
    norm_num at ha
  · have eq : midpoint ℝ A C = midpoint ℝ B D := by
      apply vsub_left_injective A
      dsimp only
      rw [midpoint_vsub, midpoint_vsub, vsub_self, ← neg_vsub_eq_vsub_rev A B, hb,
        ← vsub_add_vsub_cancel D C A, hd]
      module
    rw [eq]; exact sbtw_midpoint_of_ne ℝ hbd

end Imo1976P1
