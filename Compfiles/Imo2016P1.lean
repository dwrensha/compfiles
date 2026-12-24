/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2016, Problem 1

Triangle BCF is right-angled at B. F lies between A and C, and FA = FB.
Choose D with DA = DC and AC bisecting ∠DAB, and E with EA = ED and
AD bisecting ∠EAC. Let M be the midpoint of CF and complete the
parallelogram AMXE. Prove that BD, FX, ME are concurrent.
-/

namespace Imo2016P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

lemma reflection [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {A B C D : Pt}
    (hba : B ≠ A) (hac : A ≠ C) (hd : dist D A = dist D C) (hb : ∡ D A C = ∡ C A B) :
    ∃ k : ℝ, D -ᵥ A = C -ᵥ A - k • (B -ᵥ A) := by
  have hcd : C ≠ D := by
    rintro rfl
    simp [hac.symm] at hd
  have hp := parallel_of_two_zsmul_oangle hba hac hcd (by
    rw [oangle_rev C A B, oangle_rev A C D, ← hb, oangle_eq_oangle_of_dist_eq hd])
  have h := AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ C D)
    (right_mem_affineSpan_pair ℝ C D)
  rw [direction_affineSpan, ← AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq.mp hp,
    mem_vectorSpan_pair] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk, vsub_sub_vsub_cancel_left]⟩

/-- Compute the two reflection coefficients using the four distance or angle conditions. -/
lemma coefficients (u v : V) (f k l : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hr : ⟪u - v, f • u - v⟫ = 0) (hf : ‖f • u‖ = ‖f • u - v‖)
    (hd : ‖u - k • v‖ = ‖u - k • v - u‖)
    (he : ‖u - k • v - l • u‖ = ‖u - k • v - l • u - (u - k • v)‖) :
    2 * k * f = 1 - f ∧ l = k * f := by
  have sq (x y : V) (h : ‖x‖ = ‖x - y‖) : 2 * ⟪x, y⟫ = ⟪y, y⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have h' := congrArg (· ^ 2) h
    rw [norm_sub_sq_real] at h'
    linarith
  replace hf := sq _ _ hf
  replace hd := sq _ _ hd
  replace he := sq _ _ he
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v] at hr hf hd he
  have h : ⟪u, v⟫ ≠ 0 := by
    intro e
    rw [e, mul_zero, mul_zero, eq_comm, inner_self_eq_zero] at hf
    exact hv hf
  constructor
  · apply mul_right_cancel₀ h
    linear_combination hr + hf - f * hd
  · apply mul_right_cancel₀ (show ⟪u, u⟫ ≠ 0 from mt inner_self_eq_zero.mp hu)
    linear_combination -he + (1 - l - k * f) * hd - k ^ 2 * hf

snip end

problem imo2016_p1 [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
    (A B C D E F M X : Pt) (ht : AffineIndependent ℝ ![B,C,F]) (hr : ∠ C B F = π / 2)
    (hfa : dist F A = dist F B) (hfc : Sbtw ℝ A F C)
    (hd : dist D A = dist D C) (hb : ∡ D A C = ∡ C A B)
    (he : dist E A = dist E D) (hc : ∡ E A D = ∡ D A C)
    (hm : M = midpoint ℝ C F) (hx : X -ᵥ M = E -ᵥ A) :
    ∃ Y : Pt, Y ∈ line[ℝ, B, D] ∧ Y ∈ line[ℝ, F, X] ∧ Y ∈ line[ℝ, M, E] := by
  have hac := hfc.left_ne_right
  have hba : B ≠ A := by
    rintro rfl
    have ht' := affineIndependent_iff_not_collinear_set.mp ht
    exact ht' (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ B C)
      (right_mem_affineSpan_pair ℝ B C) hfc.wbtw.mem_affineSpan)
  have had : A ≠ D := by
    rintro rfl
    simp [hac] at hd
  obtain ⟨k, hk⟩ := reflection hba hac hd hb
  obtain ⟨l, hl⟩ := reflection hac.symm had he hc
  obtain ⟨f, _, hf⟩ := hfc.wbtw
  have hf' : F -ᵥ A = f • (C -ᵥ A) := by rw [← hf, AffineMap.lineMap_apply, vadd_vsub]
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← vsub_sub_vsub_cancel_right C B A, ← vsub_sub_vsub_cancel_right F B A, hf'] at hr
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right F B A, hf'] at hfa
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right D C A, hk] at hd
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right E D A, hl, hk] at he
  obtain ⟨e, rfl⟩ := coefficients _ _ f k l (vsub_ne_zero.mpr hac.symm) (vsub_ne_zero.mpr hba)
    hr hfa hd he
  have hm' : M -ᵥ A = (1 - k * f) • (C -ᵥ A) := by
    rw [hm, midpoint_vsub, hf', invOf_eq_inv]
    linear_combination (norm := module) (2 : ℝ)⁻¹ • e • (C -ᵥ A)
  have hx' : X -ᵥ F = D -ᵥ A := by
    rw [← vsub_add_vsub_cancel X M F, ← vsub_sub_vsub_cancel_right M F A,
      hx, hl, hm', hf']
    linear_combination (norm := module) -e • (C -ᵥ A)
  let Y := AffineMap.lineMap F X (k * f)
  refine ⟨Y, ?_, AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ F X)
    (right_mem_affineSpan_pair ℝ F X), ?_⟩
  · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨1 - k * f, (vsub_left_injective A) ?_⟩
    dsimp only [Y]
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right D B A, hx', hk, hf']
    linear_combination (norm := module) -e • (C -ᵥ A) + (k * e) • (B -ᵥ A)
  · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨k * f, (vsub_left_injective A) ?_⟩
    dsimp only [Y]
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right E M A, hx', hl, hk, hm', hf']
    linear_combination (norm := module) -e • (C -ᵥ A)

end Imo2016P1
