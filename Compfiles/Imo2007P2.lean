/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2007, Problem 2

Let ABCD be a parallelogram with BCED a cyclic quadrilateral. A line through
A meets the open segment DC at F and the line BC at G. If EF = EG = EC,
prove that this line bisects ∠DAB.
-/

namespace Imo2007P2

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

open scoped RealInnerProductSpace

snip begin

/-- Coordinates with origin C and basis CD, CB. A has coordinates (1,1).
If F = (1-r,0), the intersection of AF with CB is (0,1-1/r). -/
lemma intercept {A B C D F G : P} (ht : AffineIndependent ℝ ![C, D, B])
    (ha : A -ᵥ C = D -ᵥ C + (B -ᵥ C)) {r : ℝ}
    (hf : F -ᵥ C = (1 - r) • (D -ᵥ C))
    (hg : G ∈ line[ℝ, B, C]) (hl : G ∈ line[ℝ, A, F]) :
    r • (G -ᵥ C) = (r - 1) • (B -ᵥ C) := by
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  obtain ⟨t, ht'⟩ := mem_affineSpan_pair_iff_exists_lineMap_rev_eq.mp hg
  have h₁ : G -ᵥ C = (1 - s*r) • (D -ᵥ C) + (1-s) • (B -ᵥ C) := by
    rw [← hs, AffineMap.lineMap_apply, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right F A C, hf, ha]
    module
  have h₂ : G -ᵥ C = t • (B -ᵥ C) := by rw [← ht', AffineMap.lineMap_vsub_left]
  have he : 1 - s*r = 0 := by
    by_contra hn
    have hh : (1 - s*r) • (D -ᵥ C) = (t - (1-s)) • (B -ᵥ C) := by
      rw [sub_smul t, ← h₂, h₁, add_sub_cancel_right]
    have hm : D ∈ line[ℝ, C, B] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - s*r)⁻¹ * (t - (1-s)), ?_⟩
      rw [AffineMap.lineMap_apply, mul_smul, ← hh, inv_smul_smul₀ hn, vsub_vadd]
    apply affineIndependent_iff_not_collinear_set.mp ht
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair hm
  rw [h₁, he, zero_smul, zero_add, smul_smul, show r * (1-s) = r-1 by linarith]

/-- Express the circle through C with center O by a linear equation in
the squared length of a chord from C. -/
lemma circle {C O X : P} (h : dist X O = dist C O) :
    2 * ⟪O -ᵥ C, X -ᵥ C⟫ = ‖X -ᵥ C‖ ^ 2 := by
  rw [dist_eq_norm_vsub V, dist_comm C, dist_eq_norm_vsub V,
    ← vsub_sub_vsub_cancel_right X O C] at h
  have he := congrArg (· ^ 2) h
  rw [norm_sub_sq_real, real_inner_comm] at he
  linarith

/-- Equidistance from F and C, or from G and C, determines a projection of E. -/
lemma component {e x z : V} {a b : ℝ} (hb : b ≠ 0) (hz : a • z = b • x)
    (he : 2 * ⟪e, z⟫ = ‖z‖ ^ 2) : 2 * a * ⟪e, x⟫ = b * ‖x‖ ^ 2 := by
  have h : 2 * a * ⟪e, a • z⟫ = ‖a • z‖ ^ 2 := by
    rw [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination a ^ 2 * he
  rw [hz, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  apply mul_left_cancel₀ hb
  linear_combination h

/-- Write E = a x + b y with x = CD and y = CB. The circle condition
gives ar‖x‖² + b‖y‖² = 0. The projections of E then force a = -br. -/
lemma lengths {x y e o : V} {r a b : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : e = a • x + b • y)
    (h₁ : 2 * ⟪o, x⟫ = ‖x‖ ^ 2) (h₂ : 2 * ⟪o, y⟫ = ‖y‖ ^ 2)
    (h₃ : 2 * ⟪o, e⟫ = ‖e‖ ^ 2)
    (h₄ : 2 * ⟪e, x⟫ = (1-r) * ‖x‖ ^ 2)
    (h₅ : 2 * r * ⟪e, y⟫ = (r-1) * ‖y‖ ^ 2) :
    ‖r • x‖ = ‖y‖ := by
  have h : a*r*‖x‖^2 + b*‖y‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, he, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, ← he] at h₃
    apply mul_left_cancel₀ (show 1+r ≠ 0 by positivity)
    linear_combination 2*r*h₃ - 2*r*a*h₁ - 2*r*b*h₂ + a*r*h₄ + b*h₅
  rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm x y] at h₄
  rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h₅
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have hab : a + b*r = 0 := by
    apply mul_left_cancel₀ (show 2 * ‖x‖^2 * ‖y‖^2 ≠ 0 by positivity)
    linear_combination ‖y‖^2 * h₄ + ‖x‖^2 * h₅ - 2 * ⟪x, y⟫ * h
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hab
    rw [hab] at h₄
    nlinarith [mul_pos (sub_pos.mpr hr') (sq_pos_of_pos hx')]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  apply mul_left_cancel₀ hb
  linear_combination r * ‖x‖^2 * hab - h

snip end

problem imo2007_p2 [Fact (finrank ℝ V = 2)] (A B C D E F G : P)
    (ht : AffineIndependent ℝ ![C, D, B]) (hpar : B -ᵥ A = C -ᵥ D)
    (hcyc : Concyclic ({B, C, E, D} : Set P)) (_hside : line[ℝ, B, E].SOppSide C D)
    (_hbe : B ≠ E) (hf : Sbtw ℝ D F C)
    (hl : G ∈ line[ℝ, A, F]) (hg : G ∈ line[ℝ, B, C])
    (hef : dist E F = dist E G) (heg : dist E G = dist E C) :
    A ≠ F ∧ ∠ D A F = ∠ F A B := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let x := D -ᵥ C
  let y := B -ᵥ C
  have hx : x ≠ 0 := vsub_ne_zero.mpr (ht.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hy : y ≠ 0 := vsub_ne_zero.mpr (ht.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have ha : A -ᵥ C = x + y := by
    rw [← vsub_add_vsub_cancel A B C, ← neg_vsub_eq_vsub_rev B A, hpar, neg_vsub_eq_vsub_rev]
  obtain ⟨r, ⟨hr, hr'⟩, hrF⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hf).1
  have hF : F -ᵥ C = (1-r) • x := by rw [← hrF, AffineMap.lineMap_vsub_right]
  have hG := intercept ht ha hF hg hl
  have hAF : F -ᵥ A = -(r • x + y) := by
    rw [← vsub_sub_vsub_cancel_right F A C, hF, ha]
    module
  have hne : A ≠ F := by
    intro h
    rw [← h, vsub_self, zero_eq_neg] at hAF
    have hm : B ∈ line[ℝ, C, D] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-r, ?_⟩
      rw [AffineMap.lineMap_apply, neg_smul, neg_eq_iff_add_eq_zero.mpr hAF, vsub_vadd]
    apply affineIndependent_iff_not_collinear_set.mp ht
    exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ C D)
      (right_mem_affineSpan_pair ℝ C D) hm
  obtain ⟨O, R, ho⟩ := hcyc.Cospherical
  have he : ∃ a b : ℝ, E -ᵥ C = a • x + b • y := by
    have hm : E ∈ affineSpan ℝ (Set.range ![C, D, B]) := by
      rw [(⟨_, ht⟩ : Triangle ℝ P).affineSpan_eq_top Fact.out]
      exact AffineSubspace.mem_top ..
    obtain ⟨w, hw, hw'⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hm
    refine ⟨w 1, w 2, ?_⟩
    rw [hw', Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw C,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change w 0 • (C -ᵥ C) + w 1 • x + w 2 • y = _
    rw [vsub_self, smul_zero, zero_add]
  obtain ⟨a, b, he⟩ := he
  have heF := circle ((dist_comm F E).trans ((hef.trans heg).trans (dist_comm E C)))
  have heG := circle ((dist_comm G E).trans (heg.trans (dist_comm E C)))
  have h₁ := component (a := 1) (sub_ne_zero.mpr hr'.ne') ((one_smul ℝ _).trans hF) heF
  rw [mul_one] at h₁
  have h₂ := component (sub_ne_zero.mpr hr'.ne) hG heG
  have hlen := lengths hr hr' hx hy he
    (circle ((ho D (by simp)).trans (ho C (by simp)).symm))
    (circle ((ho B (by simp)).trans (ho C (by simp)).symm))
    (circle ((ho E (by simp)).trans (ho C (by simp)).symm)) h₁ h₂
  -- AF is a diagonal of a rhombus.
  refine ⟨hne, ?_⟩
  have hda : D -ᵥ A = -y := by
    rw [← vsub_sub_vsub_cancel_right D A C, ha]
    change x - (x + y) = -y
    abel
  have hba : B -ᵥ A = -x := hpar.trans (neg_vsub_eq_vsub_rev D C).symm
  rw [angle, angle, hda, hba, hAF, InnerProductGeometry.angle_neg_neg,
    InnerProductGeometry.angle_neg_neg, ← InnerProductGeometry.angle_smul_right_of_pos _ x hr]
  unfold InnerProductGeometry.angle
  rw [hlen, mul_comm ‖y‖, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hlen, add_comm]

end Imo2007P2
