/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1959, Problem 5

M varies strictly between A and B. On the same side of AB draw squares
AMCD and MBEF with circumcenters P and Q. Their circles meet again at N.
Show that N coincides with the intersection of AF and BC, that MN passes
through a fixed point, and determine the locus of the midpoint of PQ.
-/

namespace Imo1959P5

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- The vertices next to M on the two squares. The orientation fixes the side of AB. -/
noncomputable def C (A M : Pt) := o.rightAngleRotation (M -ᵥ A) +ᵥ M
noncomputable def F (B M : Pt) := o.rightAngleRotation (B -ᵥ M) +ᵥ M

/-- The two square diagonals AC and BF are diameters. -/
noncomputable def circles (A B M : Pt) : Sphere Pt × Sphere Pt :=
  (Sphere.ofDiameter A (C o A M), Sphere.ofDiameter B (F o B M))

noncomputable determine locus {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (A B : Pt) : Set Pt :=
  (fun X ↦ (1/4 : ℝ) • o.rightAngleRotation (B -ᵥ A) +ᵥ X) ''
    {X | Sbtw ℝ (midpoint ℝ A (midpoint ℝ A B)) X (midpoint ℝ (midpoint ℝ A B) B)}

snip begin

lemma axes {A B M : Pt} (h : Sbtw ℝ A M B) :
    ⟪F o B M -ᵥ A, C o A M -ᵥ B⟫ = 0 ∧
    ⟪F o B M -ᵥ A, o.rightAngleRotation (B -ᵥ A)⟫ ≠ 0 ∧
    ⟪M -ᵥ A, o.rightAngleRotation (B -ᵥ A)⟫ = 0 := by
  have hn := norm_pos_iff.mpr (vsub_ne_zero.mpr h.left_ne_right.symm)
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := h.mem_image_Ioo
  unfold F C
  simp only [vadd_vsub_assoc, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap,
    AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev B A, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_right]
  simp only [o.inner_comp_rightAngleRotation, o.inner_rightAngleRotation_left,
    o.inner_rightAngleRotation_right, o.areaForm_apply_self, real_inner_self_eq_norm_sq]
  refine ⟨by ring, ?_, by ring⟩
  simpa using (mul_pos (sub_pos.mpr ht') (sq_pos_of_pos hn)).ne'

lemma diameter {A B M : Pt} :
    M ∈ (circles o A B M).1 ∧ M ∈ (circles o A B M).2 := by
  simp only [circles, ← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, C, F, vadd_vsub,
    ← neg_vsub_eq_vsub_rev M A, inner_neg_left]
  simp only [o.inner_rightAngleRotation_right,
    o.areaForm_apply_self, neg_zero, and_true]

/-- The vector joining the centers is perpendicular to MS, where S is
the center of the opposite square on the whole base. -/
lemma centers {A B M : Pt} (h : Sbtw ℝ A M B) :
    let S := midpoint ℝ A (F o A B)
    let c := circles o A B M
    c.1.center ≠ c.2.center ∧ ⟪S -ᵥ M, c.2.center -ᵥ c.1.center⟫ = 0 := by
  intro S c
  have hn := norm_pos_iff.mpr (vsub_ne_zero.mpr h.left_ne_right.symm)
  obtain ⟨t, ⟨_, _⟩, ht⟩ := h.mem_image_Ioo
  have hd : c.2.center -ᵥ c.1.center =
      (1/2 : ℝ) • (B -ᵥ A) + (1/2 - t) • o.rightAngleRotation (B -ᵥ A) := by
    change midpoint ℝ B (F o B M) -ᵥ midpoint ℝ A (C o A M) = _
    rw [← vsub_sub_vsub_cancel_right _ _ A, midpoint_vsub, midpoint_vsub, vsub_self,
      F, C, vadd_vsub_assoc, vadd_vsub_assoc, ← ht, AffineMap.lineMap_vsub_left,
      AffineMap.right_vsub_lineMap, map_smul, map_smul, invOf_eq_inv]
    module
  constructor
  · intro he
    have hx := congrArg (fun v ↦ ⟪v, B -ᵥ A⟫) hd
    rw [he, vsub_self] at hx
    simp [inner_add_left, real_inner_smul_left, hn.ne'] at hx
  rw [hd, show S = midpoint ℝ A (F o A B) from rfl, midpoint_vsub, F, vadd_vsub_assoc,
    ← ht, AffineMap.left_vsub_lineMap, AffineMap.right_vsub_lineMap, invOf_eq_inv,
    ← neg_vsub_eq_vsub_rev B A, map_neg]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_neg_left]
  simp only [o.inner_comp_rightAngleRotation, o.inner_rightAngleRotation_left,
    o.inner_rightAngleRotation_right, o.areaForm_apply_self]
  ring

lemma shift (A B : Pt) (t : ℝ) :
    let c := circles o A B (AffineMap.lineMap A B t)
    midpoint ℝ c.1.center c.2.center =
      (1/4 : ℝ) • o.rightAngleRotation (B -ᵥ A) +ᵥ
        AffineMap.lineMap (midpoint ℝ A (midpoint ℝ A B)) (midpoint ℝ (midpoint ℝ A B) B) t := by
  intro c
  let M := AffineMap.lineMap A B t
  change midpoint ℝ (midpoint ℝ A (C o A M)) (midpoint ℝ B (F o B M)) = _
  apply vsub_left_injective A
  dsimp only
  rw [midpoint_vsub, midpoint_vsub, midpoint_vsub, C, F, vadd_vsub_assoc, vadd_vsub_assoc,
    show M -ᵥ A = t • (B -ᵥ A) from AffineMap.lineMap_vsub_left _ _ _,
    show B -ᵥ M = (1-t) • (B -ᵥ A) from AffineMap.right_vsub_lineMap _ _ _,
    map_smul, map_smul, vadd_vsub_assoc, AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right (midpoint ℝ (midpoint ℝ A B) B) _ A]
  simp only [midpoint_vsub, invOf_eq_inv, vsub_self]
  module

snip end

problem imo1959_p5 (A B : Pt) (hab : A ≠ B) :
    (∀ M N N₀ : Pt, Sbtw ℝ A M B → N ≠ M →
      N ∈ (circles o A B M).1 → N ∈ (circles o A B M).2 →
      N₀ ∈ line[ℝ, A, F o B M] ⊓ line[ℝ, B, C o A M] → N = N₀) ∧
    (∃ S : Pt, ∀ M N : Pt, Sbtw ℝ A M B → N ≠ M →
      N ∈ (circles o A B M).1 → N ∈ (circles o A B M).2 → S ∈ line[ℝ, M, N]) ∧
    (fun M ↦ midpoint ℝ (circles o A B M).1.center (circles o A B M).2.center) ''
      {M | Sbtw ℝ A M B} = locus o A B := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  refine ⟨?_, ⟨midpoint ℝ A (F o A B), ?_⟩, ?_⟩
  · intro M N X hm hne h₁ h₂ hx
    obtain ⟨hp, hf, ht⟩ := axes o hm
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx.1
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx.2
    have hxa : A -ᵥ X = -r • (F o B M -ᵥ A) := by
      rw [← hr, AffineMap.left_vsub_lineMap, ← neg_vsub_eq_vsub_rev (F o B M) A, smul_neg, neg_smul]
    have hxc : C o A M -ᵥ X = (1-s) • (C o A M -ᵥ B) := by
      rw [← hs, AffineMap.right_vsub_lineMap]
    have hxf : F o B M -ᵥ X = (1-r) • (F o B M -ᵥ A) := by
      rw [← hr, AffineMap.right_vsub_lineMap]
    have hxb : B -ᵥ X = -s • (C o A M -ᵥ B) := by
      rw [← hs, AffineMap.left_vsub_lineMap, ← neg_vsub_eq_vsub_rev (C o A M) B, smul_neg, neg_smul]
    have hxm : X ≠ M := by
      rintro rfl
      rw [← neg_vsub_eq_vsub_rev A X, hxa, inner_neg_left, real_inner_smul_left] at ht
      have : r = 0 := by simpa only [neg_eq_zero, mul_eq_zero, or_iff_left hf] using ht
      rw [this, AffineMap.lineMap_apply_zero] at hr
      exact hm.ne_left hr.symm
    have hm' := diameter o (A := A) (B := B) (M := M)
    have h₃ : X ∈ (circles o A B M).1 := by
      rw [circles, ← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, hxa, hxc,
        real_inner_smul_left, real_inner_smul_right, hp, mul_zero, mul_zero]
    have h₄ : X ∈ (circles o A B M).2 := by
      rw [circles, ← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, real_inner_comm, hxf, hxb,
        real_inner_smul_left, real_inner_smul_right, hp, mul_zero, mul_zero]
    exact ((eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two Fact.out
      ((Sphere.center_ne_iff_ne_of_mem h₁ h₂).mp (centers o hm).1) hne
      h₁ hm'.1 h₃ h₂ hm'.2 h₄).resolve_right hxm).symm
  · intro M N hm hne h₁ h₂
    obtain ⟨hc, hs⟩ := centers o hm
    let c := circles o A B M
    have h := diameter o (A := A) (B := B) (M := M)
    have he : ⟪N -ᵥ M, c.2.center -ᵥ c.1.center⟫ = 0 := by
      have eq (X : Pt) :
          2 * ⟪X -ᵥ M, c.2.center -ᵥ c.1.center⟫ =
          dist X c.1.center^2 - dist X c.2.center^2 - dist M c.1.center^2 + dist M c.2.center^2 := by
        rw [← vsub_sub_vsub_cancel_right c.2.center c.1.center M, inner_sub_right,
          dist_eq_norm_vsub V X, dist_eq_norm_vsub V X, dist_comm M, dist_comm M,
          dist_eq_norm_vsub V c.1.center, dist_eq_norm_vsub V c.2.center,
          ← vsub_sub_vsub_cancel_right X c.1.center M, ← vsub_sub_vsub_cancel_right X c.2.center M,
          norm_sub_sq_real, norm_sub_sq_real]
        ring
      have e := eq N
      rw [mem_sphere.mp h₁, mem_sphere.mp h₂, mem_sphere.mp h.1, mem_sphere.mp h.2] at e
      linarith
    let w := c.2.center -ᵥ c.1.center
    have hdim : finrank ℝ (ℝ ∙ w)ᗮ = 1 := by
      have h' := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
      rw [finrank_span_singleton (show w ≠ 0 from vsub_ne_zero.mpr hc.symm),
        (Fact.out : finrank ℝ V = 2)] at h'
      omega
    have hmem : (ℝ ∙ (N -ᵥ M)) = (ℝ ∙ w)ᗮ :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr he))
        ((finrank_span_singleton (vsub_ne_zero.mpr hne)).trans hdim.symm)
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ M N),
      direction_affineSpan, vectorSpan_pair_rev, hmem]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hs
  · have hne : midpoint ℝ A (midpoint ℝ A B) ≠ midpoint ℝ (midpoint ℝ A B) B := by
      intro e
      have h := congrArg (· -ᵥ A) e
      simp only [midpoint_vsub, invOf_eq_inv, vsub_self, smul_zero, zero_add,
        left_eq_add] at h
      exact hab (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).symm
    ext Y
    simp only [Set.mem_image, Set.mem_ofPred_eq, locus]
    constructor
    · rintro ⟨M, hm, rfl⟩
      obtain ⟨u,hu,rfl⟩ := hm.mem_image_Ioo
      exact ⟨_, (sbtw_lineMap_iff.mpr ⟨hne, hu⟩), (shift o A B u).symm⟩
    rintro ⟨X,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hx.mem_image_Ioo
    exact ⟨_, (sbtw_lineMap_iff.mpr ⟨hab, hu⟩), shift o A B u⟩

end Imo1959P5
