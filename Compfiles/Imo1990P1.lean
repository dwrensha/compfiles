/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1990, Problem 1

Chords AB and CD intersect at E inside a circle. Choose M strictly between E
and B. The tangent at E to the circumcircle of DEM meets BC at F and AC at G.
Given t = AM / AB, determine EG / EF.
-/

namespace Imo1990P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

lemma balance {A E B : Pt} (h : Sbtw ℝ A E B) :
    dist E B • (A -ᵥ E) = -dist E A • (B -ᵥ E) := by
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := h.mem_image_Ioo
  rw [dist_lineMap_right, dist_lineMap_left, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (sub_nonneg.mpr ht'.le), AffineMap.left_vsub_lineMap,
    AffineMap.right_vsub_lineMap, ← neg_vsub_eq_vsub_rev A B]
  module

lemma chord {s : Sphere Pt} {E X : Pt} (he : E ∈ s) (hx : X ∈ s) :
    ⟪(2 : ℝ) • (s.center -ᵥ E), X -ᵥ E⟫ = dist E X ^ 2 := by
  have h := (mem_sphere.mp hx).trans (mem_sphere.mp he).symm
  rw [dist_eq_norm_vsub V, dist_comm E, dist_eq_norm_vsub V,
    ← vsub_sub_vsub_cancel_right X s.center E] at h
  have h' := congrArg (· ^ 2) h
  rw [norm_sub_sq_real, real_inner_comm] at h'
  rw [real_inner_smul_left, dist_comm, dist_eq_norm_vsub V]
  linarith

/-- Intersect XY with the line through E normal to n by interpolating
the signed projections of the endpoints. -/
lemma intercept {X Y E Z : Pt} {n : V} {a b c : ℝ} (hc : c ≠ 0)
    (hx : ⟪n, X -ᵥ E⟫ = b * c) (hy : ⟪n, Y -ᵥ E⟫ = a * c)
    (hz : ⟪n, Z -ᵥ E⟫ = 0) (h : Z ∈ line[ℝ, X, Y]) :
    (a - b) • (Z -ᵥ E) = a • (X -ᵥ E) - b • (Y -ᵥ E) := by
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right Y X E] at hz ⊢
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, hx, hy] at hz
  have hu : (a - b) * u = -b := by
    apply mul_right_cancel₀ hc
    linear_combination hz
  rw [smul_add, smul_smul, hu]
  module

snip end

noncomputable determine answer (t : ℝ) : ℝ := t / (1 - t)

problem imo1990_p1 [Fact (finrank ℝ V = 2)] (s : Sphere Pt) (A B C D E M F G : Pt)
    (ha : A ∈ s) (hb : B ∈ s) (hc : C ∈ s) (hd : D ∈ s)
    (hab : Sbtw ℝ A E B) (hcd : Sbtw ℝ C E D) (hm : Sbtw ℝ E M B)
    (ht : AffineIndependent ℝ ![D, E, M]) (l : AffineSubspace ℝ Pt)
    (_hl : finrank ℝ l.direction = 1)
    (htan : (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere.IsTangentAt E l)
    (_hbc : B ≠ C) (_hac : A ≠ C)
    (hf : F ∈ l ⊓ line[ℝ, B, C]) (hg : G ∈ l ⊓ line[ℝ, A, C])
    (t : ℝ) (ht' : dist A M / dist A B = t) :
    dist E G / dist E F = answer t := by
  let T : Triangle ℝ Pt := ⟨_, ht⟩
  let n := (2 : ℝ) • (T.circumcenter -ᵥ E)
  have proj {X : Pt} (hx : X ∈ l) : ⟪n, X -ᵥ E⟫ = 0 := by
    have h := htan.inner_right_eq_zero_of_mem hx
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left, neg_eq_zero] at h
    rw [show n = (2 : ℝ) • (T.circumsphere.center -ᵥ E) from rfl,
      real_inner_smul_left, h, mul_zero]
  have hA := dist_pos.mpr hab.ne_left
  have hB := dist_pos.mpr hab.ne_right
  have hD := dist_pos.mpr hcd.ne_right
  have hM := dist_pos.mpr hm.ne_left.symm
  have pb : ⟪n, B -ᵥ E⟫ = dist E M * dist E B := by
    have p : ⟪n, M -ᵥ E⟫ = dist E M ^ 2 :=
      chord htan.mem_sphere (T.mem_circumsphere 2)
    obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hm.mem_image_Ioo
    rw [AffineMap.lineMap_vsub_left, real_inner_smul_right,
      dist_left_lineMap, Real.norm_of_nonneg hu.le] at p
    rw [dist_left_lineMap, Real.norm_of_nonneg hu.le]
    apply mul_left_cancel₀ hu.ne'
    linear_combination p
  have pa : ⟪n, A -ᵥ E⟫ = dist E M * -dist E A := by
    apply mul_left_cancel₀ hB.ne'
    rw [← real_inner_smul_right, balance hab, real_inner_smul_right, pb]
    ring
  have pc : ⟪n, C -ᵥ E⟫ = -dist E A * dist E B := by
    have p : ⟪n, D -ᵥ E⟫ = dist E D ^ 2 :=
      chord htan.mem_sphere (T.mem_circumsphere 0)
    have power := (Sphere.mul_dist_eq_abs_power hab.wbtw.mem_affineSpan ha hb).trans
      (Sphere.mul_dist_eq_abs_power hcd.wbtw.mem_affineSpan hc hd).symm
    apply mul_left_cancel₀ hD.ne'
    rw [← real_inner_smul_right, balance hcd, real_inner_smul_right, p]
    linear_combination dist E D * power
  have f := intercept hB.ne' pb pc (proj hf.1) hf.2
  have g := intercept (neg_ne_zero.mpr hA.ne') pa
    (show ⟪n, C -ᵥ E⟫ = dist E B * -dist E A by rw [pc, mul_comm]) (proj hg.1) hg.2
  have he : (dist E B - dist E M) • (G -ᵥ E) =
      (-dist E A - dist E M) • (F -ᵥ E) := by
    rw [f, g, balance hab]
  have hne : E ≠ F := by
    intro h
    have he' : E ∈ line[ℝ, B, C] := h.symm ▸ hf.2
    have hm' := hm.wbtw.mem_affineSpan
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne he' (left_mem_affineSpan_pair ℝ B C)
      hab.ne_right] at hm'
    have hd' := right_mem_affineSpan_pair ℝ C D
    rw [← affineSpan_pair_eq_of_right_mem_of_ne hcd.wbtw.mem_affineSpan hcd.ne_left,
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ B C)
        he' hcd.ne_left.symm] at hd'
    exact (affineIndependent_iff_not_collinear_set.mp ht)
      (collinear_triple_of_mem_affineSpan_pair hd' he' hm')
  have hmb := hm.wbtw.dist_add_dist
  have hlt : dist E M < dist E B := by linarith [dist_pos.mpr hm.ne_right]
  have ham := (hab.wbtw.trans_right_left hm.wbtw).dist_add_dist
  have hab' := hab.wbtw.dist_add_dist
  rw [dist_comm A E] at ham hab'
  have he' := congrArg norm he
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [dist_nonneg (x := M) (y := B)]),
    Real.norm_of_nonpos (by linarith), ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
    dist_comm G, dist_comm F] at he'
  rw [answer, ← ht', ← ham, ← hab']
  have hF := dist_pos.mpr hne
  rw [one_sub_div (by positivity), div_div_div_cancel_right₀ (by positivity),
    add_sub_add_left_eq_sub, div_eq_div_iff hF.ne' (sub_pos.mpr hlt).ne']
  linarith

end Imo1990P1
