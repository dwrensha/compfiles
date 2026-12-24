/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1985, Problem 5

A circle centred at O passes through A and C of triangle ABC and cuts
AB and BC again at K and N respectively. The circumcircles of ABC and
KBN meet at B and M. Prove that ∠OMB is a right angle.

We use K consistently for the point called K and later E in the English paper.
The angle presupposes O ≠ M. The perpendicularity identity also holds when O = M.
-/

namespace Imo1985P5

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

open scoped Real RealInnerProductSpace

snip begin

/-- The circumcenter projects onto the midpoint of each chord. -/
lemma chord {O B A : P} (h : dist B O = dist A O) :
    2 * ⟪O -ᵥ B, A -ᵥ B⟫ = ‖A -ᵥ B‖ ^ 2 := by
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← neg_vsub_eq_vsub_rev O B,
    norm_neg, ← vsub_sub_vsub_cancel_right A O B] at h
  have he := congrArg (· ^ 2) h
  rw [norm_sub_sq_real, real_inner_comm] at he
  linarith

/-- On BA the projections of the two circumcenters U and V add up to
the projection of O, since BK + BA is twice the distance to the midpoint of AK. -/
lemma along_side {B A K O U V' : P} (hk : Sbtw ℝ B K A)
    (ho : dist A O = dist K O) (hu : dist B U = dist A U) (hv : dist B V' = dist K V') :
    ⟪(O -ᵥ B) - (U -ᵥ B) - (V' -ᵥ B), A -ᵥ B⟫ = 0 := by
  obtain ⟨r, hr, rfl⟩ := hk.wbtw
  have hr0 : r ≠ 0 := by rintro rfl; simpa using hk.ne_left
  have hr1 : 1 - r ≠ 0 := sub_ne_zero.mpr (by rintro e; simp [← e] at hk)
  have he := chord hv
  rw [AffineMap.lineMap_vsub_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at he
  have hv' : 2 * ⟪V' -ᵥ B, A -ᵥ B⟫ = r * ‖A -ᵥ B‖ ^ 2 := by
    apply mul_left_cancel₀ hr0
    linear_combination he
  have h := chord ho
  rw [← vsub_sub_vsub_cancel_right O A B, AffineMap.lineMap_vsub_right,
    ← neg_vsub_eq_vsub_rev A B, real_inner_smul_right, inner_neg_right,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, norm_neg, mul_pow,
    Real.norm_eq_abs, sq_abs] at h
  rw [inner_sub_left, inner_sub_left]
  apply mul_left_cancel₀ hr1
  linear_combination -h / 2 - (1-r) / 2 * (chord hu) - (1-r) / 2 * hv'

snip end

problem imo1985_p5 [Fact (finrank ℝ V = 2)] (A B C K N O M : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) (hk : Sbtw ℝ A K B) (hn : Sbtw ℝ B N C)
    (hKBN : AffineIndependent ℝ ![K, B, N])
    (s : Sphere P) (hs : s.center = O)
    (ha : A ∈ s) (hc : C ∈ s) (hk' : K ∈ s) (hn' : N ∈ s)
    (hm : M ∈ (⟨_, hABC⟩ : Triangle ℝ P).circumsphere)
    (hm' : M ∈ (⟨_, hKBN⟩ : Triangle ℝ P).circumsphere) (_hmb : M ≠ B)
    (_hom : O ≠ M) :
    ∠ O M B = π / 2 := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let t : Triangle ℝ P := ⟨_, hABC⟩
  let u : Triangle ℝ P := ⟨_, hKBN⟩
  let U := t.circumcenter
  let W := u.circumcenter
  have ht (i j : Fin 3) : dist (t.points i) U = dist (t.points j) U :=
    (t.dist_circumcenter_eq_circumradius i).trans (t.dist_circumcenter_eq_circumradius j).symm
  have hu (i j : Fin 3) : dist (u.points i) W = dist (u.points j) W :=
    (u.dist_circumcenter_eq_circumradius i).trans (u.dist_circumcenter_eq_circumradius j).symm
  rw [mem_sphere, hs] at ha hc hk' hn'
  have h₁ := along_side hk.symm (ha.trans hk'.symm) (ht 1 0) (hu 1 0)
  have h₂ := along_side hn (hc.trans hn'.symm) (ht 1 2) (hu 1 2)
  -- M is an affine combination of A, B and C, so the identity holds along BM too.
  have h₃ : ⟪(O -ᵥ B) - (U -ᵥ B) - (W -ᵥ B), M -ᵥ B⟫ = 0 := by
    have hmem : M ∈ affineSpan ℝ (Set.range t.points) := by
      rw [t.affineSpan_eq_top Fact.out]
      exact AffineSubspace.mem_top ..
    obtain ⟨w, hw, hw'⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
    rw [hw', Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw B,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change ⟪_, w 0 • (A -ᵥ B) + w 1 • (B -ᵥ B) + w 2 • (C -ᵥ B)⟫ = 0
    simp only [vsub_self, smul_zero, add_zero, inner_add_right, real_inner_smul_right, h₁, h₂,
      mul_zero]
  have hU : dist B U = dist M U := (t.dist_circumcenter_eq_circumradius 1).trans
    (mem_sphere.mp hm).symm
  have hW : dist B W = dist M W := (u.dist_circumcenter_eq_circumradius 1).trans
    (mem_sphere.mp hm').symm
  rw [inner_sub_left, inner_sub_left] at h₃
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← vsub_sub_vsub_cancel_right O M B, ← neg_vsub_eq_vsub_rev M B,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith [chord hU, chord hW]

end Imo1985P5
