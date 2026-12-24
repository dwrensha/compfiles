/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Angle.Incenter
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2006, Problem 1

Let I be the incenter of triangle ABC and let P be an interior point with
∠PBA + ∠PCA = ∠PBC + ∠PCB. Prove that AP ≥ AI, with equality exactly when P = I.
-/

namespace Imo2006P1

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped NNReal Real

snip begin

variable {A B C X : Pt}

/-- An interior point splits the angles at B and C. -/
lemma split_angles (ht : AffineIndependent ℝ ![A, B, C])
    (hx : X ∈ (⟨_, ht⟩ : Triangle ℝ Pt).interior) :
    ∠ A B C = ∠ A B X + ∠ X B C ∧ ∠ A C B = ∠ A C X + ∠ X C B := by
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have hb : X ≠ B := fun h ↦ t.point_notMem_interior 1 (by subst X; exact hx)
  have hc : X ≠ C := fun h ↦ t.point_notMem_interior 2 (by subst X; exact hx)
  obtain ⟨w, hw, hw', he⟩ := hx
  have hv (Y : Pt) : X -ᵥ Y = w 0 • (A -ᵥ Y) + w 1 • (B -ᵥ Y) + w 2 • (C -ᵥ Y) := by
    rw [← he, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw Y,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    rfl
  constructor
  · rw [angle, angle, angle, InnerProductGeometry.angle_eq_angle_add_angle_iff
      (vsub_ne_zero.mpr hb)]
    right
    rw [Submodule.mem_span_pair]
    refine ⟨⟨w 0, (hw' 0).1.le⟩, ⟨w 2, (hw' 2).1.le⟩, ?_⟩
    rw [hv, vsub_self, smul_zero, add_zero]
    rfl
  · rw [angle, angle, angle, InnerProductGeometry.angle_eq_angle_add_angle_iff
      (vsub_ne_zero.mpr hc)]
    right
    rw [Submodule.mem_span_pair]
    refine ⟨⟨w 0, (hw' 0).1.le⟩, ⟨w 1, (hw' 1).1.le⟩, ?_⟩
    rw [hv, vsub_self, smul_zero, add_zero]
    rfl

/-- Interior points lie strictly on the A side of BC. -/
lemma side (ht : AffineIndependent ℝ ![A, B, C])
    (hx : X ∈ (⟨_, ht⟩ : Triangle ℝ Pt).interior) : line[ℝ, B, C].SSameSide A X := by
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have he : line[ℝ, B, C] = affineSpan ℝ (Set.range (t.faceOpposite 0).points) := by
    have h0 : ({0}ᶜ : Set (Fin 3)) = {1, 2} := by ext i; fin_cases i <;> simp
    simp [Simplex.range_faceOpposite_points, h0, Set.image_insert_eq, t]
  obtain ⟨w, hw, hw', rfl⟩ := hx
  rw [he]
  exact (t.sSameSide_affineSpan_faceOpposite_point_left_iff hw).mpr (hw' 0).1

/-- When I is between A and S, I is the unique closest point to A
on the circle centred at S through I. -/
lemma closest {I S : Pt} (hi : Sbtw ℝ A I S) (hx : dist X S = dist I S) :
    dist A X ≥ dist A I ∧ (dist A X = dist A I ↔ X = I) := by
  have he := hi.wbtw.dist_add_dist
  refine ⟨by linarith [dist_triangle A X S], ?_, by rintro rfl; rfl⟩
  intro h
  let r := dist A I / dist A S
  have hr : dist A I = r * dist A S :=
    (div_mul_cancel₀ _ (dist_ne_zero.mpr hi.left_ne_right)).symm
  have hr' : dist I S = (1 - r) * dist A S := by linarith
  exact (eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (h.trans hr) (hx.trans hr')).trans
    (eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hr hr').symm

snip end

problem imo2006_p1 [Fact (finrank ℝ V = 2)] (A B C I P : Pt)
    (ht : AffineIndependent ℝ ![A, B, C])
    (hi : I = (⟨_, ht⟩ : Triangle ℝ Pt).incenter)
    (hx : P ∈ (⟨_, ht⟩ : Triangle ℝ Pt).interior)
    (h : ∠ P B A + ∠ P C A = ∠ P B C + ∠ P C B) :
    dist A P ≥ dist A I ∧ (dist A P = dist A I ↔ P = I) := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let : Oriented ℝ V (Fin 2) := ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have hi' : I ∈ t.interior := hi.symm ▸ t.incenter_mem_interior
  have hbc : C ≠ B := ht.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  -- P and I see BC under equal angles and from the same side.
  have he : ∠ B I C = ∠ B P C := by
    obtain ⟨xb, xc⟩ := split_angles ht hx
    have ib : ∠ A B I = ∠ A B C / 2 := by
      rw [hi]
      exact t.angle_incenter_eq_angle_div_two (i₁ := 1) (i₂ := 0) (i₃ := 2)
        (by decide) (by decide) (by decide)
    have ic : ∠ A C I = ∠ A C B / 2 := by
      rw [hi]
      exact t.angle_incenter_eq_angle_div_two (i₁ := 2) (i₂ := 0) (i₃ := 1)
        (by decide) (by decide) (by decide)
    obtain ⟨ib', ic'⟩ := split_angles ht hi'
    have xi := angle_add_angle_add_angle_eq_pi P hbc
    have ii := angle_add_angle_add_angle_eq_pi I hbc
    rw [angle_comm B C P, angle_comm C P B] at xi
    rw [angle_comm B C I, angle_comm C I B] at ii
    rw [angle_comm P B A, angle_comm P C A] at h
    linarith
  have si := side ht hi'
  have sx := side ht hx
  have ho := oangle_eq_of_angle_eq_of_sign_eq he ((sx.symm.trans si).oangle_sign_eq
    (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C))
  have hn : ¬Collinear ℝ ({B, I, C} : Set Pt) := fun hc ↦ si.right_notMem
    (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbc.symm)
  obtain ⟨O, r, hor⟩ := cospherical_of_two_zsmul_oangle_eq_of_not_collinear
    (congrArg ((2 : ℤ) • ·) ho) hn
  -- The centre of BIC is the second intersection S of AI with the circumcircle.
  let S := t.southPole 0
  have hb : dist S B = dist S I := by
    rw [hi]
    exact t.dist_southPole_point_eq_dist_southPole_incenter (by decide : (0 : Fin 3) ≠ 1)
  have hc : dist S C = dist S I := by
    rw [hi]
    exact t.dist_southPole_point_eq_dist_southPole_incenter (by decide : (0 : Fin 3) ≠ 2)
  have hos : O = S := by
    by_contra hne
    have hmem : I ∉ line[ℝ, B, C] := si.right_notMem
    have h₁ : I ≠ B := fun e ↦ hmem (e ▸ left_mem_affineSpan_pair ℝ B C)
    have h₂ : I ≠ C := fun e ↦ hmem (e ▸ right_mem_affineSpan_pair ℝ B C)
    exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Fact.out hne hbc.symm
      (hor B (by simp)) (hor C (by simp)) (hor I (by simp))
      ((dist_comm B S).trans hb) ((dist_comm C S).trans hc) (dist_comm I S)).elim h₁ h₂
  have hs : Sbtw ℝ A I S := by
    rw [hi]
    exact Sphere.sbtw_secondInter (t.mem_circumsphere 0)
      (t.dist_lt_of_mem_interior_of_strictConvexSpace t.incenter_mem_interior
        fun i ↦ (t.dist_circumcenter_eq_circumradius i).le)
  apply closest hs
  rw [← hos, hor P (by simp), hor I (by simp)]

end Imo2006P1
