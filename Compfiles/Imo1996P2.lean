/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1996, Problem 2

A point P inside triangle ABC satisfies ∠APB − ∠ACB = ∠APC − ∠ABC.
Let D and E be the incenters of APB and APC, respectively. Prove that
AP, BD and CE concur.
-/

namespace Imo1996P2

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped NNReal Real

snip begin

variable {A B C X : Pt}

lemma split_angles (ht : AffineIndependent ℝ ![A, B, C])
    (hx : X ∈ (⟨_, ht⟩ : Triangle ℝ Pt).interior) :
    ∠ A B C = ∠ A B X + ∠ X B C ∧ ∠ B A C = ∠ B A X + ∠ X A C := by
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have hb : X ≠ B := fun h ↦ t.point_notMem_interior 1 (by subst X; exact hx)
  have ha : X ≠ A := fun h ↦ t.point_notMem_interior 0 (by subst X; exact hx)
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
      (vsub_ne_zero.mpr ha)]
    right
    rw [Submodule.mem_span_pair]
    refine ⟨⟨w 1, (hw' 1).1.le⟩, ⟨w 2, (hw' 2).1.le⟩, ?_⟩
    rw [hv, vsub_self, smul_zero, zero_add]
    rfl

/-- Resolve PB along and perpendicular to AP, then rotate the axes by θ. -/
lemma sine_difference {P : Pt} (hap : A ≠ P) (θ : ℝ) :
    dist P B * Real.sin (∠ A P B - θ) =
      dist A B * Real.sin (∠ P A B + θ) - dist A P * Real.sin θ := by
  have hs := law_sin P A B
  rw [angle_comm B, dist_comm B] at hs
  have hc : dist P B * Real.cos (∠ A P B) =
      dist A P - dist A B * Real.cos (∠ P A B) := by
    have h := law_cos P A B
    rw [dist_comm P A, dist_comm B A] at h
    have h' := law_cos A P B
    rw [dist_comm B P] at h'
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) (dist_ne_zero.mpr hap))
    linear_combination h + h'
  rw [Real.sin_sub, Real.sin_add]
  linear_combination -Real.cos θ * hs - Real.sin θ * hc

-- Adapted from Kimi K3's incenter_vsub in Imo2009P4.
lemma incenter_vsub {A P B : Pt} (h : AffineIndependent ℝ ![A, P, B]) :
    (⟨_, h⟩ : Affine.Triangle ℝ Pt).incenter -ᵥ B =
      (dist P B / (dist P B + dist A B + dist A P)) • (A -ᵥ B) +
        (dist A B / (dist P B + dist A B + dist A P)) • (P -ᵥ B) := by
  set t : Affine.Triangle ℝ Pt := ⟨_, h⟩
  have hf : ∀ i : Fin 3, (t.faceOpposite i).volume =
      dist (t.points (i.succAbove 0)) (t.points (i.succAbove 1)) := fun i ↦ by
    rw [Affine.Simplex.volume_eq_dist, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
      Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h0 : (t.faceOpposite 0).volume = dist P B := hf 0
  have h1 : (t.faceOpposite 1).volume = dist A B := hf 1
  have h2 : (t.faceOpposite 2).volume = dist A P := hf 2
  rw [Affine.Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      t.excenterExists_empty.sum_excenterWeights_eq_one B,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  have hsum : ∑ i, (t.faceOpposite i).volume = dist P B + dist A B + dist A P :=
    (Fin.sum_univ_three _).trans (by rw [h0, h1, h2])
  simp only [Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div,
    Affine.Simplex.excenterWeightsFace_empty, hsum, h0, h1, h2]
  change _ • (A -ᵥ B) + _ • (P -ᵥ B) + _ • (B -ᵥ B) = _
  rw [vsub_self, smul_zero, add_zero]

/-- The angle bisector at B meets AP in the ratio AB : PB. -/
lemma crossing {P : Pt} (h : AffineIndependent ℝ ![A, P, B]) :
    AffineMap.lineMap A P (dist A B / (dist P B + dist A B)) ∈
      line[ℝ, B, (⟨_, h⟩ : Triangle ℝ Pt).incenter] := by
  have hb : A ≠ B := h.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have := dist_pos.mpr hb
  let s := dist P B + dist A B
  let u := s + dist A P
  have hs : s ≠ 0 := by unfold s; positivity
  have hu : u ≠ 0 := by unfold u s; positivity
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨u / s, ?_⟩
  apply vsub_left_injective B
  dsimp only
  rw [AffineMap.lineMap_vsub_left, incenter_vsub, smul_add, smul_smul, smul_smul,
    ← vsub_add_vsub_cancel (AffineMap.lineMap A P _) A B, AffineMap.lineMap_vsub_left,
    ← vsub_sub_vsub_cancel_right P A B]
  have h₁ : u / s * (dist P B / u) = 1 - dist A B / s := by
    field_simp
    unfold s
    ring
  have h₂ : u / s * (dist A B / u) = dist A B / s := by field_simp
  change (u / s * (dist P B / u)) • _ + (u / s * (dist A B / u)) • _ =
    (dist A B / s) • _ + _
  rw [h₁, h₂]
  module

snip end

problem imo1996_p2 [Fact (finrank ℝ V = 2)] (A B C P D E : Pt)
    (ht : AffineIndependent ℝ ![A, B, C]) (hp : P ∈ (⟨_, ht⟩ : Triangle ℝ Pt).interior)
    (h : ∠ A P B - ∠ A C B = ∠ A P C - ∠ A B C)
    (hb : AffineIndependent ℝ ![A, P, B]) (hc : AffineIndependent ℝ ![A, P, C])
    (hd : D = (⟨_, hb⟩ : Triangle ℝ Pt).incenter)
    (he : E = (⟨_, hc⟩ : Triangle ℝ Pt).incenter) :
    (line[ℝ, A, P] ⊓ line[ℝ, B, D] ⊓ line[ℝ, C, E] : AffineSubspace ℝ Pt) ≠ ⊥ := by
  have hap : A ≠ P := hb.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hab : B ≠ A := ht.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hac : C ≠ A := ht.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  obtain ⟨hB, hA⟩ := split_angles ht hp
  have hsum := angle_add_angle_add_angle_eq_pi C hab
  rw [angle_comm B C A, angle_comm C A B] at hsum
  have hpos : 0 < Real.sin (∠ A P B - ∠ A C B) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hu := angle_add_angle_add_angle_eq_pi P hab
      rw [angle_comm B P A, angle_comm P A B] at hu
      have hx : 0 < ∠ P A C := by
        apply angle_pos_of_not_collinear
        rw [Set.insert_comm P A]
        exact affineIndependent_iff_not_collinear_set.mp hc
      linarith [angle_nonneg P B C]
    · have hx : 0 < ∠ A C B := by
        apply angle_pos_of_not_collinear
        rw [Set.pair_comm C B]
        exact affineIndependent_iff_not_collinear_set.mp ht
      linarith [angle_le_pi A P B]
  have hs := law_sin B C A
  rw [angle_comm B C A, dist_comm C A] at hs
  have hu := sine_difference (B := B) hap (∠ A C B)
  have hv := sine_difference (B := C) hap (∠ A B C)
  rw [angle_comm P A B, show ∠ B A P + ∠ A C B = π - (∠ P A C + ∠ A B C) by linarith,
    Real.sin_pi_sub] at hu
  rw [← h] at hv
  have hr : dist A B * dist P C = dist A C * dist P B := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination dist A B * hv - dist A C * hu + dist A P * hs
  have := dist_pos.mpr hab.symm
  have := dist_pos.mpr hac.symm
  have hr' : dist A B / (dist P B + dist A B) = dist A C / (dist P C + dist A C) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination hr
  subst D E
  apply (AffineSubspace.nonempty_iff_ne_bot _).mp
  exact ⟨_, ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, rfl⟩, crossing hb⟩,
    by rw [hr']; exact crossing hc⟩

end Imo1996P2
