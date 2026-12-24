/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2020, Problem 1

Let P be inside the convex quadrilateral ABCD. Given
∠PAD : ∠PBA : ∠DPA = 1 : 2 : 3 = ∠CBP : ∠BAP : ∠BPC,
show that the internal bisectors of ∠ADP and ∠PCB meet on
the perpendicular bisector of AB.
-/

namespace Imo2020P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open AffineSubspace

/-- Both remaining vertices and P are strictly inside each supporting line. -/
def Inside (A B C D P : Pt) : Prop :=
  line[ℝ, A, B].SSameSide P C ∧ line[ℝ, A, B].SSameSide P D ∧
  line[ℝ, B, C].SSameSide P D ∧ line[ℝ, B, C].SSameSide P A ∧
  line[ℝ, C, D].SSameSide P A ∧ line[ℝ, C, D].SSameSide P B ∧
  line[ℝ, D, A].SSameSide P B ∧ line[ℝ, D, A].SSameSide P C

snip begin

-- We use the circumcenter of ABP, as in https://eulersolve.org/imo/2020/1/.

-- If the angles at A and P in OADP are supplementary and OA = OP,
-- the cosine rule gives OD² = OA² + AD · PD and then the bisector.
lemma bisect {A O D P : Pt} (he : dist O A = dist O P)
    (ha : A ≠ D) (hp : P ≠ D) (ho : O ≠ D)
    (hc : Real.cos (∠ O A D) = -Real.cos (∠ D P O)) :
    ∠ A D O = ∠ O D P := by
  have h₁ := law_cos O A D
  have h₂ := law_cos D P O
  rw [he, hc, dist_comm D A] at h₁
  rw [dist_comm D O, dist_comm D P] at h₂
  have h₃ : dist O D ^ 2 = dist O P ^ 2 + dist A D * dist P D := by
    apply mul_left_cancel₀ (add_pos (dist_pos.mpr ha) (dist_pos.mpr hp)).ne'
    linear_combination dist P D * h₁ + dist A D * h₂
  have h₄ := law_cos A D O
  rw [dist_comm A O, he] at h₄
  apply Real.injOn_cos ⟨angle_nonneg .., angle_le_pi ..⟩ ⟨angle_nonneg .., angle_le_pi ..⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (dist_ne_zero.mpr ha))
    (dist_ne_zero.mpr hp)) (dist_ne_zero.mpr ho))
  linear_combination dist P D * h₄ - dist A D * law_cos O D P + (dist P D - dist A D) * h₃

section

variable [Fact (finrank ℝ V = 2)] [ho : Oriented ℝ V (Fin 2)]
open scoped EuclideanGeometry

include ho in
lemma half {A B D P : Pt} {s : Sphere Pt}
    (hA : A ∈ s) (hB : B ∈ s) (hP : P ∈ s)
    (ha : line[ℝ, D, A].SSameSide P B) (hb : line[ℝ, A, B].SSameSide P D)
    (h₁ : ∠ P B A = 2 * ∠ P A D) (h₂ : ∠ D P A = 3 * ∠ P A D) :
    s.center ≠ D ∧ ∠ A D s.center = ∠ s.center D P := by
  have hDA : D ≠ A := fun e ↦ hb.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hBA : B ≠ A := fun e ↦ ha.right_notMem (e ▸ right_mem_affineSpan_pair _ _ _)
  have hBP : B ≠ P := fun e ↦ hb.left_notMem (e ▸ right_mem_affineSpan_pair _ _ _)
  have hAP : A ≠ P := fun e ↦ ha.left_notMem (e ▸ right_mem_affineSpan_pair _ _ _)
  have hDP : D ≠ P := fun e ↦ ha.left_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hOA := (Sphere.ne_center_of_mem_of_mem_of_ne hA hP hAP).symm
  have hOP := (Sphere.ne_center_of_mem_of_mem_of_ne hP hA hAP.symm).symm
  have hn : ¬ Collinear ℝ ({D,P,A} : Set Pt) := fun h ↦ ha.left_notMem
    (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hDA)
  have he := (mem_sphere'.mp hA).trans (mem_sphere'.mp hP).symm
  have hOD : s.center ≠ D := by
    intro e
    rw [e] at he
    have hi := angle_eq_angle_of_dist_eq he
    rw [angle_comm D A P] at hi
    linarith [angle_pos_of_not_collinear hn]
  refine ⟨hOD, bisect he hDA.symm hDP.symm hOD ?_⟩
  have hs : (∡ D P A).sign = (∡ P B A).sign := by
    rw [oangle_rotate_sign A P B,
      ← ha.oangle_sign_eq (left_mem_affineSpan_pair ℝ D A) (right_mem_affineSpan_pair ℝ D A),
      ← hb.oangle_sign_eq (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B)]
    exact oangle_rotate_sign A D B
  have ht : ∡ P A D + ∡ D P A = (2 : ℤ) • ∡ P B A := by
    have hsign : ∀ z : SignType, z ≠ 0 → z = 1 ∨ z = -1 := by decide
    rw [two_zsmul]
    rcases hsign _ (mt oangle_sign_eq_zero_iff_collinear.mp hn) with h | h
    · rw [oangle_eq_angle_of_sign_eq_one h, oangle_eq_angle_of_sign_eq_one (hs.symm.trans h),
        oangle_eq_angle_of_sign_eq_one ((oangle_rotate_sign D P A).trans h),
        ← Real.Angle.coe_add, ← Real.Angle.coe_add]
      congr 1
      linarith
    rw [oangle_eq_neg_angle_of_sign_eq_neg_one h,
      oangle_eq_neg_angle_of_sign_eq_neg_one (hs.symm.trans h),
      oangle_eq_neg_angle_of_sign_eq_neg_one ((oangle_rotate_sign D P A).trans h),
      ← neg_add, ← neg_add, ← Real.Angle.coe_add, ← Real.Angle.coe_add]
    congr 2
    linarith
  have hm := Sphere.two_zsmul_oangle_center_add_two_zsmul_oangle_eq_pi hP hB hA hBP hBA hAP.symm
  have eq : ∡ s.center A D + ∡ D P s.center = π := by
    rw [← oangle_add hOA hAP.symm hDA, ← oangle_add hDP hAP hOP,
      oangle_eq_oangle_of_dist_eq he, ← hm, ← ht, two_zsmul]
    abel
  rw [← cos_oangle_eq_cos_angle hOA hDA, ← cos_oangle_eq_cos_angle hDP hOP,
    eq_sub_of_add_eq eq, ← Real.Angle.cos_neg, neg_sub, Real.Angle.cos_sub_pi]

end

snip end

problem imo2020_p1 [Fact (finrank ℝ V = 2)] (A B C D P : Pt) (h : Inside A B C D P)
    (h₁ : ∠ P B A = 2 * ∠ P A D) (h₂ : ∠ D P A = 3 * ∠ P A D)
    (h₃ : ∠ B A P = 2 * ∠ C B P) (h₄ : ∠ B P C = 3 * ∠ C B P) :
    ∃ O : Pt, O ∈ perpBisector A B ∧ O ≠ D ∧ O ≠ C ∧
      ∠ A D O = ∠ O D P ∧ ∠ P C O = ∠ O C B := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let _ : Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  obtain ⟨hC, hD, _, hA, _, _, hB, _⟩ := h
  have hab : A ≠ B := fun e ↦ hA.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hn : ¬ Collinear ℝ ({A,P,B} : Set Pt) := fun k ↦ hC.left_notMem
    (k.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  let t : Triangle ℝ Pt := ⟨![A,P,B], affineIndependent_iff_not_collinear_set.mpr hn⟩
  have ha : A ∈ t.circumsphere := t.mem_circumsphere 0
  have hp : P ∈ t.circumsphere := t.mem_circumsphere 1
  have hb : B ∈ t.circumsphere := t.mem_circumsphere 2
  obtain ⟨hd, h₅⟩ := half ha hb hp hB hD h₁ h₂
  rw [affineSpan_pair_comm] at hA hC
  rw [angle_comm B A P, angle_comm C B P] at h₃
  rw [angle_comm B P C, angle_comm C B P] at h₄
  obtain ⟨hc, h₆⟩ := half hb ha hp hA hC h₃ h₄
  refine ⟨_, mem_perpBisector_iff_dist_eq.mpr
    ((mem_sphere'.mp ha).trans (mem_sphere'.mp hb).symm), hd, hc, h₅, ?_⟩
  rw [angle_comm, ← h₆, angle_comm]

end Imo2020P1
