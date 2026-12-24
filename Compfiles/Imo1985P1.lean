/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1985, Problem 1

A circle centered on side AB of a cyclic quadrilateral ABCD touches the
other three sides. Prove that AD + BC = AB.
-/

namespace Imo1985P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- The side UV is tangent at X, including the requirement that the point
of contact lies on the segment. -/
def Touches (s : Sphere Pt) (U V X : Pt) : Prop :=
  s.IsTangentAt X line[ℝ, U, V] ∧ Wbtw ℝ U X V

snip begin

variable {s : Sphere Pt} {A B C D X Y Z : Pt}

lemma Touches.symm (h : Touches s A B X) : Touches s B A X :=
  ⟨by rw [Set.pair_comm]; exact h.1, h.2.symm⟩

lemma Touches.cos (h : Touches s A B X) (hab : A ≠ B) :
    Real.cos (∠ B A s.center) * dist A s.center = dist A X := by
  have ha := h.1.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ A B)
  have hb := h.1.dist_sq_eq_of_mem (right_mem_affineSpan_pair ℝ A B)
  rw [dist_comm B X] at hb
  have hc := law_cos B A s.center
  rw [dist_comm B A, dist_comm s.center A, ← h.2.dist_add_dist] at hc
  apply mul_left_cancel₀ (dist_ne_zero.mpr hab)
  rw [← h.2.dist_add_dist]
  linear_combination (hc + ha - hb) / 2

lemma Touches.pos (h : Touches s A B X) (hr : 0 < s.radius) : 0 < dist A s.center := by
  have ha := h.1.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ A B)
  nlinarith [dist_nonneg (x := A) (y := s.center), sq_nonneg (dist A X)]

lemma double_cos {a b : Real.Angle} (h : a.cos = b.cos) (hne : (a + b).cos ≠ 1) :
    (a + b).cos = 2 * a.cos ^ 2 - 1 := by
  rw [Real.Angle.cos_add, ← h] at hne ⊢
  have ha := Real.Angle.cos_sq_add_sin_sq a
  have hb := Real.Angle.cos_sq_add_sin_sq b
  rw [← h] at hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show a.sin ^ 2 = b.sin ^ 2 by linarith) with he | he
  · rw [← he]
    linarith
  · rw [he] at hne
    exact (hne (by linarith)).elim

lemma lengths {a u y r c : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (h₁ : a ^ 2 = r ^ 2 + u ^ 2) (h₂ : c * a = u)
    (h₃ : (1 - c) * (r ^ 2 + y ^ 2) = 2 * y ^ 2) : u + y = a := by
  have h : y ^ 2 = (a - u) ^ 2 := by
    apply mul_left_cancel₀ (show a + u ≠ 0 by positivity)
    linear_combination -a * h₃ - (r^2 + y^2) * h₂ - (a-u) * h₁
  have hau : 0 ≤ a - u := by nlinarith
  linarith [(sq_eq_sq₀ hy hau).mp h]

/-- The tangents from C have length AO − AX. Use the supplementary
angles at A and C, and the fact that CO bisects the angle at C. -/
lemma opposite [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
    (hr : 0 < s.radius) (hcyc : Cospherical ({B, A, C, D} : Set Pt))
    (hside : line[ℝ, B, D].SOppSide A C) (hbd : B ≠ D)
    (ho : Wbtw ℝ A s.center B)
    (hx : Touches s A D X) (hy : Touches s C B Y) (hz : Touches s C D Z) :
    dist A X + dist C Y = dist A s.center := by
  have hba : B ≠ A := fun h ↦ hside.left_notMem (h ▸ left_mem_affineSpan_pair ℝ B D)
  have hda : D ≠ A := fun h ↦ hside.left_notMem (h ▸ right_mem_affineSpan_pair ℝ B D)
  have hbc : B ≠ C := fun h ↦ hside.right_notMem (h ▸ left_mem_affineSpan_pair ℝ B D)
  have hdc : D ≠ C := fun h ↦ hside.right_notMem (h ▸ right_mem_affineSpan_pair ℝ B D)
  have hnc : ¬ Collinear ℝ ({B,C,D} : Set Pt) :=
    fun h ↦ hside.right_notMem (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbd)
  have hsu : Real.cos (∠ B A D) = -Real.cos (∠ B C D) := by
    have he := hcyc.two_zsmul_oangle_eq hba.symm hda.symm hbc.symm hdc.symm
    have hs := hside.symm.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ B D)
      (right_mem_affineSpan_pair ℝ B D)
    rw [← cos_oangle_eq_cos_angle hba hda, ← cos_oangle_eq_cos_angle hbc hdc,
      Real.Angle.eq_add_pi_of_two_zsmul_eq_of_sign_eq_neg _ _ he hs
        (oangle_sign_eq_zero_iff_collinear.not.mpr hnc), Real.Angle.cos_add_pi]
  have hco := hy.pos hr
  have hoc := (dist_ne_zero.mp hco.ne').symm
  have he := hy.1.dist_eq_of_mem_of_mem hz.1 (left_mem_affineSpan_pair ℝ C B)
    (left_mem_affineSpan_pair ℝ C D)
  have half : Real.Angle.cos (∡ B C s.center) = Real.Angle.cos (∡ s.center C D) := by
    rw [cos_oangle_eq_cos_angle hbc hoc, cos_oangle_eq_cos_angle hoc hdc,
      angle_comm s.center]
    exact mul_right_cancel₀ hco.ne' ((hy.cos hbc.symm).trans (he.trans (hz.cos hdc.symm).symm))
  have hdouble := double_cos half (by
    rw [oangle_add hbc hoc hdc, cos_oangle_eq_cos_angle hbc hdc, ne_eq,
      cos_eq_one_iff_angle_eq_zero]
    exact angle_ne_zero_of_not_collinear hnc)
  rw [oangle_add hbc hoc hdc, cos_oangle_eq_cos_angle hbc hdc, cos_oangle_eq_cos_angle hbc hoc]
    at hdouble
  apply lengths (hx.pos hr) dist_nonneg dist_nonneg
    (hx.1.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ A D)) (hx.cos hda.symm)
  rw [ho.angle_eq_right D (dist_ne_zero.mp (hx.pos hr).ne').symm, angle_comm D, hsu,
    hdouble, ← hy.1.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ C B), ← hy.cos hbc.symm]
  ring

snip end

problem imo1985_p1 [Fact (finrank ℝ V = 2)] (A B C D : Pt)
    (h : Concyclic ({A,B,C,D} : Set Pt))
    (hac : line[ℝ, A, C].SOppSide B D) (hbd : line[ℝ, B, D].SOppSide A C)
    (s : Sphere Pt) (hr : 0 < s.radius) (ho : Wbtw ℝ A s.center B)
    (X Y Z : Pt) (hx : Touches s A D X) (hy : Touches s B C Y) (hz : Touches s C D Z) :
    dist A D + dist B C = dist A B := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let : Module.Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  obtain ⟨_, _, h₁⟩ := hac.exists_sbtw
  obtain ⟨_, _, h₂⟩ := hbd.exists_sbtw
  have h₁ := opposite hr (show Cospherical ({B,A,C,D} : Set Pt) by
    rw [Set.insert_comm]; exact h.1) hbd h₁.left_ne_right ho hx hy.symm hz
  have h₂ := opposite hr (show Cospherical ({A,B,D,C} : Set Pt) by
    rw [Set.pair_comm]; exact h.1) hac h₂.left_ne_right ho.symm hy hx.symm hz.symm
  rw [← hx.2.dist_add_dist, ← hy.2.dist_add_dist, ← ho.dist_add_dist,
    dist_comm X D, dist_comm Y C, dist_comm s.center B]
  linarith

end Imo1985P1
