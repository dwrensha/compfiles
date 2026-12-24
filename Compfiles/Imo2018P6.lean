/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2018, Problem 6

A point X inside a convex quadrilateral ABCD satisfies ∠XAB = ∠XCD and
∠XBC = ∠XDA. Given AB · CD = BC · DA, prove ∠BXA + ∠DXC = 180°.
-/

namespace Imo2018P6

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Both remaining vertices and P are strictly inside each supporting line. -/
def Inside (A B C D P : Pt) : Prop :=
  line[ℝ, A, B].SSameSide P C ∧ line[ℝ, A, B].SSameSide P D ∧
  line[ℝ, B, C].SSameSide P D ∧ line[ℝ, B, C].SSameSide P A ∧
  line[ℝ, C, D].SSameSide P A ∧ line[ℝ, C, D].SSameSide P B ∧
  line[ℝ, D, A].SSameSide P B ∧ line[ℝ, D, A].SSameSide P C

snip begin

-- We follow the sine-product argument at https://eulersolve.org/imo/2018/6/.

section

variable [Fact (finrank ℝ V = 2)] [ho : Oriented ℝ V (Fin 2)]
open scoped EuclideanGeometry

lemma next_sign {A B C X : Pt}
    (ha : line[ℝ, A, B].SSameSide X C) (hb : line[ℝ, B, C].SSameSide X A) :
    (∡ A X B).sign = (∡ B X C).sign := by
  rw [← ha.oangle_sign_eq (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B),
    ← hb.oangle_sign_eq (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)]
  exact oangle_rotate_sign B A C

include ho in
lemma around {A B C D X : Pt} (h : Inside A B C D X)
    (ha : A ≠ X) (hb : B ≠ X) (hc : C ≠ X) (hd : D ≠ X)
    (hn : ¬ Collinear ℝ ({A, X, B} : Set Pt)) :
    ((∠ A X B + ∠ B X C + ∠ C X D + ∠ D X A : ℝ) : Real.Angle) = 0 := by
  obtain ⟨h₁, _, h₃, h₄, h₅, h₆, _, h₈⟩ := h
  have h₂ := next_sign h₁ h₄
  have h₇ := h₂.trans (next_sign h₃ h₆)
  have h₉ := h₇.trans (next_sign h₅ h₈)
  have he : ∡ A X B + ∡ B X C + ∡ C X D + ∡ D X A = 0 := by
    rw [oangle_add ha hb hc, oangle_add ha hc hd, oangle_add_oangle_rev]
  have hsign : ∀ z : SignType, z ≠ 0 → z = 1 ∨ z = -1 := by decide
  rw [Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_add]
  rcases hsign _ (mt oangle_sign_eq_zero_iff_collinear.mp hn) with h | h
  · rw [← oangle_eq_angle_of_sign_eq_one h, ← oangle_eq_angle_of_sign_eq_one (h₂.symm.trans h),
      ← oangle_eq_angle_of_sign_eq_one (h₇.symm.trans h),
      ← oangle_eq_angle_of_sign_eq_one (h₉.symm.trans h)]
    exact he
  rw [oangle_eq_neg_angle_of_sign_eq_neg_one h,
    oangle_eq_neg_angle_of_sign_eq_neg_one (h₂.symm.trans h),
    oangle_eq_neg_angle_of_sign_eq_neg_one (h₇.symm.trans h),
    oangle_eq_neg_angle_of_sign_eq_neg_one (h₉.symm.trans h)] at he
  simpa only [← neg_add, neg_eq_zero] using he

end

open Real

lemma turn {u v w z : ℝ} (hu : u ∈ Set.Ioo 0 π) (hv : v ∈ Set.Ioo 0 π)
    (hw : w ∈ Set.Ioo 0 π) (hz : z ∈ Set.Ioo 0 π)
    (he : ((u+v+w+z : ℝ) : Real.Angle) = 0) : u+v+w+z = 2*π := by
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp he
  rw [zsmul_eq_mul] at hn
  have h₁ : (0:ℝ) < n := pos_of_mul_pos_left (by rw [hn]; linarith [hu.1,hv.1,hw.1,hz.1])
    (by positivity : 0 ≤ 2*π)
  have h₂ : (n:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
    rw [hn]
    linarith [hu.2,hv.2,hw.2,hz.2]
  norm_cast at h₁ h₂
  rw [show n = 1 by omega, Int.cast_one, one_mul] at hn
  exact hn.symm

lemma triangle {A B X : Pt} (hab : A ≠ B) (hx : X ∉ line[ℝ, A, B]) :
    ∠ A X B ∈ Set.Ioo 0 π ∧ 0 < ∠ X A B ∧ ∠ X A B + ∠ A X B < π ∧
    sin (∠ A X B) * dist X A = sin (∠ X A B + ∠ A X B) * dist A B ∧
    sin (∠ A X B) * dist X B = sin (∠ X A B) * dist A B := by
  have hn : ¬ Collinear ℝ ({A, X, B} : Set Pt) := fun h ↦ hx
    (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  have hn' : ¬ Collinear ℝ ({X, A, B} : Set Pt) := by rwa [Set.insert_comm]
  have hn'' : ¬ Collinear ℝ ({A, B, X} : Set Pt) := by rwa [Set.pair_comm]
  have he := angle_add_angle_add_angle_eq_pi X hab.symm
  rw [angle_comm B X A] at he
  refine ⟨⟨angle_pos_of_not_collinear hn, angle_lt_pi_of_not_collinear hn⟩,
    angle_pos_of_not_collinear hn', by linarith [angle_pos_of_not_collinear hn''], ?_, ?_⟩
  · rw [show ∠ X A B + ∠ A X B = π - ∠ A B X by linarith, sin_pi_sub,
      ← angle_comm B X A, law_sin B X A]
  rw [law_sin A X B, angle_comm B A X, dist_comm B]

lemma pair {a u w b v z A B C D X Y : ℝ}
    (hne : A * C ≠ 0) (he : A * C = B * D)
    (hu : sin u * X = sin (a+u) * A) (hw : sin w * Y = sin (a+w) * C)
    (hv : sin v * Y = sin b * B) (hz : sin z * X = sin b * D) :
    (sin u*sin w) * sin b ^ 2 = (sin v*sin z) * (sin (a+u) * sin (a+w)) := by
  apply mul_right_cancel₀ hne
  calc
    _ = sin u*sin w * ((sin b * B) * (sin b * D)) := by rw [mul_assoc _ _ (A*C), he]; ring
    _ = _ := by
      rw [← hv, ← hz, show sin v*sin z * (sin (a+u) * sin (a+w)) * (A*C) =
        sin v*sin z * ((sin (a+u)*A)*(sin (a+w)*C)) by ring, ← hu, ← hw]
      ring

lemma trig {a b u v w z : ℝ}
    (hu : u ∈ Set.Ioo 0 π) (hv : v ∈ Set.Ioo 0 π) (hw : w ∈ Set.Ioo 0 π) (hz : z ∈ Set.Ioo 0 π)
    (ha : 0 < a) (hb : 0 < b) (hau : a + u < π) (haw : a + w < π)
    (hbv : b + v < π) (hbz : b + z < π) (he : u+v+w+z = 2*π)
    (h₁ : (sin u*sin w) * sin b ^ 2 = (sin v*sin z) * (sin (a+u) * sin (a+w)))
    (h₂ : (sin v*sin z) * sin a ^ 2 = (sin u*sin w) * (sin (b+v) * sin (b+z))) :
    u + w = π := by
  let s := (u+w)/2
  have hs : 0 < s := by unfold s; linarith [hu.1, hw.1]
  have hs' : s < π := by unfold s; linarith [hu.2, hw.2]
  have h₃ : 0 < sin (s+a) := sin_pos_of_pos_of_lt_pi (by positivity) (by unfold s; linarith)
  have h₄ : 0 < sin (s-b) := sin_pos_of_pos_of_lt_pi (by unfold s; linarith) (by linarith)
  have ident (t x y : ℝ) :
      sin (t+x) * sin (t+y) = sin x * sin y + sin t * sin (t+x+y) := by
    simp only [sin_add, cos_add]
    linear_combination sin x * sin y * sin_sq_add_cos_sq t
  rw [ident, show a+u+w = a+2*s by unfold s; ring] at h₁
  rw [ident, show b+v+z = b-2*s+2*π by unfold s; linarith, sin_add_two_pi] at h₂
  have aeq : sin a + sin (a+2*s) = 2*sin (s+a)*cos s := by
    rw [sin_add_sin, show (a+(a+2*s))/2 = s+a by ring, show (a-(a+2*s))/2 = -s by ring, cos_neg]
  have beq : sin b + sin (b-2*s) = -2*sin (s-b)*cos s := by
    rw [sin_add_sin, show (b+(b-2*s))/2 = -(s-b) by ring, show (b-(b-2*s))/2 = s by ring, sin_neg]
    ring
  have h₅ : 2 * (sin u*sin w*sin b*sin (s-b) + sin v*sin z*sin a*sin (s+a)) * cos s = 0 := by
    linear_combination h₂ - h₁ - sin v*sin z*sin a * aeq + sin u*sin w*sin b * beq
  have pos {x : ℝ} (hx : x ∈ Set.Ioo 0 π) : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hp := mul_pos (mul_pos (mul_pos (pos hu) (pos hw)) (pos ⟨hb, by linarith [hv.1]⟩)) h₄
  have hq := mul_pos (mul_pos (mul_pos (pos hv) (pos hz)) (pos ⟨ha, by linarith [hu.1]⟩)) h₃
  have hc := (mul_eq_zero.mp h₅).resolve_left (mul_pos two_pos (add_pos hp hq)).ne'
  have he' := Real.injOn_cos ⟨hs.le, hs'.le⟩ (show π/2 ∈ Set.Icc 0 π from
    ⟨by positivity, by linarith [Real.pi_pos]⟩) (hc.trans Real.cos_pi_div_two.symm)
  unfold s at he'
  linarith

snip end

problem imo2018_p6 [Fact (finrank ℝ V = 2)] (A B C D X : Pt)
    (hx : Inside A B C D X) (he : dist A B * dist C D = dist B C * dist D A)
    (ha : ∠ X A B = ∠ X C D) (hb : ∠ X B C = ∠ X D A) :
    ∠ B X A + ∠ D X C = π := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let _ : Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hx
  have hab : A ≠ B := fun e ↦ h₄.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hbc : B ≠ C := fun e ↦ h₆.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hcd : C ≠ D := fun e ↦ h₈.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hda : D ≠ A := fun e ↦ h₂.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hax : A ≠ X := fun e ↦ h₁.left_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hbx : B ≠ X := fun e ↦ h₃.left_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hcx : C ≠ X := fun e ↦ h₅.left_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hdx : D ≠ X := fun e ↦ h₇.left_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hn : ¬ Collinear ℝ ({A, X, B} : Set Pt) := fun h ↦ h₁.left_notMem
    (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  have hs := around ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ hax hbx hcx hdx hn
  obtain ⟨hu, hα, hau, lu, ru⟩ := triangle hab h₁.left_notMem
  obtain ⟨hv, hβ, hbv, lv, rv⟩ := triangle hbc h₃.left_notMem
  obtain ⟨hw, _, haw, lw, rw'⟩ := triangle hcd h₅.left_notMem
  obtain ⟨hz, _, hbz, lz, rz⟩ := triangle hda h₇.left_notMem
  rw [← ha] at haw lw rw'
  rw [← hb] at hbz lz rz
  have hp := mul_ne_zero (dist_ne_zero.mpr hab) (dist_ne_zero.mpr hcd)
  have hq := mul_ne_zero (dist_ne_zero.mpr hbc) (dist_ne_zero.mpr hda)
  have hrel := pair hq (he.symm.trans (mul_comm _ _)) lv lz rw' ru
  rw [mul_comm (Real.sin (∠ C X D)) (Real.sin (∠ A X B))] at hrel
  rw [angle_comm B X A, angle_comm D X C]
  exact trig hu hv hw hz hα hβ hau haw hbv hbz (turn hu hv hw hz hs)
    (pair hp he lu lw rv rz) hrel

end Imo2018P6
