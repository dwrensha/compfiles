/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Convex.Parallelepiped
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1967, Problem 1

In parallelogram ABCD let AB = a, AD = 1 and ∠BAD = α. Triangle ABD is acute.
Prove that the four closed unit disks centered at the vertices cover the
parallelogram if and only if a ≤ cos α + √3 sin α.
-/

namespace Imo1967P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

/-- If the circumradius is at most one, a weighted average of the three
squared distances to the vertices is at most one. -/
lemma cover {b d o p : V} (hb : 2 * ⟪o, b⟫ = ‖b‖^2) (hd : 2 * ⟪o, d⟫ = ‖d‖^2)
    (ho : ‖o‖^2 ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1)
    (hp : p = x • b + y • d) : ‖p‖ ≤ 1 ∨ ‖p - b‖ ≤ 1 ∨ ‖p - d‖ ≤ 1 := by
  have hp₁ : x * ⟪p, b⟫ + y * ⟪p, d⟫ = ‖p‖^2 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, ← hp,
      real_inner_self_eq_norm_sq]
  have hp₂ : 0 ≤ ‖o‖^2 - (x * ‖b‖^2 + y * ‖d‖^2) + ‖p‖^2 := by
    have he := norm_sub_sq_real o p
    rw [show ⟪o, p⟫ = x * ⟪o, b⟫ + y * ⟪o, d⟫ by
      rw [hp, inner_add_right, real_inner_smul_right, real_inner_smul_right]] at he
    linarith [congrArg (x * ·) hb, congrArg (y * ·) hd, sq_nonneg ‖o-p‖]
  by_contra! he
  obtain ⟨h₁,h₂,h₃⟩ := he
  have g₁ : 1 < ‖p‖^2 := by nlinarith
  have g₂ : 1 < ‖p-b‖^2 := by nlinarith
  have g₃ : 1 < ‖p-d‖^2 := by nlinarith
  rw [norm_sub_sq_real] at g₂ g₃
  have he' : 0 < (1-x-y)*(‖p‖^2-1) + x*(‖p-b‖^2-1) + y*(‖p-d‖^2-1) := by
    have a : 0 ≤ 1-x-y := by linarith
    have c : 0 < ‖p-b‖^2-1 := by rw [norm_sub_sq_real]; linarith
    have e : 0 < ‖p-d‖^2-1 := by rw [norm_sub_sq_real]; linarith
    have f := sub_pos.mpr g₁
    rcases lt_or_eq_of_le hx with hx | hx
    · positivity
    rcases lt_or_eq_of_le hy with hy | hy
    · positivity
    rw [← hx, ← hy]; simpa using f
  rw [norm_sub_sq_real, norm_sub_sq_real] at he'
  linarith

/-- Coordinates of the circumcenter of the triangle with vertices 0, b, d. -/
lemma center {b d : V} {a t : ℝ} (hb : ‖b‖ = a) (hd : ‖d‖ = 1)
    (he : ⟪b,d⟫ = t) (ht : 0 < t) (ht' : t < 1) (ht'' : t < a^2) :
    ∃ o ∈ parallelepiped ℝ ![b,d], 2 * ⟪o,b⟫ = ‖b‖^2 ∧ 2 * ⟪o,d⟫ = ‖d‖^2 ∧
      4*(a^2-t^2)*‖o‖^2 = a^2*(a^2+1-2*t) := by
  have h : 0 < 2*(a^2-t^2) := by nlinarith
  let x := (a^2-t) / (2*(a^2-t^2))
  let y := a^2*(1-t) / (2*(a^2-t^2))
  have hx : 0 ≤ x := div_nonneg (by linarith) h.le
  have hy : 0 ≤ y := div_nonneg (by nlinarith) h.le
  have hsum : x + y ≤ 1 := by
    unfold x y
    rw [← add_div, div_le_iff₀ h]
    nlinarith [mul_pos ht (show 0 < a^2 + 1 - 2*t by linarith)]
  let o := x • b + y • d
  have p : 2 * ⟪o,b⟫ = ‖b‖^2 := by
    unfold o x y
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm b d, he, hb]
    have : a^2 - t^2 ≠ 0 := by linarith
    field_simp; ring
  have q : 2 * ⟪o,d⟫ = ‖d‖^2 := by
    unfold o x y
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, hd]
    have : a^2 - t^2 ≠ 0 := by linarith
    field_simp; ring
  refine ⟨o, ?_, p, q, ?_⟩
  · refine ⟨![x,y], ⟨?_,?_⟩, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i
      · change x ≤ 1; linarith
      · change y ≤ 1; linarith
    dsimp only; rw [Fin.sum_univ_two]; rfl
  have r : 2 * ‖o‖^2 = x*a^2+y := by
    rw [← real_inner_self_eq_norm_sq, show ⟪o,o⟫ = x * ⟪o,b⟫ + y * ⟪o,d⟫ by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]]
    rw [hb] at p
    rw [hd] at q
    linear_combination x * p + y * q
  have ex : x * (2*(a^2-t^2)) = a^2-t := div_mul_cancel₀ _ h.ne'
  have ey : y * (2*(a^2-t^2)) = a^2*(1-t) := div_mul_cancel₀ _ h.ne'
  linear_combination 2*(a^2-t^2) * r + a^2 * ex + ey

snip end

problem imo1967_p1 [Fact (finrank ℝ V = 2)] (A B C D : Pt) (a α : ℝ)
    (_ht : AffineIndependent ℝ ![A,B,D]) (hpar : B -ᵥ A = C -ᵥ D)
    (hb : dist A B = a) (hd : dist A D = 1) (hα : ∠ B A D = α)
    (ha : ∠ B A D < π / 2) (hB : ∠ A B D < π / 2) (hD : ∠ A D B < π / 2) :
    (∀ P : Pt, P -ᵥ A ∈ parallelepiped ℝ ![B -ᵥ A, D -ᵥ A] →
      dist P A ≤ 1 ∨ dist P B ≤ 1 ∨ dist P C ≤ 1 ∨ dist P D ≤ 1) ↔
      a ≤ Real.cos α + √3 * Real.sin α := by
  let b := B -ᵥ A
  let d := D -ᵥ A
  let t := ⟪b,d⟫
  have hb' : ‖b‖ = a := by unfold b; rw [← dist_eq_norm_vsub, dist_comm, hb]
  have hd' : ‖d‖ = 1 := by unfold d; rw [← dist_eq_norm_vsub, dist_comm, hd]
  have acute {X Y Z : Pt} (h : ∠ X Y Z < π / 2) : 0 < ⟪X -ᵥ Y, Z -ᵥ Y⟫ :=
    lt_of_not_ge fun he ↦ h.not_ge (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp he)
  have ht : 0 < t := acute ha
  have h₁ := acute hB
  have h₂ := acute hD
  rw [← neg_vsub_eq_vsub_rev B A, ← vsub_sub_vsub_cancel_right D B A, inner_neg_left,
    inner_sub_right, real_inner_self_eq_norm_sq, hb'] at h₁
  rw [← neg_vsub_eq_vsub_rev D A, ← vsub_sub_vsub_cancel_right B D A, inner_neg_left,
    inner_sub_right, real_inner_self_eq_norm_sq, hd', real_inner_comm (B -ᵥ A)] at h₂
  change 0 < -(t - a ^ 2) at h₁
  change 0 < -(t - 1 ^ 2) at h₂
  have ht' : t < 1 := by linarith
  have ht'' : t < a^2 := by linarith
  obtain ⟨o, ho, p, q, r⟩ := center hb' hd' (show ⟪b,d⟫ = t from rfl) ht ht' ht''
  have bound : ‖o‖^2 ≤ 1 ↔ a ≤ Real.cos α + √3 * Real.sin α := by
    have hcos : Real.cos α * a = t := by
      rw [← hα, angle]
      simpa only [hb', hd', mul_one] using
        InnerProductGeometry.cos_angle_mul_norm_mul_norm b d
    have hs : 0 ≤ Real.sin α := by rw [← hα]; exact InnerProductGeometry.sin_angle_nonneg _ _
    have hapos : 0 < a := lt_of_le_of_ne (hb' ▸ norm_nonneg b) (by rintro h; nlinarith)
    conv_rhs => rw [← mul_le_mul_iff_left₀ hapos,  add_mul, hcos, ← sub_le_iff_le_add',
      ← sq_le_sq₀ (by nlinarith) (by positivity)]
    rw [← mul_le_mul_iff_right₀ (show 0 < 4*(a^2-t^2) by nlinarith), r, mul_one]
    have e : (√3 * Real.sin α * a)^2 = 3*(a^2-t^2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← hcos]
      linear_combination 3*a^2 * Real.sin_sq_add_cos_sq α
    rw [e]
    constructor <;> intro h <;> linarith
  rw [← bound]
  have hc : C -ᵥ A = b + d := by rw [← vsub_add_vsub_cancel C D A, ← hpar]
  have conv (P : Pt) : dist P A ≤ 1 ∨ dist P B ≤ 1 ∨ dist P C ≤ 1 ∨ dist P D ≤ 1 ↔
      ‖P -ᵥ A‖ ≤ 1 ∨ ‖(P -ᵥ A) - b‖ ≤ 1 ∨ ‖(P -ᵥ A) - (b+d)‖ ≤ 1 ∨ ‖(P -ᵥ A) - d‖ ≤ 1 := by
    rw [← hc]
    unfold b d
    simp only [vsub_sub_vsub_cancel_right, dist_eq_norm_vsub V]
  simp_rw [conv]
  constructor
  · intro h
    have e := h (o +ᵥ A) (by rw [vadd_vsub]; exact ho)
    rw [vadd_vsub] at e
    rcases e with e | e | e | e
    · nlinarith [norm_nonneg o]
    · have hsq : ‖o-b‖^2 ≤ 1 := by nlinarith [norm_nonneg (o-b)]
      rw [norm_sub_sq_real] at hsq; linarith
    · have hsq : ‖o-(b+d)‖^2 ≤ 1 := by nlinarith [norm_nonneg (o-(b+d))]
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right] at hsq
      unfold t at ht; linarith
    · have hsq : ‖o-d‖^2 ≤ 1 := by nlinarith [norm_nonneg (o-d)]
      rw [norm_sub_sq_real] at hsq; linarith
  intro h P hp
  obtain ⟨w, hw, hw'⟩ := (mem_parallelepiped_iff _ _).mp hp
  rw [Fin.sum_univ_two] at hw'
  change P -ᵥ A = w 0 • b + w 1 • d at hw'
  by_cases hsum : w 0 + w 1 ≤ 1
  · have e := cover p q h (hw.1 0) (hw.1 1) hsum hw'
    tauto
  have e := cover p q h (sub_nonneg.mpr (show w 0 ≤ 1 from hw.2 0))
    (sub_nonneg.mpr (show w 1 ≤ 1 from hw.2 1))
    (by change 1 - w 0 + (1 - w 1) ≤ 1; linarith)
    (show b+d-(P -ᵥ A) = _ by rw [hw']; module)
  rw [show b+d-(P -ᵥ A)-b = d-(P -ᵥ A) by abel,
    show b+d-(P -ᵥ A)-d = b-(P -ᵥ A) by abel, norm_sub_rev, norm_sub_rev d, norm_sub_rev b] at e
  tauto

end Imo1967P1
