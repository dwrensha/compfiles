/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2021, Problem 4

A circle with center I touches all sides of a convex quadrilateral ABCD.
The circumcircle of AIC meets BA beyond A at X and BC beyond C at Z.
It also meets AD and CD beyond D at Y and T respectively.
Show AD + DT + TX + XA = CD + DY + YZ + ZC.
-/

namespace Imo2021P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open AffineSubspace

/-- The circle touches the interior of the segment. -/
def Touches (Γ : Sphere Pt) (A B : Pt) : Prop :=
  ∃ E : Pt, Sbtw ℝ A E B ∧ Γ.IsTangentAt E line[ℝ, A, B]

variable [Fact (finrank ℝ V = 2)]

snip begin

-- Following the reflection argument at https://eulersolve.org/imo/2021/4/.

lemma chord {Ω : Sphere Pt} {I A X : Pt} (hi : I ∈ Ω) (ha : A ∈ Ω) (hx : X ∈ Ω)
    (hia : I ≠ A) (hix : I ≠ X) (hax : A ≠ X) :
    dist I X = 2 * Ω.radius * |Real.sin (∠ I A X)| := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let _ : Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  have h := Sphere.dist_div_sin_oangle_eq_two_mul_radius hi ha hx hia hix hax
  have hp : Ω.radius ≠ 0 := (mem_sphere.mp hi).symm ▸
    dist_ne_zero.mpr (Sphere.ne_center_of_mem_of_mem_of_ne hi ha hia)
  replace h := (div_eq_iff (by
    intro e
    rw [e, div_zero] at h
    exact mul_ne_zero two_ne_zero hp h.symm)).mp h
  rcases oangle_eq_angle_or_eq_neg_angle hia hax.symm with he | he <;>
    simpa only [he, Real.Angle.sin_neg, abs_neg, Real.Angle.sin_coe] using h

lemma mirror {Ω : Sphere Pt} {I X Y : Pt}
    (hi : I ∈ Ω) (hx : X ∈ Ω) (hy : Y ∈ Ω)
    (hne : X ≠ Y) (he : dist I X = dist I Y) :
    reflection line[ℝ, Ω.center, I] X = Y := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  have ho := (Sphere.ne_center_of_mem_of_mem_of_ne hx hy hne)
  have hio : Ω.center ≠ I := fun e ↦ ho <| dist_eq_zero.mp <| by
    rw [mem_sphere.mp hx, ← mem_sphere.mp hi, e, dist_self]
  have hc : Collinear ℝ (perpBisector X Y : Set Pt) := by
    rw [collinear_iff_finrank_le_one, ← direction_eq_vectorSpan]
    have hproper : (perpBisector X Y).direction ≠ ⊤ := by
      rw [ne_eq, direction_eq_top_iff_of_nonempty perpBisector_nonempty, perpBisector_eq_top]
      exact hne
    simpa only [show finrank ℝ V = 2 from Fact.out, Nat.lt_succ_iff] using
      Submodule.finrank_lt hproper
  have h₁ : Ω.center ∈ perpBisector X Y :=
    mem_perpBisector_iff_dist_eq.mpr ((mem_sphere'.mp hx).trans (mem_sphere'.mp hy).symm)
  have h₂ := mem_perpBisector_iff_dist_eq.mpr he
  have hl : line[ℝ, Ω.center, I] = perpBisector X Y := by
    refine le_antisymm (affineSpan_pair_le_of_mem_of_mem h₁ h₂) ?_
    intro P hP
    exact hc.mem_affineSpan_of_mem_of_ne h₁ h₂ hP hio
  simp only [hl, reflection_perpBisector_left]

lemma pair {Γ Ω : Sphere Pt} {A B D E H X Y : Pt}
    (hr : 0 < Γ.radius) (hi : Γ.center ∈ Ω) (ha : A ∈ Ω) (hx : X ∈ Ω) (hy : Y ∈ Ω)
    (hx' : Sbtw ℝ B A X) (hy' : Sbtw ℝ A D Y)
    (he : Sbtw ℝ A E B) (hh : Sbtw ℝ A H D)
    (te : Γ.IsTangentAt E line[ℝ, A, B]) (th : Γ.IsTangentAt H line[ℝ, A, D]) :
    reflection line[ℝ, Ω.center, Γ.center] X = Y ∧
      dist A D + dist X A = dist D Y + 2 * dist D H := by
  have hax := hx'.ne_right
  have hay := hy'.left_ne_right
  have hA := left_mem_affineSpan_pair ℝ A B
  have hA' := left_mem_affineSpan_pair ℝ A D
  have hX : X ∈ line[ℝ, A, B] := by rw [affineSpan_pair_comm]; exact hx'.right_mem_affineSpan
  have hY := hy'.right_mem_affineSpan
  have hia : Γ.center ≠ A := fun e ↦
    te.isTangent.notMem_of_dist_lt (by rwa [dist_self]) (by rw [e]; exact hA)
  have hix : Γ.center ≠ X := fun e ↦
    te.isTangent.notMem_of_dist_lt (by rwa [dist_self]) (e.symm ▸ hX)
  have hiy : Γ.center ≠ Y := fun e ↦
    th.isTangent.notMem_of_dist_lt (by rwa [dist_self]) (e.symm ▸ hY)
  have heq := te.dist_eq_of_mem_of_mem th hA hA'
  have h₁ := (hx'.symm.trans_right_left he).wbtw.dist_add_dist
  have h₂ := (hy'.trans_left hh).symm.wbtw.dist_add_dist
  rw [heq] at h₁
  rw [dist_comm H A] at h₂
  have hc : Real.cos (∠ Γ.center A X) = -Real.cos (∠ Γ.center A Y) := by
    have h₃ := law_cos Γ.center A X
    have h₄ := law_cos Γ.center A Y
    have h₅ := te.dist_sq_eq_of_mem hX
    have h₆ := th.dist_sq_eq_of_mem hY
    have h₇ := th.dist_sq_eq_of_mem hA'
    rw [← h₁, dist_comm X Γ.center] at h₅
    rw [dist_comm Y Γ.center] at h₆
    rw [dist_comm A Γ.center] at h₇
    rw [← h₂] at h₄
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (dist_ne_zero.mpr hia))
      (dist_ne_zero.mpr hax.symm)) (dist_ne_zero.mpr hay.symm))
    rw [← h₂]
    linear_combination (dist Y H + dist A H) * (h₃ - h₅ + h₇) + dist X A * (h₄ - h₆ + h₇)
  have he' : dist Γ.center X = dist Γ.center Y := by
    rw [chord hi ha hx hia hix hax, chord hi ha hy hia hiy hay]
    congr 1
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs, Real.sin_sq, Real.sin_sq, hc, neg_sq]
  have hdist : dist X E = dist Y H := by
    have hk := te.dist_sq_eq_of_mem hX
    rw [dist_comm X Γ.center, he', dist_comm Γ.center Y, th.dist_sq_eq_of_mem hY] at hk
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (add_left_cancel hk.symm)
  have hne : X ≠ Y := by
    intro e
    rw [hdist, e] at h₁
    linarith [dist_pos.mpr hh.ne_left.symm]
  refine ⟨mirror hi hx hy hne he', ?_⟩
  rw [← hh.wbtw.dist_add_dist, dist_comm D H]
  linarith [(hy'.trans_left_right hh).symm.wbtw.dist_add_dist, dist_comm D Y, dist_comm D H]

snip end

problem imo2021_p4 (Γ Ω : Sphere Pt) (A B C D X Y Z T : Pt)
    (hr : 0 < Γ.radius)
    (hab : Touches Γ A B) (hcb : Touches Γ C B) (hcd : Touches Γ C D) (had : Touches Γ A D)
    (ha : A ∈ Ω) (hi : Γ.center ∈ Ω) (hc : C ∈ Ω)
    (hx : X ∈ Ω) (hx' : Sbtw ℝ B A X) (hz : Z ∈ Ω) (hz' : Sbtw ℝ B C Z)
    (hy : Y ∈ Ω) (hy' : Sbtw ℝ A D Y) (ht : T ∈ Ω) (ht' : Sbtw ℝ C D T) :
    dist A D + dist D T + dist T X + dist X A =
      dist C D + dist D Y + dist Y Z + dist Z C := by
  obtain ⟨E, he, te⟩ := hab
  obtain ⟨F, hf, tf⟩ := hcb
  obtain ⟨G, hg, tg⟩ := hcd
  obtain ⟨H, hh, th⟩ := had
  have h := tg.dist_eq_of_mem_of_mem th (right_mem_affineSpan_pair ℝ C D)
    (right_mem_affineSpan_pair ℝ A D)
  obtain ⟨h₁, h₂⟩ := pair hr hi ha hx hy hx' hy' he hh te th
  obtain ⟨h₃, h₄⟩ := pair hr hi hc hz ht hz' ht' hf hg tf tg
  have h₅ := (reflection line[ℝ, Ω.center, Γ.center]).isometry.dist_eq X T
  rw [h₁, ← h₃, reflection_reflection, h₃, dist_comm X T] at h₅
  linarith

end Imo2021P4
