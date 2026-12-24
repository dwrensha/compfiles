/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2008, Problem 1

Let H be the orthocenter of an acute triangle ABC. Draw a circle through H
centered at the midpoint of each side. Each such circle cuts the corresponding
sideline in two points. Prove that the six points are concyclic.
-/

namespace Imo2008P1

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- An intersection of the sideline BC with the circle through H centered at its midpoint. -/
def OnSideCircle (B C H X : P) : Prop :=
  X ∈ line[ℝ, B, C] ∧ dist X (midpoint ℝ B C) = dist H (midpoint ℝ B C)

snip begin

open scoped RealInnerProductSpace

/-- With O as origin, Sylvester's theorem gives H = A + 2M, where M bisects BC.
Since OM is perpendicular to MX, we get 2 OX² = 2 OM² + 2 HM² = OH² + OA². -/
lemma radius_sq {O A B C H X : P} (hO : dist O B = dist O C)
    (hH : H -ᵥ O = (A -ᵥ O) + (B -ᵥ O) + (C -ᵥ O)) (hX : OnSideCircle B C H X) :
    dist X O ^ 2 = (dist H O ^ 2 + dist A O ^ 2) / 2 := by
  let M := midpoint ℝ B C
  have hperp : ⟪O -ᵥ M, C -ᵥ B⟫ = 0 :=
    AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp
      (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hO)
  have hXM : ⟪O -ᵥ M, X -ᵥ M⟫ = 0 := by
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX.1
    rw [← vsub_sub_vsub_cancel_right X M B, ← hr, AffineMap.lineMap_vsub_left,
      show M = midpoint ℝ B C from rfl, midpoint_vsub_left, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, hperp]
    ring
  have hA : A -ᵥ O = (H -ᵥ M) + (O -ᵥ M) := by
    rw [← vsub_sub_vsub_cancel_right H M O, ← neg_vsub_eq_vsub_rev M O, hH,
      show M = midpoint ℝ B C from rfl, midpoint_vsub, invOf_eq_inv]
    module
  rw [dist_eq_norm_vsub V X O, ← vsub_sub_vsub_cancel_right X O M, norm_sub_sq_real,
    real_inner_comm, hXM, ← dist_eq_norm_vsub, hX.2, dist_eq_norm_vsub V H O,
    ← vsub_sub_vsub_cancel_right H O M, dist_eq_norm_vsub V A O, hA,
    norm_sub_sq_real, norm_add_sq_real, dist_eq_norm_vsub V H]
  dsimp [M]
  ring

snip end

problem imo2008_p1 [Fact (finrank ℝ V = 2)] {A B C H A₁ A₂ B₁ B₂ C₁ C₂ : P}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (_hacute : (⟨_, hABC⟩ : Triangle ℝ P).AcuteAngled)
    (hH : H = Triangle.orthocenter ⟨_, hABC⟩)
    (_ha : A₁ ≠ A₂) (_hb : B₁ ≠ B₂) (_hc : C₁ ≠ C₂)
    (ha₁ : OnSideCircle B C H A₁) (ha₂ : OnSideCircle B C H A₂)
    (hb₁ : OnSideCircle C A H B₁) (hb₂ : OnSideCircle C A H B₂)
    (hc₁ : OnSideCircle A B H C₁) (hc₂ : OnSideCircle A B H C₂) :
    Concyclic ({A₁, A₂, B₁, B₂, C₁, C₂} : Set P) := by
  let t : Triangle ℝ P := ⟨_, hABC⟩
  let O := t.circumcenter
  have a : dist A O = t.circumradius := t.dist_circumcenter_eq_circumradius 0
  have b : dist B O = t.circumradius := t.dist_circumcenter_eq_circumradius 1
  have c : dist C O = t.circumradius := t.dist_circumcenter_eq_circumradius 2
  have h : H -ᵥ O = (A -ᵥ O) + (B -ᵥ O) + (C -ᵥ O) := by
    rw [hH, t.orthocenter_vsub_circumcenter_eq_sum_vsub, Fin.sum_univ_three]
    rfl
  have ra {X : P} := radius_sq (X := X)
    (by rw [dist_comm O B, dist_comm O C, b, c] : dist O B = dist O C) h
  have rb {X : P} := radius_sq (X := X) (A := B) (H := H)
    (by rw [dist_comm O C, dist_comm O A, c, a] : dist O C = dist O A) (by rw [h]; abel)
  have rc {X : P} := radius_sq (X := X) (A := C) (H := H)
    (by rw [dist_comm O A, dist_comm O B, a, b] : dist O A = dist O B) (by rw [h]; abel)
  refine ⟨⟨O, √((dist H O ^ 2 + t.circumradius ^ 2) / 2), fun X hX ↦ ?_⟩,
    coplanar_of_finrank_eq_two _ Fact.out⟩
  rw [← Real.sqrt_sq (dist_nonneg (x := X) (y := O))]
  congr 1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ra ha₁, a]
  · rw [ra ha₂, a]
  · rw [rb hb₁, b]
  · rw [rb hb₂, b]
  · rw [rc hc₁, c]
  · rw [rc hc₂, c]

end Imo2008P1
