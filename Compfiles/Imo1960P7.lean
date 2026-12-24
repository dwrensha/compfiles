/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1960, Problem 7

For an isosceles trapezoid with bases a and c and height h, find the points
on its axis of symmetry from which both legs are seen at right angles.
Find their distances from each base and determine when such points exist.
-/

namespace Imo1960P7

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- The points on the symmetry axis satisfying both right-angle conditions. -/
def locus (A B C D M N : Pt) : Set Pt :=
  {P | P ∈ line[ℝ, M, N] ∧ ∠ A P D = π / 2 ∧ ∠ B P C = π / 2}

noncomputable determine answer {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt] (M N : Pt) (a c h : ℝ) : Set (Pt × ℝ × ℝ) × Prop :=
  let d := h ^ 2 - a * c
  let point := fun x : ℝ ↦ (AffineMap.lineMap M N (x / h), x, h - x)
  (if d < 0 then ∅ else {point ((h + √d) / 2), point ((h - √d) / 2)}, a * c ≤ h ^ 2)

snip begin

lemma base_dist {A B M P : Pt} (hm : M = midpoint ℝ A B)
    (h : ⟪P -ᵥ M, B -ᵥ A⟫ = 0) :
    Metric.infDist P (line[ℝ, A, B] : Set Pt) = dist P M := by
  have hm' : M ∈ line[ℝ, A, B] := hm.symm ▸ (wbtw_midpoint ℝ A B).mem_affineSpan
  refine le_antisymm (Metric.infDist_le_dist_of_mem hm') ((Metric.le_infDist ⟨M, hm'⟩).mpr ?_)
  intro X hx
  have hv := AffineSubspace.vsub_mem_direction hx hm'
  rw [direction_affineSpan, mem_vectorSpan_pair_rev] at hv
  obtain ⟨t, ht⟩ := hv
  have he : ⟪P -ᵥ M, X -ᵥ M⟫ = 0 := by rw [← ht, real_inner_smul_right, h, mul_zero]
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V P X, ← vsub_sub_vsub_cancel_right P X M]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, he]
  nlinarith

lemma quadratic (a c h : ℝ) (u : ℝ) :
    a * c / 4 = u * (1 - u) * h ^ 2 ↔
    0 ≤ h ^ 2 - a * c ∧
    (u * h = (h + √(h ^ 2 - a * c)) / 2 ∨ u * h = (h - √(h ^ 2 - a * c)) / 2) := by
  have he : a * c / 4 = u * (1 - u) * h ^ 2 ↔
      (2 * (u * h) - h) ^ 2 = h ^ 2 - a * c := by constructor <;> intro e <;> linarith
  rw [he]
  by_cases hd : 0 ≤ h ^ 2 - a * c
  · rw [and_iff_right hd, ← Real.sq_sqrt hd, sq_eq_sq_iff_eq_or_eq_neg, Real.sqrt_sq
      (Real.sqrt_nonneg _)]
    constructor <;> intro e <;> rcases e with e | e
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  simp only [hd, false_and, iff_false]
  exact ne_of_gt (lt_of_lt_of_le (lt_of_not_ge hd) (sq_nonneg _))

snip end

problem imo1960_p7 [Fact (finrank ℝ V = 2)] (A B C D M N : Pt)
    (a c h : ℝ) (ha : 0 < a) (hc : 0 < c) (hh : 0 < h)
    (hab : dist A B = a) (hdc : dist D C = c)
    (hm : M = midpoint ℝ A B) (hn : N = midpoint ℝ D C) (hmn : dist M N = h)
    (hpar : SameRay ℝ (B -ᵥ A) (C -ᵥ D)) (hsym : N ∈ AffineSubspace.perpBisector A B) :
    (fun P ↦ (P, Metric.infDist P (line[ℝ, A, B] : Set Pt),
      Metric.infDist P (line[ℝ, D, C] : Set Pt))) '' locus A B C D M N = (answer M N a c h).1 ∧
      ((locus A B C D M N).Nonempty ↔ (answer M N a c h).2) := by
  have x : ‖B -ᵥ A‖ = a := by rw [← dist_eq_norm_vsub, dist_comm, hab]
  have y : ‖C -ᵥ D‖ = c := by rw [← dist_eq_norm_vsub, dist_comm, hdc]
  have z : ‖N -ᵥ M‖ = h := by rw [← dist_eq_norm_vsub, dist_comm, hmn]
  obtain ⟨r, hr, he⟩ := hpar.symm.exists_pos_right (norm_ne_zero_iff.mp (y.trans_ne hc.ne'))
    (norm_ne_zero_iff.mp (x.trans_ne ha.ne'))
  have h₁ : ⟪N -ᵥ M, B -ᵥ A⟫ = 0 := by
    rw [hm]; exact AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp hsym
  have h₂ : ⟪N -ᵥ M, C -ᵥ D⟫ = 0 := by rw [he, real_inner_smul_right, h₁, mul_zero]
  have h₃ : ⟪B -ᵥ A, C -ᵥ D⟫ = a * c := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, x]
    rw [he, norm_smul, Real.norm_of_nonneg hr.le, x] at y
    rw [← y]; ring
  let F := fun P : Pt ↦ (P, Metric.infDist P (line[ℝ, A, B] : Set Pt),
    Metric.infDist P (line[ℝ, D, C] : Set Pt))
  let L := AffineMap.lineMap (k := ℝ) M N
  have iff' (u : ℝ) : L u ∈ locus A B C D M N ↔ a * c / 4 = u * (1 - u) * h ^ 2 := by
    have left : L u -ᵥ M = u • (N -ᵥ M) := AffineMap.lineMap_vsub_left _ _ _
    have right : L u -ᵥ N = (1-u) • -(N -ᵥ M) := by
      rw [neg_vsub_eq_vsub_rev]; exact AffineMap.lineMap_vsub_right _ _ _
    have hx := real_inner_comm (N -ᵥ M) (B -ᵥ A)
    rw [h₁] at hx
    simp only [locus, Set.mem_ofPred_eq, and_iff_right (show L u ∈ line[ℝ, M, N] from
      AffineMap.lineMap_mem_affineSpan_pair _ _ _), angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    rw [← vsub_sub_vsub_cancel_right A (L u) M, ← vsub_sub_vsub_cancel_right B (L u) M,
      ← vsub_sub_vsub_cancel_right D (L u) N, ← vsub_sub_vsub_cancel_right C (L u) N, left, right]
    have a₁ : A -ᵥ M = (2 : ℝ)⁻¹ • -(B -ᵥ A) := by
      rw [hm, left_vsub_midpoint, neg_vsub_eq_vsub_rev, invOf_eq_inv]
    have a₂ : D -ᵥ N = (2 : ℝ)⁻¹ • -(C -ᵥ D) := by
      rw [hn, left_vsub_midpoint, neg_vsub_eq_vsub_rev, invOf_eq_inv]
    have b₁ : B -ᵥ M = (2 : ℝ)⁻¹ • (B -ᵥ A) := by rw [hm, right_vsub_midpoint, invOf_eq_inv]
    have b₂ : C -ᵥ N = (2 : ℝ)⁻¹ • (C -ᵥ D) := by rw [hn, right_vsub_midpoint, invOf_eq_inv]
    simp only [a₁, a₂, b₁, b₂, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_neg_left, inner_neg_right, h₂, hx, h₃,
      real_inner_self_eq_norm_sq, z]
    constructor
    · rintro ⟨_, e⟩; linarith
    · intro e; constructor <;> linarith
  have calcF (u : ℝ) (hu : a * c / 4 = u * (1-u) * h^2) :
      F (L u) = (L (u*h/h), u*h, h - u*h) := by
    have hp : 0 < u * (1-u) := pos_of_mul_pos_left (hu ▸ (by positivity : 0 < a*c/4)) (sq_nonneg h)
    have hu₀ : 0 ≤ u := by nlinarith
    have hu₁ : 0 ≤ 1-u := by nlinarith
    have e₁ : ⟪L u -ᵥ M, B -ᵥ A⟫ = 0 := by
      unfold L; rw [AffineMap.lineMap_vsub_left, real_inner_smul_left, h₁, mul_zero]
    have e₂ : ⟪L u -ᵥ N, C -ᵥ D⟫ = 0 := by
      unfold L
      rw [AffineMap.lineMap_vsub_right, ← neg_vsub_eq_vsub_rev N M, real_inner_smul_left,
        inner_neg_left, h₂, neg_zero, mul_zero]
    unfold F
    rw [base_dist hm e₁, base_dist hn e₂, mul_div_cancel_right₀ _ hh.ne']
    unfold L
    rw [dist_lineMap_left, dist_lineMap_right, Real.norm_of_nonneg hu₀,
      Real.norm_of_nonneg hu₁, hmn, sub_mul, one_mul]
  have image : F '' locus A B C D M N = (answer M N a c h).1 := by
    ext w
    unfold answer
    simp only [Set.mem_image]
    by_cases hd : h^2 - a*c < 0
    · simp only [ite_eq_left hd, Set.notMem_empty, iff_false]
      rintro ⟨P, hp, rfl⟩
      obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp.1
      exact (not_le.mpr hd) (((quadratic a c h u).mp ((iff' u).mp hp)).1)
    rw [ite_eq_right hd, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hp, rfl⟩
      obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp.1
      have hu := (iff' u).mp hp
      change F (L u) = _ ∨ F (L u) = _
      rw [calcF u hu]
      rcases ((quadratic a c h u).mp hu).2 with h | h
      · left; rw [h]
      · right; rw [h]
    · have root (x : ℝ) (hx : x = (h + √(h^2-a*c))/2 ∨ x = (h - √(h^2-a*c))/2) :
          ∃ P ∈ locus A B C D M N, F P = (L (x/h), x, h-x) := by
        have e' := div_mul_cancel₀ x hh.ne'
        have hu := (quadratic a c h (x/h)).mpr ⟨le_of_not_gt hd, e'.symm ▸ hx⟩
        exact ⟨_, (iff' _).mpr hu, by rw [calcF _ hu, e']⟩
      rintro (rfl | rfl)
      · exact root _ (Or.inl rfl)
      · exact root _ (Or.inr rfl)
  refine ⟨image, ?_⟩
  rw [← Set.image_nonempty (f := F), image]
  unfold answer
  dsimp only
  split <;> simp <;> linarith

end Imo1960P7
