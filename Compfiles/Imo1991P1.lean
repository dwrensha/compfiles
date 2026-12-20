/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Tactic.Linarith
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1991, Problem 1

Let I be the incenter of triangle ABC. The internal angle bisectors
meet the opposite sides at A', B', C'. Prove that
1/4 < AI · BI · CI / (AA' · BB' · CC') ≤ 8/27.

We specify the point on each opposite side by requiring that the
incenter lie strictly between it and the corresponding vertex.
-/

namespace Imo1991P1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open Affine

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

/-- The fraction of each angle bisector up to I is one minus the
corresponding barycentric coordinate of I. -/
lemma fraction (T : Triangle ℝ P) (i : Fin 3) {D : P}
    (hd : D ∈ (T.faceOpposite i).closedInterior) (hi : Sbtw ℝ (T.points i) T.incenter D) :
    dist (T.points i) T.incenter / dist (T.points i) D = 1 - T.excenterWeights ∅ i := by
  have hd' := Simplex.closedInterior_subset_affineSpan hd
  rw [Simplex.range_faceOpposite_points] at hd'
  have hz : T.signedInfDist i D = 0 := AffineSubspace.signedInfDist_apply_of_mem _ hd'
  have hw := T.sum_excenterWeights_eq_one_iff.mpr T.excenterExists_empty
  have hp : T.signedInfDist i T.incenter = T.excenterWeights ∅ i * T.height i := by
    rw [T.incenter_eq_affineCombination, T.signedInfDist_affineCombination i hw,
      ← dist_eq_norm_vsub]
    rfl
  obtain ⟨t, ht, he⟩ := hi.mem_image_Ioo
  have hmap : T.signedInfDist i (AffineMap.lineMap (T.points i) D t) =
      AffineMap.lineMap (T.signedInfDist i (T.points i)) (T.signedInfDist i D) t :=
    (T.signedInfDist i).toAffineMap.apply_lineMap _ _ _
  rw [← he, hmap, AffineMap.lineMap_apply_ring, hz,
    T.signedInfDist_apply_self, ← dist_eq_norm_vsub, mul_zero, add_zero] at hp
  have heq := mul_right_cancel₀ (T.height_pos i).ne' hp
  rw [← he, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht.1,
    mul_div_cancel_right₀ _ (dist_ne_zero.mpr hi.left_ne_right)]
  linarith

lemma bounds (a b c : ℝ) (ha : 1/2 < a) (hb : 1/2 < b) (hc : 1/2 < c)
    (hs : a + b + c = 2) : 1/4 < a * b * c ∧ a * b * c ≤ 8/27 := by
  constructor
  · -- Expand the product after subtracting 1/2 from each factor.
    have h₁ := sub_pos.mpr ha
    have h₂ := sub_pos.mpr hb
    have h₃ := sub_pos.mpr hc
    linarith [mul_pos (mul_pos h₁ h₂) h₃, mul_pos h₁ h₂, mul_pos h₂ h₃, mul_pos h₁ h₃]
  · have h : 4 * b * c ≤ (2 - a) ^ 2 := by
      rw [show 2 - a = b + c by linarith]
      nlinarith [sq_nonneg (b - c)]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ a by linarith),
      mul_nonneg (sq_nonneg (3 * a - 2)) (show 0 ≤ 8 - 3 * a by linarith)]

snip end

problem imo1991_p1 (T : Triangle ℝ P) (D : Fin 3 → P)
    (hd : ∀ i, D i ∈ (T.faceOpposite i).closedInterior)
    (hi : ∀ i, Sbtw ℝ (T.points i) T.incenter (D i)) :
    let ratio := (∏ i, dist (T.points i) T.incenter) / (∏ i, dist (T.points i) (D i))
    1 / 4 < ratio ∧ ratio ≤ 8 / 27 := by
  dsimp only
  simp_rw [← Finset.prod_div_distrib, fun i => fraction T i (hd i) (hi i)]
  rw [Fin.prod_univ_three]
  have h (i : Fin 3) : 1/2 < 1 - T.excenterWeights ∅ i := by
    linarith [T.excenterWeights_empty_lt_inv_two i]
  apply bounds _ _ _ (h 0) (h 1) (h 2)
  have hw := T.sum_excenterWeights_eq_one_iff.mpr T.excenterExists_empty
  rw [Fin.sum_univ_three] at hw
  linarith

end Imo1991P1
