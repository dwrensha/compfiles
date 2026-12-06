/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Hirtz, Farzad Jafarrahmani, Abdelmouksit Sagueni
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Inequality] }

/-!
# International Mathematical Olympiad 1961, Problem 4

In the interior of triangle `P₁P₂P₃` a point `P` is given. Let `Q₁`, `Q₂`, `Q₃`
be the intersections of `PP₁`, `PP₂`, `PP₃` with the opposing edges of triangle
`P₁P₂P₃`. Prove that among the ratios `PP₁/PQ₁`, `PP₂/PQ₂`, `PP₃/PQ₃`
there exists one not larger than 2 and one not smaller than 2.
-/

namespace Imo1961P4

open Set Affine EuclideanGeometry Module

variable {V Pt : Type*}
variable [NormedAddCommGroup V]
variable [InnerProductSpace ℝ V]
variable [MetricSpace Pt]
variable [NormedAddTorsor V Pt]

snip begin

/-
The raw formalization of the problem statement was produced by SAGE; the variables and
notation were then adapted to comply with Compfiles and Mathlib conventions.
Paper: https://arxiv.org/abs/2609.35790

# Solution

Write `P = w₀ P₁ + w₁ P₂ + w₂ P₃` with positive weights summing to `1`. The line `PP₁`
meets the opposite edge at `Q₁ = (w₁ P₂ + w₂ P₃) / (w₁ + w₂)`, and `P = w₀ P₁ + (1 - w₀) Q₁`,
so `PP₁ / PQ₁ = (1 - w₀) / w₀`. This is at most `2` exactly when `w₀ ≥ 1/3` and at least
`2` exactly when `w₀ ≤ 1/3`. Since the weights sum to `1`, one of them is at least `1/3`
and one of them is at most `1/3`.
-/

/-- The cevian through the vertex `A`, where `P = a A + b B + c C`. -/
lemma cevian {A B C P : Pt} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hPA : P ≠ A) (hP : P -ᵥ A = b • (B -ᵥ A) + c • (C -ᵥ A)) :
    ∃ Q, Wbtw ℝ B Q C ∧ Q ∈ line[ℝ, P, A] ∧ P ≠ Q ∧ dist P A / dist P Q = (1 - a) / a := by
  obtain rfl : a = 1 - b - c := by linarith
  have hbc : 0 < b + c := by linarith
  have hQA : AffineMap.lineMap B C (c / (b + c)) -ᵥ A = (1 / (b + c)) • (P -ᵥ A) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A, hP]
    match_scalars <;> field_simp
    ring
  have hPQ : P -ᵥ AffineMap.lineMap B C (c / (b + c)) =
      (-(1 - b - c) / (b + c)) • (P -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right P _ A, hQA]
    match_scalars
    field_simp
    ring
  have hPA' : 0 < ‖P -ᵥ A‖ := norm_pos_iff.2 (vsub_ne_zero.2 hPA)
  refine ⟨AffineMap.lineMap B C (c / (b + c)), ⟨c / (b + c), ⟨by positivity, ?_⟩, rfl⟩, ?_, ?_, ?_⟩
  · rw [div_le_one hbc]
    linarith
  · have : AffineMap.lineMap B C (c / (b + c)) = AffineMap.lineMap A P (1 / (b + c)) := by
      rw [AffineMap.lineMap_apply A P, ← hQA, vsub_vadd]
    rw [this, Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [← vsub_ne_zero, hPQ]
    exact smul_ne_zero (div_ne_zero (by linarith) hbc.ne') (vsub_ne_zero.2 hPA)
  · rw [dist_eq_norm_vsub V P A, dist_eq_norm_vsub V P, hPQ, norm_smul, Real.norm_eq_abs,
      abs_div, abs_neg, abs_of_pos ha, abs_of_pos hbc]
    field_simp
    ring

snip end

problem imo1961_p4
    (T : Affine.Triangle ℝ Pt)
    (P : Pt)
    (h_interior : P ∈ T.interior) :
    ∃ Q₁ Q₂ Q₃ : Pt,
      Wbtw ℝ (T.points 1) Q₁ (T.points 2) ∧
      Wbtw ℝ (T.points 2) Q₂ (T.points 0) ∧
      Wbtw ℝ (T.points 0) Q₃ (T.points 1) ∧
      Q₁ ∈ affineSpan ℝ ({P, T.points 0} : Set Pt) ∧
      Q₂ ∈ affineSpan ℝ ({P, T.points 1} : Set Pt) ∧
      Q₃ ∈ affineSpan ℝ ({P, T.points 2} : Set Pt) ∧
      P ≠ Q₁ ∧
      P ≠ Q₂ ∧
      P ≠ Q₃ ∧
      (dist P (T.points 0) / dist P Q₁ ≤ 2 ∨
        dist P (T.points 1) / dist P Q₂ ≤ 2 ∨
        dist P (T.points 2) / dist P Q₃ ≤ 2) ∧
      (2 ≤ dist P (T.points 0) / dist P Q₁ ∨
        2 ≤ dist P (T.points 1) / dist P Q₂ ∨
        2 ≤ dist P (T.points 2) / dist P Q₃) := by
  have hne : ∀ i, P ≠ T.points i := fun i h ↦ T.point_notMem_interior i (h ▸ h_interior)
  obtain ⟨w, hw1, hw, rfl⟩ := h_interior
  rw [Fin.sum_univ_three] at hw1
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  -- `P` relative to each vertex.
  have hP : ∀ i, Finset.univ.affineCombination ℝ T.points w -ᵥ T.points i =
      ∑ j, w j • (T.points j -ᵥ T.points i) := by
    intro i
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w T.points
      (by rw [Fin.sum_univ_three]; exact hw1) (T.points i), vadd_vsub,
      Finset.weightedVSubOfPoint_apply]
  obtain ⟨Q₁, hb1, hl1, hn1, hr1⟩ := cevian (A := T.points 0) (B := T.points 1)
    (C := T.points 2) h0.1 h1.1 h2.1 hw1 (hne 0)
    (by rw [hP 0, Fin.sum_univ_three, vsub_self, smul_zero, zero_add])
  obtain ⟨Q₂, hb2, hl2, hn2, hr2⟩ := cevian (A := T.points 1) (B := T.points 2)
    (C := T.points 0) h1.1 h2.1 h0.1 (by linarith) (hne 1)
    (by rw [hP 1, Fin.sum_univ_three, vsub_self, smul_zero, add_zero, add_comm])
  obtain ⟨Q₃, hb3, hl3, hn3, hr3⟩ := cevian (A := T.points 2) (B := T.points 0)
    (C := T.points 1) h2.1 h0.1 h1.1 (by linarith) (hne 2)
    (by rw [hP 2, Fin.sum_univ_three, vsub_self, smul_zero, add_zero])
  refine ⟨Q₁, Q₂, Q₃, hb1, hb2, hb3, hl1, hl2, hl3, hn1, hn2, hn3, ?_, ?_⟩
  · rw [hr1, hr2, hr3, div_le_iff₀ h0.1, div_le_iff₀ h1.1, div_le_iff₀ h2.1]
    by_contra h
    push Not at h
    linarith
  · rw [hr1, hr2, hr3, le_div_iff₀ h0.1, le_div_iff₀ h1.1, le_div_iff₀ h2.1]
    by_contra h
    push Not at h
    linarith

end Imo1961P4
