/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.Tactic.NormNum
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1961, Problem 6

A triangle ABC lies strictly on one side of a plane ε, which is not
parallel to the plane of ABC. Let A', B', C' vary independently in ε,
and let L, M, N be the midpoints of AA', BB', CC'. Determine the locus of
the centroid of LMN, excluding positions where LMN is degenerate.
-/

namespace Imo1961P6

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open scoped Affine

noncomputable section

determine locus (T : Affine.Triangle ℝ P) (ε : AffineSubspace ℝ P) : Set P :=
  ε.map (AffineMap.homothety T.centroid (⅟(2 : ℝ)))

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open Finset

/-- Taking the centroid commutes with taking corresponding midpoints.
The moving triple need not itself be a triangle. -/
lemma centroid_midpoints (T U : Affine.Triangle ℝ P) (q : Fin 3 → P)
    (hu : ∀ i, U.points i = midpoint ℝ (T.points i) (q i)) :
    U.centroid = midpoint ℝ T.centroid (univ.centroid ℝ q) := by
  apply vsub_left_injective T.centroid
  dsimp only
  rw [U.centroid_vsub_eq, midpoint_vsub, vsub_self, smul_zero, zero_add,
    centroid_vsub_const _ _ (p := q) univ_nonempty,
    centroid_def, affineCombination_eq_linear_combination
      (hw := sum_centroidWeights_eq_one_of_nonempty _ _ univ_nonempty)]
  have hz := T.centroid_vsub_eq T.centroid
  simp only [vsub_self] at hz
  simp only [hu, midpoint_vsub, sum_add_distrib, ← smul_sum,
    centroidWeights_apply, card_univ, Fintype.card_fin]
  rw [smul_add, smul_comm _ (⅟(2 : ℝ)), ← hz, smul_zero, zero_add, smul_comm]
  norm_num

snip end

problem imo1961_p6 (T : Affine.Triangle ℝ P) (ε : AffineSubspace ℝ P)
    (_hd : Module.finrank ℝ ε.direction = 2)
    (_hs : ∀ i j, ε.SSameSide (T.points i) (T.points j))
    (_hn : ¬ affineSpan ℝ (Set.range T.points) ∥ ε) :
    {G : P | ∃ (q : Fin 3 → P) (U : Affine.Triangle ℝ P), (∀ i, q i ∈ ε) ∧
      (∀ i, U.points i = midpoint ℝ (T.points i) (q i)) ∧ U.centroid = G} = locus T ε := by
  ext G
  constructor
  · rintro ⟨q, U, hq, hu, rfl⟩
    have h : affineSpan ℝ (Set.range q) ≤ ε :=
      affineSpan_le.mpr (Set.range_subset_iff.mpr hq)
    refine ⟨Finset.univ.centroid ℝ q,
      h (centroid_mem_affineSpan_of_nonempty ℝ q Finset.univ_nonempty), ?_⟩
    rw [centroid_midpoints T U q hu]
    rfl
  · rintro ⟨p, hp, rfl⟩
    -- Take all three moving points equal. The midpoint triangle is a
    -- homothetic copy of ABC, so this always gives an allowed position.
    let f := AffineMap.homothety p (⅟(2 : ℝ))
    have hf : Function.Injective f := AffineMap.homothety_injective _ (by norm_num)
    refine ⟨fun _ => p, T.map f hf, fun _ => hp, fun i => ?_, ?_⟩
    · rw [midpoint_comm]
      rfl
    · rw [T.centroid_map]
      exact midpoint_comm (R := ℝ) p T.centroid

end

end Imo1961P6
