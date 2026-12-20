/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1962, Problem 3

In a cube ABCDA'B'C'D', X and Y travel at the same constant speed around
the faces ABCDA and B'C'CBB' respectively. They start simultaneously from
A and B'. Determine and draw the locus of the midpoint of XY.
-/

namespace Imo1962P3

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry
open scoped Real

/-- Three mutually perpendicular edges of equal positive length at A,
with the opposite face a translate of ABCD. -/
def IsCube (A B C D A' B' C' D' : P) : Prop :=
  A ≠ B ∧ dist A B = dist A D ∧ dist A B = dist A A' ∧
  ∠ B A D = π / 2 ∧ ∠ B A A' = π / 2 ∧ ∠ D A A' = π / 2 ∧
  C -ᵥ D = B -ᵥ A ∧ B' -ᵥ B = A' -ᵥ A ∧ C' -ᵥ C = A' -ᵥ A ∧ D' -ᵥ D = A' -ᵥ A

/-- Time is given by the edge number i (modulo 4) and the fraction t
of that edge already traversed. All eight traversals take equal time. -/
noncomputable def position (vertices : Fin 4 → P) (i : Fin 4) (t : ℝ) : P :=
  AffineMap.lineMap (vertices i) (vertices (i + 1)) t

noncomputable section

determine locus {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A B C D B' C' : P) : Set P :=
  let U := midpoint ℝ D B
  let V := midpoint ℝ A B'
  let W := midpoint ℝ B C'
  {M | Wbtw ℝ V M W ∨ Wbtw ℝ W M C ∨ Wbtw ℝ C M U ∨ Wbtw ℝ U M V}

snip begin

-- See also the rhombus in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

/- At the four changes of direction, the midpoint is successively at
the centers of faces ABB'A' and BCC'B', at C, and at the center of ABCD.
It travels along the sides of the following rhombus.

          C
         / \
        U   W
         \ /
          V
-/

open AffineMap

lemma trace_edge (a b c d : P) (t : ℝ) :
    midpoint ℝ (lineMap a b t) (lineMap c d t) =
      lineMap (midpoint ℝ a c) (midpoint ℝ b d) t := by
  let f : ℝ →ᵃ[ℝ] P := midpoint ℝ (lineMap a b) (lineMap c d)
  have h := f.apply_lineMap 0 1 t
  simpa [f, midpoint, lineMap_apply_ring] using h

snip end

problem imo1962_p3 (A B C D A' B' C' D' : P) (_hc : IsCube A B C D A' B' C' D') :
    {M : P | ∃ i : Fin 4, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      midpoint ℝ (position ![A, B, C, D] i t) (position ![B', C', C, B] i t) = M} =
      locus A B C D B' C' := by
  ext M
  simp only [Set.mem_ofPred_eq, position, trace_edge, locus, Wbtw, affineSegment,
    Set.mem_image, Fin.exists_fin_succ]
  simp [Matrix.cons_val, show (3 : Fin 4) + 1 = 0 by decide]

end

end Imo1962P3
