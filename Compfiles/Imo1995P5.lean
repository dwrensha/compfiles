/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Inequality] }

/-!
# International Mathematical Olympiad 1995, Problem 5

Let ABCDEF be a convex hexagon with AB = BC = CD and DE = EF = FA, such that
∠BCD = ∠EFA = π/3. Suppose G and H are points in the interior of the hexagon
such that ∠AGB = ∠DHE = 2π/3. Prove that AG + GB + GH + DH + HE ≥ CF.
-/

namespace Imo1995P5

open scoped EuclideanGeometry Real
open EuclideanGeometry

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
# Solution

The triangles `BCD` and `EFA` are equilateral, so `BA = BD` and `EA = ED`. Hence the reflection
`ρ` in the perpendicular bisector of `AD` swaps `A` and `D` and fixes `B` and `E`. Let `C' = ρ(C)`
and `F' = ρ(F)`. Then `ABC'` and `DEF'` are equilateral, so by Ptolemy's inequality
`GC' ≤ GA + GB` and `HF' ≤ HD + HE`. Therefore

  `CF = C'F' ≤ C'G + GH + HF' ≤ AG + GB + GH + DH + HE`.

The convexity of the hexagon and the conditions on `G` and `H` are not needed.
-/

section

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

/-- An isosceles triangle with apex angle `π / 3` is equilateral. -/
lemma dist_eq_of_angle {X Y Z : P} (h : dist X Y = dist Y Z) (ha : ∠ X Y Z = π / 3) :
    dist X Z = dist X Y := by
  have L := law_cos X Y Z
  rw [ha, Real.cos_pi_div_three, dist_comm Z Y, ← h] at L
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by linear_combination L)

include V in
/-- If `XYZ` is equilateral then `GZ ≤ GX + GY` for every point `G`. -/
lemma dist_le_of_equilateral {X Y Z : P} (G : P) (h1 : dist X Z = dist X Y)
    (h2 : dist Y Z = dist X Y) : dist G Z ≤ dist G X + dist G Y := by
  rcases eq_or_lt_of_le (dist_nonneg (x := X) (y := Y)) with h | h
  · rw [← h, dist_eq_zero] at h2
    rw [← h2]
    exact le_add_of_nonneg_left dist_nonneg
  · have key := mul_dist_le_mul_dist_add_mul_dist (V := V) G X Z Y
    rw [dist_comm Z Y, h1, h2] at key
    exact le_of_mul_le_mul_right (by linear_combination key) h

include V in
/-- The inequality, given that `BCD` and `EFA` are equilateral. -/
lemma main_ineq {A B C D E F : P} (G H : P)
    (hAB : dist A B = dist B C) (hBC : dist B C = dist C D) (hBD : dist B D = dist B C)
    (hDE : dist D E = dist E F) (hEF : dist E F = dist F A) (hEA : dist E A = dist E F) :
    dist C F ≤ dist A G + dist G B + dist G H + dist D H + dist H E := by
  let ρ := reflection (AffineSubspace.perpBisector A D)
  have hρD : ρ D = A := reflection_perpBisector_right D A
  have hρA : ρ A = D := reflection_perpBisector_left A D
  have hρB : ρ B = B := (reflection_eq_self_iff B).2 <|
    AffineSubspace.mem_perpBisector_iff_dist_eq.2 (by rw [dist_comm B A, hAB, hBD])
  have hρE : ρ E = E := (reflection_eq_self_iff E).2 <|
    AffineSubspace.mem_perpBisector_iff_dist_eq.2 (by rw [hEA, dist_comm E D, hDE])
  have hC₁ : dist A (ρ C) = dist A B := by
    rw [hAB, ← hρD, ρ.dist_map, dist_comm, ← hBC]
  have hC₂ : dist B (ρ C) = dist A B := by
    rw [hAB, ← ρ.dist_map B C, hρB]
  have hF₁ : dist D (ρ F) = dist D E := by
    rw [hDE, ← hρA, ρ.dist_map, dist_comm, ← hEF]
  have hF₂ : dist E (ρ F) = dist D E := by
    rw [hDE, ← ρ.dist_map E F, hρE]
  have h1 := dist_le_of_equilateral (V := V) G hC₁ hC₂
  have h2 := dist_le_of_equilateral (V := V) H hF₁ hF₂
  have h3 := dist_triangle4 (ρ C) G H (ρ F)
  rw [← ρ.dist_map C F]
  rw [dist_comm G A, dist_comm G (ρ C)] at h1
  rw [dist_comm H D] at h2
  linarith

end

snip end

problem imo1995_p5 (A B C D E F G H : Pt)
    (_hconvex : ∀ i j k : Fin 6, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, ![A, B, C, D, E, F] i, ![A, B, C, D, E, F] (i + 1)].SSameSide
        (![A, B, C, D, E, F] j) (![A, B, C, D, E, F] k))
    (hAB : dist A B = dist B C) (hBC : dist B C = dist C D)
    (hDE : dist D E = dist E F) (hEF : dist E F = dist F A)
    (hBCD : ∠ B C D = π / 3) (hEFA : ∠ E F A = π / 3)
    (_hG : G ∈ interior (convexHull ℝ {A, B, C, D, E, F}))
    (_hH : H ∈ interior (convexHull ℝ {A, B, C, D, E, F}))
    (_hAGB : ∠ A G B = 2 * π / 3) (_hDHE : ∠ D H E = 2 * π / 3) :
    dist C F ≤ dist A G + dist G B + dist G H + dist D H + dist H E :=
  main_ineq (V := Pt) G H hAB hBC (dist_eq_of_angle hBC hBCD) hDE hEF (dist_eq_of_angle hEF hEFA)

end Imo1995P5
