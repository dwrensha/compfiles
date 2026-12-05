/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2017, Problem 4

Let R and S be different points on a circle Ω such that RS is not a diameter.
Let ℓ be the tangent line to Ω at R. Point T is such that S is the midpoint of
the line segment RT. Point J is chosen on the shorter arc RS of Ω so that the
circumcircle Γ of triangle JST intersects ℓ at two distinct points. Let A be
the common point of Γ and ℓ that is closer to R. Line AJ meets Ω again at K.
Prove that the line KT is tangent to Γ.
-/

open scoped RealInnerProductSpace Affine

namespace Imo2017P4

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
We use coordinates with origin `R`. Write `o`, `c` for the centers of `Ω`, `Γ`,
and `s`, `j`, `a` for `S`, `J`, `A`, so that `T = 2s` and `K = a + μ (j - a)`.

Since `K` and `J` lie on `Ω` and `a ⟂ o`, the power of the point `A` gives
`|a|² = μ |j - a|²`. Writing `a = x s + y j`, the remaining hypotheses and this
relation combine to give `|j - a|² ⟪K - T, T - c⟫ = 0`.
-/

/-- The problem in coordinates. -/
lemma aux (o1 o2 s1 s2 j1 j2 a1 a2 c1 c2 μ : ℝ)
    (e1 : s1 ^ 2 + s2 ^ 2 = 2 * (s1 * o1 + s2 * o2))
    (e2 : j1 ^ 2 + j2 ^ 2 = 2 * (j1 * o1 + j2 * o2))
    (e3 : (a1 + μ * (j1 - a1)) ^ 2 + (a2 + μ * (j2 - a2)) ^ 2 =
      2 * ((a1 + μ * (j1 - a1)) * o1 + (a2 + μ * (j2 - a2)) * o2))
    (e4 : a1 * o1 + a2 * o2 = 0)
    (e5 : (s1 - c1) ^ 2 + (s2 - c2) ^ 2 = (2 * s1 - c1) ^ 2 + (2 * s2 - c2) ^ 2)
    (e6 : (j1 - c1) ^ 2 + (j2 - c2) ^ 2 = (s1 - c1) ^ 2 + (s2 - c2) ^ 2)
    (e7 : (a1 - c1) ^ 2 + (a2 - c2) ^ 2 = (s1 - c1) ^ 2 + (s2 - c2) ^ 2)
    (hμ : μ ≠ 1) (hD : s1 * j2 - s2 * j1 ≠ 0) :
    (a1 + μ * (j1 - a1) - 2 * s1) * (2 * s1 - c1) +
      (a2 + μ * (j2 - a2) - 2 * s2) * (2 * s2 - c2) = 0 := by
  -- Write `a = x s + y j`.
  obtain ⟨x, y, rfl, rfl⟩ : ∃ x y, a1 = x * s1 + y * j1 ∧ a2 = x * s2 + y * j2 :=
    ⟨(a1 * j2 - a2 * j1) / (s1 * j2 - s2 * j1), (s1 * a2 - s2 * a1) / (s1 * j2 - s2 * j1),
      by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]; ring,
      by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]; ring⟩
  -- `A ≠ J`, since otherwise `J = R`.
  have hne : (j1 - (x * s1 + y * j1)) ^ 2 + (j2 - (x * s2 + y * j2)) ^ 2 ≠ 0 := by
    intro h
    have h1 : j1 - (x * s1 + y * j1) = 0 := by
      nlinarith [sq_nonneg (j1 - (x * s1 + y * j1)), sq_nonneg (j2 - (x * s2 + y * j2))]
    have h2 : j2 - (x * s2 + y * j2) = 0 := by
      nlinarith [sq_nonneg (j1 - (x * s1 + y * j1)), sq_nonneg (j2 - (x * s2 + y * j2))]
    have h3 : j1 ^ 2 + j2 ^ 2 = 0 := by
      linear_combination e2 + 2 * e4 + 2 * o1 * h1 + 2 * o2 * h2
    have h4 : j1 = 0 := by nlinarith [sq_nonneg j1, sq_nonneg j2]
    have h5 : j2 = 0 := by nlinarith [sq_nonneg j1, sq_nonneg j2]
    exact hD (by rw [h4, h5]; ring)
  -- The power of the point `A` with respect to `Ω`.
  have hpow : (x * s1 + y * j1) ^ 2 + (x * s2 + y * j2) ^ 2 =
      μ * ((j1 - (x * s1 + y * j1)) ^ 2 + (j2 - (x * s2 + y * j2)) ^ 2) := by
    have h : (1 - μ) * ((x * s1 + y * j1) ^ 2 + (x * s2 + y * j2) ^ 2 -
        μ * ((j1 - (x * s1 + y * j1)) ^ 2 + (j2 - (x * s2 + y * j2)) ^ 2)) = 0 := by
      linear_combination e3 + (2 - 2 * μ) * e4 - μ * e2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by linarith) hμ
    · linarith
  have key : ((j1 - (x * s1 + y * j1)) ^ 2 + (j2 - (x * s2 + y * j2)) ^ 2) *
      (((x * s1 + y * j1) + μ * (j1 - (x * s1 + y * j1)) - 2 * s1) * (2 * s1 - c1) +
        ((x * s2 + y * j2) + μ * (j2 - (x * s2 + y * j2)) - 2 * s2) * (2 * s2 - c2)) = 0 := by
    linear_combination
      (-((j1 - (x * s1 + y * j1)) * (2 * s1 - c1) +
        (j2 - (x * s2 + y * j2)) * (2 * s2 - c2))) * hpow +
      ((j1 ^ 2 + j2 ^ 2) * (y - 1) + (s1 * j1 + s2 * j2) * (x - 2 * y + 2) -
        2 * (s1 ^ 2 + s2 ^ 2) * x) * (x * e1 + y * e2 + 2 * e4) +
      ((j1 ^ 2 + j2 ^ 2) * (2 * x * y - 2 * x + 3 * y ^ 2 - 6 * y + 3) / 2 +
        (s1 * j1 + s2 * j2) * x * (x + 2 * y - 2) + (s1 ^ 2 + s2 ^ 2) * x ^ 2 / 2) * e5 +
      ((j1 ^ 2 + j2 ^ 2) * y * (2 - y) + (s1 ^ 2 + s2 ^ 2) * x ^ 2) / 2 * e6 -
      (j1 ^ 2 + j2 ^ 2) / 2 * e7
  exact (mul_eq_zero.1 key).resolve_left hne

snip end

problem imo2017_p4 (R S T J A K : Pt) (Ω Γ : EuclideanGeometry.Sphere Pt)
    (hR : R ∈ Ω) (hS : S ∈ Ω) (hRS : R ≠ S) (_hdiam : ¬ Ω.IsDiameter R S)
    (hT : S = midpoint ℝ R T)
    (hJ : J ∈ Ω) (hJarc : line[ℝ, R, S].SOppSide J Ω.center)
    (hJΓ : J ∈ Γ) (hSΓ : S ∈ Γ) (hTΓ : T ∈ Γ)
    (hA : A ∈ Γ) (hAℓ : A ∈ Ω.orthRadius R)
    (_hA : ∃ B ∈ Γ, B ∈ Ω.orthRadius R ∧ dist A R < dist B R)
    (hK : K ∈ Ω) (hKAJ : K ∈ line[ℝ, A, J]) (hKJ : K ≠ J) :
    Γ.IsTangent line[ℝ, K, T] := by
  have hJRS : J ∉ line[ℝ, R, S] := hJarc.left_notMem
  -- Write `K = A + μ (J - A)`.
  obtain ⟨μ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hKAJ
  have hμ : μ ≠ 1 := by
    rintro rfl
    simp at hKJ
  -- The coordinates of `T`.
  have hT0 : T 0 = 2 * S 0 - R 0 := by
    have := congrArg (fun p : Pt ↦ p 0) hT
    simp only [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      invOf_eq_inv] at this
    linarith
  have hT1 : T 1 = 2 * S 1 - R 1 := by
    have := congrArg (fun p : Pt ↦ p 1) hT
    simp only [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      invOf_eq_inv] at this
    linarith
  -- `J` is not on the line `RS`.
  have hD : (S 0 - R 0) * (J 1 - R 1) - (S 1 - R 1) * (J 0 - R 0) ≠ 0 := by
    intro hD
    apply hJRS
    have hs : (S 0 - R 0) ^ 2 + (S 1 - R 1) ^ 2 ≠ 0 := by
      intro h
      apply hRS
      have h0 : S 0 - R 0 = 0 := by nlinarith [sq_nonneg (S 0 - R 0), sq_nonneg (S 1 - R 1)]
      have h1 : S 1 - R 1 = 0 := by nlinarith [sq_nonneg (S 0 - R 0), sq_nonneg (S 1 - R 1)]
      ext i
      fin_cases i
      · exact (sub_eq_zero.1 h0).symm
      · exact (sub_eq_zero.1 h1).symm
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨((J 0 - R 0) * (S 0 - R 0) + (J 1 - R 1) * (S 1 - R 1)) /
      ((S 0 - R 0) ^ 2 + (S 1 - R 1) ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Fin.zero_eta]
      field_simp
      linear_combination (S 1 - R 1) * hD
    · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Fin.mk_one]
      field_simp
      linear_combination -(S 0 - R 0) * hD
  -- Metric relations, in coordinates.
  have dS : dist S Ω.center ^ 2 = dist R Ω.center ^ 2 := by
    rw [EuclideanGeometry.mem_sphere.1 hS, EuclideanGeometry.mem_sphere.1 hR]
  have dJ : dist J Ω.center ^ 2 = dist R Ω.center ^ 2 := by
    rw [EuclideanGeometry.mem_sphere.1 hJ, EuclideanGeometry.mem_sphere.1 hR]
  have dK : dist (AffineMap.lineMap A J μ) Ω.center ^ 2 = dist R Ω.center ^ 2 := by
    rw [EuclideanGeometry.mem_sphere.1 hK, EuclideanGeometry.mem_sphere.1 hR]
  have dT : dist S Γ.center ^ 2 = dist T Γ.center ^ 2 := by
    rw [EuclideanGeometry.mem_sphere.1 hSΓ, EuclideanGeometry.mem_sphere.1 hTΓ]
  have dJ' : dist J Γ.center ^ 2 = dist S Γ.center ^ 2 := by
    rw [EuclideanGeometry.mem_sphere.1 hJΓ, EuclideanGeometry.mem_sphere.1 hSΓ]
  have dA : dist A Γ.center ^ 2 = dist S Γ.center ^ 2 := by
    rw [EuclideanGeometry.mem_sphere.1 hA, EuclideanGeometry.mem_sphere.1 hSΓ]
  have hAR := EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.1 hAℓ
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, hT0, hT1] at dS dJ dK dT dJ' dA
  simp only [vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    Real.inner_apply] at hAR
  have key := aux (Ω.center 0 - R 0) (Ω.center 1 - R 1) (S 0 - R 0) (S 1 - R 1)
    (J 0 - R 0) (J 1 - R 1) (A 0 - R 0) (A 1 - R 1) (Γ.center 0 - R 0) (Γ.center 1 - R 1) μ
    (by linear_combination dS) (by linear_combination dJ) (by linear_combination dK)
    (by linear_combination -hAR) (by linear_combination dT) (by linear_combination dJ')
    (by linear_combination dA) hμ hD
  -- The line `KT` is tangent to `Γ` at `T`.
  refine ⟨T, hTΓ, right_mem_affineSpan_pair ℝ _ T,
    affineSpan_pair_le_of_mem_of_mem ?_ (EuclideanGeometry.Sphere.self_mem_orthRadius _ _)⟩
  rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left]
  simp only [vsub_eq_sub, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    Real.inner_apply, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hT0, hT1]
  linear_combination key

end Imo2017P4
