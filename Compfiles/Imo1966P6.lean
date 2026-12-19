/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1966, Problem 6

In the interior of sides BC, CA, AB of triangle ABC, any points K, L, M,
respectively, are selected. Prove that the area of at least one of the
triangles AML, BKM, CLK is less than or equal to one quarter of the area
of triangle ABC.
-/

namespace Imo1966P6

open scoped EuclideanGeometry

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-- If `P` is strictly between `X` and `Y`, then `P = lineMap X Y t` for some `t ∈ (0, 1)`. -/
lemma exists_lineMap_of_sbtw {X P Y : Pt} (h : Sbtw ℝ X P Y) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ AffineMap.lineMap X Y t = P := by
  obtain ⟨t, ⟨ht0, ht1⟩, hP⟩ := h.wbtw
  refine ⟨t, lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_, hP⟩
  · rintro rfl
    exact h.ne_left (by simpa using hP.symm)
  · rintro rfl
    exact h.ne_right (by simpa using hP.symm)

/-- If `P = lineMap O X r` and `Q = lineMap O Y s` with `r, s > 0`, where `O, X, Y` are the
vertices of `T_OXY` at distinct indices `i₀, i₁, i₂`, then
`volume(O, P, Q) = r * s * volume(T_OXY)`. -/
lemma volume_corner {O X Y P Q : Pt} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hP : AffineMap.lineMap O X r = P) (hQ : AffineMap.lineMap O Y s = Q)
    (T_OXY T_OPQ : Affine.Triangle ℝ Pt)
    {i₀ i₁ i₂ : Fin 3} (h₁₀ : i₁ ≠ i₀) (h₁₂ : i₁ ≠ i₂) (h₀₂ : i₀ ≠ i₂)
    (h0 : T_OXY.points i₀ = O) (h1 : T_OXY.points i₁ = X) (h2 : T_OXY.points i₂ = Y)
    (hOPQ : T_OPQ.points = ![O, P, Q]) :
    T_OPQ.volume = r * s * T_OXY.volume := by
  have hv1 := T_OPQ.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hv2 := T_OXY.volume_eq_mul_sin h₁₀ h₁₂ h₀₂
  rw [hOPQ] at hv1
  rw [h0, h1, h2] at hv2
  change T_OPQ.volume = 2⁻¹ * dist P O * dist O Q * Real.sin (∠ P O Q) at hv1
  have hPO : P -ᵥ O = r • (X -ᵥ O) := by
    rw [← hP, AffineMap.lineMap_apply, vadd_vsub]
  have hQO : Q -ᵥ O = s • (Y -ᵥ O) := by
    rw [← hQ, AffineMap.lineMap_apply, vadd_vsub]
  have hdP : dist P O = r * dist X O := by
    rw [dist_eq_norm_vsub, hPO, norm_smul, Real.norm_of_nonneg hr.le, dist_eq_norm_vsub]
  have hdQ : dist O Q = s * dist O Y := by
    rw [dist_comm O Q, dist_comm O Y, dist_eq_norm_vsub, hQO, norm_smul,
      Real.norm_of_nonneg hs.le, dist_eq_norm_vsub]
  have hang : ∠ P O Q = ∠ X O Y := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hPO, hQO,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
  rw [hv1, hv2, hdP, hdQ, hang]
  ring

snip end

problem imo1966_p6
    (A B C K L M : Pt)
    (T_ABC : Affine.Triangle ℝ Pt) (hABC : T_ABC.points = ![A, B, C])
    (hK : Sbtw ℝ B K C) (hL : Sbtw ℝ C L A) (hM : Sbtw ℝ A M B)
    (T_AML T_BKM T_CLK : Affine.Triangle ℝ Pt)
    (hAML : T_AML.points = ![A, M, L])
    (hBKM : T_BKM.points = ![B, K, M])
    (hCLK : T_CLK.points = ![C, L, K]) :
    T_AML.volume ≤ T_ABC.volume / 4 ∨
    T_BKM.volume ≤ T_ABC.volume / 4 ∨
    T_CLK.volume ≤ T_ABC.volume / 4 := by
  obtain ⟨x, hx0, hx1, hxK⟩ := exists_lineMap_of_sbtw hK
  obtain ⟨y, hy0, hy1, hyL⟩ := exists_lineMap_of_sbtw hL
  obtain ⟨z, hz0, hz1, hzM⟩ := exists_lineMap_of_sbtw hM
  -- Express each corner triangle's area as a fraction of `T_ABC.volume`.
  have hA : T_ABC.points 0 = A := by simp [hABC]
  have hB : T_ABC.points 1 = B := by simp [hABC]
  have hC : T_ABC.points 2 = C := by simp [hABC]
  have h1 : T_AML.volume = z * (1 - y) * T_ABC.volume := by
    have hyL' : AffineMap.lineMap A C (1 - y) = L := by
      rw [AffineMap.lineMap_apply_one_sub, hyL]
    exact volume_corner hz0 (by linarith) hzM hyL' T_ABC T_AML
      (by decide) (by decide) (by decide) hA hB hC hAML
  have h2 : T_BKM.volume = x * (1 - z) * T_ABC.volume := by
    have hzM' : AffineMap.lineMap B A (1 - z) = M := by
      rw [AffineMap.lineMap_apply_one_sub, hzM]
    exact volume_corner hx0 (by linarith) hxK hzM' T_ABC T_BKM
      (by decide) (by decide) (by decide) hB hC hA hBKM
  have h3 : T_CLK.volume = y * (1 - x) * T_ABC.volume := by
    have hxK' : AffineMap.lineMap C B (1 - x) = K := by
      rw [AffineMap.lineMap_apply_one_sub, hxK]
    exact volume_corner hy0 (by linarith) hyL hxK' T_ABC T_CLK
      (by decide) (by decide) (by decide) hC hA hB hCLK
  -- Since `(z*(1-y)) * (x*(1-z)) * (y*(1-x)) = x(1-x) * y(1-y) * z(1-z) ≤ (1/4)^3`,
  -- at least one of the three factors is at most `1/4`.
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb, hc⟩ := hcon
  have hV_nonneg : 0 ≤ T_ABC.volume := by
    rw [T_ABC.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)]
    have hsin : 0 ≤ Real.sin (∠ (T_ABC.points 0) (T_ABC.points 1) (T_ABC.points 2)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) dist_nonneg) dist_nonneg) hsin
  have hV : 0 < T_ABC.volume := lt_of_le_of_ne hV_nonneg fun h0 => by
    rw [← h0] at h1 ha
    linarith
  have ha' : 1 / 4 < z * (1 - y) := by rw [h1] at ha; nlinarith
  have hb' : 1 / 4 < x * (1 - z) := by rw [h2] at hb; nlinarith
  have hc' : 1 / 4 < y * (1 - x) := by rw [h3] at hc; nlinarith
  have hprod_gt : (1 / 4 : ℝ) ^ 3 < (z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)) := by
    have h12 : (1 / 4 : ℝ) * (1 / 4) < (z * (1 - y)) * (x * (1 - z)) := by nlinarith
    have h123 : (1 / 4 : ℝ) * (1 / 4) * (1 / 4) <
        ((z * (1 - y)) * (x * (1 - z))) * (y * (1 - x)) := by nlinarith
    linarith
  have hq : ∀ t : ℝ, t * (1 - t) ≤ 1 / 4 := fun t => by nlinarith [sq_nonneg (t - 1 / 2)]
  have hprod_le : (x * (1 - x)) * (y * (1 - y)) * (z * (1 - z)) ≤ (1 / 4 : ℝ) ^ 3 := by
    have hxy : (x * (1 - x)) * (y * (1 - y)) ≤ (1 / 4) * (1 / 4) :=
      mul_le_mul (hq x) (hq y) (by nlinarith) (by norm_num)
    have hxyz : (x * (1 - x)) * (y * (1 - y)) * (z * (1 - z)) ≤ (1 / 4) * (1 / 4) * (1 / 4) :=
      mul_le_mul hxy (hq z) (by nlinarith) (by norm_num)
    linarith
  linarith

end Imo1966P6
