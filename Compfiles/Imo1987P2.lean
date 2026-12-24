/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1987, Problem 2

In acute triangle ABC the bisector at A meets BC at L and the circumcircle
again at N. Let K and M be the feet of the perpendiculars from L to AB
and AC. Prove that AKNM has the same area as ABC.
-/

namespace Imo1987P2

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped RealInnerProductSpace Real

snip begin

section

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- The square of twice the area is the square of the signed area form. -/
lemma area_sq {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    (2 * (⟨_, h⟩ : Triangle ℝ Pt).volume) ^ 2 = o.areaForm (B -ᵥ A) (C -ᵥ A) ^ 2 := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  have hb : B ≠ A := h.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hc : C ≠ A := h.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hn := mul_ne_zero (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hb))
    (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hc))
  have he := Real.sin_sq_add_cos_sq (∠ B A C)
  rw [angle, InnerProductGeometry.cos_angle, div_pow, ← eq_sub_iff_add_eq',
    div_eq_iff (pow_ne_zero 2 hn)] at he
  rw [t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)]
  change (2 * (2⁻¹ * dist B A * dist A C * Real.sin (∠ B A C))) ^ 2 = _
  rw [dist_comm A C, dist_eq_norm_vsub V B, dist_eq_norm_vsub V C, angle]
  linear_combination he - o.inner_sq_add_areaForm_sq (B -ᵥ A) (C -ᵥ A)

lemma independent {A B C : Pt} (h : o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0) :
    AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show A ∈ ({A,B,C} : Set Pt) by simp)).mp hc
  obtain ⟨a, ha⟩ := hv B (by simp)
  obtain ⟨b, hb⟩ := hv C (by simp)
  apply h
  rw [ha, hb, vadd_vsub, vadd_vsub, map_smul, map_smul, LinearMap.smul_apply,
    o.areaForm_apply_self, smul_zero, smul_zero]

end

/-- Twice the projection of a circle's center along a chord. -/
lemma chord {O C X : Pt} (h : dist X O = dist C O) :
    2 * ⟪O -ᵥ C, X -ᵥ C⟫ = ‖X -ᵥ C‖ ^ 2 := by
  rw [dist_eq_norm_vsub V, dist_comm C, dist_eq_norm_vsub V,
    ← vsub_sub_vsub_cancel_right X O C] at h
  have he := congrArg (· ^ 2) h
  rw [norm_sub_sq_real, real_inner_comm] at he
  linarith

/-- Write AN = p AB + q AC. Equality of the two angles gives p·AB = q·AC.
The circumcircle equation then determines both projections of AN. -/
lemma projections {x y z o : V} {p q : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : ⟪x, y⟫ ≠ ‖x‖ * ‖y‖)
    (he : z = p • x + q • y)
    (ha : InnerProductGeometry.angle x z = InnerProductGeometry.angle z y)
    (h₁ : 2 * ⟪o, x⟫ = ‖x‖ ^ 2) (h₂ : 2 * ⟪o, y⟫ = ‖y‖ ^ 2)
    (h₃ : 2 * ⟪o, z⟫ = ‖z‖ ^ 2) :
    p * ‖x‖ = q * ‖y‖ ∧
    2 * ⟪z, x⟫ = ‖x‖ * (‖x‖ + ‖y‖) ∧ 2 * ⟪z, y⟫ = ‖y‖ * (‖x‖ + ‖y‖) := by
  have a := norm_ne_zero_iff.mpr hx
  have b := norm_ne_zero_iff.mpr hy
  have c := norm_ne_zero_iff.mpr hz
  have h := congrArg Real.cos ha
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    div_eq_div_iff (mul_ne_zero a c) (mul_ne_zero c b), real_inner_comm z x] at h
  have hcos : ⟪z, x⟫ * ‖y‖ = ⟪z, y⟫ * ‖x‖ := by
    apply mul_right_cancel₀ c
    linear_combination h
  have hpq : p * ‖x‖ = q * ‖y‖ := by
    rw [he, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm x y] at hcos
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination -hcos
  have hp : p ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hpq
    rw [(mul_eq_zero.mp hpq.symm).resolve_right b, zero_smul, zero_smul, zero_add] at he
    exact hz he
  have hsum : p * ‖x‖^2 + q * ‖y‖^2 = p * ⟪z, x⟫ + q * ⟪z, y⟫ := by
    rw [← real_inner_self_eq_norm_sq, he, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, ← he] at h₃
    linear_combination h₃ - p*h₁ - q*h₂
  have hzx : 2 * ⟪z, x⟫ = ‖x‖ * (‖x‖ + ‖y‖) := by
    apply mul_left_cancel₀ (mul_ne_zero hp b)
    linear_combination -‖y‖ * hsum + p * hcos + (⟪z, y⟫ - ‖y‖^2) * hpq
  refine ⟨hpq, hzx, ?_⟩
  apply mul_left_cancel₀ a
  linear_combination ‖y‖ * hzx - 2 * hcos

lemma projection {O X D Y : Pt} (hy : Y = orthogonalProjection line[ℝ, O, X] D) :
    ∃ t : ℝ, Y -ᵥ O = t • (X -ᵥ O) ∧ t * ‖X -ᵥ O‖ ^ 2 = ⟪X -ᵥ O, D -ᵥ O⟫ := by
  have hm : Y ∈ line[ℝ, O, X] := hy ▸ orthogonalProjection_mem _
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have he : Y -ᵥ O = t • (X -ᵥ O) := by rw [← ht, AffineMap.lineMap_vsub_left]
  have hp : ⟪X -ᵥ O, D -ᵥ Y⟫ = 0 := by
    rw [hy]
    exact Submodule.inner_right_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ O X)
        (left_mem_affineSpan_pair ℝ O X)) (vsub_orthogonalProjection_mem_direction_orthogonal _ D)
  rw [← vsub_sub_vsub_cancel_right D Y O, he, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hp
  exact ⟨t, he, (sub_eq_zero.mp hp).symm⟩

/-- Each projection cuts out half the area of ABC, with the sign determined by
which side we project onto. -/
lemma half_area [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {A B C L K N : Pt} {p q r : ℝ} (hb : B ≠ A)
    (hk : K = orthogonalProjection line[ℝ, A, B] L)
    (hl : L -ᵥ A = r • (N -ᵥ A)) (he : N -ᵥ A = p • (B -ᵥ A) + q • (C -ᵥ A))
    (h : r * q * (‖B -ᵥ A‖ + ‖C -ᵥ A‖) = ‖B -ᵥ A‖)
    (hz : 2 * ⟪N -ᵥ A, B -ᵥ A⟫ = ‖B -ᵥ A‖ * (‖B -ᵥ A‖ + ‖C -ᵥ A‖)) :
    2 * o.areaForm (K -ᵥ A) (N -ᵥ A) = o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  obtain ⟨s, hs, hs'⟩ := projection hk
  rw [hl, real_inner_smul_right, real_inner_comm] at hs'
  have hsq : 2 * s * q = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hb)))
    linear_combination 2*q*hs' + r*q*hz + ‖B -ᵥ A‖*h
  rw [hs, he, map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul,
    o.areaForm_apply_self, smul_zero, zero_add, smul_eq_mul, smul_eq_mul]
  linear_combination o.areaForm (B -ᵥ A) (C -ᵥ A) * hsq

snip end

-- Split the quadrilateral along AN.
problem imo1987_p2 [Fact (finrank ℝ V = 2)] (A B C L N K M : Pt)
    (ht : AffineIndependent ℝ ![A, B, C])
    (_ha : ∠ B A C < π / 2) (_hb : ∠ A B C < π / 2) (_hc : ∠ A C B < π / 2)
    (hl : L ∈ line[ℝ, B, C]) (hl' : L ∈ line[ℝ, A, N])
    (hr : N ≠ A) (hm : N ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere)
    (ha : ∠ B A N = ∠ N A C)
    (hk : K = orthogonalProjection line[ℝ, A, B] L)
    (hM : M = orthogonalProjection line[ℝ, A, C] L) :
    ∃ (h₁ : AffineIndependent ℝ ![A, K, N]) (h₂ : AffineIndependent ℝ ![A, M, N]),
      (⟨_, h₁⟩ : Triangle ℝ Pt).volume + (⟨_, h₂⟩ : Triangle ℝ Pt).volume =
        (⟨_, ht⟩ : Triangle ℝ Pt).volume := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have hb : B ≠ A := ht.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hc : C ≠ A := ht.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hba := vsub_ne_zero.mpr hb
  have hca := vsub_ne_zero.mpr hc
  have hn : ⟪B -ᵥ A, C -ᵥ A⟫ ≠ ‖B -ᵥ A‖ * ‖C -ᵥ A‖ := by
    intro he
    have h0 : ∠ B A C = 0 :=
      (InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero hba hca).mp he
    apply affineIndependent_iff_not_collinear_set.mp ht
    rw [Set.insert_comm A B]
    exact collinear_of_angle_eq_zero h0
  have hmem : N ∈ affineSpan ℝ (Set.range t.points) := by
    rw [t.affineSpan_eq_top Fact.out]
    exact AffineSubspace.mem_top ..
  obtain ⟨w, hw, hw'⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
  have he : N -ᵥ A = w 1 • (B -ᵥ A) + w 2 • (C -ᵥ A) := by
    rw [hw', Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw A,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change w 0 • (A -ᵥ A) + w 1 • (B -ᵥ A) + w 2 • (C -ᵥ A) = _
    rw [vsub_self, smul_zero, zero_add]
  have hd : dist A t.circumcenter = t.circumradius := t.dist_circumcenter_eq_circumradius 0
  obtain ⟨hpq, h₁, h₂⟩ := projections hba hca (vsub_ne_zero.mpr hr) hn he ha
    (chord ((t.dist_circumcenter_eq_circumradius 1).trans hd.symm))
    (chord ((t.dist_circumcenter_eq_circumradius 2).trans hd.symm))
    (chord ((mem_sphere.mp hm).trans hd.symm))
  have hbase : o.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
    intro hz
    have h := area_sq o ht
    rw [hz] at h
    have := (⟨_, ht⟩ : Triangle ℝ Pt).volume_pos
    nlinarith
  obtain ⟨r, hr'⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl'
  have hL : L -ᵥ A = r • (N -ᵥ A) := by rw [← hr', AffineMap.lineMap_vsub_left]
  -- Since L lies on BC, its two coefficients sum to one.
  have hsum : r * (w 1 + w 2) = 1 := by
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
    have h : o.areaForm (C -ᵥ B) (L -ᵥ B) = 0 := by
      rw [← hs, AffineMap.lineMap_vsub_left, map_smul, o.areaForm_apply_self, smul_zero]
    rw [← vsub_sub_vsub_cancel_right C B A, ← vsub_sub_vsub_cancel_right L B A, hL, he] at h
    simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, smul_eq_mul,
      o.areaForm_apply_self, o.areaForm_swap (C -ᵥ A) (B -ᵥ A)] at h
    apply mul_right_cancel₀ hbase
    linear_combination -h
  have hK := half_area o hb hk hL he (by linear_combination ‖B -ᵥ A‖*hsum - r*hpq) h₁
  rw [add_comm] at he
  rw [add_comm ‖B -ᵥ A‖] at h₂
  have hM' := half_area o hc hM hL he (by linear_combination ‖C -ᵥ A‖*hsum + r*hpq) h₂
  rw [o.areaForm_swap (C -ᵥ A) (B -ᵥ A)] at hM'
  have hK' := independent o (right_ne_zero_of_mul (hK ▸ hbase :
    2 * o.areaForm (K -ᵥ A) (N -ᵥ A) ≠ 0))
  have hM'' := independent o (right_ne_zero_of_mul (show
    2 * o.areaForm (M -ᵥ A) (N -ᵥ A) ≠ 0 by rw [hM']; exact neg_ne_zero.mpr hbase))
  refine ⟨hK', hM'', ?_⟩
  have eq (X : Pt) (hx : AffineIndependent ℝ ![A, X, N])
      (h : (2 * o.areaForm (X -ᵥ A) (N -ᵥ A)) ^ 2 = o.areaForm (B -ᵥ A) (C -ᵥ A) ^ 2) :
      2 * (⟨_, hx⟩ : Triangle ℝ Pt).volume = t.volume := by
    apply (sq_eq_sq₀ (by positivity) t.volume_pos.le).mp
    rw [mul_pow, ← area_sq o hx, ← area_sq o ht] at h
    dsimp [t]
    linarith
  linarith [eq K hK' (by rw [hK]), eq M hM'' (by rw [hM', neg_sq])]

end Imo1987P2
