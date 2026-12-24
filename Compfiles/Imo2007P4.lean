/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2007, Problem 4

The bisector of ∠BCA in triangle ABC meets the circumcircle again at R.
It crosses the perpendicular bisectors of BC and AC at P and Q, respectively.
Write K and L for the midpoints of BC and AC. Show that RPK and RQL
are triangles of equal area.
-/

namespace Imo2007P4

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped RealInnerProductSpace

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

/-- Write CR = p CB + q CA. Equality of the two angles gives p·CB = q·CA.
The circumcircle equation then determines both projections of CR. -/
lemma projections {x y z o : V} {p q : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : ⟪x, y⟫ ≠ ‖x‖ * ‖y‖)
    (he : z = p • x + q • y)
    (ha : InnerProductGeometry.angle x z = InnerProductGeometry.angle z y)
    (h₁ : 2 * ⟪o, x⟫ = ‖x‖ ^ 2) (h₂ : 2 * ⟪o, y⟫ = ‖y‖ ^ 2)
    (h₃ : 2 * ⟪o, z⟫ = ‖z‖ ^ 2) :
    p * ‖x‖ = q * ‖y‖ ∧ p ≠ 0 ∧ q ≠ 0 ∧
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
  have hq : q ≠ 0 := fun hq ↦ mul_ne_zero hp a (by rw [hpq, hq, zero_mul])
  have hsum : p * ‖x‖^2 + q * ‖y‖^2 = p * ⟪z, x⟫ + q * ⟪z, y⟫ := by
    rw [← real_inner_self_eq_norm_sq, he, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, ← he] at h₃
    linear_combination h₃ - p*h₁ - q*h₂
  have hzx : 2 * ⟪z, x⟫ = ‖x‖ * (‖x‖ + ‖y‖) := by
    apply mul_left_cancel₀ (mul_ne_zero hp b)
    linear_combination -‖y‖ * hsum + p * hcos + (⟪z, y⟫ - ‖y‖^2) * hpq
  refine ⟨hpq, hp, hq, hzx, ?_⟩
  apply mul_left_cancel₀ a
  linear_combination ‖y‖ * hzx - 2 * hcos

/-- If T is the intersection on the perpendicular bisector of BC, then
CT / CR = BC / (BC + a). Compute the signed area with this denominator cleared. -/
lemma scaled_area [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {B C R T K : Pt} {a : ℝ} (hb : B ≠ C)
    (ht : T ∈ line[ℝ, C, R]) (hp : T ∈ AffineSubspace.perpBisector B C)
    (hk : K = midpoint ℝ B C)
    (hproj : 2 * ⟪R -ᵥ C, B -ᵥ C⟫ = ‖B -ᵥ C‖ * (‖B -ᵥ C‖ + a)) :
    2 * (‖B -ᵥ C‖ + a) * o.areaForm (T -ᵥ R) (K -ᵥ R) =
      -a * o.areaForm (R -ᵥ C) (B -ᵥ C) := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ht
  have hT : T -ᵥ C = r • (R -ᵥ C) := by rw [← hr, AffineMap.lineMap_vsub_left]
  have h := chord (AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hp)
  rw [hT, real_inner_smul_left] at h
  have he : r * (‖B -ᵥ C‖ + a) = ‖B -ᵥ C‖ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hb))
    linear_combination h - r * hproj
  rw [← vsub_sub_vsub_cancel_right T R C, ← vsub_sub_vsub_cancel_right K R C,
    hT, hk, midpoint_vsub_right, invOf_eq_inv]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    Orientation.areaForm_apply_self]
  linear_combination o.areaForm (R -ᵥ C) (B -ᵥ C) * he

snip end

problem imo2007_p4 [Fact (finrank ℝ V = 2)] (A B C R P Q K L : Pt)
    (ht : AffineIndependent ℝ ![A, B, C]) (hr : R ≠ C)
    (hm : R ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere)
    (ha : ∠ B C R = ∠ R C A)
    (hx : P ∈ line[ℝ, C, R] ⊓ AffineSubspace.perpBisector B C)
    (hy : Q ∈ line[ℝ, C, R] ⊓ AffineSubspace.perpBisector A C)
    (hk : K = midpoint ℝ B C) (hl : L = midpoint ℝ A C) :
    ∃ (h₁ : AffineIndependent ℝ ![R, P, K]) (h₂ : AffineIndependent ℝ ![R, Q, L]),
      (⟨_, h₁⟩ : Triangle ℝ Pt).volume = (⟨_, h₂⟩ : Triangle ℝ Pt).volume := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have hb : B ≠ C := ht.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hc : A ≠ C := ht.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hbc := vsub_ne_zero.mpr hb
  have hac := vsub_ne_zero.mpr hc
  have hn : ⟪B -ᵥ C, A -ᵥ C⟫ ≠ ‖B -ᵥ C‖ * ‖A -ᵥ C‖ := by
    intro he
    have h0 : ∠ B C A = 0 :=
      (InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero hbc hac).mp he
    apply affineIndependent_iff_not_collinear_set.mp ht
    rw [Set.insert_comm A B, Set.pair_comm A C]
    exact collinear_of_angle_eq_zero h0
  have hmem : R ∈ affineSpan ℝ (Set.range t.points) := by
    rw [t.affineSpan_eq_top Fact.out]
    exact AffineSubspace.mem_top ..
  obtain ⟨w, hw, hw'⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hmem
  have he : R -ᵥ C = w 1 • (B -ᵥ C) + w 0 • (A -ᵥ C) := by
    rw [hw', Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw C,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change w 0 • (A -ᵥ C) + w 1 • (B -ᵥ C) + w 2 • (C -ᵥ C) = _
    rw [vsub_self, smul_zero, add_zero, add_comm]
  have hd : dist C t.circumcenter = t.circumradius := t.dist_circumcenter_eq_circumradius 2
  obtain ⟨hpq, _, hq, h₁, h₂⟩ := projections hbc hac (vsub_ne_zero.mpr hr) hn he ha
    (chord ((t.dist_circumcenter_eq_circumradius 1).trans hd.symm))
    (chord ((t.dist_circumcenter_eq_circumradius 0).trans hd.symm))
    (chord ((mem_sphere.mp hm).trans hd.symm))
  have hK := scaled_area o hb hx.1 hx.2 hk h₁
  rw [add_comm ‖B -ᵥ C‖] at h₂
  have hL := scaled_area o hc hy.1 hy.2 hl h₂
  rw [add_comm ‖A -ᵥ C‖] at hL
  -- The two signed areas are opposite and nonzero.
  rw [he, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, o.areaForm_apply_self, smul_zero,
    zero_add, smul_eq_mul] at hK
  rw [he, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, o.areaForm_apply_self, smul_zero,
    add_zero, smul_eq_mul, o.areaForm_swap (B -ᵥ C) (A -ᵥ C)] at hL
  have hb' := norm_pos_iff.mpr hbc
  have hc' := norm_pos_iff.mpr hac
  have heq : o.areaForm (P -ᵥ R) (K -ᵥ R) = -o.areaForm (Q -ᵥ R) (L -ᵥ R) := by
    apply mul_left_cancel₀ (show 2 * (‖B -ᵥ C‖ + ‖A -ᵥ C‖) ≠ 0 by positivity)
    linear_combination hK + hL + o.areaForm (A -ᵥ C) (B -ᵥ C) * hpq
  have hbase : o.areaForm (A -ᵥ C) (B -ᵥ C) ≠ 0 := by
    have hca : AffineIndependent ℝ ![C, A, B] := by
      rw [affineIndependent_iff_not_collinear_set, Set.insert_comm C A, Set.pair_comm C B]
      exact affineIndependent_iff_not_collinear_set.mp ht
    intro hz
    have h := area_sq o hca
    rw [hz] at h
    have := (⟨_, hca⟩ : Triangle ℝ Pt).volume_pos
    nlinarith
  have hP : o.areaForm (P -ᵥ R) (K -ᵥ R) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hK
    exact mul_ne_zero (neg_ne_zero.mpr hc'.ne') (mul_ne_zero hq hbase) hK.symm
  have hQ : o.areaForm (Q -ᵥ R) (L -ᵥ R) ≠ 0 := by simpa [heq] using hP
  have h₁' := independent o hP
  have h₂' := independent o hQ
  refine ⟨h₁', h₂', ?_⟩
  have he' := area_sq o h₁'
  rw [heq, neg_sq, ← area_sq o h₂'] at he'
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    ((sq_eq_sq₀ (by positivity) (by positivity)).mp he')

end Imo2007P4
