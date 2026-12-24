/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1964, Problem 3

In triangle ABC of side lengths a, b, c, draw the three tangents to the
incircle parallel to the sides, each cutting off a smaller triangle.
Find the total area of the original incircle and the three incircles of
the smaller triangles in terms of a, b, c.
-/

namespace Imo1964P3

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- The sideline opposite vertex i. -/
noncomputable def side (T : Triangle ℝ Pt) (i : Fin 3) :=
  affineSpan ℝ (Set.range (T.faceOpposite i).points)

/-- U is cut off at vertex i by the other parallel tangent to the incircle. -/
def Cut (T U : Triangle ℝ Pt) (i : Fin 3) : Prop :=
  U.points i = T.points i ∧
  (∀ j, j ≠ i → Sbtw ℝ (T.points i) (U.points j) (T.points j)) ∧
  side U i ∥ side T i ∧ side U i ≠ side T i ∧ T.insphere.IsTangent (side U i)

noncomputable determine answer (a b c : ℝ) : ℝ :=
  let s := (a+b+c)/2
  π * (s-a)*(s-b)*(s-c)/s * (1 + (1-a/s)^2 + (1-b/s)^2 + (1-c/s)^2)

snip begin

noncomputable def length (T : Triangle ℝ Pt) (i : Fin 3) := (T.faceOpposite i).volume

noncomputable def semi (T : Triangle ℝ Pt) := (∑ i, length T i) / 2

lemma semi_pos (T : Triangle ℝ Pt) : 0 < semi T :=
  half_pos (Finset.sum_pos (fun i _ ↦ (T.faceOpposite i).volume_pos) Finset.univ_nonempty)

lemma area (T : Triangle ℝ Pt) : T.volume = T.inradius * semi T := by
  rw [T.volume_eq_inradius_mul]
  unfold semi length
  norm_num
  ring

lemma heron (T : Triangle ℝ Pt) :
    T.inradius ^ 2 * semi T =
      (semi T - length T 0) * (semi T - length T 1) * (semi T - length T 2) := by
  have he (i : Fin 3) : length T i =
      dist (T.points (i.succAbove 0)) (T.points (i.succAbove 1)) := by
    rw [length, Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h := T.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have h₀ : length T 0 = dist (T.points 1) (T.points 2) := he 0
  have h₁ : length T 1 = dist (T.points 0) (T.points 2) := he 1
  have h₂ : length T 2 = dist (T.points 0) (T.points 1) := he 2
  have hs : (length T 2 + length T 1 + length T 0) / 2 = semi T := by
    rw [semi, Fin.sum_univ_three]; ring
  rw [area, ← h₀, ← h₁, ← h₂, hs] at h
  apply mul_left_cancel₀ (semi_pos T).ne'
  linear_combination h

lemma scale {T U : Triangle ℝ Pt} (k : ℝ) (hk : 0 < k)
    (hd : ∀ i j, dist (U.points i) (U.points j) = k * dist (T.points i) (T.points j)) :
    U.inradius = k * T.inradius := by
  have he (i : Fin 3) : length U i = k * length T i := by
    simp only [length, Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove, hd]
  have hs : semi U = k * semi T := by simp only [semi, he, ← Finset.mul_sum]; ring
  have h := heron U
  rw [hs, he, he, he, ← mul_sub, ← mul_sub, ← mul_sub] at h
  apply (sq_eq_sq₀ U.inradius_pos.le (mul_pos hk T.inradius_pos).le).mp
  apply mul_right_cancel₀ (mul_pos hk (semi_pos T)).ne'
  linear_combination h - k^3 * heron T

/-- The opposite point of tangency is the reflection of the original
touchpoint in the incenter. Its signed height is twice the inradius. -/
lemma tangent_height [Fact (finrank ℝ V = 2)] {T U : Triangle ℝ Pt} {i : Fin 3}
    (h : Cut T U i) {X : Pt} (hx : X ∈ side U i) :
    T.signedInfDist i X = 2 * T.inradius := by
  obtain ⟨_, _, hp, hn, ht⟩ := h
  let Y := T.touchpoint ∅ i
  have hy : Y ∈ side T i := T.touchpoint_mem_affineSpan _ _
  have he : side T i = T.insphere.orthRadius Y := by
    apply (T.isTangentAt_insphere_touchpoint i).eq_orthRadius_of_finrank_add_one_eq
    · exact T.inradius_pos.ne'
    rw [direction_affineSpan, (T.faceOpposite i).independent.finrank_vectorSpan
      (n := 1) (by simp), (Fact.out : finrank ℝ V = 2)]
  have he' := ht.eq_orthRadius_or_eq_orthRadius_pointReflection_of_parallel_orthRadius
    (he ▸ hp) (T.touchpoint_mem_insphere i)
  let Z := Equiv.pointReflection T.incenter Y
  have hz : Z ∈ side U i := by
    rw [he'.resolve_left (fun e ↦ hn (e.trans he.symm))]
    exact Sphere.self_mem_orthRadius _ _
  let f := (T.signedInfDist i).toAffineMap
  have zero (P : Pt) (h : P ∈ side T i) : f P = 0 := by
    rw [side, Simplex.range_faceOpposite_points] at h
    exact AffineSubspace.signedInfDist_apply_of_mem _ h
  have hd := AffineSubspace.vsub_mem_direction hx hz
  rw [hp.direction_eq] at hd
  have hy' := (AffineSubspace.vadd_mem_iff_mem_direction _ hy).mpr hd
  have hz' : f Z = 2 * T.inradius := by
    have hi : f T.incenter = T.inradius := T.signedInfDist_incenter i
    unfold Z
    rw [Equiv.pointReflection_apply, f.map_vadd, f.linear_apply_vsub, hi, zero Y hy,
      vsub_eq_sub, vadd_eq_add]; ring
  have h' := zero _ hy'
  rw [f.map_vadd, f.linear_apply_vsub, zero Y hy, vadd_eq_add, vsub_eq_sub, hz'] at h'
  change f X = _
  linarith

lemma cut_radius [Fact (finrank ℝ V = 2)] {T U : Triangle ℝ Pt} {i : Fin 3}
    (h : Cut T U i) : U.inradius = (1 - length T i / semi T) * T.inradius := by
  let k := 1 - length T i / semi T
  have ht : T.height i * length T i = 2 * T.inradius * semi T := by
    have e := T.volume_eq i
    rw [area, Nat.cast_ofNat] at e
    unfold length; linear_combination -2 * e
  have ratio (j : Fin 3) (hj : j ≠ i) :
      0 < k ∧ U.points j = AffineMap.lineMap (T.points i) (T.points j) k := by
    obtain ⟨u, hu, he⟩ := (h.2.1 j hj).mem_image_Ioo
    have eq := tangent_height h (U.points_mem_affineSpan_faceOpposite.mpr hj)
    rw [← he, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring] at eq
    change (1-u)*T.signedInfDist i (T.points i) + u*T.signedInfDist i (T.points j) = _ at eq
    have height : T.signedInfDist i (T.points i) = T.height i := by
      rw [T.signedInfDist_apply_self, ← dist_eq_norm_vsub]; rfl
    rw [height, T.signedInfDist_apply_of_ne hj] at eq
    have e : u = k := by
      unfold k
      have hs := semi_pos T
      field_simp
      apply mul_right_cancel₀ (T.height_pos i).ne'
      linear_combination ht - semi T * eq
    exact e ▸ ⟨hu.1, he.symm⟩
  have hk := (ratio (i+1) (by simp)).1
  have coord (j : Fin 3) : U.points j = AffineMap.lineMap (T.points i) (T.points j) k := by
    by_cases hj : j = i
    · rw [hj, h.1, AffineMap.lineMap_same_apply]
    exact (ratio j hj).2
  apply scale k hk
  intro j l
  rw [dist_eq_norm_vsub V, coord, coord, AffineMap.lineMap_vsub_lineMap,
    AffineMap.lineMap_apply_module, vsub_self, smul_zero, zero_add, norm_smul,
    Real.norm_of_nonneg hk.le, ← dist_eq_norm_vsub]

snip end

problem imo1964_p3 [Fact (finrank ℝ V = 2)] (T : Triangle ℝ Pt) (a b c : ℝ)
    (ha : dist (T.points 1) (T.points 2) = a)
    (hb : dist (T.points 0) (T.points 2) = b)
    (hc : dist (T.points 0) (T.points 1) = c)
    (U : Fin 3 → Triangle ℝ Pt) (hu : ∀ i, Cut T (U i) i) :
    π * T.inradius ^ 2 + ∑ i, π * (U i).inradius ^ 2 = answer a b c := by
  have he (i : Fin 3) : length T i =
      dist (T.points (i.succAbove 0)) (T.points (i.succAbove 1)) := by
    rw [length, Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h₀ : length T 0 = a := (he 0).trans ha
  have h₁ : length T 1 = b := (he 1).trans hb
  have h₂ : length T 2 = c := (he 2).trans hc
  have hs : (a+b+c)/2 = semi T := by rw [semi, Fin.sum_univ_three, h₀, h₁, h₂]
  have hr := (eq_div_iff (semi_pos T).ne').mpr (heron T)
  rw [h₀, h₁, h₂] at hr
  unfold answer
  simp only [Fin.sum_univ_three, cut_radius (hu _), hs, h₀, h₁, h₂, mul_pow, hr]
  ring

end Imo1964P3
