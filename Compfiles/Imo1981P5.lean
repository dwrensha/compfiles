/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1981, Problem 5

Three distinct circles of the same radius lie inside a triangle and pass
through a common point O. Each touches two sides of the triangle.
Prove that O, the incenter and the circumcenter are collinear.
-/

namespace Imo1981P5

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

snip begin

/-- Two tangencies determine the two barycentric coordinates away from
vertex i. Both are proportional to those of the incenter. -/
lemma center (T : Triangle ℝ P) (s : Sphere P) (i : Fin 3)
    (hin : s.center ∈ T.closedInterior)
    (ht : ∀ j, j ≠ i → s.IsTangent (affineSpan ℝ (Set.range (T.faceOpposite j).points))) :
    s.center -ᵥ T.incenter =
      (1 - s.radius / T.inradius) • (T.points i -ᵥ T.incenter) := by
  obtain ⟨w, hw, hw', he⟩ := hin
  obtain ⟨u, hu, _, he'⟩ := T.incenter_mem_interior
  have height (j : Fin 3) (v : Fin 3 → ℝ) (hv : ∑ k, v k = 1) :
      T.signedInfDist j (Finset.univ.affineCombination ℝ T.points v) = v j * T.height j := by
    rw [T.signedInfDist_affineCombination j hv, Simplex.height, dist_eq_norm_vsub V]
    rfl
  have weight (j : Fin 3) (hj : j ≠ i) : w j = s.radius / T.inradius * u j := by
    have h₁ := T.abs_signedInfDist_eq_dist_of_mem_affineSpan_range j
      (show s.center ∈ affineSpan ℝ (Set.range T.points) by
        rw [← he]
        exact affineCombination_mem_affineSpan_of_nonempty hw _)
    have h₂ := Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent.mpr (ht j hj)
    have h₃ := h₁.trans h₂
    rw [← he, height j w hw, abs_of_nonneg (mul_nonneg (hw' j).1 (T.height_pos j).le)] at h₃
    have h₄ := T.signedInfDist_incenter j
    rw [← he', height j u hu] at h₄
    apply mul_right_cancel₀ (T.height_pos j).ne'
    rw [mul_assoc, h₄, div_mul_cancel₀ _ T.inradius_pos.ne', h₃]
  have hv : s.center -ᵥ T.points i =
      (s.radius / T.inradius) • (T.incenter -ᵥ T.points i) := by
    rw [← he, ← he', Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      _ _ _ hw (T.points i), Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      _ _ _ hu (T.points i), vadd_vsub, vadd_vsub, Finset.weightedVSubOfPoint_apply,
      Finset.weightedVSubOfPoint_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j = i
    · simp [h]
    rw [weight j h, smul_smul]
  rw [← vsub_add_vsub_cancel s.center (T.points i) T.incenter, hv,
    ← neg_vsub_eq_vsub_rev (T.points i) T.incenter]
  module

snip end

problem imo1981_p5 [Fact (finrank ℝ V = 2)] (T : Triangle ℝ P) (O : P)
    (s : Fin 3 → Sphere P) (hs : Function.Injective s)
    (r : ℝ) (hr : 0 < r) (hrad : ∀ i, (s i).radius = r)
    (ho : ∀ i, O ∈ s i)
    (hin : ∀ i, Metric.closedBall (s i).center r ⊆ T.closedInterior)
    (ht : ∀ i, ∃ j : Fin 3, ∀ k, k ≠ j →
      (s i).IsTangent (affineSpan ℝ (Set.range (T.faceOpposite k).points))) :
    Collinear ℝ ({O, T.incenter, T.circumcenter} : Set P) := by
  choose f hf using ht
  let a := 1 - r / T.inradius
  have h (i : Fin 3) : (s i).center -ᵥ T.incenter = a • (T.points (f i) -ᵥ T.incenter) := by
    rw [center T (s i) (f i) (hin i (Metric.mem_closedBall_self hr.le)) (hf i), hrad]
  have inj : Function.Injective f := by
    intro i j hij
    apply hs
    refine Sphere.ext ((vsub_left_injective T.incenter) ?_) ((hrad i).trans (hrad j).symm)
    dsimp only
    rw [h, h, hij]
  have ha : a ≠ 0 := by
    intro ha
    apply (show (0 : Fin 3) ≠ 1 by decide)
    apply hs
    refine Sphere.ext ((vsub_left_injective T.incenter) ?_) ((hrad 0).trans (hrad 1).symm)
    dsimp only
    rw [h, h, ha, zero_smul, zero_smul]
  -- Undo the homothety. The inverse image of O is equidistant from the vertices.
  let X := a⁻¹ • (O -ᵥ T.incenter) +ᵥ T.incenter
  have hx : X = T.circumcenter := by
    let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
    apply T.eq_circumcenter_of_dist_eq (r := ‖a⁻¹‖ * r)
    · rw [T.affineSpan_eq_top Fact.out]
      exact AffineSubspace.mem_top ℝ V _
    intro j
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective inj j
    have hv : T.points (f i) -ᵥ X = a⁻¹ • ((s i).center -ᵥ O) := by
      rw [← vsub_sub_vsub_cancel_right (T.points (f i)) X T.incenter,
        ← vsub_sub_vsub_cancel_right (s i).center O T.incenter, h, smul_sub,
        inv_smul_smul₀ ha, show X -ᵥ T.incenter = a⁻¹ • (O -ᵥ T.incenter) from vadd_vsub _ _]
    rw [dist_eq_norm_vsub V, hv, norm_smul, ← dist_eq_norm_vsub, dist_comm,
      mem_sphere.mp (ho i), hrad]
  rw [← hx, Set.pair_comm, Set.insert_comm, Set.pair_comm]
  exact collinear_insert_of_mem_affineSpan_pair
    (smul_vsub_vadd_mem_affineSpan_pair a⁻¹ T.incenter O)

end Imo1981P5
