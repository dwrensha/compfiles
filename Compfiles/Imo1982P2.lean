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
# International Mathematical Olympiad 1982, Problem 2

A non-isosceles triangle A₁A₂A₃ is given with sides a₁, a₂, a₃ (aᵢ is the side
opposite Aᵢ). For all i = 1, 2, 3, Mᵢ is the midpoint of side aᵢ, and Tᵢ is the
point where the incircle touches side aᵢ. Denote by Sᵢ the reflection of Tᵢ in
the interior bisector of angle Aᵢ. Prove that the lines M₁S₁, M₂S₂ and M₃S₃
are concurrent.
-/

open Affine EuclideanGeometry

namespace Imo1982P2

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

snip begin

/-
# Solution

Write `a`, `b`, `c` for the side lengths opposite `A`, `B`, `C`. The incircle touches `BC`
at `T = B + l (C - B)` with `l = (a + c - b) / (2a)`, and the bisector at `A` has direction
`(B - A) / c + (C - A) / b`. Reflection in the bisector swaps the unit vectors along `AB`
and `AC`, so

  `S - A = (l b / c) (B - A) + ((1 - l) c / b) (C - A)`.

Using this for each vertex, one checks that `Sᵢ - Sⱼ = k (Mᵢ - Mⱼ)` for all `i`, `j`, where
`k = (b + c - a)(c + a - b)(a + b - c) / (abc)`. (This is `2r / R`: the triangles `S₁S₂S₃`
and `M₁M₂M₃` are homothetic.) Now

  `abc (1 - k) = x (b - c)² + y (c - a)² + z (a - b)²`

with `2x = b + c - a`, `2y = c + a - b`, `2z = a + b - c`, which is positive since the
triangle is not equilateral. So the point `Mᵢ + (Sᵢ - Mᵢ) / (1 - k)` does not depend on
`i`, and it lies on all three lines.
-/

/-- The volume of a side of a triangle. -/
lemma volume_faceOpposite (t : Affine.Triangle ℝ P) {m p q : Fin 3} (hp : p ≠ m) (hq : q ≠ m)
    (hpq : p ≠ q) : (t.faceOpposite m).volume = dist (t.points p) (t.points q) := by
  rw [Affine.Simplex.volume_eq_dist, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  fin_cases m <;> fin_cases p <;> fin_cases q <;>
    first
    | exact absurd rfl hp
    | exact absurd rfl hq
    | exact absurd rfl hpq
    | rfl
    | exact dist_comm _ _

/-- The incenter is the combination of the vertices with weights proportional to the
lengths of the opposite sides. -/
lemma incenter_vsub (t : Affine.Triangle ℝ P) {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    t.incenter -ᵥ t.points x =
      (dist (t.points x) (t.points z) / (dist (t.points y) (t.points z) +
        dist (t.points x) (t.points z) + dist (t.points x) (t.points y))) •
          (t.points y -ᵥ t.points x) +
      (dist (t.points x) (t.points y) / (dist (t.points y) (t.points z) +
        dist (t.points x) (t.points z) + dist (t.points x) (t.points y))) •
          (t.points z -ᵥ t.points x) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {x, y, z} := by
    clear t
    decide +revert
  have hx := volume_faceOpposite t hxy.symm hxz.symm hyz
  have hy := volume_faceOpposite t hxy hyz.symm hxz
  have hz := volume_faceOpposite t hxz hyz hxy
  have hsum : ∑ m, t.excenterWeightsFace ∅ m = dist (t.points y) (t.points z) +
      dist (t.points x) (t.points z) + dist (t.points x) (t.points y) := by
    rw [huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    simp only [Affine.Simplex.excenterWeightsFace_empty, hx, hy, hz]
    ring
  rw [Affine.Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      t.excenterExists_empty.sum_excenterWeights_eq_one (t.points x),
    vadd_vsub, Finset.weightedVSubOfPoint_apply, huniv,
    Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, vsub_self, smul_zero, zero_add]
  simp only [Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div, hsum]
  simp only [Affine.Simplex.excenterWeightsFace_empty, hy, hz]

/-- The position of the point where the incircle touches a side. -/
lemma touchpoint_eq (t : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    t.touchpoint ∅ i = AffineMap.lineMap (t.points j) (t.points k)
      ((dist (t.points j) (t.points k) + dist (t.points i) (t.points j) -
        dist (t.points i) (t.points k)) / (2 * dist (t.points j) (t.points k))) := by
  obtain ⟨l, -, hl⟩ := (t.sbtw_touchpoint_empty hij.symm hjk hik).wbtw
  have horth : inner ℝ (t.touchpoint ∅ i -ᵥ t.incenter) (t.points k -ᵥ t.points j) = 0 := by
    have h := orthogonalProjection_vsub_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (t.faceOpposite i).points)) (t.excenter ∅)
    refine Submodule.inner_left_of_mem_orthogonal ?_ h
    rw [Affine.Simplex.range_faceOpposite_points]
    exact AffineSubspace.vsub_mem_direction
      (mem_affineSpan ℝ (Set.mem_image_of_mem _ hik.symm))
      (mem_affineSpan ℝ (Set.mem_image_of_mem _ hij.symm))
  have hI := incenter_vsub t hij.symm hjk hik
  rw [dist_comm (t.points j) (t.points i)] at hI
  have ha0 : 0 < dist (t.points j) (t.points k) := dist_pos.2 (t.independent.injective.ne hjk)
  have hb0 : 0 < dist (t.points i) (t.points k) := dist_pos.2 (t.independent.injective.ne hik)
  have hc0 : 0 < dist (t.points i) (t.points j) := dist_pos.2 (t.independent.injective.ne hij)
  have hin : inner ℝ (t.points i -ᵥ t.points j) (t.points k -ᵥ t.points j) =
      (dist (t.points i) (t.points j) ^ 2 + dist (t.points j) (t.points k) ^ 2 -
        dist (t.points i) (t.points k) ^ 2) / 2 := by
    have h1 : dist (t.points i) (t.points k) ^ 2 =
        ‖(t.points i -ᵥ t.points j) - (t.points k -ᵥ t.points j)‖ ^ 2 := by
      rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub]
    rw [@norm_sub_sq_real, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (t.points k)] at h1
    linear_combination h1 / 2
  rw [← hl, ← vsub_sub_vsub_cancel_right _ _ (t.points j), hI, AffineMap.lineMap_vsub_left,
    inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hin, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub,
    dist_comm (t.points k)] at horth
  generalize dist (t.points j) (t.points k) = a at *
  generalize dist (t.points i) (t.points k) = b at *
  generalize dist (t.points i) (t.points j) = c at *
  have hS : (b + a + c) ≠ 0 := by positivity
  have key : a * (b + a + c) * (l * (2 * a) - (a + c - b)) = 0 := by
    rw [sub_eq_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hS] at horth
    linear_combination 2 * horth
  have hl' : l = (a + c - b) / (2 * a) :=
    eq_div_of_mul_eq (by positivity)
      (sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (by positivity)))
  rw [← hl, hl']

/-- Reflection in the bisector at `A`, where `p` and `q` are the vectors along the sides
at `A` and the bisector passes through `I`. -/
lemma reflection_bisector {A I X : P} {p q : V} {b c S x₁ x₂ : ℝ} (hc : ‖p‖ = c) (hb : ‖q‖ = b)
    (hc0 : 0 < c) (hb0 : 0 < b) (hS : 0 < S) (hI : I -ᵥ A = (b / S) • p + (c / S) • q)
    (hX : X -ᵥ A = x₁ • p + x₂ • q) :
    reflection line[ℝ, A, I] X -ᵥ A = (x₂ * b / c) • p + (x₁ * c / b) • q := by
  obtain ⟨Q, hQ⟩ : ∃ Q : P, Q = AffineMap.lineMap A I ((x₁ * c + x₂ * b) * S / (2 * b * c)) :=
    ⟨_, rfl⟩
  have hQA : Q -ᵥ A = ((x₁ * c + x₂ * b) / (2 * c)) • p + ((x₁ * c + x₂ * b) / (2 * b)) • q := by
    rw [hQ, AffineMap.lineMap_vsub_left, hI]
    match_scalars <;> field_simp
  have hproj : (orthogonalProjection line[ℝ, A, I] X : P) = Q := by
    rw [coe_orthogonalProjection_eq_iff_mem]
    refine ⟨hQ ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
    rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right, ← vsub_sub_vsub_cancel_right X Q A,
      hX, hQA, hI]
    simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hc, hb, real_inner_comm p q]
    field_simp
    ring
  rw [reflection_apply', hproj, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right Q X A, hX, hQA]
  match_scalars <;> field_simp <;> ring

/-- The reflection of a touchpoint in the bisector at the opposite vertex. -/
lemma vertex (t : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    reflection line[ℝ, t.points i, t.incenter] (t.touchpoint ∅ i) -ᵥ t.points i =
      ((dist (t.points j) (t.points k) + dist (t.points i) (t.points j) -
        dist (t.points i) (t.points k)) / (2 * dist (t.points j) (t.points k)) *
          dist (t.points i) (t.points k) / dist (t.points i) (t.points j)) •
            (t.points j -ᵥ t.points i) +
      ((1 - (dist (t.points j) (t.points k) + dist (t.points i) (t.points j) -
        dist (t.points i) (t.points k)) / (2 * dist (t.points j) (t.points k))) *
          dist (t.points i) (t.points j) / dist (t.points i) (t.points k)) •
            (t.points k -ᵥ t.points i) := by
  have ha0 : 0 < dist (t.points j) (t.points k) := dist_pos.2 (t.independent.injective.ne hjk)
  have hb0 : 0 < dist (t.points i) (t.points k) := dist_pos.2 (t.independent.injective.ne hik)
  have hc0 : 0 < dist (t.points i) (t.points j) := dist_pos.2 (t.independent.injective.ne hij)
  refine reflection_bisector (by rw [← dist_eq_norm_vsub V, dist_comm])
    (by rw [← dist_eq_norm_vsub V, dist_comm]) hc0 hb0 (by positivity)
    (incenter_vsub t hij hik hjk) ?_
  rw [touchpoint_eq t hij hik hjk, AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right (t.points k) (t.points j) (t.points i)]
  module

snip end

problem imo1982_p2 (t : Affine.Triangle ℝ P)
    (hscalene : Function.Injective fun i ↦ dist (t.points (i + 1)) (t.points (i + 2)))
    (M S : Fin 3 → P)
    (hM : ∀ i, M i = midpoint ℝ (t.points (i + 1)) (t.points (i + 2)))
    (hS : ∀ i, S i = reflection line[ℝ, t.points i, t.incenter] (t.touchpoint ∅ i)) :
    ∃ X, ∀ i, X ∈ line[ℝ, M i, S i] := by
  have hne : ∀ i j : Fin 3, i ≠ j → 0 < dist (t.points i) (t.points j) := fun i j h ↦
    dist_pos.2 (t.independent.injective.ne h)
  have ha0 := hne 1 2 (by decide)
  have ha1 := hne 2 0 (by decide)
  have ha2 := hne 0 1 (by decide)
  have h01 : dist (t.points 1) (t.points 2) ≠ dist (t.points 2) (t.points 0) :=
    hscalene.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 : dist (t.points 1) (t.points 2) ≠ dist (t.points 0) (t.points 1) :=
    hscalene.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 : dist (t.points 2) (t.points 0) ≠ dist (t.points 0) (t.points 1) :=
    hscalene.ne (by decide : (1 : Fin 3) ≠ 2)
  have tri0 := dist_triangle (t.points 1) (t.points 0) (t.points 2)
  have tri1 := dist_triangle (t.points 2) (t.points 1) (t.points 0)
  have tri2 := dist_triangle (t.points 0) (t.points 2) (t.points 1)
  rw [dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2)] at tri0
  rw [dist_comm (t.points 2) (t.points 1), dist_comm (t.points 1) (t.points 0)] at tri1
  rw [dist_comm (t.points 0) (t.points 2), dist_comm (t.points 2) (t.points 1)] at tri2
  -- The points `Sᵢ` relative to the vertices.
  have v0 := vertex t (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have v1 := vertex t (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have v2 := vertex t (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  rw [← hS 0, dist_comm (t.points 0) (t.points 2)] at v0
  rw [← hS 1, dist_comm (t.points 1) (t.points 0)] at v1
  rw [← hS 2, dist_comm (t.points 2) (t.points 1)] at v2
  -- The midpoints and the points `Sᵢ` relative to the first vertex.
  have hM0 : M 0 -ᵥ t.points 0 =
      (1 / 2 : ℝ) • (t.points 1 -ᵥ t.points 0) + (1 / 2 : ℝ) • (t.points 2 -ᵥ t.points 0) := by
    rw [hM 0, ← vsub_add_vsub_cancel _ (t.points 1) (t.points 0)]
    change midpoint ℝ (t.points 1) (t.points 2) -ᵥ t.points 1 + _ = _
    rw [midpoint_vsub_left, ← vsub_sub_vsub_cancel_right (t.points 2) (t.points 1) (t.points 0),
      invOf_eq_inv]
    module
  have hM1 : M 1 -ᵥ t.points 0 =
      (0 : ℝ) • (t.points 1 -ᵥ t.points 0) + (1 / 2 : ℝ) • (t.points 2 -ᵥ t.points 0) := by
    rw [hM 1]
    change midpoint ℝ (t.points 2) (t.points 0) -ᵥ t.points 0 = _
    rw [midpoint_vsub_right, invOf_eq_inv]
    module
  have hM2 : M 2 -ᵥ t.points 0 =
      (1 / 2 : ℝ) • (t.points 1 -ᵥ t.points 0) + (0 : ℝ) • (t.points 2 -ᵥ t.points 0) := by
    rw [hM 2]
    change midpoint ℝ (t.points 0) (t.points 1) -ᵥ t.points 0 = _
    rw [midpoint_vsub_left, invOf_eq_inv]
    module
  rw [← vsub_sub_vsub_cancel_right (S 1) (t.points 1) (t.points 0),
    ← vsub_sub_vsub_cancel_right (t.points 2) (t.points 1) (t.points 0),
    ← neg_vsub_eq_vsub_rev (t.points 1) (t.points 0), sub_eq_iff_eq_add] at v1
  rw [← vsub_sub_vsub_cancel_right (S 2) (t.points 2) (t.points 0),
    ← vsub_sub_vsub_cancel_right (t.points 1) (t.points 2) (t.points 0),
    ← neg_vsub_eq_vsub_rev (t.points 2) (t.points 0), sub_eq_iff_eq_add] at v2
  generalize dist (t.points 1) (t.points 2) = a₀ at *
  generalize dist (t.points 2) (t.points 0) = a₁ at *
  generalize dist (t.points 0) (t.points 1) = a₂ at *
  generalize t.points 1 -ᵥ t.points 0 = u at *
  generalize t.points 2 -ᵥ t.points 0 = v at *
  -- The triangle is not equilateral, so the homothety ratio is not `1`.
  obtain ⟨D, hD⟩ : ∃ D, D = a₀ * a₁ * a₂ - (a₁ + a₂ - a₀) * (a₀ + a₂ - a₁) * (a₀ + a₁ - a₂) :=
    ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by
    have e : 2 * D = (a₁ + a₂ - a₀) * (a₁ - a₂) ^ 2 + (a₀ + a₂ - a₁) * (a₂ - a₀) ^ 2 +
        (a₀ + a₁ - a₂) * (a₀ - a₁) ^ 2 := by
      rw [hD]
      ring
    have t1 := mul_nonneg (sub_nonneg.2 tri0) (sq_nonneg (a₁ - a₂))
    have t2 := mul_nonneg (sub_nonneg.2 tri1) (sq_nonneg (a₂ - a₀))
    have t3 := mul_nonneg (sub_nonneg.2 tri2) (sq_nonneg (a₀ - a₁))
    rcases (sub_nonneg.2 tri0).eq_or_lt' with h | h
    · have : 0 < (a₀ + a₂ - a₁) * (a₂ - a₀) ^ 2 :=
        mul_pos (by linarith) (sq_pos_iff.2 (sub_ne_zero.2 (Ne.symm h02)))
      linarith
    · have : 0 < (a₁ + a₂ - a₀) * (a₁ - a₂) ^ 2 :=
        mul_pos (by linarith) (sq_pos_iff.2 (sub_ne_zero.2 h12))
      linarith
  have ha0' := ha0.ne'
  have ha1' := ha1.ne'
  have ha2' := ha2.ne'
  -- The centre of the homothety.
  have key : ∀ {m s : P} {m₁ m₂ s₁ s₂ : ℝ}, m -ᵥ t.points 0 = m₁ • u + m₂ • v →
      s -ᵥ t.points 0 = s₁ • u + s₂ • v →
      AffineMap.lineMap m s (a₀ * a₁ * a₂ / D) -ᵥ t.points 0 =
        (m₁ + a₀ * a₁ * a₂ / D * (s₁ - m₁)) • u + (m₂ + a₀ * a₁ * a₂ / D * (s₂ - m₂)) • v := by
    intro m s m₁ m₂ s₁ s₂ hm hs
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right s m (t.points 0),
      hm, hs]
    module
  have v1' : S 1 -ᵥ t.points 0 =
      (1 - (a₁ + a₀ - a₂) / (2 * a₁) * a₂ / a₀ - (1 - (a₁ + a₀ - a₂) / (2 * a₁)) * a₀ / a₂) • u +
        ((a₁ + a₀ - a₂) / (2 * a₁) * a₂ / a₀) • v := by
    rw [v1]
    module
  have v2' : S 2 -ᵥ t.points 0 = ((1 - (a₂ + a₁ - a₀) / (2 * a₂)) * a₁ / a₀) • u +
      (1 - (a₂ + a₁ - a₀) / (2 * a₂) * a₀ / a₁ -
        (1 - (a₂ + a₁ - a₀) / (2 * a₂)) * a₁ / a₀) • v := by
    rw [v2]
    module
  have h0 := AffineMap.lineMap_mem_affineSpan_pair (a₀ * a₁ * a₂ / D) (M 0) (S 0)
  have h1 : AffineMap.lineMap (M 0) (S 0) (a₀ * a₁ * a₂ / D) ∈ line[ℝ, M 1, S 1] := by
    have e : AffineMap.lineMap (M 0) (S 0) (a₀ * a₁ * a₂ / D) =
        AffineMap.lineMap (M 1) (S 1) (a₀ * a₁ * a₂ / D) := by
      apply vsub_left_cancel (p := t.points 0)
      rw [key hM0 v0, key hM1 v1']
      congr 2 <;> field_simp <;> (subst hD; ring)
    rw [e]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have h2 : AffineMap.lineMap (M 0) (S 0) (a₀ * a₁ * a₂ / D) ∈ line[ℝ, M 2, S 2] := by
    have e : AffineMap.lineMap (M 0) (S 0) (a₀ * a₁ * a₂ / D) =
        AffineMap.lineMap (M 2) (S 2) (a₀ * a₁ * a₂ / D) := by
      apply vsub_left_cancel (p := t.points 0)
      rw [key hM0 v0, key hM2 v2']
      congr 2 <;> field_simp <;> (subst hD; ring)
    rw [e]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  refine ⟨AffineMap.lineMap (M 0) (S 0) (a₀ * a₁ * a₂ / D), fun i ↦ ?_⟩
  fin_cases i
  exacts [h0, h1, h2]

end Imo1982P2
