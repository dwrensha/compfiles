/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Geometry.Euclidean.Angle.Incenter
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1989, Problem 2

Let A₁, B₁, C₁ be the second intersections of the internal bisectors of
triangle ABC with its circumcircle. Let A₀, B₀, C₀ be its excenters, each
on the corresponding internal bisector and the other two external bisectors.
Prove that [A₀B₀C₀] = 2 [AC₁BA₁CB₁] ≥ 4 [ABC].
-/

namespace Imo1989P2

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

local notation "ω" => Module.Oriented.positiveOrientation.areaForm

/-- Unsigned area of a triangle. -/
noncomputable def triArea (A B C : Pt) : ℝ :=
  |ω (B -ᵥ A) (C -ᵥ A)| / 2

/-- Unsigned area of a convex hexagon in boundary order, by the shoelace formula. -/
noncomputable def hexArea (A B C D E F : Pt) : ℝ :=
  |ω (B -ᵥ A) (C -ᵥ A) + ω (C -ᵥ A) (D -ᵥ A) +
    ω (D -ᵥ A) (E -ᵥ A) + ω (E -ᵥ A) (F -ᵥ A)| / 2

snip begin

omit [Module.Oriented ℝ V (Fin 2)] [Fact (finrank ℝ V = 2)] in
lemma pole (t : Triangle ℝ Pt) (i : Fin 3) :
    t.southPole i = midpoint ℝ t.incenter (t.excenter {i}) := by
  have hi : dist t.incenter t.circumsphere.center < t.circumsphere.radius :=
    t.dist_lt_of_mem_interior_of_strictConvexSpace t.incenter_mem_interior
      (fun j ↦ (mem_sphere.mp (t.mem_circumsphere j)).le)
  have hn : t.southPole i ≠ t.points i := (Sphere.sbtw_secondInter
    (t.mem_circumsphere i) hi).left_ne_right.symm
  have hs := t.nsPole_mem_affineSpan_pair {i} i
  rw [t.nsPole_singleton_self i] at hs
  have hl : line[ℝ, t.points i, t.incenter] = line[ℝ, t.points i, t.excenter {i}] :=
    (affineSpan_pair_eq_of_right_mem_of_ne (t.southPole_mem_affineSpan_pair i) hn).symm.trans
      (affineSpan_pair_eq_of_right_mem_of_ne hs hn)
  have hh := t.southPole_mem_affineSpan_pair i
  have he := right_mem_affineSpan_pair ℝ (t.points i) (t.excenter {i})
  rw [← hl] at he
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ (t.points i) t.incenter)
    he (t.excenter_singleton_ne_incenter i).symm] at hh
  obtain ⟨j, hij⟩ := exists_ne i
  have eq := (t.dist_southPole_point_eq_dist_southPole_incenter hij.symm).symm.trans
    (t.dist_southPole_point_eq_dist_southPole_excenter hij.symm)
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hh
  rw [← hr, dist_lineMap_left, dist_lineMap_right,
    mul_left_inj' (dist_ne_zero.mpr (t.excenter_singleton_ne_incenter i).symm),
    Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs] at eq
  rw [← hr, show r = (⅟2 : ℝ) by rw [invOf_eq_inv]; rcases eq with h|h <;> linarith]
  rfl

omit [Module.Oriented ℝ V (Fin 2)] [Fact (finrank ℝ V = 2)] in
lemma ex (t : Triangle ℝ Pt) (i : Fin 3) :
    t.excenter {i} -ᵥ t.points 0 =
      (t.excenterWeights {i} 1) • (t.points 1 -ᵥ t.points 0) +
      (t.excenterWeights {i} 2) • (t.points 2 -ᵥ t.points 0) := by
  rw [t.excenter_eq_affineCombination, ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub
    _ _ _ _ (t.excenterExists_singleton i).sum_excenterWeights_eq_one, Fin.sum_univ_three,
    vsub_self, smul_zero, zero_add]

lemma bound {a b c : ℝ} (hx : 0 < -a+b+c) (hy : 0 < a+-b+c) (hz : 0 < a+b+-c) :
    4 ≤ 4*a*b*c/((-a+b+c)*(a+-b+c)*(a+b+-c)) := by
  rw [le_div_iff₀ (by positivity)]
  linear_combination (1/2) * mul_nonneg hx.le (sq_nonneg ((a+-b+c)-(a+b+-c))) +
    (1/2) * mul_nonneg hy.le (sq_nonneg ((a+b+-c)-(-a+b+c))) +
    (1/2) * mul_nonneg hz.le (sq_nonneg ((-a+b+c)-(a+-b+c)))

set_option maxHeartbeats 600000 in
lemma areas (A B C I X Y Z : Pt) (a b c : ℝ)
    (hx : 0 < -a+b+c) (hy : 0 < a+-b+c) (hz : 0 < a+b+-c)
    (ex : X -ᵥ A = ((-a+b+c)⁻¹*b) • (B -ᵥ A) + ((-a+b+c)⁻¹*c) • (C -ᵥ A))
    (ey : Y -ᵥ A = ((a+-b+c)⁻¹ * -b) • (B -ᵥ A) + ((a+-b+c)⁻¹*c) • (C -ᵥ A))
    (ez : Z -ᵥ A = ((a+b+-c)⁻¹*b) • (B -ᵥ A) + ((a+b+-c)⁻¹ * -c) • (C -ᵥ A)) :
    triArea X Y Z = 2 * hexArea A (midpoint ℝ I Z) B (midpoint ℝ I X) C (midpoint ℝ I Y) ∧
    4 * triArea A B C ≤ triArea X Y Z := by
  let k := 4*a*b*c/((-a+b+c)*(a+-b+c)*(a+b+-c))
  have hk : 4 ≤ k := bound hx hy hz
  have e : ω (Y -ᵥ X) (Z -ᵥ X) = k * ω (B -ᵥ A) (C -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right Y X A, ← vsub_sub_vsub_cancel_right Z X A, ex, ey, ez]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, Orientation.areaForm_apply_self,
      Module.Oriented.positiveOrientation.areaForm_swap (C -ᵥ A) (B -ᵥ A)]
    unfold k
    field_simp
    ring
  have e' : 2 * (ω (midpoint ℝ I Z -ᵥ A) (B -ᵥ A) + ω (B -ᵥ A) (midpoint ℝ I X -ᵥ A) +
      ω (midpoint ℝ I X -ᵥ A) (C -ᵥ A) + ω (C -ᵥ A) (midpoint ℝ I Y -ᵥ A)) =
      k * ω (B -ᵥ A) (C -ᵥ A) := by
    rw [midpoint_vsub, midpoint_vsub, midpoint_vsub, invOf_eq_inv, ex, ey, ez]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Orientation.areaForm_apply_self,
      Module.Oriented.positiveOrientation.areaForm_swap (C -ᵥ A) (B -ᵥ A),
      Module.Oriented.positiveOrientation.areaForm_swap (I -ᵥ A) (B -ᵥ A),
      Module.Oriented.positiveOrientation.areaForm_swap (I -ᵥ A) (C -ᵥ A)]
    unfold k
    field_simp
    ring
  unfold triArea hexArea
  rw [e]
  constructor
  · rw [← e', abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  · rw [abs_mul, abs_of_pos (show 0 < k by linarith)]
    linarith [mul_le_mul_of_nonneg_right hk (abs_nonneg (ω (B -ᵥ A) (C -ᵥ A)))]

snip end

problem imo1989_p2 (t : Triangle ℝ Pt) :
    triArea (t.excenter {0}) (t.excenter {1}) (t.excenter {2}) =
      2 * hexArea (t.points 0) (t.southPole 2) (t.points 1) (t.southPole 0)
        (t.points 2) (t.southPole 1) ∧
    4 * triArea (t.points 0) (t.points 1) (t.points 2) ≤
      triArea (t.excenter {0}) (t.excenter {1}) (t.excenter {2}) := by
  rw [pole, pole, pole]
  apply areas _ _ _ _ _ _ _ (t.height 0)⁻¹ (t.height 1)⁻¹ (t.height 2)⁻¹
  · simpa [Fin.sum_univ_three, Simplex.excenterWeightsUnnorm] using
      t.sum_excenterWeightsUnnorm_singleton_pos 0
  · simpa [Fin.sum_univ_three, Simplex.excenterWeightsUnnorm] using
      t.sum_excenterWeightsUnnorm_singleton_pos 1
  · simpa [Fin.sum_univ_three, Simplex.excenterWeightsUnnorm] using
      t.sum_excenterWeightsUnnorm_singleton_pos 2
  all_goals
    rw [ex]
    simp [Simplex.excenterWeights, Simplex.excenterWeightsUnnorm, Fin.sum_univ_three]

end Imo1989P2
