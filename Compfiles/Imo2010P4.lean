/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2010, Problem 4

Let P be inside triangle ABC. The lines AP, BP, CP meet its circumcircle
again at K, L, M respectively. The tangent at C meets AB at S.
If SC = SP, prove that MK = ML.
-/

namespace Imo2010P4

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped RealInnerProductSpace

snip begin

/-- Stewart's identity for an arbitrary point on the whole line AB. -/
lemma stewart {A B S : Pt} {r : ℝ} (hs : AffineMap.lineMap A B r = S) (X : Pt) :
    dist S X ^ 2 = (1-r) * dist A X ^ 2 + r * dist B X ^ 2 -
      r * (1-r) * dist A B ^ 2 := by
  rw [← hs, dist_comm A B, dist_eq_norm_vsub V, dist_eq_norm_vsub V A,
    dist_eq_norm_vsub V B X, dist_eq_norm_vsub V B A,
    ← vsub_add_vsub_cancel (AffineMap.lineMap A B r) A X, AffineMap.lineMap_vsub_left,
    ← vsub_add_vsub_cancel B A X, norm_add_sq_real, norm_add_sq_real, real_inner_smul_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The triangles MPK and APC are similar. -/
lemma chord_ratio {s : Sphere Pt} {A C K M P : Pt}
    (ha : A ∈ s) (hc : C ∈ s) (hk : K ∈ s) (hm : M ∈ s)
    (hak : Sbtw ℝ A P K) (hcm : Sbtw ℝ C P M) :
    dist M K * dist A P = dist M P * dist A C := by
  have h := (Sphere.mul_dist_eq_abs_power hak.wbtw.mem_affineSpan ha hk).trans
    (Sphere.mul_dist_eq_abs_power hcm.wbtw.mem_affineSpan hc hm).symm
  rw [dist_comm P A, dist_comm P K, dist_comm P C, dist_comm P M] at h
  have he : ∠ M P K = ∠ A P C := by
    have h₁ := angle_add_angle_eq_pi_of_angle_eq_pi M hak.angle₁₂₃_eq_pi
    rw [angle_comm M P A] at h₁
    linarith [angle_add_angle_eq_pi_of_angle_eq_pi A hcm.angle₁₂₃_eq_pi]
  have hp := dist_ne_zero.mpr hak.ne_left.symm
  rw [dist_mul_of_eq_angle_of_dist_mul A P C M P K (dist M P / dist A P) he
    (by field_simp) (by field_simp; linear_combination h)]
  field_simp

snip end

problem imo2010_p4 [Fact (finrank ℝ V = 2)] (A B C P K L M S : Pt)
    (ht : AffineIndependent ℝ ![A, B, C])
    (hp : P ∈ (⟨_, ht⟩ : Triangle ℝ Pt).interior)
    (hk : K ∈ line[ℝ, A, P]) (hk' : K ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere) (hka : K ≠ A)
    (hl : L ∈ line[ℝ, B, P]) (hl' : L ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere) (hlb : L ≠ B)
    (hm : M ∈ line[ℝ, C, P]) (hm' : M ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere) (hmc : M ≠ C)
    (hs : S ∈ line[ℝ, A, B])
    (htan : (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere.IsTangentAt C line[ℝ, S, C])
    (he : dist S C = dist S P) :
    dist M K = dist M L := by
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  have ha : A ∈ t.circumsphere := t.mem_circumsphere 0
  have hb : B ∈ t.circumsphere := t.mem_circumsphere 1
  have hc : C ∈ t.circumsphere := t.mem_circumsphere 2
  have hP : dist P t.circumsphere.center < t.circumsphere.radius :=
    t.dist_lt_of_mem_interior_of_strictConvexSpace hp
      (fun i ↦ (mem_sphere.mp (t.mem_circumsphere i)).le)
  have between {X Y : Pt} (hx : X ∈ t.circumsphere) (hy : Y ∈ t.circumsphere)
      (hxy : Y ∈ line[ℝ, X, P]) (hne : Y ≠ X) : Sbtw ℝ X P Y :=
    (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ X P)
      (right_mem_affineSpan_pair ℝ X P) hxy).sbtw_of_dist_eq_of_dist_lt
        (mem_sphere.mp hx) hP (mem_sphere.mp hy) hne.symm
  have hak := between ha hk' hk hka
  have hbl := between hb hl' hl hlb
  have hcm := between hc hm' hm hmc
  -- Both C and P lie on the circle of radius √(power S) centered at S.
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hs
  have ratio (X : Pt) (hx : dist S C = dist S X) :
      (1-r) * dist A X ^ 2 + r * dist B X ^ 2 = 0 := by
    have h : t.circumsphere.power S = dist S C ^ 2 := htan.power_eq_dist_sq
    rw [Sphere.power, hx, stewart hr, stewart hr X, mem_sphere.mp ha, mem_sphere.mp hb] at h
    linear_combination -h
  have hratio : dist A C * dist B P = dist B C * dist A P := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    linear_combination (dist B P^2 - dist A P^2) * ratio C rfl -
      (dist B C^2 - dist A C^2) * ratio P he
  apply mul_right_cancel₀ (mul_ne_zero (dist_ne_zero.mpr hak.ne_left.symm)
    (dist_ne_zero.mpr hbl.ne_left.symm))
  linear_combination dist B P * chord_ratio ha hc hk' hm' hak hcm -
    dist A P * chord_ratio hb hc hl' hm' hbl hcm + dist M P * hratio

end Imo2010P4
