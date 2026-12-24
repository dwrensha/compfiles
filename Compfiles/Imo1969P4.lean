/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1969, Problem 4

Let C lie on the semicircle with diameter AB, with perpendicular foot D on AB.
In addition to the incircle of ABC, consider the two circles inscribed in
the regions bounded by CD, AB and the semicircle. Show that the three circles
have another common tangent besides AB.
-/

namespace Imo1969P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Tangencies to the bounding segments and to the semicircle. -/
def Inscribed (A B C D : Pt) (s : Sphere Pt) : Prop :=
  0 < s.radius ∧ s.IsIntTangent (Sphere.ofDiameter A B) ∧
  ∃ E F : Pt, Sbtw ℝ D E A ∧ Sbtw ℝ D F C ∧
    s.IsTangentAt E line[ℝ, A, B] ∧ s.IsTangentAt F line[ℝ, D, C]

variable [Fact (finrank ℝ V = 2)]

snip begin

-- As in https://eulersolve.org/imo/1969/4/, we show that the incenter
-- of ABC is the midpoint of the two other centers, then reflect AB.

lemma coordinates {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫ = 0) (h : ⟪w,u⟫ = 0) (k : ⟪w,v⟫ = 0) : w = 0 := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have hx := o.inner_mul_areaForm_sub w u v
  have hy := o.inner_sq_add_areaForm_sq u v
  rw [h,k, zero_mul, mul_zero, sub_zero] at hx
  rw [ho, hu, hv] at hy
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx.symm).resolve_right
    (fun he ↦ by rw [he] at hy; norm_num at hy)))

omit [Fact (finrank ℝ V = 2)] in
lemma along {A D E : Pt} {u : V} (h : Sbtw ℝ D E A) (ha : A -ᵥ D = dist A D • u) :
    E -ᵥ D = dist E D • u := by
  obtain ⟨t, ht, rfl⟩ := h.mem_image_Ioo
  rw [AffineMap.lineMap_vsub_left, dist_eq_norm_vsub V, AffineMap.lineMap_vsub_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, ← dist_eq_norm_vsub, ha, mul_smul]

omit [Fact (finrank ℝ V = 2)] in
lemma opposite {A B D : Pt} {u : V} (h : Sbtw ℝ A D B)
    (ha : A -ᵥ D = dist A D • u) : B -ᵥ D = dist B D • (-u) := by
  obtain ⟨_,t,ht,he⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h.angle₁₂₃_eq_pi
  have k := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht, ← dist_eq_norm_vsub,
    ← dist_eq_norm_vsub] at k
  rw [ha] at he
  rw [he, k, mul_smul, neg_smul, smul_neg, smul_neg, neg_neg]

omit [Fact (finrank ℝ V = 2)] in
lemma component {D E : Pt} {u : V} {s : Sphere Pt} {L : AffineSubspace ℝ Pt}
    (he : s.IsTangentAt E L) (hd : D ∈ L) (hne : E ≠ D)
    (hu : ‖u‖ = 1) (hp : E -ᵥ D = dist E D • u) :
    ⟪s.center -ᵥ D,u⟫ = dist E D := by
  have h := he.inner_left_eq_zero_of_mem hd
  rw [← neg_vsub_eq_vsub_rev E D, hp, inner_neg_left, neg_eq_zero, real_inner_smul_left] at h
  have hk := (mul_eq_zero.mp h).resolve_left (dist_ne_zero.mpr hne)
  rw [← vsub_add_vsub_cancel s.center E D, inner_add_left, ← neg_vsub_eq_vsub_rev E s.center,
    inner_neg_left, real_inner_comm u _, hk, hp, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hu]
  ring

lemma corner {A B C D E F : Pt} {u v : V} {s : Sphere Pt}
    (h : Sbtw ℝ A D B) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    (ha : A -ᵥ D = dist A D • u) (hc : C -ᵥ D = dist C D • v)
    (hb : dist B C ^ 2 = dist A B * dist B D)
    (hi : s.IsIntTangent (Sphere.ofDiameter A B))
    (he : Sbtw ℝ D E A) (hf : Sbtw ℝ D F C)
    (te : s.IsTangentAt E line[ℝ,A,B]) (tf : s.IsTangentAt F line[ℝ,D,C]) :
    s.center -ᵥ D = (dist B C - dist B D) • (u+v) := by
  have hd := left_mem_affineSpan_pair ℝ D C
  have ht := te.dist_eq_of_mem_of_mem tf h.wbtw.mem_affineSpan hd
  rw [dist_comm D E, dist_comm D F] at ht
  have hE := along he ha
  have hF := along hf hc
  have h₁ := component te h.wbtw.mem_affineSpan he.ne_left hu hE
  have h₂ := component tf hd hf.ne_left hv hF
  rw [← ht] at h₂
  have h₃ : s.center -ᵥ D = dist E D • (u+v) := by
    apply sub_eq_zero.mp
    apply coordinates hu hv ho <;>
      rw [inner_sub_left, real_inner_smul_left, inner_add_left] <;>
      simp [ho, real_inner_comm u v, h₁, h₂, hu, hv]
  have hr : s.radius = dist E D := by
    rw [← mem_sphere'.mp te.mem_sphere, dist_eq_norm_vsub V,
      ← vsub_sub_vsub_cancel_right s.center E D, h₃, hE, smul_add, add_sub_cancel_left,
      norm_smul, hv, mul_one, Real.norm_eq_abs, abs_dist]
  have h₄ := hi.dist_center
  change dist s.center (midpoint ℝ A B) = dist A B / 2 - s.radius at h₄
  have hm : midpoint ℝ A B -ᵥ D = ((dist A D - dist B D)/2) • u := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ A B) A D, midpoint_vsub_left, invOf_eq_inv,
      ← vsub_sub_vsub_cancel_right B A D, opposite h ha, ha]
    module
  have h₅ : (dist A B / 2 - dist E D)^2 =
      (dist E D - (dist A D - dist B D)/2)^2 + dist E D ^ 2 := by
    rw [← hr, ← h₄, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right s.center _ D,
      h₃, hm, hr, smul_add, add_sub_right_comm, ← sub_smul, norm_add_sq_real,
      norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, ho]
    ring
  have hab := h.wbtw.dist_add_dist
  rw [dist_comm D B] at hab
  have hk : dist E D + dist B D = dist B C := by
    apply (sq_eq_sq₀ (by positivity) dist_nonneg).mp
    rw [← hab] at h₅ hb
    linarith
  rw [h₃, ← hk, add_sub_cancel_right]

omit [Fact (finrank ℝ V = 2)] in
lemma center {P Q R T O : Pt} (h : AffineIndependent ℝ ![P, Q, R]) :
    (⟨_, h⟩ : Triangle ℝ Pt).incenter = O ↔
      dist Q R • (P -ᵥ T) + dist P R • (Q -ᵥ T) + dist P Q • (R -ᵥ T) =
        (dist Q R + dist P R + dist P Q) • (O -ᵥ T) := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  have hf : ∀ i : Fin 3, (t.faceOpposite i).volume =
      dist (t.points (i.succAbove 0)) (t.points (i.succAbove 1)) := fun i ↦ by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h0 : (t.faceOpposite 0).volume = dist Q R := hf 0
  have h1 : (t.faceOpposite 1).volume = dist P R := hf 1
  have h2 : (t.faceOpposite 2).volume = dist P Q := hf 2
  have hsum : ∑ i, (t.faceOpposite i).volume = dist Q R + dist P R + dist P Q :=
    (Fin.sum_univ_three _).trans (by rw [h0, h1, h2])
  have hp := dist_pos.mpr (show Q ≠ R from h.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hn : dist Q R + dist P R + dist P Q ≠ 0 := by positivity
  change t.incenter = O ↔ _
  rw [← (vsub_left_injective T).eq_iff, Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      t.excenterExists_empty.sum_excenterWeights_eq_one T, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Simplex.excenterWeights_eq_excenterWeightsFace_div,
    Simplex.excenterWeightsFace_empty, hsum, h0, h1, h2, div_eq_inv_mul, mul_smul,
    ← smul_add, inv_smul_eq_iff₀ hn]
  rfl

omit [Fact (finrank ℝ V = 2)] in
lemma coeffs {a b c x y h : ℝ} (ha : a^2 = c*x) (hb : b^2 = c*y) (hc : x+y = c)
    (hh : h^2 = x*y) (ha' : 0 < a) (hb' : 0 < b) (hc' : 0 < c) (hh' : 0 < h) :
    (c+b+a) * ((b-y) - (a-x)) = 2*(b*x-a*y) ∧
    (c+b+a) * ((b-y) + (a-x)) = 2*c*h := by
  have he : c*h = a*b := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, ha, hb, hh]
    ring
  rw [mul_assoc 2 c h, he]
  subst c
  constructor <;> linarith

omit [Fact (finrank ℝ V = 2)] in
lemma midpoint_center {A B C D J K : Pt} {u v : V}
    (ht : AffineIndependent ℝ ![A,B,C]) (hd : Sbtw ℝ A D B) (hne : C ≠ D)
    (ha : A -ᵥ D = dist A D • u) (hc : C -ᵥ D = dist C D • v)
    (h₁ : dist A C ^ 2 = dist A B * dist A D) (h₂ : dist B C ^ 2 = dist A B * dist B D)
    (h₃ : dist C D ^ 2 = dist A D * dist B D)
    (hj : J -ᵥ D = (dist B C - dist B D) • (u+v))
    (hk : K -ᵥ D = (dist A C - dist A D) • (-u+v)) :
    (⟨_,ht⟩ : Triangle ℝ Pt).incenter = midpoint ℝ J K := by
  have h := hd.wbtw.dist_add_dist
  rw [dist_comm D B] at h
  have hab := dist_pos.mpr hd.left_ne_right
  have hac := dist_pos.mpr (show A ≠ C from ht.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have hbc := dist_pos.mpr (show B ≠ C from ht.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  obtain ⟨hx,hy⟩ := coeffs h₁ h₂ h h₃ hac hbc hab (dist_pos.mpr hne)
  have hm : midpoint ℝ J K -ᵥ D =
      (((dist B C - dist B D) - (dist A C - dist A D))/2) • u +
      (((dist B C - dist B D) + (dist A C - dist A D))/2) • v := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ J K) J D, midpoint_vsub_left, invOf_eq_inv,
      ← vsub_sub_vsub_cancel_right K J D, hj, hk]
    module
  rw [center (T := D), hm, opposite hd ha, ha, hc,
    add_comm (dist B C + dist A C), ← add_assoc (dist A B), smul_add,
    smul_smul _ (_/2), smul_smul _ (_/2), ← mul_div_assoc, ← mul_div_assoc, hx, hy]
  module

omit [Fact (finrank ℝ V = 2)] in
lemma reflect_tangent {A B : Pt} {s : Sphere Pt} (f : Pt ≃ᵃⁱ[ℝ] Pt)
    (hf : f s.center = s.center) (ht : s.IsTangent line[ℝ,A,B]) :
    s.IsTangent line[ℝ,f A,f B] := by
  rw [← Sphere.infDist_eq_radius_iff_isTangent]
  have hm : (line[ℝ,f A,f B] : Set Pt) = f '' (line[ℝ,A,B] : Set Pt) := by
    change _ = ((line[ℝ,A,B]).map f.toAffineEquiv.toAffineMap : Set Pt)
    rw [AffineSubspace.map_span, Set.image_pair]
    rfl
  rw [hm, ← hf, Metric.infDist_image f.isometry, ht.infDist_eq_radius]

omit [Fact (finrank ℝ V = 2)] in
lemma different {A B E G : Pt} {s t : Sphere Pt} (he : E ≠ G) (hr : 0 < s.radius)
    (h : s.IsTangentAt E line[ℝ,A,B]) (k : t.IsTangentAt G line[ℝ,A,B]) :
    line[ℝ,reflection line[ℝ,s.center,t.center] A, reflection line[ℝ,s.center,t.center] B] ≠
      line[ℝ,A,B] := by
  let f := reflection line[ℝ,s.center,t.center]
  have ha := (reflection_eq_self_iff _).mpr (left_mem_affineSpan_pair ℝ s.center t.center)
  have hb := (reflection_eq_self_iff _).mpr (right_mem_affineSpan_pair ℝ s.center t.center)
  change f s.center = s.center at ha
  change f t.center = t.center at hb
  intro e
  have hmap : ∀ X ∈ line[ℝ,A,B], f X ∈ line[ℝ,A,B] := by
    intro X hX
    have hm : f X ∈ (line[ℝ,A,B]).map f.toAffineEquiv.toAffineMap :=
      ⟨X,hX,rfl⟩
    rw [AffineSubspace.map_span, Set.image_pair] at hm
    exact e ▸ (show f X ∈ line[ℝ,f A,f B] from hm)
  have he' : E ∈ line[ℝ,s.center,t.center] := by
    apply (reflection_eq_self_iff _).mp
    apply h.eq_of_mem_of_mem _ (hmap E h.mem_space)
    rw [mem_sphere, ← ha, f.isometry.dist_eq, mem_sphere.mp h.mem_sphere]
  have hg' : G ∈ line[ℝ,s.center,t.center] := by
    apply (reflection_eq_self_iff _).mp
    apply k.eq_of_mem_of_mem _ (hmap G k.mem_space)
    rw [mem_sphere, ← hb, f.isometry.dist_eq, mem_sphere.mp k.mem_sphere]
  have hl := (affineSpan_pair_eq_of_mem_of_mem_of_ne h.mem_space k.mem_space he).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne he' hg' he)
  have hmem : s.center ∈ line[ℝ,A,B] := hl.symm ▸ left_mem_affineSpan_pair _ _ _
  exact h.isTangent.notMem_of_dist_lt (by rwa [dist_self]) hmem

snip end

problem imo1969_p4 (A B C D : Pt) (s t : Sphere Pt)
    (ht : AffineIndependent ℝ ![A,B,C]) (hc : C ∈ Sphere.ofDiameter A B)
    (hd : Sbtw ℝ A D B) (ho : ∠ A D C = π/2)
    (hs : Inscribed A B C D s) (hk : Inscribed B A C D t) :
    ∃ X Y : Pt, X ≠ Y ∧ line[ℝ,X,Y] ≠ line[ℝ,A,B] ∧
      (⟨_,ht⟩ : Triangle ℝ Pt).insphere.IsTangent line[ℝ,X,Y] ∧
      s.IsTangent line[ℝ,X,Y] ∧ t.IsTangent line[ℝ,X,Y] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  obtain ⟨hr, hi, E, F, he, hf, te, tf⟩ := hs
  obtain ⟨_, hj, G, H, hg, hh, tg, th⟩ := hk
  have hne := hf.left_ne_right.symm
  let u := (dist A D)⁻¹ • (A -ᵥ D)
  let v := (dist C D)⁻¹ • (C -ᵥ D)
  have ha : A -ᵥ D = dist A D • u := (smul_inv_smul₀ (dist_ne_zero.mpr hd.left_ne) _).symm
  have hv : C -ᵥ D = dist C D • v := (smul_inv_smul₀ (dist_ne_zero.mpr hne) _).symm
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, ← dist_eq_norm_vsub, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (dist_pos.mpr hd.left_ne)), inv_mul_cancel₀ (dist_ne_zero.mpr hd.left_ne)]
  have hv' : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, ← dist_eq_norm_vsub, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (dist_pos.mpr hne)), inv_mul_cancel₀ (dist_ne_zero.mpr hne)]
  have huv : ⟪u,v⟫ = 0 := by
    unfold u v
    rw [real_inner_smul_left, real_inner_smul_right,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr ho, mul_zero, mul_zero]
  have ho' : ∠ B D C = π/2 := by
    rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, opposite hd ha, hv,
      real_inner_smul_left, real_inner_smul_right, inner_neg_left, huv, neg_zero, mul_zero, mul_zero]
  have hx := Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.mpr hc
  have h₁ := dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two' hd ho hx
  have h₂ := dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two' hd.symm ho'
    ((angle_comm B C A).trans hx)
  have h₃ := dist_sq_eq_dist_mul_dist_of_angle_eq_pi_div_two hd ho hx
  rw [dist_comm B A] at h₂
  have hs' := corner hd hu hv' huv ha hv h₂ hi he hf te tf
  have hk' := corner hd.symm (u := -u) (by rw [norm_neg,hu]) hv' (by rw [inner_neg_left,huv,neg_zero])
    (opposite hd ha) hv (by rw [dist_comm B A]; exact h₁) hj hg hh tg th
  have hm := midpoint_center ht hd hne ha hv h₁ h₂ h₃ hs' hk'
  let f := reflection line[ℝ,s.center,t.center]
  rw [Set.pair_comm B A] at tg
  have heg : E ≠ G := by
    intro e
    have h₄ := along he ha
    rw [e, along hg (opposite hd ha)] at h₄
    have h₅ := smul_right_injective V (dist_ne_zero.mpr hg.ne_left) h₄
    have h₆ := congrArg (fun w ↦ ⟪u,w⟫) h₅
    norm_num [hu] at h₆
  refine ⟨f A, f B, f.injective.ne hd.left_ne_right, different heg hr te tg,
    reflect_tangent f ?_ ?_, reflect_tangent f ?_ te.isTangent, reflect_tangent f ?_ tg.isTangent⟩
  · rw [Simplex.insphere_center, hm]
    exact (reflection_eq_self_iff _).mpr (wbtw_midpoint ℝ _ _).mem_affineSpan
  · let T : Triangle ℝ Pt := ⟨_, ht⟩
    have hl : Set.range (T.faceOpposite 2).points = {A,B} := by
      ext X
      rw [Set.mem_range, Fin.exists_fin_two, Simplex.faceOpposite_point_eq_point_succAbove,
        Simplex.faceOpposite_point_eq_point_succAbove, Set.mem_insert_iff, Set.mem_singleton_iff]
      change (A = X ∨ B = X) ↔ X = A ∨ X = B
      exact or_congr eq_comm eq_comm
    have h := (T.isTangentAt_insphere_touchpoint 2).isTangent
    rw [hl] at h
    exact h
  · exact (reflection_eq_self_iff _).mpr (left_mem_affineSpan_pair ..)
  exact (reflection_eq_self_iff _).mpr (right_mem_affineSpan_pair ..)

end Imo1969P4
