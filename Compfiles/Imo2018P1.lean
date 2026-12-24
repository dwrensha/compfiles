/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2018, Problem 1

In acute triangle ABC choose D and E on sides AB and AC with AD = AE.
The perpendicular bisectors of BD and CE meet the minor arcs AB and AC
of the circumcircle at F and G respectively. Prove that DE and FG are
parallel or coincident.
-/

namespace Imo2018P1

open Affine EuclideanGeometry Module

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open scoped Real RealInnerProductSpace

snip begin

section

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- Vanishing of the signed area detects parallel lines. -/
lemma parallel_iff {A B C D : Pt} (hab : A ≠ B) (hcd : C ≠ D) :
    line[ℝ, A, B] ∥ line[ℝ, C, D] ↔ o.areaForm (B -ᵥ A) (D -ᵥ C) = 0 := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul']
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr, Units.smul_def, map_smul, o.areaForm_apply_self, smul_zero]
  intro h
  let r := ⟪B -ᵥ A, D -ᵥ C⟫ / ‖B -ᵥ A‖ ^ 2
  have hn : ‖B -ᵥ A‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hab.symm)
  have he : r • (B -ᵥ A) = D -ᵥ C := by
    apply ext_inner_right ℝ
    intro v
    unfold r
    rw [real_inner_smul_left, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    have hi := o.inner_mul_inner_add_areaForm_mul_areaForm (B -ᵥ A) (D -ᵥ C) v
    rw [h, zero_mul, add_zero, mul_comm (‖_‖ ^ 2)] at hi
    exact hi
  have hr : r ≠ 0 := by
    rintro hr
    rw [hr, zero_smul] at he
    exact vsub_ne_zero.mpr hcd.symm he.symm
  exact ⟨Units.mk0 r hr, he⟩

lemma opposite_side {A B X Y : Pt} (h : line[ℝ, A, B].SOppSide X Y) :
    ∃ r : ℝ, 0 < r ∧ o.areaForm (B -ᵥ A) (X -ᵥ A) =
      -r * o.areaForm (B -ᵥ A) (Y -ᵥ A) := by
  have ha := left_mem_affineSpan_pair ℝ A B
  obtain ⟨hx, hy, Q, hq, he⟩ := (AffineSubspace.sOppSide_iff_exists_left ha).mp h
  obtain ⟨r, hr, hr'⟩ := he.exists_pos_right
    (vsub_ne_zero.mpr (fun e ↦ hx (e.symm ▸ ha)))
    (vsub_ne_zero.mpr (fun e ↦ hy (e ▸ hq)))
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  refine ⟨r, hr, ?_⟩
  rw [hr', ← vsub_sub_vsub_cancel_right Q Y A, ← hs, AffineMap.lineMap_vsub_left,
    map_smul, map_sub, map_smul, o.areaForm_apply_self, smul_zero, smul_eq_mul]
  ring

omit [Fact (finrank ℝ V = 2)] in
lemma chord {O B A : Pt} (h : dist B O = dist A O) :
    2 * ⟪O -ᵥ B, A -ᵥ B⟫ = ‖A -ᵥ B‖ ^ 2 := by
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← neg_vsub_eq_vsub_rev O B,
    norm_neg, ← vsub_sub_vsub_cancel_right A O B] at h
  have he := congrArg (· ^ 2) h
  rw [norm_sub_sq_real, real_inner_comm] at he
  linarith

/-- In an acute triangle the circumcenter O is on the C side of AB.
For F on the minor arc, OF points to the opposite side. -/
lemma arc_sign {A B C O F : Pt}
    (ha : ∠ A C B < π / 2) (hb : B ≠ A) (ho : dist A O = dist B O)
    (ho' : dist A O = dist C O) (hf : line[ℝ, A, B].SOppSide F O) :
    o.areaForm (B -ᵥ A) (F -ᵥ O) * o.areaForm (B -ᵥ A) (C -ᵥ A) < 0 := by
  have hp : 0 < ⟪A -ᵥ C, B -ᵥ C⟫ := by
    have h := Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg A C B, Real.pi_pos], ha⟩
    rw [angle, InnerProductGeometry.cos_angle] at h
    exact (div_pos_iff.mp h).elim And.left (fun e ↦ absurd e.2 (not_lt.mpr (by positivity)))
  rw [← neg_vsub_eq_vsub_rev C A, ← vsub_sub_vsub_cancel_right B C A, inner_neg_left,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm] at hp
  have hpos : 0 < o.areaForm (B -ᵥ A) (O -ᵥ A) * o.areaForm (B -ᵥ A) (C -ᵥ A) := by
    have h := o.inner_mul_inner_add_areaForm_mul_areaForm (B -ᵥ A) (O -ᵥ A) (C -ᵥ A)
    rw [real_inner_comm (O -ᵥ A) (B -ᵥ A)] at h
    have hx := norm_pos_iff.mpr (vsub_ne_zero.mpr hb)
    linarith only [h, mul_pos (pow_pos hx 2) hp,
      congrArg (· * ⟪B -ᵥ A, C -ᵥ A⟫) (chord ho),
      congrArg (‖B -ᵥ A‖^2 * ·) (chord ho')]
  obtain ⟨r, hr, hr'⟩ := opposite_side o hf
  rw [← vsub_sub_vsub_cancel_right F O A, map_sub, hr']
  linarith only [hpos, mul_pos hr hpos]

omit [Fact (finrank ℝ V = 2)] in
/-- The perpendicular bisector of BD fixes the component of OF along AD. -/
lemma side_projection {A B D F O : Pt} (hd : Sbtw ℝ A D B)
    (ho : dist A O = dist B O) (hf : F ∈ AffineSubspace.perpBisector B D) :
    2 * ⟪D -ᵥ A, F -ᵥ O⟫ = ‖D -ᵥ A‖ ^ 2 := by
  obtain ⟨r, _, rfl⟩ := hd.wbtw
  have hr : 1 - r ≠ 0 := sub_ne_zero.mpr (by rintro e; simp [← e] at hd)
  have h := chord (AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hf)
  rw [← vsub_sub_vsub_cancel_right F B A, AffineMap.lineMap_vsub_right,
    ← neg_vsub_eq_vsub_rev B A, real_inner_smul_right, inner_neg_right,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, norm_neg, mul_pow,
    Real.norm_eq_abs, sq_abs] at h
  rw [AffineMap.lineMap_vsub_left, ← vsub_sub_vsub_cancel_right F O A,
    real_inner_smul_left, real_inner_comm, inner_sub_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  apply mul_left_cancel₀ hr
  linear_combination -r * h - r*(1-r) * chord ho

lemma side_sign {A B C D E O F : Pt} (hd : Sbtw ℝ A D B) (he : Sbtw ℝ A E C)
    (ha : ∠ A C B < π / 2) (ho : dist A O = dist B O) (ho' : dist A O = dist C O)
    (hf : line[ℝ, A, B].SOppSide F O) :
    o.areaForm (D -ᵥ A) (F -ᵥ O) * o.areaForm (D -ᵥ A) (E -ᵥ A) < 0 := by
  have h := arc_sign o ha hd.left_ne_right.symm ho ho' hf
  obtain ⟨r, hr, rfl⟩ := hd.wbtw
  obtain ⟨s, hs, rfl⟩ := he.wbtw
  have hr' : 0 < r := hr.1.lt_of_ne (by rintro e; simp [← e] at hd)
  have hs' : 0 < s := hs.1.lt_of_ne (by rintro e; simp [← e] at he)
  simp only [AffineMap.lineMap_vsub_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination (r^2*s) * h

/-- Equal projections and opposite transverse components give parallel chords. -/
lemma parallel_chords {x y f g : V} (he : ‖x‖ = ‖y‖) (hr : ‖f‖ = ‖g‖)
    (hf : 2 * ⟪x, f⟫ = ‖x‖ ^ 2) (hg : 2 * ⟪y, g⟫ = ‖y‖ ^ 2)
    (hs : o.areaForm x f * o.areaForm x y < 0)
    (ht : o.areaForm y g * o.areaForm y x < 0) :
    x ≠ y ∧ f ≠ g ∧ o.areaForm (y - x) (g - f) = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at hs
  have hn := norm_pos_iff.mpr hx
  have hi : ⟪x, f⟫ = ⟪y, g⟫ := by rw [← he] at hg; linarith
  have ha : o.areaForm x f = -o.areaForm y g := by
    have h := o.inner_sq_add_areaForm_sq x f
    rw [hi, he, hr, ← o.inner_sq_add_areaForm_sq y g] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel h) with h | h
    · rw [h] at hs
      rw [o.areaForm_swap y x] at ht
      linarith
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp at hs
  · rintro rfl
    have h := o.inner_mul_inner_add_areaForm_mul_areaForm x f y
    rw [real_inner_comm y f, ← hi] at h
    have hxy := norm_sub_sq_real x y
    rw [← he] at hxy
    have hle : 0 ≤ ‖x‖^2 - ⟪x, y⟫ := by linarith [sq_nonneg ‖x-y‖]
    linarith [mul_nonneg (show 0 ≤ ⟪x, f⟫ by nlinarith) hle]
  · have h := o.inner_mul_areaForm_sub x y f
    have h' := o.inner_mul_areaForm_sub y x g
    rw [real_inner_comm x y, o.areaForm_swap y x, ← hi, ← he] at h'
    rw [ha] at h
    simp only [map_sub, LinearMap.sub_apply, ha]
    apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
    linear_combination h + h'

end

snip end

-- D and E are interior to their segments so BD, CE and DE are nondegenerate.
-- A minor arc lies across its chord from the circumcenter.
problem imo2018_p1 [Fact (finrank ℝ V = 2)] (A B C D E F G : Pt)
    (ht : AffineIndependent ℝ ![A, B, C])
    (_ha : ∠ B A C < π / 2) (hb : ∠ A B C < π / 2) (hc : ∠ A C B < π / 2)
    (hd : Sbtw ℝ A D B) (he : Sbtw ℝ A E C) (heq : dist A D = dist A E)
    (hf : F ∈ AffineSubspace.perpBisector B D) (hg : G ∈ AffineSubspace.perpBisector C E)
    (hf' : F ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere)
    (hg' : G ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere)
    (hfarc : line[ℝ, A, B].SOppSide F (⟨_, ht⟩ : Triangle ℝ Pt).circumcenter)
    (hgarc : line[ℝ, A, C].SOppSide G (⟨_, ht⟩ : Triangle ℝ Pt).circumcenter) :
    D ≠ E ∧ F ≠ G ∧ line[ℝ, D, E] ∥ line[ℝ, F, G] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  let t : Triangle ℝ Pt := ⟨_, ht⟩
  let O := t.circumcenter
  have ho (i : Fin 3) : dist A O = dist (t.points i) O :=
    (t.dist_circumcenter_eq_circumradius 0).trans (t.dist_circumcenter_eq_circumradius i).symm
  have hr : dist F O = dist G O := (mem_sphere.mp hf').trans (mem_sphere.mp hg').symm
  rw [dist_comm A D, dist_comm A E, dist_eq_norm_vsub V, dist_eq_norm_vsub V] at heq
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V] at hr
  obtain ⟨hde, hfg, h⟩ := parallel_chords o heq hr (side_projection hd (ho 1) hf)
    (side_projection he (ho 2) hg) (side_sign o hd he hc (ho 1) (ho 2) hfarc)
    (side_sign o he hd hb (ho 2) (ho 1) hgarc)
  rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right] at h
  have h₁ : D ≠ E := fun e ↦ hde (by rw [e])
  have h₂ : F ≠ G := fun e ↦ hfg (by rw [e])
  exact ⟨h₁, h₂, (parallel_iff o h₁ h₂).mpr h⟩

end Imo2018P1
