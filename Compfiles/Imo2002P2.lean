/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Geometry.Euclidean.Angle.Incenter
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2002, Problem 2

BC is a diameter of a circle with center O. A lies on the circle with
∠AOC > 60°. The perpendicular bisector of AO cuts the circle at E and F.
Let D be the midpoint of the minor arc AB. The parallel to AD through O
meets AC at J. Prove that J is the incenter of triangle CEF.
-/

namespace Imo2002P2

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

variable {s : Sphere Pt} {A B C D E F O X : Pt}

lemma axis [Fact (finrank ℝ V = 2)] (hef : E ≠ F)
    (h₁ : dist A E = dist A F) (h₂ : dist O E = dist O F) (h₃ : dist X E = dist X F) :
    Collinear ℝ ({A, O, X} : Set Pt) := by
  by_contra h
  let t : Triangle ℝ Pt := ⟨_, affineIndependent_iff_not_collinear_set.mpr h⟩
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  apply hef
  rw [← AffineSubspace.perpBisector_eq_top]
  apply top_unique
  rw [← t.affineSpan_eq_top Fact.out, affineSpan_le]
  rintro _ ⟨i, rfl⟩
  change t.points i ∈ AffineSubspace.perpBisector E F
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

/-- Among the two points of the circle on the perpendicular bisector of EF,
the one farther from C is A. -/
lemma far [Fact (finrank ℝ V = 2)] (ha : A ∈ s) (hc : C ∈ s) (hx : X ∈ s)
    (he : E ∈ s) (hf : F ∈ s) (hef : E ≠ F)
    (hae : dist A E = s.radius) (haf : dist A F = s.radius) (hac : s.radius < dist A C)
    (heq : dist X E = dist X F) (hlt : dist X E < dist X C) : X = A := by
  by_contra h
  have ho : dist s.center E = dist s.center F := by
    rw [dist_comm, mem_sphere.mp he, dist_comm, mem_sphere.mp hf]
  have hr : 0 < s.radius := by
    rw [← mem_sphere.mp he]
    exact dist_pos.mpr (Sphere.ne_center_of_mem_of_mem_of_ne he hf hef)
  have hs := (axis hef (hae.trans haf.symm) ho heq).sbtw_of_dist_eq_of_dist_lt
    (mem_sphere.mp ha) (by simpa using hr) (mem_sphere.mp hx) (Ne.symm h)
  have hd : s.IsDiameter A X :=
    (Sphere.center_mem_affineSpan_pair_iff_isDiameter ha hx).mp hs.wbtw.mem_affineSpan
  have sq (Y : Pt) (hy : Y ∈ s) : dist A X ^ 2 = dist A Y ^ 2 + dist X Y ^ 2 := by
    have l := law_cos A Y X
    rw [(Sphere.thales_theorem hd).mpr hy, Real.cos_pi_div_two] at l
    linarith
  have h₁ := sq E he
  rw [hae] at h₁
  nlinarith [sq C hc, dist_nonneg (x := X) (y := E)]

/-- The arc midpoint A is the south pole of C in triangle CEF.
The trident lemma now gives AI = AE. -/
lemma pole [Fact (finrank ℝ V = 2)] (ha : A ∈ s) (hc : C ∈ s) (he : E ∈ s) (hf : F ∈ s)
    (hae : dist A E = s.radius) (haf : dist A F = s.radius) (hac : s.radius < dist A C)
    (h : AffineIndependent ℝ ![C,E,F]) :
    let I := (⟨_, h⟩ : Triangle ℝ Pt).incenter
    Sbtw ℝ C I A ∧ dist A I = s.radius := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let t : Triangle ℝ Pt := ⟨_, h⟩
  let X := t.southPole 0
  have hs : s = t.circumsphere := by
    apply t.circumsphere_unique_dist_eq.2
    constructor
    · rw [t.affineSpan_eq_top Fact.out]
      exact AffineSubspace.mem_top ℝ _ _
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hc
    · exact he
    · exact hf
  have hx : X ∈ s := hs.symm ▸ t.southPole_mem_circumsphere 0
  have h₁ : dist X E = dist X t.incenter :=
    t.dist_southPole_point_eq_dist_southPole_incenter (by decide : (0 : Fin 3) ≠ 1)
  have h₂ : dist X F = dist X t.incenter :=
    t.dist_southPole_point_eq_dist_southPole_incenter (by decide : (0 : Fin 3) ≠ 2)
  have hlt : dist X E < dist X C := by
    by_contra! hn
    have h' : dist t.incenter X < dist X t.incenter := by
      apply t.dist_lt_of_mem_interior_of_strictConvexSpace t.incenter_mem_interior
      intro i
      rw [dist_comm]
      fin_cases i
      · exact hn.trans h₁.le
      · exact h₁.le
      · exact h₂.le
    exact h'.ne (dist_comm ..)
  have hef : E ≠ F := h.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have e := far ha hc hx he hf hef hae haf hac (h₁.trans h₂.symm) hlt
  have hw : A ∈ line[ℝ, C, t.incenter] := e ▸ t.southPole_mem_affineSpan_pair 0
  have hi : dist t.incenter s.center < s.radius := by
    rw [hs]
    exact t.dist_lt_of_mem_interior_of_strictConvexSpace t.incenter_mem_interior
      (fun i ↦ (mem_sphere.mp (t.mem_circumsphere i)).le)
  have hca := (dist_pos.mp ((Sphere.radius_nonneg_of_mem ha).trans_lt hac)).symm
  exact ⟨(collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ C t.incenter)
    (right_mem_affineSpan_pair ℝ C t.incenter) hw).sbtw_of_dist_eq_of_dist_lt
    (mem_sphere.mp hc) hi (mem_sphere.mp ha) hca, e ▸ h₁.symm.trans (e.symm ▸ hae)⟩

/-- OD is along CA, since the midpoint of AB is on OD. -/
lemma ray (hbc : s.IsDiameter B C) (ha : A ∈ s) (hab : A ≠ B) (he : dist D A = dist D B)
    (hs : line[ℝ, A, B].SOppSide D s.center) :
    SameRay ℝ (A -ᵥ C) (D -ᵥ s.center) := by
  obtain ⟨H, hh, hb⟩ := hs.symm.exists_sbtw
  have h₀ : s.center ∈ AffineSubspace.perpBisector A B := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq', mem_sphere.mp ha, mem_sphere.mp hbc.left_mem]
  have h₁ := AffineSubspace.mem_perpBisector_iff_dist_eq.mpr he
  have heq : dist H A = dist H B := by
    rw [← AffineSubspace.mem_perpBisector_iff_dist_eq]
    obtain ⟨u, _, hu⟩ := hb.wbtw
    rw [← hu]
    exact AffineMap.lineMap_mem _ h₀ h₁
  have hmid : H = midpoint ℝ A B := by
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hh
    rw [dist_lineMap_left, dist_lineMap_right, mul_left_inj' (dist_ne_zero.mpr hab),
      Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs] at heq
    rw [show r = (⅟2 : ℝ) by rw [invOf_eq_inv]; rcases heq with h|h <;> linarith]
    rfl
  have hv := hb.wbtw.sameRay_vsub_left
  rw [hmid, ← hbc.midpoint_eq_center, midpoint_comm B C, midpoint_vsub_midpoint,
    vsub_self, midpoint_eq_smul_add, add_zero, invOf_eq_inv] at hv
  rw [← hbc.midpoint_eq_center, midpoint_comm B C]
  refine (SameRay.sameRay_pos_smul_left _ (by norm_num : 0 < (2 : ℝ)⁻¹)).symm.trans hv ?_
  simp
  exact Or.inl

snip end

problem imo2002_p2 [Fact (finrank ℝ V = 2)] (s : Sphere Pt) (A B C D E F J : Pt)
    (hbc : s.IsDiameter B C) (ha : A ∈ s) (hab : A ≠ B)
    (hang : π / 3 < ∠ A s.center C)
    (he : E ∈ s) (hf : F ∈ s) (hef : E ≠ F)
    (he' : E ∈ AffineSubspace.perpBisector A s.center)
    (hf' : F ∈ AffineSubspace.perpBisector A s.center)
    (hd : D ∈ s) (heq : dist D A = dist D B)
    (hside : line[ℝ, A, B].SOppSide D s.center)
    (hj : J ∈ line[ℝ, A, C]) (l : AffineSubspace ℝ Pt)
    (ho : s.center ∈ l) (hjl : J ∈ l) (hp : l ∥ line[ℝ, A, D]) :
    ∃ h : AffineIndependent ℝ ![C,E,F], J = (⟨_, h⟩ : Triangle ℝ Pt).incenter := by
  have hc := hbc.right_mem
  have hae : dist A E = s.radius := by
    rw [dist_comm, AffineSubspace.mem_perpBisector_iff_dist_eq.mp he', mem_sphere.mp he]
  have haf : dist A F = s.radius := by
    rw [dist_comm, AffineSubspace.mem_perpBisector_iff_dist_eq.mp hf', mem_sphere.mp hf]
  have hr : 0 < s.radius := by
    rw [← mem_sphere.mp ha]
    exact dist_pos.mpr (Sphere.ne_center_of_mem_of_mem_of_ne ha hbc.left_mem hab)
  have hac : s.radius < dist A C := by
    have h := Real.strictAntiOn_cos
      (show π / 3 ∈ Set.Icc (0:ℝ) π from ⟨by positivity, by linarith [Real.pi_pos]⟩)
      ⟨angle_nonneg .., angle_le_pi ..⟩ hang
    rw [Real.cos_pi_div_three] at h
    have q := law_cos A s.center C
    rw [mem_sphere.mp ha, mem_sphere.mp hc] at q
    nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos hr), dist_nonneg (x := A) (y := C)]
  have hce : C ≠ E := fun h ↦ hac.ne (hae.symm.trans (by rw [h]))
  have hcf : C ≠ F := fun h ↦ hac.ne (haf.symm.trans (by rw [h]))
  have h := s.cospherical.affineIndependent_of_mem_of_ne hc he hf hce hcf hef
  refine ⟨h, ?_⟩
  let t : Triangle ℝ Pt := ⟨_, h⟩
  obtain ⟨hi, hir⟩ := pole ha hc he hf hae haf hac h
  have hd' : A -ᵥ t.incenter = D -ᵥ s.center := by
    apply (hi.wbtw.sameRay_vsub_right.symm.trans (ray hbc ha hab heq hside) ?_).eq_of_norm_eq
    · rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hir, mem_sphere.mp hd]
    exact fun h ↦ False.elim (vsub_ne_zero.mpr hi.left_ne_right.symm h)
  have hil : t.incenter ∈ l := by
    have hv : t.incenter -ᵥ s.center = A -ᵥ D := by
      rw [← vsub_sub_vsub_cancel_right A D s.center, ← hd', vsub_sub_vsub_cancel_left]
    rw [← vsub_vadd t.incenter s.center]
    apply AffineSubspace.vadd_mem_of_mem_direction _ ho
    rw [hv, (AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mp hp).1]
    exact AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ A D)
      (right_mem_affineSpan_pair ℝ A D)
  by_contra hji
  have hji' : J ≠ t.incenter := hji
  have hv := AffineSubspace.vsub_mem_direction hjl hil
  rw [(AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mp hp).1,
    direction_affineSpan, mem_vectorSpan_pair] at hv
  obtain ⟨c, hc'⟩ := hv
  have hne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc'
    exact hji' (vsub_eq_zero_iff_eq.mp hc'.symm)
  have hi' : t.incenter ∈ line[ℝ, A, C] := hi.symm.wbtw.mem_affineSpan
  have hh := (line[ℝ, A, C]).direction.smul_mem c⁻¹
    (AffineSubspace.vsub_mem_direction hj hi')
  rw [← hc', inv_smul_smul₀ hne] at hh
  have h₀ : s.center ∈ line[ℝ, A, C] := by
    have e : s.center -ᵥ t.incenter = -(A -ᵥ D) := by
      rw [← neg_vsub_eq_vsub_rev, ← vsub_sub_vsub_cancel_right A D s.center,
        ← hd', vsub_sub_vsub_cancel_left]
    rw [← vsub_vadd s.center t.incenter]
    exact AffineSubspace.vadd_mem_of_mem_direction (e.symm ▸ (line[ℝ, A, C]).direction.neg_mem hh) hi'
  exact hab (((Sphere.center_mem_affineSpan_pair_iff_isDiameter ha hc).mp h₀).left_eq_of_isDiameter hbc)

end Imo2002P2
