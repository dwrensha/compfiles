/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1998, Problem 1

In convex quadrilateral ABCD the diagonals are perpendicular and
AB and CD are not parallel. Their perpendicular bisectors meet at P inside ABCD.
Prove that ABCD is cyclic if and only if ABP and CDP have equal areas.
-/

namespace Imo1998P1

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

lemma same_side {A B X Y : Pt} (h : line[ℝ, A, B].SSameSide X Y) :
    ∃ r : ℝ, 0 < r ∧ o.areaForm (B -ᵥ A) (X -ᵥ A) =
      r * o.areaForm (B -ᵥ A) (Y -ᵥ A) := by
  have ha := left_mem_affineSpan_pair ℝ A B
  obtain ⟨hx, hy, Q, hq, he⟩ := (AffineSubspace.sSameSide_iff_exists_left ha).mp h
  obtain ⟨r, hr, hr'⟩ := he.exists_pos_right
    (vsub_ne_zero.mpr (fun e ↦ hx (e.symm ▸ ha)))
    (vsub_ne_zero.mpr (fun e ↦ hy (e.symm ▸ hq)))
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  refine ⟨r, hr, ?_⟩
  rw [hr', ← vsub_sub_vsub_cancel_right Y Q A, ← hs, AffineMap.lineMap_vsub_left,
    map_smul, map_sub, map_smul, o.areaForm_apply_self, smul_zero, smul_eq_mul]
  ring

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

/-- ABC and CDA have the same orientation. So do ABP and CDP. -/
lemma same_sign {A B C D P : Pt} (h : line[ℝ, A, C].SOppSide B D)
    (h₁ : line[ℝ, A, B].SSameSide P C) (h₂ : line[ℝ, C, D].SSameSide P A) :
    0 ≤ o.areaForm (B -ᵥ A) (P -ᵥ A) * o.areaForm (D -ᵥ C) (P -ᵥ C) := by
  obtain ⟨r, hr, hr'⟩ := same_side o h₁
  obtain ⟨s, hs, hs'⟩ := same_side o h₂
  obtain ⟨t, ht, ht'⟩ := opposite_side o h
  rw [o.areaForm_swap (C -ᵥ A) (B -ᵥ A), neg_mul, neg_inj] at ht'
  have he : o.areaForm (D -ᵥ C) (A -ᵥ C) = o.areaForm (C -ᵥ A) (D -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right D C A, ← neg_vsub_eq_vsub_rev C A,
      map_neg, map_sub, LinearMap.sub_apply, o.areaForm_apply_self, o.areaForm_swap]
    ring
  rw [hr', hs', he, ht', show ∀ a : ℝ, r * (t * a) * (s * a) = r*t*s*a^2 by intro a; ring]
  positivity

/-- For perpendicular diagonals, the signed area difference is proportional to
the difference of the squared radii. Use u = AC and v = BD. -/
lemma area_difference {a b u v : V} (h : ⟪u, v⟫ = 0)
    (h₁ : ‖a‖ = ‖b‖) (h₂ : ‖u + a‖ = ‖v + b‖) :
    2 * ‖u‖^2 * ‖v‖^2 * (o.areaForm (u + a) (v + b) - o.areaForm a b) =
      o.areaForm u v * (‖u‖^2 + ‖v‖^2) * (‖u + a‖^2 - ‖a‖^2) := by
  have hu := o.inner_mul_areaForm_sub u a v
  have hv := o.inner_mul_areaForm_sub v u b
  rw [h, mul_zero, sub_zero] at hu
  rw [real_inner_comm u v, h, zero_mul, o.areaForm_swap v u] at hv
  have he : ‖u + a‖^2 - ‖a‖^2 = ‖v‖^2 + 2 * ⟪v, b⟫ := by
    rw [h₂, h₁, norm_add_sq_real]
    ring
  simp only [map_add, LinearMap.add_apply, norm_add_sq_real]
  rw [norm_add_sq_real] at he
  linear_combination -2 * ‖v‖^2 * hu - 2 * ‖u‖^2 * hv - o.areaForm u v * ‖u‖^2 * he

end

snip end

-- The diagonals separate opposite vertices, and P lies inside all four sides.
problem imo1998_p1 [Fact (finrank ℝ V = 2)] (A B C D P : Pt)
    (hac : line[ℝ, A, C].SOppSide B D) (hbd : line[ℝ, B, D].SOppSide A C)
    (hperp : ⟪C -ᵥ A, D -ᵥ B⟫ = 0)
    (hp : P ∈ AffineSubspace.perpBisector A B ⊓ AffineSubspace.perpBisector C D)
    (hnp : ¬ line[ℝ, A, B] ∥ line[ℝ, C, D])
    (h₁ : line[ℝ, A, B].SSameSide P C) (_h₂ : line[ℝ, B, C].SSameSide P D)
    (h₃ : line[ℝ, C, D].SSameSide P A) (_h₄ : line[ℝ, D, A].SSameSide P B) :
    ∃ (ht : AffineIndependent ℝ ![A, B, P]) (ht' : AffineIndependent ℝ ![C, D, P]),
      Concyclic ({A, B, C, D} : Set Pt) ↔
        (⟨_, ht⟩ : Triangle ℝ Pt).volume = (⟨_, ht'⟩ : Triangle ℝ Pt).volume := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have triangle {X Y : Pt} (hne : X ≠ Y) (hp' : P ∉ line[ℝ, X, Y]) :
      AffineIndependent ℝ ![X, Y, P] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact fun h ↦ hp' (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne)
  have hab' : A ≠ B := fun e ↦ hac.2.1 (e ▸ left_mem_affineSpan_pair ℝ A C)
  have hcd' : C ≠ D := fun e ↦ hac.2.2 (e ▸ right_mem_affineSpan_pair ℝ A C)
  have ht := triangle hab' h₁.2.1
  have ht' := triangle hcd' h₃.2.1
  refine ⟨ht, ht', ?_⟩
  have hab := AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hp.1
  have hcd := AffineSubspace.mem_perpBisector_iff_dist_eq'.mp hp.2
  have hcyc : Concyclic ({A, B, C, D} : Set Pt) ↔ dist C P = dist A P := by
    constructor
    · rintro ⟨⟨Q, r, hr⟩, _⟩
      simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at hr
      obtain ⟨ha, hb, hc, hd⟩ := hr
      have hqp : Q = P := by
        by_contra h
        apply hnp
        apply (parallel_iff o hab' hcd').mpr
        have hz := o.inner_mul_areaForm_sub (Q -ᵥ P) (B -ᵥ A) (D -ᵥ C)
        rw [EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq hab (ha.trans hb.symm),
          EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq hcd (hc.trans hd.symm),
          zero_mul, mul_zero, sub_zero] at hz
        exact (mul_eq_zero.mp hz.symm).resolve_left
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr h)))
      subst Q
      exact hc.trans ha.symm
    · intro h
      refine ⟨⟨P, dist A P, ?_⟩, coplanar_of_fact_finrank_eq_two _⟩
      simp [← hab, ← hcd, h]
  have hca : C ≠ A := fun e ↦ AffineSubspace.not_sOppSide_self _ _ (e ▸ hbd)
  have hdb : D ≠ B := fun e ↦ AffineSubspace.not_sOppSide_self _ _ (e ▸ hac)
  have hx := norm_pos_iff.mpr (vsub_ne_zero.mpr hca)
  have hy := norm_pos_iff.mpr (vsub_ne_zero.mpr hdb)
  have hn : o.areaForm (C -ᵥ A) (D -ᵥ B) ≠ 0 := by
    intro hz
    have h := o.inner_sq_add_areaForm_sq (C -ᵥ A) (D -ᵥ B)
    rw [hz, hperp] at h
    exact (show 0 < ‖C -ᵥ A‖^2 * ‖D -ᵥ B‖^2 by positivity).ne (by simpa using h)
  have hd := area_difference o (a := A -ᵥ P) (b := B -ᵥ P) hperp
    (by simpa only [← dist_eq_norm_vsub V] using hab)
    (by rw [vsub_add_vsub_cancel, vsub_add_vsub_cancel, ← dist_eq_norm_vsub V,
      ← dist_eq_norm_vsub V, hcd])
  have shift (X Y : Pt) :
      o.areaForm (X -ᵥ P) (Y -ᵥ P) = o.areaForm (Y -ᵥ X) (P -ᵥ X) := by
    rw [← vsub_sub_vsub_cancel_right Y X P, ← neg_vsub_eq_vsub_rev X P,
      map_neg, map_sub, LinearMap.sub_apply, o.areaForm_apply_self, o.areaForm_swap]
    ring
  rw [vsub_add_vsub_cancel, vsub_add_vsub_cancel, shift, shift,
    ← dist_eq_norm_vsub V C P, ← dist_eq_norm_vsub V A P] at hd
  have hs := same_sign o hac h₁ h₃
  have hsq := area_sq o ht
  have hsq' := area_sq o ht'
  rw [hcyc]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at hd
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (by positivity))
    rw [he, ← hsq] at hsq'
    exact mul_left_cancel₀ (two_ne_zero' ℝ)
      ((sq_eq_sq₀ (by positivity) (by positivity)).mp hsq'.symm)
  intro h
  rw [h, hsq'] at hsq
  have he : o.areaForm (D -ᵥ C) (P -ᵥ C) = o.areaForm (B -ᵥ A) (P -ᵥ A) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
    · exact he
    rw [he] at hs
    have hz : o.areaForm (B -ᵥ A) (P -ᵥ A) = 0 := by nlinarith
    rw [he, hz, neg_zero]
  rw [he, sub_self, mul_zero] at hd
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (by positivity)))

end Imo1998P1
