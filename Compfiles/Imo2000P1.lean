/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2000, Problem 1

The circles CAMN and NMBD have a common tangent AB. M lies between C
and D, and CD is parallel to AB. Chords NA and CM meet at P, chords NB
and MD meet at Q, and rays CA and DB meet at E. Show that PE = QE.
-/

namespace Imo2000P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

variable {A B M X Y Z : Pt}

/-- The perpendicular bisector of a chord passes through the center. -/
lemma chord {s : Sphere Pt} (hm : M ∈ s) (hx : X ∈ s) :
    2 * ⟪X -ᵥ M, s.center -ᵥ M⟫ = ‖X -ᵥ M‖ ^ 2 := by
  have h := (mem_sphere.mp hx).trans (mem_sphere.mp hm).symm
  rw [dist_eq_norm_vsub V, dist_comm M, dist_eq_norm_vsub V,
    ← vsub_sub_vsub_cancel_right X s.center M] at h
  have h' := congrArg (· ^ 2) h
  rw [norm_sub_sq_real] at h'
  linarith

lemma normal {s : Sphere Pt} {l : AffineSubspace ℝ Pt} {u : V}
    (h : s.IsTangentAt A l) (hu : u ∈ l.direction) :
    ⟪u, s.center -ᵥ M⟫ = ⟪u, A -ᵥ M⟫ := by
  have e := h.le_orthRadius (AffineSubspace.vadd_mem_of_mem_direction hu h.mem_space)
  rw [Sphere.mem_orthRadius_iff_inner_left, vadd_vsub,
    ← vsub_sub_vsub_cancel_right A s.center M, inner_sub_right] at e
  exact (sub_eq_zero.mp e).symm

/-- For a chord parallel to a tangent, the contact point projects
to the midpoint of the chord. -/
lemma half {s : Sphere Pt} {l : AffineSubspace ℝ Pt} {u : V} {c : ℝ}
    (h : s.IsTangentAt A l) (hu : u ∈ l.direction)
    (hm : M ∈ s) (hx : X ∈ s) (hne : X ≠ M) (hc : X -ᵥ M = c • u) :
    2 * ⟪u, A -ᵥ M⟫ = c * ‖u‖ ^ 2 := by
  have hn : c ≠ 0 := fun he ↦ vsub_ne_zero.mpr hne (by rw [hc, he, zero_smul])
  have he := chord hm hx
  rw [hc, real_inner_smul_left, normal h hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at he
  apply mul_left_cancel₀ hn
  linear_combination he

lemma ray (h : SameRay ℝ (A -ᵥ X) (Z -ᵥ X)) (hne : A ≠ X) : Z ∈ line[ℝ, A, X] := by
  rcases wbtw_total_of_sameRay_vsub_left h with h | h
  · rw [Set.pair_comm, affineSpan_pair_eq_of_right_mem_of_ne h.mem_affineSpan hne]
    exact right_mem_affineSpan_pair _ _ _
  exact h.symm.mem_affineSpan

/-- Two joins between parallel lines meet at the same affine parameter. -/
lemma joins (hab : A ≠ B) {u : V} {c d : ℝ} (hu : u = B -ᵥ A)
    (hm : M ∉ line[ℝ, A, B]) (hc : X -ᵥ M = c • u) (hd : Y -ᵥ M = d • u)
    (ha : Z ∈ line[ℝ, A, X]) (hb : Z ∈ line[ℝ, B, Y]) :
    ∃ t : ℝ, Z -ᵥ M = (1-t) • (A -ᵥ M) + (t*c) • u ∧
      1-t + t*(d-c) = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  have a : Z -ᵥ M = (1-t) • (A -ᵥ M) + (t*c) • u := by
    rw [← ht, AffineMap.lineMap_apply, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right X A M, hc]
    module
  have b : Z -ᵥ M = (1-v) • (A -ᵥ M) + (1-v+v*d) • u := by
    rw [← hv, AffineMap.lineMap_apply, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right Y B M, hd, ← vsub_add_vsub_cancel B A M, ← hu]
    module
  have hn : u ≠ 0 := hu.symm ▸ vsub_ne_zero.mpr hab.symm
  have e : (v-t) • (A -ᵥ M) = (1-v+v*d-t*c) • u := by
    rw [sub_smul (1-v+v*d), ← sub_eq_iff_eq_add'.mpr b]
    rw [a]
    module
  have he : v = t := by
    by_contra h
    apply hm
    rw [← vsub_vadd M A, ← neg_vsub_eq_vsub_rev A M,
      ← inv_smul_smul₀ (sub_ne_zero.mpr h) (A -ᵥ M), e, smul_smul, ← neg_smul, hu]
    exact smul_vsub_vadd_mem_affineSpan_pair _ _ _
  subst v
  rw [sub_self, zero_smul, eq_comm, smul_eq_zero] at e
  exact ⟨t, a, by linarith [e.resolve_right hn]⟩

snip end

problem imo2000_p1 [Fact (finrank ℝ V = 2)] (A B C D M N P Q E : Pt)
    (s t : Sphere Pt) (hab : A ≠ B) (_hmn : M ≠ N)
    (ha : s.IsTangentAt A line[ℝ, A, B]) (hb : t.IsTangentAt B line[ℝ, A, B])
    (hc : C ∈ s) (hm : M ∈ s) (hn : N ∈ s) (hd : D ∈ t) (hm' : M ∈ t) (hn' : N ∈ t)
    (hcm : Sbtw ℝ C M D) (hp : line[ℝ, C, D] ∥ line[ℝ, A, B])
    (hP : Wbtw ℝ N P A) (hP' : Wbtw ℝ C P M)
    (hQ : Wbtw ℝ N Q B) (hQ' : Wbtw ℝ M Q D)
    (hE : SameRay ℝ (A -ᵥ C) (E -ᵥ C)) (hE' : SameRay ℝ (B -ᵥ D) (E -ᵥ D)) :
    dist P E = dist Q E := by
  let u := B -ᵥ A
  have hu : u ∈ line[ℝ, A, B].direction :=
    AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ A B)
      (left_mem_affineSpan_pair ℝ A B)
  have off : M ∉ line[ℝ, A, B] := fun h ↦
    hab ((ha.eq_of_mem_of_mem hm h).symm.trans (hb.eq_of_mem_of_mem hm' h))
  have hmcd := hcm.wbtw.mem_affineSpan
  have par {X : Pt} (h : X ∈ line[ℝ, C, D]) : ∃ c : ℝ, X -ᵥ M = c • u := by
    have e := AffineSubspace.vsub_mem_direction h hmcd
    rw [(AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mp hp).1,
      direction_affineSpan, mem_vectorSpan_pair_rev] at e
    exact ⟨e.choose, e.choose_spec.symm⟩
  obtain ⟨c, ec⟩ := par (left_mem_affineSpan_pair ℝ C D)
  obtain ⟨d, ed⟩ := par (right_mem_affineSpan_pair ℝ C D)
  have ac := half ha hu hm hc hcm.left_ne ec
  have bd := half hb hu hm' hd hcm.right_ne ed
  have hba : B -ᵥ M = u + (A -ᵥ M) := (vsub_add_vsub_cancel _ _ _).symm
  rw [hba, inner_add_right, real_inner_self_eq_norm_sq] at bd
  have hdc : d - c = 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hab.symm)))
    change (d-c) * ‖u‖ ^ 2 = _
    linear_combination ac - bd
  have neq {X : Pt} (h : X ∈ line[ℝ, C, D]) {Y : Pt} (hy : Y ∈ line[ℝ, A, B]) : Y ≠ X := by
    obtain ⟨v, hv⟩ := par h
    intro he
    subst X
    apply off
    rw [← vsub_vadd M Y, ← neg_vsub_eq_vsub_rev Y M, hv]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _
      (Submodule.smul_mem _ v hu)) hy
  have hca := left_mem_affineSpan_pair ℝ C D
  have hdb := right_mem_affineSpan_pair ℝ C D
  have hA := left_mem_affineSpan_pair ℝ A B
  have hB := right_mem_affineSpan_pair ℝ A B
  obtain ⟨e, he, he'⟩ := joins hab rfl off ec ed (ray hE (neq hca hA)) (ray hE' (neq hdb hB))
  rw [hdc] at he'
  have perp : ⟪u, E -ᵥ M⟫ = 0 := by
    rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show e = -1 by linarith]
    linarith
  have hpm : P ∈ line[ℝ, C, D] := by
    obtain ⟨r, _, rfl⟩ := hP'
    exact AffineMap.lineMap_mem r hca hmcd
  have hqm : Q ∈ line[ℝ, C, D] := by
    obtain ⟨r, _, rfl⟩ := hQ'
    exact AffineMap.lineMap_mem r hmcd hdb
  obtain ⟨p, ep⟩ := par hpm
  obtain ⟨q, eq⟩ := par hqm
  have hnp : N ∈ line[ℝ, A, P] := by
    rw [affineSpan_pair_eq_of_right_mem_of_ne hP.symm.mem_affineSpan (neq hpm hA).symm]
    exact right_mem_affineSpan_pair _ _ _
  have hnq : N ∈ line[ℝ, B, Q] := by
    rw [affineSpan_pair_eq_of_right_mem_of_ne hQ.symm.mem_affineSpan (neq hqm hB).symm]
    exact right_mem_affineSpan_pair _ _ _
  obtain ⟨n, en, en'⟩ := joins hab rfl off ep eq hnp hnq
  -- The radical axis MN passes through the midpoint of AB.
  have fn : 2 * ⟪N -ᵥ M, t.center -ᵥ M⟫ = 2 * ⟪N -ᵥ M, s.center -ᵥ M⟫ :=
    (chord hm' hn').trans (chord hm hn).symm
  have ea := chord hm ha.mem_sphere
  have eb := chord hm' hb.mem_sphere
  rw [hba, inner_add_left, normal hb hu, hba, inner_add_right, real_inner_self_eq_norm_sq,
    norm_add_sq_real] at eb
  rw [en, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, normal ha hu, normal hb hu, hba,
    inner_add_right, real_inner_self_eq_norm_sq] at fn
  have hn' : 2*n*p = 1-n := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hab.symm)))
    change _ * ‖u‖ ^ 2 = _
    linear_combination fn - (1-n) * (eb - ea)
  have hpq : p = -q := by
    have hnn : n ≠ 0 := by rintro rfl; norm_num at en'
    apply mul_left_cancel₀ hnn
    linarith
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    ← vsub_sub_vsub_cancel_right P E M, ← vsub_sub_vsub_cancel_right Q E M, ep, eq, hpq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_left, perp, norm_neg]
  ring

end Imo2000P1
