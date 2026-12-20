/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1981, Problem 1

Let P be inside triangle ABC and let D, E, F be the feet of the
perpendiculars from P to the lines BC, CA, AB. Find all points P
minimizing BC/PD + CA/PE + AB/PF.
-/

namespace Imo1981P1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open Affine

noncomputable section

/-- Each summand uses a side and the distance to the foot on its line. -/
def cost (T : Triangle ℝ P) (x : P) : ℝ :=
  ∑ i, let e := T.faceOpposite i
       dist (e.points 0) (e.points 1) / dist x (e.orthogonalProjectionSpan x)

determine minimizers (T : Triangle ℝ P) : Set P := {T.incenter}

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

variable (T : Triangle ℝ P) {x : P}

lemma in_span (hx : x ∈ T.interior) : x ∈ affineSpan ℝ (Set.range T.points) :=
  Simplex.closedInterior_subset_affineSpan (T.interior_subset_closedInterior hx)

/-- The three triangles with common vertex x partition ABC. -/
lemma areas (hx : x ∈ T.interior) :
    (∀ i, 0 < T.signedInfDist i x) ∧
    ∑ i, (T.faceOpposite i).volume * T.signedInfDist i x = 2 * T.volume := by
  obtain ⟨w, hw, hp, rfl⟩ := hx
  have hd (i) : T.signedInfDist i (Finset.univ.affineCombination ℝ T.points w) =
      w i * T.height i := by
    rw [T.signedInfDist_affineCombination i hw, ← dist_eq_norm_vsub]
    rfl
  simp_rw [hd]
  refine ⟨fun i => mul_pos (hp i).1 (T.height_pos i), ?_⟩
  calc
    _ = ∑ i, w i * (2 * T.volume) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [T.volume_eq i]
      norm_num
      ring
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

lemma cost_eq (hx : x ∈ T.interior) :
    cost T x = ∑ i, (T.faceOpposite i).volume / T.signedInfDist i x := by
  apply Finset.sum_congr rfl
  intro i _
  have h := Simplex.abs_signedInfDist_eq_dist_of_mem_affineSpan_range i (in_span T hx)
  rw [abs_of_pos ((areas T hx).1 i)] at h
  rw [h, Simplex.volume_eq_dist]

/-- After subtracting the value at the incenter the linear terms
cancel by the area identity, leaving a sum of nonnegative terms. -/
lemma strict (hx : x ∈ T.interior) (hne : x ≠ T.incenter) : cost T T.incenter < cost T x := by
  let r := T.inradius
  let d := fun i => T.signedInfDist i x
  let a := fun i => (T.faceOpposite i).volume
  have hr : 0 < r := T.inradius_pos
  have hd : ∀ i, 0 < d i := (areas T hx).1
  have ha (i) : 0 < a i := (T.faceOpposite i).volume_pos
  have he : ∑ i, a i * (d i - r) = 0 := by
    have h := (areas T T.incenter_mem_interior).2
    simp_rw [T.signedInfDist_incenter] at h
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((areas T hx).2.trans h.symm)
  have hdiff : cost T x - cost T T.incenter =
      ∑ i, a i * (d i - r) ^ 2 / (d i * r ^ 2) := by
    rw [cost_eq T hx, cost_eq T T.incenter_mem_interior]
    simp_rw [T.signedInfDist_incenter]
    calc
      _ = (∑ i, a i / d i) - (∑ i, a i / r) + (∑ i, a i * (d i - r)) / r ^ 2 := by
        rw [he, zero_div, add_zero]
      _ = _ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have := hd i
        field_simp
        ring
  have h : ∃ i, d i ≠ r := by
    by_contra! h
    exact hne ((T.exists_forall_signedInfDist_eq_iff_eq_incenter (in_span T hx)).mp ⟨r, h⟩)
  obtain ⟨i, hi⟩ := h
  rw [← sub_pos, hdiff]
  exact Finset.sum_pos' (fun j _ => div_nonneg (mul_nonneg (ha j).le (sq_nonneg _))
    (mul_pos (hd j) (sq_pos_of_pos hr)).le)
    ⟨i, Finset.mem_univ _, div_pos (mul_pos (ha i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)))
      (mul_pos (hd i) (sq_pos_of_pos hr))⟩

snip end

problem imo1981_p1 (T : Triangle ℝ P) :
    {x ∈ T.interior | IsMinOn (cost T) T.interior x} = minimizers T := by
  ext x
  rw [Set.mem_ofPred, isMinOn_iff, minimizers, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    by_contra hne
    exact (strict T hx hne).not_ge (h _ T.incenter_mem_interior)
  · rintro rfl
    refine ⟨T.incenter_mem_interior, fun y hy => ?_⟩
    rcases eq_or_ne y T.incenter with heq | hne
    · rw [heq]
    exact (strict T hy hne).le

end

end Imo1981P1
