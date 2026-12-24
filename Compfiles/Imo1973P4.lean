/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.Module
public import Mathlib.Topology.EMetricSpace.PathLength
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1973, Problem 4

Starting at A, a soldier must search the whole equilateral triangle ABC
with a mine detector whose range is half the altitude. Find a shortest route.
-/

namespace Imo1973P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open Set
open scoped Pointwise ENNReal

def covers (A B C : V) {Z : V} (p : Path A Z) : Prop :=
  ∀ U ∈ convexHull ℝ ({B, A, C} : Set V), ∃ t, dist U (p t) ≤ dist B (midpoint ℝ A C) / 2

noncomputable determine route {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A B C : V) : Σ Z : V, Path A Z :=
  let D := midpoint ℝ A C
  let X := midpoint ℝ B D
  let Y := AffineMap.lineMap C X (dist B D / 2 / dist C X)
  ⟨Y, (Path.segment A X).trans (Path.segment X Y)⟩

snip begin

-- Geometric construction from https://eulersolve.org/imo/1973/4/
private lemma straight (A Z : V) : (Path.segment A Z).length = edist A Z := by
  refine le_antisymm ?_ (Path.edist_le_length _)
  rw [Path.length_eq_eVariationOn_extend]
  have h := (lipschitzWith_lineMap (𝕜 := ℝ) A Z).lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_id (Icc (0 : ℝ) 1))
  rw [eVariationOn_id_Icc] at h
  refine (eVariationOn.congr (g := (AffineMap.lineMap A Z : ℝ → V) ∘ id)
    (fun t ht ↦ by rw [Path.extend_apply _ ht, Path.segment_apply]; rfl)).le.trans ?_
  simpa using h

omit [InnerProductSpace ℝ V] in
private lemma ordered {A Z : V} (p : Path A Z) {t u : unitInterval} (h : t ≤ u) :
    ENNReal.ofReal (dist A (p t) + dist (p t) (p u)) ≤ p.length := by
  rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist, ← edist_dist,
    Path.length_eq_eVariationOn]
  have h₀ : (0 : unitInterval) ≤ t := bot_le
  have e := eVariationOn.Icc_add_Icc p h₀ h (mem_univ t)
  simp only [univ_inter] at e
  refine le_trans ?_ (e.le.trans (eVariationOn.mono p (subset_univ _)))
  refine add_le_add ?_ (eVariationOn.edist_le p (left_mem_Icc.mpr h) (right_mem_Icc.mpr h))
  simpa using eVariationOn.edist_le p (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀)

private lemma splitSide (A C : V) :
    segment ℝ A C ⊆ segment ℝ A (midpoint ℝ A C) ∪ segment ℝ (midpoint ℝ A C) C := by
  rw [segment_eq_image]
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  simp only [midpoint_eq_smul_add, invOf_eq_inv, segment_eq_image]
  rcases le_total (2*t) 1 with h|h
  · exact Or.inl ⟨2*t, ⟨by linarith, h⟩, by module⟩
  · exact Or.inr ⟨2*t-1, ⟨by linarith, by linarith⟩, by module⟩

private lemma search (A B C X Y : V) (r : ℝ) (hr : 0 ≤ r)
    (hB : dist B X ≤ r) (hD : dist (midpoint ℝ A C) X ≤ r) (hC : dist C Y ≤ r) :
    ∀ U ∈ convexHull ℝ ({B,A,C} : Set V),
      ∃ t, dist U (((Path.segment A X).trans (Path.segment X Y)) t) ≤ r := by
  let ball := Metric.closedBall (0 : V) r
  have add {P Q : V} {s : Set V} (hp : P ∈ s) (hq : dist Q P ≤ r) : Q ∈ s + ball :=
    ⟨P, hp, Q-P, by simpa [ball, dist_eq_norm] using hq, by abel_nf⟩
  have l := (convex_segment A X).add (convex_closedBall (0 : V) r)
  have m := (convex_segment X Y).add (convex_closedBall (0 : V) r)
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair]
  intro U hU
  rw [mem_convexJoin] at hU
  obtain ⟨_, rfl : _ = B, W, hw, h⟩ := hU
  have hu : U ∈ (segment ℝ A X ∪ segment ℝ X Y) + ball := by
    rw [Set.union_add]
    rcases splitSide A C hw with hw|hw
    · exact Or.inl (l.segment_subset (add (right_mem_segment ..) hB)
        (l.segment_subset (add (left_mem_segment ..) (by simpa using hr))
          (add (right_mem_segment ..) hD) hw) h)
    · exact Or.inr (m.segment_subset (add (left_mem_segment ..) hB)
        (m.segment_subset (add (left_mem_segment ..) hD) (add (right_mem_segment ..) hC) hw) h)
  rw [← Path.range_segment, ← Path.range_segment, ← Path.trans_range] at hu
  obtain ⟨_, ⟨t, rfl⟩, v, hv, rfl⟩ := hu
  exact ⟨t, by simpa [ball, dist_eq_norm] using hv⟩

private lemma measures (A B C : V) (h : dist A B = dist A C) (k : dist B C = dist A C) :
    let r := dist B (midpoint ℝ A C) / 2
    let X := midpoint ℝ B (midpoint ℝ A C)
    dist A X = dist C X ∧ dist C X ^ 2 = r ^ 2 + (dist A C / 2) ^ 2 ∧
    r ^ 2 = 3 / 16 * dist A C ^ 2 := by
  let D := midpoint ℝ A C
  have u := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq A B D
  have v := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq C B D
  have w := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq B A C
  rw [show dist A D = _ from dist_left_midpoint (𝕜 := ℝ) A C, Real.norm_two, h] at u
  rw [show dist C D = _ from dist_right_midpoint (𝕜 := ℝ) A C, Real.norm_two, dist_comm C B, k] at v
  rw [dist_comm B A, h, k] at w
  change dist A (midpoint ℝ B D) = dist C (midpoint ℝ B D) ∧
    dist C (midpoint ℝ B D) ^ 2 = (dist B D / 2) ^ 2 + (dist A C / 2) ^ 2 ∧
    (dist B D / 2) ^ 2 = 3 / 16 * dist A C ^ 2
  change _ = 2 * (dist B D ^ 2 + (dist A C / 2) ^ 2) at w
  refine ⟨?_, by linarith, by linarith⟩
  nlinarith [dist_nonneg (x := A) (y := midpoint ℝ B D),
    dist_nonneg (x := C) (y := midpoint ℝ B D)]

-- A supporting linear functional at X for the sum of the two distances.
private lemma support (A X P : V) :
    dist A X ^ 2 + ⟪X-A, P-X⟫ ≤ dist A X * dist A P := by
  rw [dist_comm A X, dist_comm A P, dist_eq_norm, dist_eq_norm,
    ← real_inner_self_eq_norm_sq, ← inner_add_right, show X-A+(P-X) = P-A by abel]
  exact real_inner_le_norm _ _

private lemma lower (A B C P : V) (h : dist A B = dist A C) (k : dist B C = dist A C)
    (hne : A ≠ C) (hp : dist B P ≤ dist B (midpoint ℝ A C) / 2) :
    2 * dist C (midpoint ℝ B (midpoint ℝ A C)) ≤ dist A P + dist P C := by
  let D := midpoint ℝ A C
  let X := midpoint ℝ B D
  have he : dist A X = dist C X := (measures A B C h k).1
  have hx : 0 < dist C X := by
    have e : dist C X ^ 2 = (dist B D / 2) ^ 2 + (dist A C / 2) ^ 2 :=
      (measures A B C h k).2.1
    nlinarith [dist_pos.mpr hne, dist_nonneg (x := C) (y := X), sq_nonneg (dist B D)]
  have hb := support B X P
  have bx : dist B X = dist B D / 2 := by rw [dist_left_midpoint, Real.norm_two]; ring
  have pb : dist B P ≤ dist B X := by rw [bx]; exact hp
  have hs : ⟪X-A, P-X⟫ + ⟪X-C, P-X⟫ = -2 * ⟪X-B, P-X⟫ := by
    rw [← inner_add_left, ← real_inner_smul_left]
    congr 1
    simp only [X, D, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have sa := support A X P
  rw [he] at sa
  rw [dist_comm P C]
  apply le_of_mul_le_mul_left _ hx
  change dist C X * (2 * dist C X) ≤ _
  nlinarith [support C X P, mul_le_mul_of_nonneg_left pb (dist_nonneg (x := B) (y := X))]

snip end

problem imo1973_p4 [Fact (finrank ℝ V = 2)] (A B C : V)
    (h : dist A B = dist A C) (k : dist B C = dist A C) (hne : A ≠ C) :
    covers A B C (route A B C).2 ∧
    ∀ (Z : V) (p : Path A Z), covers A B C p → (route A B C).2.length ≤ p.length := by
  let D := midpoint ℝ A C
  let X := midpoint ℝ B D
  let r := dist B D / 2
  let Y := AffineMap.lineMap C X (r / dist C X)
  have hr : 0 ≤ r := by unfold r; positivity
  have hcx : dist C X ^ 2 = r ^ 2 + (dist A C / 2) ^ 2 := (measures A B C h k).2.1
  have lt : r < dist C X := by nlinarith [dist_pos.mpr hne, dist_nonneg (x := C) (y := X)]
  have pos := hr.trans_lt lt
  have cy : dist C Y = r := by
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr pos.le),
      div_mul_cancel₀ _ pos.ne']
  have xy : dist X Y = dist C X - r := by
    rw [dist_comm, dist_lineMap_right, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one pos).mpr lt.le)), sub_mul, one_mul,
      div_mul_cancel₀ _ pos.ne']
  constructor
  · apply search A B C X Y r hr _ _ cy.le
    · rw [dist_left_midpoint, Real.norm_two]; unfold r; linarith
    · rw [dist_right_midpoint, Real.norm_two]; unfold r; linarith
  intro Z p hp
  obtain ⟨t, ht⟩ := hp B (subset_convexHull ℝ _ (by simp))
  obtain ⟨u, hu⟩ := hp C (subset_convexHull ℝ _ (by simp))
  change dist B (p t) ≤ r at ht
  change dist C (p u) ≤ r at hu
  change ((Path.segment A X).trans (Path.segment X Y)).length ≤ _
  rw [Path.length_trans, straight, straight, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg, xy]
  have ax : dist A X = dist C X := (measures A B C h k).1
  rcases le_total t u with e|e
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ordered p e)
    have l : 2 * dist C X ≤ dist A (p t) + dist (p t) C := lower A B C (p t) h k hne ht
    linarith [dist_triangle_right (p t) C (p u)]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ordered p e)
    let D' := midpoint ℝ A B
    let X' := midpoint ℝ C D'
    have k' : dist C B = dist A B := by rw [dist_comm C B, k, h]
    have eq := measures A C B h.symm k'
    have sq : (dist C D' / 2) ^ 2 = r ^ 2 := by
      exact eq.2.2.trans (by rw [h]; exact (measures A B C h k).2.2.symm)
    have r' : r = dist C D' / 2 := by nlinarith [dist_nonneg (x := C) (y := D')]
    have sq' : dist B X' ^ 2 = dist C X ^ 2 := eq.2.1.trans (by rw [h, hcx, sq])
    have bx' : dist B X' = dist C X := by nlinarith [dist_nonneg (x := B) (y := X')]
    have l : 2 * dist B X' ≤ dist A (p u) + dist (p u) B :=
      lower A C B (p u) h.symm k' (dist_pos.mp (h.symm ▸ dist_pos.mpr hne)) (hu.trans r'.le)
    linarith [dist_triangle_right (p u) B (p t)]

end Imo1973P4
