/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 1983, Problem 4

Let ABC be an equilateral triangle and E the union of its three closed sides.
Determine whether, for every partition of E into two disjoint subsets, at
least one subset contains the vertices of a right-angled triangle.
-/

namespace Imo1983P4

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry Real

def HasRightTriangle (S : Set P) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, AffineIndependent ℝ ![A,B,C] ∧ ∠ A B C = π / 2

determine answer : Bool := true

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open AffineMap
open scoped RealInnerProductSpace

/-- Along two sides starting at A, the perpendicular projection of the
point at fraction t on AB lies at fraction t/2 on AC. -/
lemma exclude {S : Set P} (hS : ¬ HasRightTriangle S) {A B C : P} {r : ℝ}
    (hr : 0 < r) (hab : dist A B = r) (hac : dist A C = r) (hbc : dist B C = r)
    {t : ℝ} (ht : 0 < t) (hq : lineMap A B t ∈ S) (hx : lineMap A C (t/2) ∈ S)
    {s : ℝ} (hs : s ≠ t/2) : lineMap A C s ∉ S := by
  intro hy
  have hu : ‖B -ᵥ A‖ = r := by rw [← dist_eq_norm_vsub, dist_comm, hab]
  have hv : ‖C -ᵥ A‖ = r := by rw [← dist_eq_norm_vsub, dist_comm, hac]
  have hne : lineMap A B t ≠ lineMap A C (t/2) := by
    intro h
    have he := congrArg (fun p => ‖p -ᵥ A‖) h
    simp only [lineMap_vsub_left, norm_smul, hu, hv, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (show 0 ≤ t/2 by positivity)] at he
    nlinarith
  have hne' := (lineMap_injective ℝ (dist_pos.mp (hac.symm ▸ hr))).ne hs
  have hsides := norm_sub_sq_real (B -ᵥ A) (C -ᵥ A)
  rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, hbc, hu, hv] at hsides
  have hang : ∠ (lineMap A B t) (lineMap A C (t/2)) (lineMap A C s) = π / 2 := by
    apply (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
    rw [← vsub_sub_vsub_cancel_right _ _ A, ← vsub_sub_vsub_cancel_right (lineMap A C s) _ A]
    simp only [lineMap_vsub_left, inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, hv, mul_pow,
      Real.norm_eq_abs, sq_abs]
    linear_combination (s*t/2-t^2/4) * hsides
  apply hS
  refine ⟨_,hq,_,hx,_,hy,affineIndependent_iff_not_collinear_set.mpr ?_,hang⟩
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, hang]
  exact not_or.mpr ⟨hne, not_or.mpr ⟨hne', by push Not; constructor <;> linarith [pi_pos]⟩⟩

/-- If two consecutive trisection points have the same color, the whole
side through the first one, except that point, has the other color. -/
lemma force {A B C : P} {r : ℝ} (hr : 0 < r)
    (hab : dist A B = r) (hac : dist A C = r) (hbc : dist B C = r)
    {S T : Set P} (hS : ¬ HasRightTriangle S) (hT : ¬ HasRightTriangle T)
    (cover : ∀ t ∈ Set.Icc (0 : ℝ) 1, lineMap C B t ∈ S ∪ T)
    (ha : A ∈ S ∪ T) (hz : lineMap A B (2/3 : ℝ) ∈ S ∪ T)
    (hx : lineMap B C (2/3 : ℝ) ∈ S) (hy : lineMap C A (2/3 : ℝ) ∈ S) : False := by
  have rev (D E : P) : lineMap D E (2/3 : ℝ) = lineMap E D (1/3 : ℝ) := by
    rw [show (2/3 : ℝ) = 1-1/3 by norm_num, lineMap_apply_one_sub]
  rw [rev] at hx
  have rest (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hne : s ≠ 1/3) : lineMap C B s ∈ T := by
    apply (cover s hs).resolve_left
    apply exclude hS hr ((dist_comm C A).trans hac) ((dist_comm C B).trans hbc)
      hab (by norm_num : (0:ℝ) < 2/3) hy
    · norm_num; exact hx
    · norm_num; exact hne
  have hb : B ∈ T := by simpa using rest 1 (by norm_num) (by norm_num)
  have hw : lineMap B C ((1/3 : ℝ)/2) ∈ T := by
    rw [← lineMap_apply_one_sub]
    exact rest _ (by norm_num) (by norm_num)
  have hmid : lineMap B C ((1:ℝ)/2) ∈ T := by
    rw [← lineMap_apply_one_sub]
    exact rest _ (by norm_num) (by norm_num)
  have hz' : lineMap A B (2/3 : ℝ) ∈ S := by
    apply hz.resolve_right
    intro h
    rw [rev] at h
    exact exclude hT hr ((dist_comm B A).trans hab) hbc hac (by norm_num) h hw
      (s := 0) (by norm_num) (by simpa)
  have ha' : A ∈ T := by
    apply ha.resolve_left
    intro h
    rw [rev] at hy
    exact exclude hS hr hab hac hbc (by norm_num) hz' (by norm_num; exact hy)
      (s := 0) (by norm_num) (by simpa)
  exact exclude hT hr ((dist_comm B A).trans hab) hbc hac (by norm_num : (0:ℝ) < 1)
    (by simpa) hmid (s := 0) (by norm_num) (by simpa)

snip end

problem imo1983_p4 (t : Affine.Triangle ℝ P) (he : t.Equilateral) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let E := affineSegment ℝ A B ∪ affineSegment ℝ B C ∪ affineSegment ℝ C A
    answer = true ↔ ∀ S T : Set P, Disjoint S T → S ∪ T = E →
      HasRightTriangle S ∨ HasRightTriangle T := by
  intro A B C E
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  intro S T _ h
  by_contra! hn
  obtain ⟨r,hr⟩ := he
  have hab : dist A B = r := hr 0 1 (by decide)
  have hbc : dist B C = r := hr 1 2 (by decide)
  have hca : dist C A = r := hr 2 0 (by decide)
  have hp : 0 < r := hab ▸ dist_pos.mpr (t.independent.injective.ne (by decide : (0:Fin 3) ≠ 1))
  have allSide (D F : P) (hf : affineSegment ℝ D F ⊆ E) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      AffineMap.lineMap F D u ∈ S ∪ T := by
    rw [h]
    apply hf
    exact (wbtw_lineMap_iff.mpr (Or.inr hu)).symm
  have ab := allSide A B (by unfold E; grind)
  have bc := allSide B C (by unfold E; grind)
  have ca := allSide C A (by unfold E; grind)
  have ha : A ∈ S ∪ T := by simpa using ab 1 (by norm_num)
  have hb : B ∈ S ∪ T := by simpa using bc 1 (by norm_num)
  have hc : C ∈ S ∪ T := by simpa using ca 1 (by norm_num)
  have third (D F : P) (hf : affineSegment ℝ D F ⊆ E) :
      AffineMap.lineMap D F (2/3 : ℝ) ∈ S ∪ T := by
    rw [h]
    exact hf (wbtw_lineMap_iff.mpr (Or.inr (by norm_num)))
  have hx := third B C (by unfold E; grind)
  have hy := third C A (by unfold E; grind)
  have hz := third A B (by unfold E; grind)
  have avoid (U W : Set P) (hu : ¬ HasRightTriangle U) (hw : ¬ HasRightTriangle W)
      (eq : U ∪ W = S ∪ T) :
      (AffineMap.lineMap B C (2/3 : ℝ) ∈ U → AffineMap.lineMap C A (2/3 : ℝ) ∉ U) ∧
      (AffineMap.lineMap C A (2/3 : ℝ) ∈ U → AffineMap.lineMap A B (2/3 : ℝ) ∉ U) ∧
      (AffineMap.lineMap A B (2/3 : ℝ) ∈ U → AffineMap.lineMap B C (2/3 : ℝ) ∉ U) := by
    refine ⟨force hp hab ((dist_comm A C).trans hca) hbc hu hw ?_ ?_ ?_,
      force hp hbc ((dist_comm B A).trans hab) hca hu hw ?_ ?_ ?_,
      force hp hca ((dist_comm C B).trans hbc) hab hu hw ?_ ?_ ?_⟩ <;>
      simp only [eq] <;> assumption
  have h₁ := avoid S T hn.1 hn.2 rfl
  have h₂ := avoid T S hn.2 hn.1 (Set.union_comm _ _)
  grind

end Imo1983P4
