/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Projection
public import Mathlib.Geometry.Euclidean.MongePoint
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1965, Problem 5

In a triangle OAB with acute angle AOB, project M ≠ O orthogonally onto
OA and OB to get P and Q. Find the locus of the orthocenter of OPQ as
M ranges over (a) the side AB and (b) the interior of OAB.
-/

namespace Imo1965P5

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

open scoped Real RealInnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable [Fact (finrank ℝ V = 2)]

/-- Orthogonal projection onto the line OX, with values in the ambient plane. -/
noncomputable def foot (O X : P) : P →ᵃ[ℝ] P :=
  (line[ℝ, O, X]).subtype.comp (orthogonalProjection line[ℝ, O, X]).toAffineMap

def locus (O A B : P) (S : Set P) : Set P :=
  {H | ∃ M ∈ S, M ≠ O ∧ ∃ h : AffineIndependent ℝ ![O, foot O A M, foot O B M],
    H = Triangle.orthocenter ⟨_, h⟩}

noncomputable determine answerA {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O A B : P) : Set P :=
  affineSegment ℝ (foot O B A) (foot O A B)

noncomputable determine answerB {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O A B : P) : Set P :=
  {X | ∃ h : AffineIndependent ℝ ![O, foot O B A, foot O A B],
    X ∈ (⟨_, h⟩ : Triangle ℝ P).interior}

snip begin

variable {O A B M : P}

omit [Fact (finrank ℝ V = 2)] in
lemma foot_ne (h : 0 < ⟪M -ᵥ O, A -ᵥ O⟫) : foot O A M ≠ O := by
  have hp : ⟪M -ᵥ foot O A M, A -ᵥ O⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ O A)
        (left_mem_affineSpan_pair ℝ O A))
      (vsub_orthogonalProjection_mem_direction_orthogonal _ M)
  intro e
  rw [e] at hp
  exact h.ne' hp

omit [Fact (finrank ℝ V = 2)] in
/-- Replacing each endpoint by a nonzero point on the same line preserves
noncollinearity. -/
lemma independent_feet (h : AffineIndependent ℝ ![O, A, B]) {X Y : P}
    (hx : X ∈ line[ℝ, O, A]) (hy : Y ∈ line[ℝ, O, B]) (hxo : X ≠ O) (hyo : Y ≠ O) :
    AffineIndependent ℝ ![O, X, Y] := by
  rw [affineIndependent_iff_not_collinear_set] at h ⊢
  intro hc
  have hxy : Y ∈ line[ℝ, O, X] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxo.symm
  rw [affineSpan_pair_eq_of_right_mem_of_ne hx hxo] at hxy
  have he := (affineSpan_pair_eq_of_right_mem_of_ne hy hyo).symm.trans
    (affineSpan_pair_eq_of_right_mem_of_ne hxy hyo)
  apply h
  exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ O A)
    (right_mem_affineSpan_pair ℝ O A) (he ▸ right_mem_affineSpan_pair ℝ O B)

/-- The circle on diameter OM passes through both feet. Sylvester's theorem
therefore expresses the orthocenter as an affine function of M. -/
lemma orthocenter_eq (h : AffineIndependent ℝ ![O, foot O A M, foot O B M]) :
    Triangle.orthocenter ⟨_, h⟩ = (foot O A M -ᵥ M) +ᵥ foot O B M := by
  let t : Triangle ℝ P := ⟨_, h⟩
  have hd := Sphere.isDiameter_ofDiameter O M
  have hm : midpoint ℝ O M = t.circumcenter := by
    apply t.eq_circumcenter_of_dist_eq (r := (Sphere.ofDiameter O M).radius)
    · rw [t.affineSpan_eq_top Fact.out]
      exact AffineSubspace.mem_top ℝ _ _
    intro i
    fin_cases i
    · exact hd.left_mem
    · exact (Sphere.thales_theorem hd).mp
        (angle_orthogonalProjection_self M (left_mem_affineSpan_pair ℝ O A))
    · exact (Sphere.thales_theorem hd).mp
        (angle_orthogonalProjection_self M (left_mem_affineSpan_pair ℝ O B))
  apply vsub_left_injective t.circumcenter
  dsimp only
  rw [t.orthocenter_vsub_circumcenter_eq_sum_vsub, Fin.sum_univ_three, ← hm,
    vadd_vsub_assoc]
  change (O -ᵥ midpoint ℝ O M) + (foot O A M -ᵥ midpoint ℝ O M) +
    (foot O B M -ᵥ midpoint ℝ O M) = _
  rw [left_vsub_midpoint, ← vsub_sub_vsub_cancel_right (foot O A M) (midpoint ℝ O M) M,
    midpoint_vsub_right]
  abel

/-- The map taking M to H. -/
noncomputable def f (O A B : P) : P →ᵃ[ℝ] P :=
  (foot O A -ᵥ AffineMap.id ℝ P) +ᵥ foot O B

lemma locus_eq (h : AffineIndependent ℝ ![O, A, B]) {S : Set P}
    (hs : ∀ M ∈ S, 0 < ⟪M -ᵥ O, A -ᵥ O⟫ ∧ 0 < ⟪M -ᵥ O, B -ᵥ O⟫) :
    locus O A B S = f O A B '' S := by
  ext H
  constructor
  · rintro ⟨M, hm, -, hi, rfl⟩
    exact ⟨M, hm, (orthocenter_eq hi).symm⟩
  · rintro ⟨M, hm, rfl⟩
    obtain ⟨ha, hb⟩ := hs M hm
    have hi := independent_feet h (X := foot O A M) (Y := foot O B M)
      (orthogonalProjection_mem _) (orthogonalProjection_mem _) (foot_ne ha) (foot_ne hb)
    refine ⟨M, hm, ?_, hi, (orthocenter_eq hi).symm⟩
    rintro rfl
    simp at ha

snip end

problem imo1965_p5 (O A B : P) (h : AffineIndependent ℝ ![O, A, B])
    (hangle : ∠ A O B < π / 2) :
    locus O A B (affineSegment ℝ A B) = answerA O A B ∧
    locus O A B (⟨_, h⟩ : Triangle ℝ P).interior = answerB O A B := by
  have hab : 0 < ⟪A -ᵥ O, B -ᵥ O⟫ :=
    lt_of_not_ge (fun hn ↦ hangle.not_ge
      (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp hn))
  have hba := hab
  rw [real_inner_comm] at hba
  have haa : 0 < ⟪A -ᵥ O, A -ᵥ O⟫ :=
    real_inner_self_pos.mpr (vsub_ne_zero.mpr (h.injective.ne (by decide : (1 : Fin 3) ≠ 0)))
  have hbb : 0 < ⟪B -ᵥ O, B -ᵥ O⟫ :=
    real_inner_self_pos.mpr (vsub_ne_zero.mpr (h.injective.ne (by decide : (2 : Fin 3) ≠ 0)))
  have fix {X Y : P} (hy : Y ∈ line[ℝ, O, X]) : foot O X Y = Y :=
    orthogonalProjection_eq_self_iff.mpr hy
  have fo : f O A B O = O := by
    change (foot O A O -ᵥ O) +ᵥ foot O B O = O
    rw [fix (left_mem_affineSpan_pair _ _ _), fix (left_mem_affineSpan_pair _ _ _),
      vsub_self, zero_vadd]
  have fa : f O A B A = foot O B A := by
    change (foot O A A -ᵥ A) +ᵥ foot O B A = _
    rw [fix (right_mem_affineSpan_pair _ _ _), vsub_self, zero_vadd]
  have fb : f O A B B = foot O A B := by
    change (foot O A B -ᵥ B) +ᵥ foot O B B = _
    rw [fix (right_mem_affineSpan_pair _ _ _), vsub_vadd]
  constructor
  · rw [locus_eq h, affineSegment_image, fa, fb]
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
    rw [← vsub_add_vsub_cancel ((AffineMap.lineMap A B) r) A O, AffineMap.lineMap_vsub_left,
      ← vsub_sub_vsub_cancel_right B A O, smul_sub]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    rcases hr.eq_or_lt with rfl | hr
    · simpa using And.intro haa hab
    constructor <;> nlinarith [mul_pos hr hba, mul_pos hr hbb]
  · have hi : AffineIndependent ℝ ![O, foot O B A, foot O A B] := by
      rw [affineIndependent_iff_not_collinear_set, Set.pair_comm (foot O B A),
        ← affineIndependent_iff_not_collinear_set]
      exact independent_feet h (orthogonalProjection_mem _) (orthogonalProjection_mem _)
        (foot_ne hba) (foot_ne hab)
    rw [locus_eq h]
    · have he : f O A B ∘ ![O, A, B] = ![O, foot O B A, foot O A B] := by
        funext i
        fin_cases i <;> simp [fo, fa, fb]
      ext X
      constructor
      · rintro ⟨_, ⟨w, hw, hw', rfl⟩, rfl⟩
        refine ⟨hi, w, hw, hw', ?_⟩
        rw [Finset.map_affineCombination _ _ _ hw, he]
      · rintro ⟨_, w, hw, hw', rfl⟩
        refine ⟨_, ⟨w, hw, hw', rfl⟩, ?_⟩
        rw [Finset.map_affineCombination _ _ _ hw, he]
    rintro _ ⟨w, hw, hw', rfl⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw O,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    have h1 := (hw' 1).1
    have h2 := (hw' 2).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vsub_self,
      smul_zero, zero_add, inner_add_left, real_inner_smul_left]
    exact ⟨add_pos (mul_pos h1 haa) (mul_pos h2 hba), add_pos (mul_pos h1 hab) (mul_pos h2 hbb)⟩

end Imo1965P5
