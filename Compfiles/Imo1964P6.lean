/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.SignedDist
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FinCases
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1964, Problem 6

Let D₀ be the centroid of face ABC of tetrahedron ABCD. The parallels to DD₀
through A, B, C meet the opposite face planes at A₁, B₁, C₁. Show that
the volume of A₁B₁C₁D₀ is three times that of ABCD. Does this remain true
for any D₀ inside ABC?
-/

namespace Imo1964P6

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Number D first, followed by A, B, C. Each X i lies on the parallel
through the corresponding vertex and in the plane of the opposite face. -/
def Intersections (T : Simplex ℝ Pt 3) (D₀ : Pt) (X : Fin 3 → Pt) : Prop :=
  ∀ i, X i ∈ AffineSubspace.mk' (T.points i.succ) (ℝ ∙ (D₀ -ᵥ T.points 0)) ⊓
    affineSpan ℝ (Set.range (T.faceOpposite i.succ).points)

/-- The intersections and D₀ form a tetrahedron with the asserted volume. -/
def TripleVolume (T : Simplex ℝ Pt 3) (D₀ : Pt) : Prop :=
  ∀ X, Intersections T D₀ X → ∃ U : Simplex ℝ Pt 3,
    U.points 0 = D₀ ∧ (∀ i : Fin 3, U.points i.succ = X i) ∧ U.volume = 3 * T.volume

determine answer : Prop := True

snip begin

lemma rank_one [FiniteDimensional ℝ V] (g : V →ₗ[ℝ] ℝ) (v : V) :
    LinearMap.det (LinearMap.id + g.smulRight v) = 1 + g v := by
  let b := Module.finBasis ℝ V
  let c := Basis.singleton Unit ℝ
  let u := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
  change LinearMap.det (LinearMap.id + u.comp g) = _
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp c b c, Matrix.det_unique]
  simp [LinearMap.toMatrix_apply, c, u]

/-- The affine coordinate of a vertex vanishes on the opposite plane. -/
lemma zero (T : Simplex ℝ Pt 3) (i : Fin 4) {X : Pt}
    (hx : X ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points)) :
    T.signedInfDist i X = 0 := by
  rw [Simplex.range_faceOpposite_points] at hx
  exact AffineSubspace.signedInfDist_apply_of_mem _ hx

lemma general [Fact (finrank ℝ V = 3)] (T : Simplex ℝ Pt 3) (P : Pt)
    (hp : P ∈ (T.faceOpposite 0).interior) : TripleVolume T P := by
  let : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ V = 3)
  obtain ⟨w, hw, hw', he⟩ := hp
  let d := fun i ↦ (T.signedInfDist i).toAffineMap
  have height (i : Fin 4) : d i (T.points i) = T.height i := by
    change T.signedInfDist i (T.points i) = _
    rw [T.signedInfDist_apply_self, ← dist_eq_norm_vsub]; rfl
  have other {i j : Fin 4} (h : j ≠ i) : d i (T.points j) = 0 :=
    T.signedInfDist_apply_of_ne h
  have value (i : Fin 4) : d i P = ∑ j : Fin 3, w j * d i (T.points j.succ) := by
    rw [← he, Finset.map_affineCombination _ _ _ hw, Finset.affineCombination_eq_linear_combination
      _ _ _ hw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Function.comp_apply, Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have p₀ : d 0 P = 0 := by
    rw [value]; exact Finset.sum_eq_zero fun j _ ↦ by rw [other (Fin.succ_ne_zero j), mul_zero]
  have p (i : Fin 3) : d i.succ P = w i * T.height i.succ := by
    rw [value, Finset.sum_eq_single i, height]
    · exact fun j _ h ↦ by rw [other (fun e ↦ h (Fin.succ_injective _ e)), mul_zero]
    · simp
  -- Along v, move the first vertex by +1 and each other vertex by -1/wᵢ.
  let v := P -ᵥ T.points 0
  let f : Pt →ᵃ[ℝ] ℝ := (T.height 0)⁻¹ • d 0 -
    ∑ i : Fin 3, (d i.succ P)⁻¹ • d i.succ
  have eval (Z : Pt) : f Z = (T.height 0)⁻¹ * d 0 Z -
      ∑ i : Fin 3, (d i.succ P)⁻¹ * d i.succ Z := by
    unfold f; rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl
  have pos (i : Fin 3) : 0 < d i.succ P := by rw [p]; exact mul_pos (hw' i).1 (T.height_pos _)
  have f₀ : f (T.points 0) = 1 := by
    rw [eval, height, inv_mul_cancel₀ (T.height_pos _).ne', Finset.sum_eq_zero, sub_zero]
    exact fun j _ ↦ by rw [other (Fin.succ_ne_zero j).symm, mul_zero]
  have fp : f P = -3 := by
    rw [eval, p₀]
    simp [inv_mul_cancel₀ (pos _).ne']
  have fi (i : Fin 3) : f (T.points i.succ) = -(d i.succ P)⁻¹ * T.height i.succ := by
    rw [eval, other (Fin.succ_ne_zero i), mul_zero, zero_sub, Finset.sum_eq_single i, height,
      neg_mul]
    · exact fun j _ h ↦ by rw [other (fun e ↦ h (Fin.succ_injective _ e.symm)), mul_zero]
    · simp
  let u := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
  let F := (u.toAffineMap.comp f) +ᵥ AffineMap.id ℝ Pt
  have Fval (X : Pt) : F X = f X • v +ᵥ X := rfl
  have det : LinearMap.det F.linear = -3 := by
    change LinearMap.det (f.linear.smulRight v + LinearMap.id) = _
    rw [add_comm, rank_one]
    unfold v
    rw [f.linear_apply_vsub, fp, f₀, vsub_eq_sub]
    norm_num
  have inj : Function.Injective F := by
    rw [← AffineMap.linear_injective_iff, ← LinearMap.ker_eq_bot,
      ← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det, det]
    norm_num
  intro X hx
  refine ⟨T.map F inj, ?_, ?_, ?_⟩
  · change F (T.points 0) = P
    rw [Fval, f₀, one_smul]; exact vsub_vadd _ _
  · intro i
    have hi : X i -ᵥ T.points i.succ ∈ ℝ ∙ v := (hx i).1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hi
    have hz : d i.succ (X i) = 0 := zero T _ (hx i).2
    have he' := congrArg (d i.succ).linear ha
    rw [map_smul, AffineMap.linear_apply_vsub _ (X i), hz, height] at he'
    unfold v at he'
    rw [AffineMap.linear_apply_vsub, other (Fin.succ_ne_zero i).symm, vsub_eq_sub,
      vsub_eq_sub, sub_zero, smul_eq_mul] at he'
    have fe : f (T.points i.succ) = a := by
      rw [fi]
      have := pos i
      field_simp; linarith
    change F (T.points i.succ) = X i
    rw [Fval, fe, ha, vsub_vadd]
  rw [T.volume_map_of_finrank_eq Fact.out inj, LinearMap.normDet_eq_norm_det, det]
  norm_num

snip end

problem imo1964_p6 [Fact (finrank ℝ V = 3)] (T : Simplex ℝ Pt 3) :
    TripleVolume T (T.faceOpposite 0).centroid ∧
    ((∀ P ∈ (T.faceOpposite 0).interior, TripleVolume T P) ↔ answer) := by
  refine ⟨general T _ ?_, iff_true_intro (general T)⟩
  rw [Simplex.centroid_eq_affineCombination]
  refine ⟨_, Finset.sum_centroidWeights_eq_one_of_nonempty _ _ Finset.univ_nonempty, ?_, rfl⟩
  intro i
  norm_num [Finset.centroidWeights, Set.mem_Ioo]

end Imo1964P6
