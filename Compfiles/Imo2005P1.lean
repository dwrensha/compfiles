/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2005, Problem 1

On BC, CA, AB of an equilateral triangle ABC choose A₁, A₂, B₁, B₂, C₁, C₂,
respectively, so that in this order they form a convex hexagon with equal
sides. Prove that A₁B₂, B₁C₂ and C₁A₂ are concurrent.
-/

namespace Imo2005P1

open Affine Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

/-- The six vertices are in cyclic order on a strictly convex hexagon. -/
def IsConvexHexagon (o : Orientation ℝ V (Fin 2)) (p : Polygon Pt 6) : Prop :=
  Function.Injective p.vertices ∧ ∀ i j : Fin 6, j ≠ i → j ≠ i+1 →
    0 < o.areaForm (p (i+1) -ᵥ p i) (p j -ᵥ p i)

snip begin

open AffineMap

variable (o : Orientation ℝ V (Fin 2))

lemma cyclic (A B C : Pt) :
    o.areaForm (C -ᵥ B) (A -ᵥ B) = o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  rw [← vsub_sub_vsub_cancel_right C B A, ← neg_vsub_eq_vsub_rev B A,
    map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self,
    o.areaForm_swap (C -ᵥ A)]
  ring

/-- The three base intervals have the same orientation along the sides of ABC. -/
lemma sign {A B C X Y Z : Pt} {x a y : ℝ}
    (hx : lineMap B C x = X) (ha : lineMap B C a = Y) (hy : lineMap C A y = Z)
    (hy' : 0 ≤ y) (h : 0 < o.areaForm (Y -ᵥ X) (Z -ᵥ X)) :
    0 < y ∧ 0 < (a-x) * o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  have e : Y -ᵥ X = (a-x) • (C -ᵥ B) := by
    rw [← vsub_sub_vsub_cancel_right Y X B, ← ha, ← hx, lineMap_vsub_left,
      lineMap_vsub_left, sub_smul]
  rw [e, ← vsub_sub_vsub_cancel_right Z X C, ← hy, ← hx, lineMap_vsub_left,
    lineMap_vsub_right, ← neg_vsub_eq_vsub_rev C B, ← vsub_sub_vsub_cancel_right A C B,
    map_smul o.areaForm, LinearMap.smul_apply, smul_eq_mul, map_sub, map_smul, map_smul,
    map_sub, map_neg, o.areaForm_apply_self, cyclic] at h
  have hp : 0 < y * ((a-x) * o.areaForm (B -ᵥ A) (C -ᵥ A)) := by
    simp only [smul_eq_mul] at h
    linarith
  exact ⟨lt_of_le_of_ne hy' (by rintro rfl; simp at hp), pos_of_mul_pos_right hp hy'⟩

omit [Fact (finrank ℝ V = 2)] in
lemma step_eq {A B C X Y Z W : Pt} {x a y b Δ : ℝ}
    (hx : lineMap B C x = X) (ha : lineMap B C a = Y)
    (hy : lineMap C A y = Z) (hb : lineMap C A b = W)
    (h₁ : 0 < (a-x) * Δ) (h₂ : 0 < (b-y) * Δ)
    (he : dist X Y = dist Z W) (hd : dist B C = dist C A) (hne : 0 < dist B C) :
    b-y = a-x := by
  rw [← hx, ← ha, ← hy, ← hb, dist_lineMap_lineMap, dist_lineMap_lineMap, ← hd,
    mul_left_inj' hne.ne', dist_comm x, dist_comm y, Real.dist_eq, Real.dist_eq] at he
  rcases abs_eq_abs.mp he with h | h
  · exact h.symm
  rw [h, neg_mul] at h₁
  linarith

omit [Fact (finrank ℝ V = 2)] in
/-- The side joining consecutive base intervals gives a quadratic equation. -/
lemma corner {A B C X Y Z : Pt} {x t y : ℝ}
    (hx : lineMap B C x = X) (ht : lineMap B C (x+t) = Y) (hy : lineMap C A y = Z)
    (he : dist X Y = dist Y Z) (h₁ : dist A B = dist B C) (h₂ : dist B C = dist C A)
    (hne : 0 < dist B C) :
    (1-t-x)^2 + y^2 - (1-t-x)*y = t^2 := by
  have e := congrArg (· ^ 2) he
  rw [← hx, ← ht, ← hy, dist_lineMap_lineMap, Real.dist_eq, mul_pow, sq_abs,
    dist_eq_norm_vsub V (lineMap _ _ _), ← vsub_sub_vsub_cancel_right _ _ C,
    lineMap_vsub_right, lineMap_vsub_left, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
    dist_comm A C, ← h₂] at e
  have hd : 2 * ⟪B -ᵥ C, A -ᵥ C⟫ = dist B C ^ 2 := by
    have h := congrArg (· ^ 2) h₁
    rw [dist_comm A B, dist_eq_norm_vsub V B A, ← vsub_sub_vsub_cancel_right B A C,
      norm_sub_sq_real, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm A C, ← h₂] at h
    linarith
  apply mul_right_cancel₀ (pow_ne_zero 2 hne.ne')
  linear_combination -e + (1-t-x)*y * hd

lemma equal_starts {x y z t : ℝ} (ht : t < 1)
    (h₁ : (1-t-x)^2 + y^2 - (1-t-x)*y = t^2)
    (h₂ : (1-t-y)^2 + z^2 - (1-t-y)*z = t^2)
    (h₃ : (1-t-z)^2 + x^2 - (1-t-z)*x = t^2) : x = y := by
  let s := x+y+z
  let c := 1-t
  have h : 0 < s^2-3*s*c+3*c^2 := by
    have hc : 0 < c := sub_pos.mpr ht
    nlinarith [sq_nonneg (2*s-3*c), sq_pos_of_pos hc]
  apply mul_left_cancel₀ h.ne'
  unfold s c
  linear_combination -(1-t) * (h₁-h₂) - (x+y+z-(1-t)) * (h₂-h₃)

omit [Fact (finrank ℝ V = 2)] in
lemma through {A B C X W O : Pt} {x t : ℝ}
    (hx : lineMap B C x = X) (hw : lineMap C A (x+t) = W) (hne : X ≠ W)
    (he : (1-t-x)^2 + x^2 - (1-t-x)*x = t^2)
    (ho : O -ᵥ C = (1/3 : ℝ) • ((A -ᵥ C) + (B -ᵥ C))) :
    O ∈ line[ℝ, X, W] := by
  have h : 3 * (1-x) * (x+t) = (1-x)+(x+t) := by linear_combination -he
  have hn : x+t ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero, add_zero] at h
    rw [show x = 1 by linarith, lineMap_apply_one] at hx
    rw [hzero, lineMap_apply_zero] at hw
    exact hne (hx.symm.trans hw)
  let u := (3*(x+t))⁻¹
  have hu : u * (x+t) = 1/3 := by unfold u; field_simp
  have hv : (1-u) * (1-x) = 1/3 := by
    unfold u
    field_simp
    linear_combination h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨u, vsub_left_cancel (p := C) ?_⟩
  rw [ho, lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right W X C,
    ← hx, ← hw, lineMap_vsub_right, lineMap_vsub_left]
  calc
    _ = (u*(x+t)) • (A -ᵥ C) + ((1-u)*(1-x)) • (B -ᵥ C) := by module
    _ = _ := by rw [hu, hv, smul_add]

snip end

problem imo2005_p1 (A B C A₁ A₂ B₁ B₂ C₁ C₂ : Pt) (ht : AffineIndependent ℝ ![A,B,C])
    (he : (⟨_, ht⟩ : Triangle ℝ Pt).Equilateral)
    (ha₁ : Wbtw ℝ B A₁ C) (ha₂ : Wbtw ℝ B A₂ C)
    (hb₁ : Wbtw ℝ C B₁ A) (hb₂ : Wbtw ℝ C B₂ A)
    (hc₁ : Wbtw ℝ A C₁ B) (hc₂ : Wbtw ℝ A C₂ B)
    (o : Orientation ℝ V (Fin 2))
    (hp : IsConvexHexagon o ⟨![A₁,A₂,B₁,B₂,C₁,C₂]⟩)
    (hs : dist A₁ A₂ = dist A₂ B₁ ∧ dist A₂ B₁ = dist B₁ B₂ ∧
      dist B₁ B₂ = dist B₂ C₁ ∧ dist B₂ C₁ = dist C₁ C₂ ∧ dist C₁ C₂ = dist C₂ A₁) :
    (line[ℝ,A₁,B₂] ⊓ line[ℝ,B₁,C₂] ⊓ line[ℝ,C₁,A₂] : AffineSubspace ℝ Pt) ≠ ⊥ := by
  obtain ⟨x, hx', hx⟩ := ha₁
  obtain ⟨a, ha', ha⟩ := ha₂
  obtain ⟨y, hy', hy⟩ := hb₁
  obtain ⟨b, _, hb⟩ := hb₂
  obtain ⟨z, hz', hz⟩ := hc₁
  obtain ⟨c, _, hc⟩ := hc₂
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  rw [Triangle.equilateral_iff_dist_eq_and_dist_eq (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)] at he
  change dist A B = dist A C ∧ dist A B = dist B C at he
  rw [dist_comm A C] at he
  have hbc := he.2.symm.trans he.1
  have hab := dist_pos.mpr (show A ≠ B from ht.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have hbc' := he.2 ▸ hab
  have hca' := he.1 ▸ hab
  obtain ⟨_, pa⟩ := sign o hx ha hy hy'.1 (hp.2 0 2 (by decide) (by decide))
  obtain ⟨_, pb⟩ := sign o hy hb hz hz'.1 (hp.2 2 4 (by decide) (by decide))
  obtain ⟨hxpos, pc⟩ := sign o hz hc hx hx'.1 (hp.2 4 0 (by decide) (by decide))
  rw [cyclic] at pb
  rw [cyclic, cyclic] at pc
  let t := a-x
  have ht' : t < 1 := by unfold t; linarith [ha'.2]
  have eb := step_eq hx ha hy hb pa pb (h₁.trans h₂) hbc hbc'
  have ec := step_eq hy hb hz hc pb pc (h₃.trans h₄) he.1.symm hca'
  rw [show c = z+t by unfold t; linarith] at hc
  rw [show b = y+t by unfold t; linarith] at hb
  rw [show a = x+t by unfold t; ring] at ha
  have ea := corner hx ha hy h₁ he.2 hbc hbc'
  have ef := corner hy hb hz h₃ hbc he.1.symm hca'
  have eg := corner hz hc hx h₅ he.1.symm he.2 hab
  have ex := equal_starts ht' ea ef eg
  have ey := equal_starts ht' ef eg ea
  subst z y
  let T : Triangle ℝ Pt := ⟨_, ht⟩
  have center (X : Pt) : T.centroid -ᵥ X =
      (1/3 : ℝ) • ((A -ᵥ X) + (B -ᵥ X) + (C -ᵥ X)) := by
    rw [T.centroid_vsub_eq, Fin.sum_univ_three]
    norm_num [T]
  have hm : T.centroid ∈ line[ℝ,A₁,B₂] ⊓ line[ℝ,B₁,C₂] ⊓ line[ℝ,C₁,A₂] := by
    refine ⟨⟨through hx hb (hp.1.ne (by decide : (0:Fin 6) ≠ 3)) ea ?_,
      through hy hc (hp.1.ne (by decide : (2:Fin 6) ≠ 5)) ea ?_⟩,
      through hz ha (hp.1.ne (by decide : (4:Fin 6) ≠ 1)) ea ?_⟩
    all_goals rw [center, vsub_self]; module
  exact fun h ↦ by rw [h] at hm; exact hm

end Imo2005P1
