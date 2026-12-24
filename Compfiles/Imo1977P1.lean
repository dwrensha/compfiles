/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1977, Problem 1

Equilateral triangles ABK, BCL, CDM, DAN are drawn inside a square ABCD.
Show that the midpoints of KL, LM, MN, NK and of AK, BK, BL, CL, CM,
DM, DN, AN are the vertices of a regular dodecagon.
-/

namespace Imo1977P1

open Affine Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

/-- The apex of the equilateral triangle on AB is on the side containing C. -/
def Inward (A B C K : Pt) : Prop :=
  line[ℝ, A, B].SSameSide K C ∧ ∃ h : AffineIndependent ℝ ![A, B, K],
    (⟨_, h⟩ : Triangle ℝ Pt).Equilateral

/-- A regular dodecagon is obtained from a point by repeated 30° rotations
about a center distinct from that point. -/
def RegularDodecagon (s : Set Pt) : Prop :=
  ∃ (O : Pt) (o : Orientation ℝ V (Fin 2)) (p : Fin 12 → Pt), Set.range p = s ∧
    p 0 ≠ O ∧ ∀ i, p (i+1) -ᵥ O = o.rotation (π / 6 : ℝ) (p i -ᵥ O)

snip begin

variable (o : Orientation ℝ V (Fin 2))

-- As in Imo1998P1, project the same-side relation perpendicular to AB.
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

lemma apex {A B C K : Pt} (h : Inward A B C K)
    (hbc : C -ᵥ B = o.rightAngleRotation (B -ᵥ A)) :
    K -ᵥ A = (1/2 : ℝ) • (B -ᵥ A) + (√3 / 2) • o.rightAngleRotation (B -ᵥ A) := by
  obtain ⟨hs, ht, he⟩ := h
  have hn : 0 < ‖B -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr
    (ht.injective.ne (by decide : (1 : Fin 3) ≠ 0)))
  rw [Affine.Triangle.equilateral_iff_dist_eq_and_dist_eq (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)] at he
  change dist A B = dist A K ∧ dist A B = dist B K at he
  rw [dist_comm A B, dist_comm A K, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right B K A] at he
  have hd := congrArg (· ^ 2) he.2
  rw [norm_sub_sq_real, ← he.1] at hd
  have hi : ⟪B -ᵥ A, K -ᵥ A⟫ = ‖B -ᵥ A‖^2 / 2 := by linarith
  obtain ⟨r, hr, ha⟩ := same_side o hs
  rw [← vsub_add_vsub_cancel C B A, hbc, map_add, o.areaForm_rightAngleRotation_right,
    o.areaForm_apply_self, add_zero, real_inner_self_eq_norm_sq] at ha
  have harea : o.areaForm (B -ᵥ A) (K -ᵥ A) = √3 / 2 * ‖B -ᵥ A‖^2 := by
    apply (sq_eq_sq₀ (by rw [ha]; positivity) (by positivity)).mp
    have hsq := o.inner_sq_add_areaForm_sq (B -ᵥ A) (K -ᵥ A)
    rw [hi, ← he.1] at hsq
    linear_combination hsq - ‖B -ᵥ A‖^4 / 4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply ext_inner_right ℝ
  intro w
  apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
  rw [← o.inner_mul_inner_add_areaForm_mul_areaForm, hi, harea, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, o.inner_rightAngleRotation_left]
  ring

/-- A 30° turn in the frame of one side and its quarter-turn. -/
lemma turn {v w : V} (x : V) (a b c d : ℝ)
    (hv : v = (a/4) • x + (b/4) • o.rightAngleRotation x)
    (hw : w = (c/4) • x + (d/4) • o.rightAngleRotation x)
    (hc : c = (√3*a-b)/2) (hd : d = (a+√3*b)/2) :
    w = o.rotation (π / 6 : ℝ) v := by
  rw [hv, hw, hc, hd, o.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_pi_div_six, Real.sin_pi_div_six, map_add, map_smul, map_smul,
    o.rightAngleRotation_rightAngleRotation]
  module

/-- Three successive steps take us through one quadrant. -/
lemma sector {A B C D K L M N O : Pt}
    (hO : O -ᵥ A = (1/2 : ℝ) • ((B -ᵥ A) + (C -ᵥ B)))
    (h₁ : C -ᵥ B = o.rightAngleRotation (B -ᵥ A))
    (h₂ : D -ᵥ C = o.rightAngleRotation (C -ᵥ B))
    (h₃ : A -ᵥ D = o.rightAngleRotation (D -ᵥ C))
    (h₄ : B -ᵥ A = o.rightAngleRotation (A -ᵥ D))
    (hk : Inward A B C K) (hl : Inward B C D L)
    (hm : Inward C D A M) (hn : Inward D A B N) :
    midpoint ℝ A K ≠ O ∧
    midpoint ℝ L M -ᵥ O = o.rotation (π / 6 : ℝ) (midpoint ℝ A K -ᵥ O) ∧
    midpoint ℝ A N -ᵥ O = o.rotation (π / 6 : ℝ) (midpoint ℝ L M -ᵥ O) ∧
    midpoint ℝ B L -ᵥ O = o.rotation (π / 6 : ℝ) (midpoint ℝ A N -ᵥ O) := by
  let x := B -ᵥ A
  let y := o.rightAngleRotation x
  have k := apex o hk h₁
  have l := apex o hl h₂
  have m := apex o hm h₃
  have n := apex o hn h₄
  have he : D -ᵥ C = -x := by rw [h₂, h₁, o.rightAngleRotation_rightAngleRotation]
  have hf : A -ᵥ D = -y := by rw [h₃, he, map_neg]
  rw [h₁] at hO l
  rw [he] at m
  rw [hf] at n
  change O -ᵥ A = (1/2 : ℝ) • (x+y) at hO
  have hy : o.rightAngleRotation y = -x := o.rightAngleRotation_rightAngleRotation _
  have a : midpoint ℝ A K -ᵥ O = ((-1:ℝ)/4) • x + ((√3-2)/4) • y := by
    rw [← vsub_sub_vsub_cancel_right (midpoint ℝ _ _) O A, midpoint_vsub, hO,
      vsub_self, k, invOf_eq_inv]
    unfold y x
    module
  have b : midpoint ℝ L M -ᵥ O = ((1-√3)/4) • x + ((1-√3)/4) • y := by
    rw [← vsub_sub_vsub_cancel_right (midpoint ℝ _ _) O A, midpoint_vsub, hO,
      ← vsub_add_vsub_cancel L B A, ← vsub_add_vsub_cancel M C A,
      ← vsub_add_vsub_cancel C B A, l, m, h₁, invOf_eq_inv,
      o.rightAngleRotation_rightAngleRotation, map_neg]
    unfold y x
    module
  have c : midpoint ℝ A N -ᵥ O = ((√3-2)/4) • x + ((-1:ℝ)/4) • y := by
    rw [← vsub_sub_vsub_cancel_right (midpoint ℝ _ _) O A, midpoint_vsub, hO,
      ← vsub_add_vsub_cancel N D A, vsub_self, n, ← neg_vsub_eq_vsub_rev A D, hf,
      map_neg, hy, invOf_eq_inv]
    module
  have d : midpoint ℝ B L -ᵥ O = ((2-√3)/4) • x + ((-1:ℝ)/4) • y := by
    rw [← vsub_sub_vsub_cancel_right (midpoint ℝ _ _) O A, midpoint_vsub, hO,
      ← vsub_add_vsub_cancel L B A, l, o.rightAngleRotation_rightAngleRotation, invOf_eq_inv]
    unfold y x
    module
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨?_, turn o x _ _ _ _ a b ?_ ?_, turn o x _ _ _ _ b c ?_ ?_,
    turn o x _ _ _ _ c d ?_ ?_⟩
  · intro h
    obtain ⟨_, ht, _⟩ := hk
    have hx : x ≠ 0 := vsub_ne_zero.mpr (ht.injective.ne (by decide : (1 : Fin 3) ≠ 0))
    have h' := congrArg (fun v ↦ ⟪v, x⟫) a
    rw [h, vsub_self, inner_zero_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, o.inner_rightAngleRotation_self, real_inner_self_eq_norm_sq] at h'
    nlinarith [norm_pos_iff.mpr hx]
  all_goals nlinarith

snip end

problem imo1977_p1 (A B C D K L M N : Pt) (o : Orientation ℝ V (Fin 2))
    (h₁ : C -ᵥ B = o.rightAngleRotation (B -ᵥ A))
    (h₂ : D -ᵥ C = o.rightAngleRotation (C -ᵥ B))
    (h₃ : A -ᵥ D = o.rightAngleRotation (D -ᵥ C))
    (h₄ : B -ᵥ A = o.rightAngleRotation (A -ᵥ D))
    (hk : Inward A B C K) (hl : Inward B C D L)
    (hm : Inward C D A M) (hn : Inward D A B N) :
    RegularDodecagon {midpoint ℝ K L, midpoint ℝ L M, midpoint ℝ M N, midpoint ℝ N K,
      midpoint ℝ A K, midpoint ℝ B K, midpoint ℝ B L, midpoint ℝ C L,
      midpoint ℝ C M, midpoint ℝ D M, midpoint ℝ D N, midpoint ℝ A N} := by
  let O := midpoint ℝ A C
  have he : O = midpoint ℝ B D := by
    apply vsub_left_injective C
    change midpoint ℝ A C -ᵥ C = midpoint ℝ B D -ᵥ C
    rw [midpoint_vsub, midpoint_vsub, vsub_self,
      ← vsub_add_vsub_cancel A B C, h₂, h₁, o.rightAngleRotation_rightAngleRotation,
      ← neg_vsub_eq_vsub_rev B A, invOf_eq_inv]
    module
  have mid (X Y Z : Pt) :
      midpoint ℝ X Z -ᵥ X = (1/2 : ℝ) • ((Y -ᵥ X) + (Z -ᵥ Y)) := by
    rw [midpoint_vsub_left, invOf_eq_inv, one_div, add_comm, vsub_add_vsub_cancel]
  have a := sector o (mid A B C) h₁ h₂ h₃ h₄ hk hl hm hn
  have b := sector o (mid B C D) h₂ h₃ h₄ h₁ hl hm hn hk
  have c := sector o (mid C D A) h₃ h₄ h₁ h₂ hm hn hk hl
  have d := sector o (mid D A B) h₄ h₁ h₂ h₃ hn hk hl hm
  rw [← he] at b
  rw [midpoint_comm C A] at c
  rw [midpoint_comm D B, ← he] at d
  let p : Fin 12 → Pt := ![midpoint ℝ A K, midpoint ℝ L M, midpoint ℝ A N,
    midpoint ℝ B L, midpoint ℝ M N, midpoint ℝ B K, midpoint ℝ C M, midpoint ℝ N K,
    midpoint ℝ C L, midpoint ℝ D N, midpoint ℝ K L, midpoint ℝ D M]
  refine ⟨O, o, p, ?_, a.1, ?_⟩
  · ext x
    simp only [p, Matrix.range_cons, Matrix.range_empty, Set.notMem_empty, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  intro i
  fin_cases i
  exacts [a.2.1, a.2.2.1, a.2.2.2, b.2.1, b.2.2.1, b.2.2.2,
    c.2.1, c.2.2.1, c.2.2.2, d.2.1, d.2.2.1, d.2.2.2]

end Imo1977P1
