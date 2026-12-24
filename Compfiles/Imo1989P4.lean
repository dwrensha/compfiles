/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1989, Problem 4

In a convex quadrilateral ABCD let AB = AD + BC. A point P in the interior
is at distance h from CD and satisfies AP = h + AD and BP = h + BC.
Prove that 1/√h ≥ 1/√AD + 1/√BC.
-/

namespace Imo1989P4

open Affine Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Both remaining vertices and P are strictly inside each supporting line. -/
def Inside (A B C D P : Pt) : Prop :=
  line[ℝ, A, B].SSameSide P C ∧ line[ℝ, A, B].SSameSide P D ∧
  line[ℝ, B, C].SSameSide P D ∧ line[ℝ, B, C].SSameSide P A ∧
  line[ℝ, C, D].SSameSide P A ∧ line[ℝ, C, D].SSameSide P B ∧
  line[ℝ, D, A].SSameSide P B ∧ line[ℝ, D, A].SSameSide P C

snip begin

section

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

-- As in Imo1998P1.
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

lemma on_line {X Y Z : Pt} (hne : X ≠ Y)
    (h : o.areaForm (Y -ᵥ X) (Z -ᵥ X) = 0) : Z ∈ line[ℝ, X, Y] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨⟪Y -ᵥ X, Z -ᵥ X⟫ / ‖Y -ᵥ X‖ ^ 2, vsub_left_cancel (p := X) ?_⟩
  rw [AffineMap.lineMap_vsub_left]
  apply ext_inner_right ℝ
  intro v
  have hn := norm_pos_iff.mpr (vsub_ne_zero.mpr hne.symm)
  rw [real_inner_smul_left, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  have hi := o.inner_mul_inner_add_areaForm_mul_areaForm (Y -ᵥ X) (Z -ᵥ X) v
  rw [h, zero_mul, add_zero, mul_comm (‖_‖ ^ 2)] at hi
  exact hi

open AffineMap

lemma cyclic (A B C : Pt) :
    o.areaForm (B -ᵥ A) (C -ᵥ A) = o.areaForm (C -ᵥ B) (A -ᵥ B) := by
  rw [← vsub_sub_vsub_cancel_right C B A, ← neg_vsub_eq_vsub_rev B A,
    map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self,
    o.areaForm_swap (C -ᵥ A)]
  ring

/-- The projection of XY onto a normal to AB has the same sign as that of XP. -/
lemma transverse {A B C D P X : Pt} (hc : line[ℝ, A, B].SSameSide P C)
    (hd : line[ℝ, A, B].SSameSide P D) (hx : X ∈ line[ℝ, A, B]) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ o.areaForm (B -ᵥ A) (lineMap C D t -ᵥ X) =
      r * o.areaForm (B -ᵥ A) (P -ᵥ X) := by
  obtain ⟨c, hc', ec⟩ := same_side o hc.symm
  obtain ⟨d, hd', ed⟩ := same_side o hd.symm
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  refine ⟨(1-t)*c + t*d, ?_, ?_⟩
  · by_cases h : t = 0
    · simpa [h] using hc'
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hc'.le)
      (mul_pos (ht.1.lt_of_ne (Ne.symm h)) hd')
  rw [← vsub_sub_vsub_cancel_right _ (lineMap A B s) A,
    ← vsub_sub_vsub_cancel_right P (lineMap A B s) A, lineMap_vsub_left,
    lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right D C A]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, o.areaForm_apply_self, ec, ed]
  ring

-- Join corresponding points of AB and DC. At least one such segment passes
-- through P, by the intermediate value theorem applied to its signed area with P.
include o in
lemma sweep {A B C D P : Pt} (h : Inside A B C D P) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, Wbtw ℝ (lineMap A B t) P (lineMap D C t) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  let f := fun t : ℝ ↦ o.areaForm (lineMap A B t -ᵥ P) (lineMap D C t -ᵥ P)
  have hf : Continuous f := by
    change Continuous fun t : ℝ ↦ o.areaForm' (lineMap A B t -ᵥ P) (lineMap D C t -ᵥ P)
    simp only [lineMap_apply]
    fun_prop
  have hsign : f 0 * f 1 ≤ 0 := by
    obtain ⟨a, ha, ea⟩ := same_side o h₇
    obtain ⟨b, hb, eb⟩ := same_side o h₄
    obtain ⟨c, hc, ec⟩ := same_side o h₁.symm
    obtain ⟨d, hd, ed⟩ := same_side o h₂.symm
    simp only [f, lineMap_apply_zero, lineMap_apply_one]
    rw [o.areaForm_swap (A -ᵥ P), cyclic o P D A, cyclic o P B C, ea, eb,
      cyclic o D A B, cyclic o B C A, cyclic o C A B, ec, ed]
    rw [show ∀ x : ℝ, -(a*(d*x)) * (b*(c*x)) = -(a*b*c*d*x^2) by intro; ring]
    exact neg_nonpos.mpr (by positivity)
  obtain ⟨t, ht, he⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, f t = 0 := by
    rcases mul_nonpos_iff.mp hsign with h | h
    · exact intermediate_value_Icc' zero_le_one hf.continuousOn (show 0 ∈ Set.Icc (f 1) (f 0)
        from ⟨h.2, h.1⟩)
    exact intermediate_value_Icc zero_le_one hf.continuousOn ⟨h.1, h.2⟩
  let X := lineMap A B t
  let Y := lineMap D C t
  have hx : X ∈ line[ℝ, A, B] := lineMap_mem_affineSpan_pair _ _ _
  have hy : Y ∈ line[ℝ, C, D] := by rw [Set.pair_comm]; exact lineMap_mem_affineSpan_pair _ _ _
  obtain ⟨r, hr, er⟩ := transverse o h₂ h₁ hx ht
  obtain ⟨s, hs, es⟩ := transverse o h₅ h₆ hy ht
  have nonzero {U W Z : Pt} (hu : U ≠ W) (hp : P ∉ line[ℝ, U, W]) (hz : Z ∈ line[ℝ, U, W]) :
      o.areaForm (W -ᵥ U) (P -ᵥ Z) ≠ 0 := by
    obtain ⟨z, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    rw [← vsub_sub_vsub_cancel_right P _ U, lineMap_vsub_left, map_sub, map_smul,
      o.areaForm_apply_self, smul_zero, sub_zero]
    exact fun hn ↦ hp (on_line o hu hn)
  have nab := nonzero (show A ≠ B from fun e ↦ h₄.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _))
    h₁.left_notMem hx
  have ncd := nonzero (show C ≠ D from fun e ↦ h₃.right_notMem (e ▸ right_mem_affineSpan_pair _ _ _))
    h₅.left_notMem hy
  change o.areaForm _ (Y -ᵥ X) = _ at er
  change o.areaForm _ (X -ᵥ Y) = _ at es
  have hxy : X ≠ Y := by
    intro e
    rw [← e, vsub_self, map_zero] at er
    exact mul_ne_zero hr.ne' nab er.symm
  have hp : P ∈ line[ℝ, X, Y] := on_line o hxy ((cyclic o P X Y).symm.trans he)
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  have ex : u*r = 1 := by
    apply mul_right_cancel₀ nab
    rw [mul_assoc, ← er, ← smul_eq_mul, ← map_smul, ← lineMap_vsub_left, hu, one_mul]
  have ey : (1-u)*s = 1 := by
    apply mul_right_cancel₀ ncd
    rw [mul_assoc, ← es, ← smul_eq_mul, ← map_smul, ← lineMap_vsub_right, hu, one_mul]
  refine ⟨t, ht, u, ⟨?_, ?_⟩, hu⟩
  · nlinarith
  nlinarith

end

lemma stewart {A B S : Pt} {r : ℝ} (hs : AffineMap.lineMap A B r = S) (X : Pt) :
    dist S X ^ 2 = (1-r) * dist A X ^ 2 + r * dist B X ^ 2 -
      r * (1-r) * dist A B ^ 2 := by
  rw [← hs, dist_comm A B, dist_eq_norm_vsub V, dist_eq_norm_vsub V A,
    dist_eq_norm_vsub V B X, dist_eq_norm_vsub V B A,
    ← vsub_add_vsub_cancel (AffineMap.lineMap A B r) A X, AffineMap.lineMap_vsub_left,
    ← vsub_add_vsub_cancel B A X, norm_add_sq_real, norm_add_sq_real, real_inner_smul_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma estimate {a b h t x : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hx : 0 ≤ x)
    (he : x ^ 2 = (1-t)*(h+a)^2 + t*(h+b)^2 - t*(1-t)*(a+b)^2)
    (hle : x + h ≤ (1-t)*a + t*b) :
    1/√h ≥ 1/√a + 1/√b := by
  have he' : h*((1-t)*a + t*b) ≤ t*(1-t)*a*b := by
    have hsq := pow_le_pow_left₀ hx (show x ≤ (1-t)*a + t*b - h by linarith) 2
    linarith
  have e₁ := Real.sq_sqrt ha.le
  have e₂ := Real.sq_sqrt hb.le
  have e₃ := Real.sq_sqrt hh.le
  have hbound : t*(1-t)*(√a+√b)^2 ≤ (1-t)*a + t*b := by
    have hs := sq_nonneg ((1-t)*√a-t*√b)
    linear_combination hs + (1-t)*e₁ + t*e₂
  have hpos : 0 < (1-t)*a + t*b := by linarith
  have hmain : h*(√a+√b)^2 ≤ a*b := by
    apply le_of_mul_le_mul_left _ hpos
    have h₁ := mul_le_mul_of_nonneg_right he' (sq_nonneg (√a+√b))
    have h₂ := mul_le_mul_of_nonneg_right hbound (mul_pos ha hb).le
    linarith
  have hroot : √h * (√a+√b) ≤ √a * √b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, e₁, e₂, e₃]
    exact hmain
  field_simp
  linarith

snip end

problem imo1989_p4 [Fact (finrank ℝ V = 2)] (A B C D P : Pt) (h : ℝ)
    (hp : Inside A B C D P) (hh : h = Metric.infDist P line[ℝ, C, D])
    (hab : dist A B = dist A D + dist B C)
    (ha : dist A P = h + dist A D) (hb : dist B P = h + dist B C) :
    1/√h ≥ 1/√(dist A D) + 1/√(dist B C) := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  obtain ⟨t, ht, he⟩ := sweep o hp
  let X := AffineMap.lineMap A B t
  let Y := AffineMap.lineMap D C t
  have hy : Y ∈ line[ℝ, C, D] := by
    rw [Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  obtain ⟨h₁, h₂, _, _, h₅, _⟩ := hp
  have had : A ≠ D := fun e ↦ h₂.right_notMem (e ▸ left_mem_affineSpan_pair _ _ _)
  have hbc : B ≠ C := fun e ↦ h₁.right_notMem (e ▸ right_mem_affineSpan_pair _ _ _)
  have hpos : 0 < h := by
    rw [hh]
    exact (line[ℝ, C, D].isClosed_of_finiteDimensional.notMem_iff_infDist_pos ⟨Y, hy⟩).mp
      h₅.left_notMem
  apply estimate (dist_pos.mpr had) (dist_pos.mpr hbc) hpos (t := t) (dist_nonneg (x := X) (y := P))
  · rw [stewart (show AffineMap.lineMap A B t = X from rfl), ha, hb, hab]
  have hpy : h ≤ dist P Y := hh ▸ Metric.infDist_le_dist_of_mem hy
  calc
    dist X P + h ≤ dist X P + dist P Y := by gcongr
    _ = dist X Y := he.dist_add_dist
    _ ≤ (1-t)*dist A D + t*dist B C := by
      rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V A, dist_eq_norm_vsub V B,
        show X -ᵥ Y = (1-t) • (A -ᵥ D) + t • (B -ᵥ C) from
          by
            unfold X Y
            rw [AffineMap.lineMap_vsub_lineMap, AffineMap.lineMap_apply_module]]
      convert norm_add_le ((1-t) • (A -ᵥ D)) (t • (B -ᵥ C)) using 1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

end Imo1989P4
