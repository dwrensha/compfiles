/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1998, Problem 5

The incircle of triangle ABC has center I and touches BC, CA, AB at K, L, M
respectively. The parallel to MK through B meets LM at R and LK at S.
Prove that ∠RIS is acute.
-/

namespace Imo1998P5

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

/-- With the circle center as origin, its two contact points m and k have
opposite signed areas against b. -/
lemma opposite [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {b m k : V} (h0 : b ≠ 0) (hne : m ≠ k) (he : ‖m‖ = ‖k‖) (hb : ⟪b, m⟫ = ⟪b, k⟫) :
    o.areaForm b k = -o.areaForm b m := by
  have h := o.inner_sq_add_areaForm_sq b k
  rw [← he, ← hb] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show o.areaForm b k ^ 2 = o.areaForm b m ^ 2 by
      linarith [o.inner_sq_add_areaForm_sq b m]) with h' | h'
  · have h'' := o.inner_sq_add_areaForm_sq b (m - k)
    rw [inner_sub_right, hb, sub_self, map_sub, h', sub_self] at h''
    have hpos := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h0))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith
  exact h'

/-- Project onto b and its perpendicular. The two intersections have the
same parameter u along LM and LK, so the cross terms cancel. -/
lemma secants [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {b m k l x y : V} {u v r : ℝ} (hr : 0 < r) (hb : r < ‖b‖)
    (hm : ‖m‖ = r) (hk : ‖k‖ = r) (hl : ‖l‖ = r) (hne : m ≠ k)
    (pm : ⟪b, m⟫ = r ^ 2) (pk : ⟪b, k⟫ = r ^ 2)
    (px : ⟪b, x⟫ = ‖b‖ ^ 2) (py : ⟪b, y⟫ = ‖b‖ ^ 2)
    (hx : x = l + u • (m - l)) (hy : y = l + v • (k - l)) :
    ⟪x, y⟫ = r ^ 2 := by
  have hu := px
  have hv := py
  rw [hx, inner_add_right, real_inner_smul_right, inner_sub_right, pm] at hu
  rw [hy, inner_add_right, real_inner_smul_right, inner_sub_right, pk] at hv
  have huv : u = v := by
    apply mul_right_cancel₀ (show r ^ 2 - ⟪b, l⟫ ≠ 0 by
      intro he
      rw [he, mul_zero, add_zero] at hu
      nlinarith)
    linarith
  subst v
  have h0 := norm_pos_iff.mp (hr.trans hb)
  have h := o.inner_mul_inner_add_areaForm_mul_areaForm b x y
  rw [px, py, hx, hy, map_add, map_add, map_smul, map_smul, map_sub, map_sub,
    smul_eq_mul, smul_eq_mul, opposite o h0 hne (hm.trans hk.symm) (pm.trans pk.symm)] at h
  have a := o.inner_sq_add_areaForm_sq b m
  have c := o.inner_sq_add_areaForm_sq b l
  rw [pm, hm] at a
  rw [hl] at c
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  rw [hx, hy]
  linear_combination -h + (1-u)^2 * c - u^2 * a -
    (‖b‖^2 + (1-u)*⟪b, l⟫ - u*r^2) * hu

snip end

problem imo1998_p5 [Fact (finrank ℝ V = 2)] (A B C I K L M R S : Pt)
    (ht : AffineIndependent ℝ ![A, B, C])
    (hi : I = (⟨_, ht⟩ : Triangle ℝ Pt).incenter)
    (hk : K = (⟨_, ht⟩ : Triangle ℝ Pt).touchpoint ∅ 0)
    (hl : L = (⟨_, ht⟩ : Triangle ℝ Pt).touchpoint ∅ 1)
    (hm : M = (⟨_, ht⟩ : Triangle ℝ Pt).touchpoint ∅ 2)
    (t : AffineSubspace ℝ Pt) (hb : B ∈ t) (hp : t ∥ line[ℝ, M, K])
    (hr : R ∈ t ⊓ line[ℝ, L, M]) (hs : S ∈ t ⊓ line[ℝ, L, K]) :
    R ≠ I ∧ S ≠ I ∧ 0 < ∠ R I S ∧ ∠ R I S < π / 2 := by
  let T : Triangle ℝ Pt := ⟨_, ht⟩
  have hn (i : Fin 3) : ‖T.touchpoint ∅ i -ᵥ I‖ = T.inradius := by
    rw [hi, ← dist_eq_norm_vsub, dist_comm]
    exact T.dist_incenter i
  have contact (i : Fin 3) (h : 1 ≠ i) :
      ⟪B -ᵥ I, T.touchpoint ∅ i -ᵥ I⟫ = T.inradius ^ 2 := by
    have he := (T.isTangentAt_insphere_touchpoint i).inner_left_eq_zero_of_mem
      (T.points_mem_affineSpan_faceOpposite.mpr h)
    rw [← vsub_add_vsub_cancel B (T.touchpoint ∅ i) I, inner_add_left,
      real_inner_self_eq_norm_sq, hn, hi]
    exact add_eq_right.mpr he
  have pm : ⟪B -ᵥ I, M -ᵥ I⟫ = T.inradius ^ 2 := hm.symm ▸ contact 2 (by decide)
  have pk : ⟪B -ᵥ I, K -ᵥ I⟫ = T.inradius ^ 2 := hk.symm ▸ contact 0 (by decide)
  have parallel {X : Pt} (h : X ∈ t) : ⟪B -ᵥ I, X -ᵥ I⟫ = ‖B -ᵥ I‖ ^ 2 := by
    have hd := AffineSubspace.vsub_mem_direction h hb
    rw [(AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mp hp).1,
      direction_affineSpan, mem_vectorSpan_pair] at hd
    obtain ⟨a, ha⟩ := hd
    rw [← vsub_add_vsub_cancel X B I, ← ha, ← vsub_sub_vsub_cancel_right M K I,
      inner_add_right, real_inner_smul_right, inner_sub_right, pm, pk,
      real_inner_self_eq_norm_sq, sub_self, mul_zero, zero_add]
  have param {X Y : Pt} (h : X ∈ line[ℝ, L, Y]) :
      ∃ u : ℝ, X -ᵥ I = L -ᵥ I + u • ((Y -ᵥ I) - (L -ᵥ I)) := by
    obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    exact ⟨u, by rw [AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_sub_vsub_cancel_right,
      add_comm]⟩
  obtain ⟨u, hu⟩ := param hr.2
  obtain ⟨v, hv⟩ := param hs.2
  have hbi : T.inradius < ‖B -ᵥ I‖ := by
    rw [hi, ← dist_eq_norm_vsub]
    exact T.inradius_lt_dist_point_incenter 1
  have hmk : M -ᵥ I ≠ K -ᵥ I := by
    apply (vsub_left_injective I).ne
    rw [hm, hk]
    exact T.touchpoint_empty_injective.ne (by decide : (2 : Fin 3) ≠ 0)
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have dot := secants o T.inradius_pos hbi (hm.symm ▸ hn 2) (hk.symm ▸ hn 0) (hl.symm ▸ hn 1)
    hmk pm pk (parallel hr.1) (parallel hs.1) hu hv
  have longer {X : Pt} (hx : X ∈ t) : T.inradius < ‖X -ᵥ I‖ := by
    have bound := real_inner_le_norm (B -ᵥ I) (X -ᵥ I)
    rw [parallel hx, sq] at bound
    exact hbi.trans_le (le_of_mul_le_mul_left bound (T.inradius_pos.trans hbi))
  have hr' := longer hr.1
  have hs' := longer hs.1
  have hrp := T.inradius_pos.trans hr'
  have hsp := T.inradius_pos.trans hs'
  refine ⟨vsub_ne_zero.mp (norm_pos_iff.mp hrp), vsub_ne_zero.mp (norm_pos_iff.mp hsp), ?_, ?_⟩
  · rw [angle]
    refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun he ↦ ?_
    have ht' := InnerProductGeometry.inner_eq_mul_norm_of_angle_eq_zero he.symm
    rw [dot, sq] at ht'
    exact (mul_lt_mul hr' hs'.le T.inradius_pos hrp.le).ne ht'
  · rw [angle, InnerProductGeometry.angle, Real.arccos_lt_pi_div_two, dot]
    exact div_pos (sq_pos_of_pos T.inradius_pos) (mul_pos hrp hsp)

end Imo1998P5
