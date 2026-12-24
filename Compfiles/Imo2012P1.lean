/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2012, Problem 1

The A-excircle of ABC has center J and touches BC, AB, AC at M, K, L.
LM meets BJ at F, and KM meets CJ at G. AF and AG meet BC at S and T.
Prove that M is the midpoint of ST.
-/

namespace Imo2012P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

variable {A B C F J K L M S T : Pt}
lemma axis [Fact (finrank ℝ V = 2)] {E F O X : Pt} (hef : E ≠ F)
    (h₁ : dist A E = dist A F) (h₂ : dist O E = dist O F) (h₃ : dist X E = dist X F) :
    Collinear ℝ ({A, O, X} : Set Pt) := by
  by_contra h
  let t : Triangle ℝ Pt := ⟨_, affineIndependent_iff_not_collinear_set.mpr h⟩
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  apply hef
  rw [← AffineSubspace.perpBisector_eq_top]
  apply top_unique
  rw [← t.affineSpan_eq_top Fact.out, affineSpan_le]
  rintro _ ⟨i, rfl⟩
  change t.points i ∈ AffineSubspace.perpBisector E F
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

/-- Extend MB by BA. The midpoint of AS is on BJ, by a homothety centered at B. -/
lemma extend [Fact (finrank ℝ V = 2)] (hb : Sbtw ℝ A B K) (hm : B ≠ M)
    (hkm : K ≠ M) (hbj : B ≠ J) (he : dist B K = dist B M) (hj : dist J K = dist J M) :
    ∃ S : Pt, S ∈ line[ℝ, B, M] ∧ S -ᵥ M = (dist A K / dist B M) • (B -ᵥ M) ∧
      midpoint ℝ A S ∈ line[ℝ, B, J] ∧ ∃ f : ℝ, A -ᵥ S = f • (K -ᵥ M) := by
  have hu : midpoint ℝ K M ∈ line[ℝ, B, J] := by
    have hmid := AffineSubspace.midpoint_mem_perpBisector K M
    have h := axis hkm he hj (AffineSubspace.mem_perpBisector_iff_dist_eq.mp hmid)
    exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbj
  let f := dist A B / dist B M
  let S := AffineMap.lineMap B M (-f)
  have hs : S -ᵥ B = -f • (M -ᵥ B) := by
    unfold S
    rw [AffineMap.lineMap_apply, vadd_vsub]
  have ha : A -ᵥ B = -f • (K -ᵥ B) := by
    have h := hb.wbtw.sameRay_vsub.norm_smul_eq
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm B A, dist_comm K B, he] at h
    rw [← neg_vsub_eq_vsub_rev B A, neg_smul]
    unfold f
    rw [div_eq_inv_mul, mul_smul, h, inv_smul_smul₀ (dist_ne_zero.mpr hm)]
  refine ⟨S, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-f, rfl⟩, ?_, ?_, -f, ?_⟩
  · rw [← vsub_add_vsub_cancel S B M, hs, ← neg_vsub_eq_vsub_rev B M,
      ← hb.wbtw.dist_add_dist, he, add_div, div_self (dist_ne_zero.mpr hm)]
    unfold f
    module
  · rw [← vsub_vadd (midpoint ℝ A S) B]
    apply AffineSubspace.vadd_mem_of_mem_direction _ (left_mem_affineSpan_pair ℝ B J)
    have e : midpoint ℝ A S -ᵥ B = -f • (midpoint ℝ K M -ᵥ B) := by
      rw [midpoint_vsub, midpoint_vsub, ha, hs]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hu
      (left_mem_affineSpan_pair ℝ B J))
  · rw [← vsub_sub_vsub_cancel_right A S B, ha, hs, ← vsub_sub_vsub_cancel_right K M B]
    module

lemma unique {P Q R U X Y : Pt} (h : P ∉ line[ℝ, R, U])
    (hx : X ∈ line[ℝ, P, Q]) (hx' : X ∈ line[ℝ, R, U])
    (hy : Y ∈ line[ℝ, P, Q]) (hy' : Y ∈ line[ℝ, R, U]) : X = Y := by
  by_contra hne
  apply h
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hx' hy' hne,
    affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne]
  exact left_mem_affineSpan_pair _ _ _

/-- Since M bisects ST and AT is parallel to LM, the midpoint of AS
is also the intersection of BJ and LM. -/
lemma identify (h : A ∉ line[ℝ, B, C]) (hj : M ∉ line[ℝ, B, J])
    {S' : Pt} (hs' : S' ∈ line[ℝ, B, C]) (hu : midpoint ℝ A S' ∈ line[ℝ, B, J])
    (ht : ∃ f : ℝ, A -ᵥ T = f • (L -ᵥ M)) (hm : S' -ᵥ M = M -ᵥ T)
    (hf : F ∈ line[ℝ, M, L]) (hf' : F ∈ line[ℝ, B, J])
    (hs : S ∈ line[ℝ, A, F]) (hsb : S ∈ line[ℝ, B, C]) : S = S' := by
  have e : F = midpoint ℝ A S' := by
    refine unique hj hf hf' ?_ hu
    obtain ⟨f, he⟩ := ht
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(⅟2 : ℝ) * f, (vsub_left_injective M) ?_⟩
    dsimp only
    rw [AffineMap.lineMap_apply, vadd_vsub, midpoint_vsub, hm, mul_smul, ← he,
      ← vsub_add_vsub_cancel A M T, smul_add]
  refine unique h hs hsb ?_ hs'
  rw [e, affineSpan_pair_eq_of_right_mem_of_ne
    ((wbtw_midpoint ℝ A S').mem_affineSpan) (mt (midpoint_eq_left_iff ℝ).mp
      (show A ≠ S' from fun e ↦ h (e.symm ▸ hs')))]
  exact right_mem_affineSpan_pair _ _ _

snip end

problem imo2012_p1 [Fact (finrank ℝ V = 2)] (A B C : Pt)
    (h : AffineIndependent ℝ ![A,B,C]) (J M K L F G S T : Pt)
    (hj : J = (⟨_,h⟩ : Triangle ℝ Pt).excenter {0})
    (hm : M = (⟨_,h⟩ : Triangle ℝ Pt).touchpoint {0} 0)
    (hk : K = (⟨_,h⟩ : Triangle ℝ Pt).touchpoint {0} 2)
    (hl : L = (⟨_,h⟩ : Triangle ℝ Pt).touchpoint {0} 1)
    (hf : F ∈ line[ℝ, M, L]) (hf' : F ∈ line[ℝ, B, J])
    (hg : G ∈ line[ℝ, M, K]) (hg' : G ∈ line[ℝ, C, J])
    (hs : S ∈ line[ℝ, A, F]) (hs' : S ∈ line[ℝ, B, C])
    (ht : T ∈ line[ℝ, A, G]) (ht' : T ∈ line[ℝ, B, C]) :
    M = midpoint ℝ S T := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  have ex := t.excenterExists {0}
  have eq (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) :
      dist (t.points i) (t.touchpoint {0} j) = dist (t.points i) (t.touchpoint {0} k) :=
    (ex.isTangentAt_touchpoint j).dist_eq_of_mem_of_mem (ex.isTangentAt_touchpoint k)
      (t.points_mem_affineSpan_faceOpposite.mpr hij)
      (t.points_mem_affineSpan_faceOpposite.mpr hik)
  have ne (i : Fin 3) : t.points i ≠ J := by
    rw [hj]
    apply dist_pos.mp
    exact lt_of_le_of_lt (by rw [← ex.dist_excenter 0]; exact dist_nonneg)
      (ex.exradius_lt_dist_point_excenter i)
  have hb : Sbtw ℝ A B K := by
    rw [hk]
    exact (t.touchpoint_singleton_sbtw (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide)).symm
  have hc : Sbtw ℝ A C L := by
    rw [hl]
    exact (t.touchpoint_singleton_sbtw (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide)).symm
  have hbc : Sbtw ℝ B M C := by
    rw [hm]
    exact t.sbtw_touchpoint_singleton (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide)
  have hbm : dist B K = dist B M := by rw [hk, hm]; exact eq 1 2 0 (by decide) (by decide)
  have hcm : dist C L = dist C M := by rw [hl, hm]; exact eq 2 1 0 (by decide) (by decide)
  have hkm : K ≠ M := by rw [hk, hm]; exact ex.touchpoint_injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hlm : L ≠ M := by rw [hl, hm]; exact ex.touchpoint_injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hjk : dist J K = dist J M := by rw [hj, hk, hm]; exact ex.dist_excenter_eq_dist_excenter 2 0
  have hjl : dist J L = dist J M := by rw [hj, hl, hm]; exact ex.dist_excenter_eq_dist_excenter 1 0
  obtain ⟨U, hu, eu, hu', ku⟩ := extend hb hbc.ne_left.symm hkm (ne 1) hbm hjk
  obtain ⟨W, hw, ew, hw', lw⟩ := extend hc hbc.ne_right.symm hlm (ne 2) hcm hjl
  have em : U -ᵥ M = M -ᵥ W := by
    have e : dist A K = dist A L := by rw [hk, hl]; exact eq 0 2 1 (by decide) (by decide)
    have r := hbc.symm.wbtw.sameRay_vsub.inv_norm_smul_eq
      (vsub_ne_zero.mpr hbc.ne_right) (vsub_ne_zero.mpr hbc.ne_left.symm)
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm M C] at r
    rw [eu, ← neg_vsub_eq_vsub_rev W M, ew, e, div_eq_mul_inv, div_eq_mul_inv, mul_smul,
      mul_smul, ← r, ← smul_neg, ← smul_neg, neg_vsub_eq_vsub_rev]
  have na : A ∉ line[ℝ, B, C] := fun h' ↦ affineIndependent_iff_not_collinear_set.mp h
    (collinear_triple_of_mem_affineSpan_pair h' (left_mem_affineSpan_pair ℝ B C)
      (right_mem_affineSpan_pair ℝ B C))
  have nm {P Q : Pt} (hn : Q ≠ M) (hp : dist P Q = dist P M) (hq : dist J Q = dist J M) :
      M ∉ line[ℝ, P, J] := by
    intro h'
    exact hn (AffineSubspace.right_mem_perpBisector.mp
      (affineSpan_pair_le_of_mem_of_mem (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hp)
        (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hq) h'))
  rw [affineSpan_pair_eq_of_right_mem_of_ne hbc.wbtw.mem_affineSpan hbc.ne_left] at hu
  rw [affineSpan_pair_eq_of_right_mem_of_ne hbc.symm.wbtw.mem_affineSpan hbc.ne_right] at hw
  rw [identify na (nm hkm hbm hjk) hu hu' lw em hf hf' hs hs']
  rw [Set.pair_comm] at na ht'
  have em' : W -ᵥ M = M -ᵥ U := by rw [← neg_vsub_eq_vsub_rev M W, ← em, neg_vsub_eq_vsub_rev]
  rw [identify na (nm hlm hcm hjl) hw hw' ku em' hg hg' ht ht']
  apply (vsub_left_injective M)
  dsimp only
  rw [vsub_self, midpoint_vsub, em, ← neg_vsub_eq_vsub_rev W M, smul_neg, neg_add_cancel]

end Imo2012P1
