/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1997, Problem 2

In triangle ABC, ∠BAC is the smallest angle. U lies in the interior of
the arc BC of the circumcircle not containing A. The perpendicular bisectors
of AB, AC meet AU at X, Y respectively. BX and CY meet at T.
Prove that AU = TB + TC.
-/

namespace Imo1997P2

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

section

variable [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
variable {A B C U X Y T H : Pt}

local notation "d" => (2 : ℤ)

lemma reflection (hab : A ≠ B) (hau : A ≠ U) (hbc : B ≠ C)
    (hx : X ∈ line[ℝ, A, U]) (he : X ∈ AffineSubspace.perpBisector A B) :
    X ≠ B ∧ d • ∡ X B C = d • ∡ B A U + d • ∡ A B C := by
  have xa : X ≠ A := by
    rintro rfl
    exact hab (AffineSubspace.left_mem_perpBisector.mp he)
  have xb : X ≠ B := by
    rintro rfl
    exact hab (AffineSubspace.right_mem_perpBisector.mp he)
  have col := collinear_triple_of_mem_affineSpan_pair hx (left_mem_affineSpan_pair ℝ A U)
    (right_mem_affineSpan_pair ℝ A U)
  refine ⟨xb, ?_⟩
  rw [← oangle_add xb hab hbc.symm, smul_add, oangle_eq_oangle_of_dist_eq
    (AffineSubspace.mem_perpBisector_iff_dist_eq.mp he).symm,
    col.two_zsmul_oangle_eq_right xa hau.symm]

lemma sine {t : ℝ} (ha : A ≠ B) (hc : C ≠ B)
    (h : d • ∡ A B C = d • (t : Real.Angle)) (h₀ : 0 < t) (hπ : t < π) :
    Real.sin (∠ A B C) = Real.sin t := by
  rw [angle_eq_abs_oangle_toReal ha hc, ← Real.abs_sin_eq_sin_abs_of_abs_le_pi
    (by rw [← angle_eq_abs_oangle_toReal ha hc]; exact angle_le_pi ..)]
  rw [Real.Angle.sin_toReal]
  rw [Real.Angle.abs_sin_eq_of_two_zsmul_eq h, Real.Angle.sin_coe,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi h₀ hπ)]

lemma nonzero {t : ℝ} (h : d • ∡ A B C = d • (t : Real.Angle))
    (h₀ : 0 < t) (hπ : t < π) : ¬Collinear ℝ ({A,B,C} : Set Pt) := by
  rw [← oangle_eq_zero_or_eq_pi_iff_collinear, ← Real.Angle.two_zsmul_eq_zero_iff, h,
    Real.Angle.two_zsmul_eq_zero_iff, ← Real.Angle.sin_eq_zero_iff, Real.Angle.sin_coe]
  exact (Real.sin_pos_of_pos_of_lt_pi h₀ hπ).ne'

set_option maxHeartbeats 600000 in
lemma positive {s : Sphere Pt} (ha : A ∈ s) (hb : B ∈ s) (hc : C ∈ s) (hu : U ∈ s)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) (hbu : B ≠ U) (hcu : C ≠ U)
    (h₁ : ∠ B A C ≤ ∠ A B C) (h₂ : ∠ B A C ≤ ∠ A C B)
    (h₃ : Sbtw ℝ B H C) (h₄ : Sbtw ℝ A H U)
    (hx : X ∈ line[ℝ, A, U]) (hy : Y ∈ line[ℝ, A, U])
    (he : X ∈ AffineSubspace.perpBisector A B) (hf : Y ∈ AffineSubspace.perpBisector A C)
    (ht : T ∈ line[ℝ, B, X]) (ht' : T ∈ line[ℝ, C, Y])
    (hs : (∡ B A C).sign = 1) :
    dist A U = dist T B + dist T C := by
  let a := ∠ B A C
  let b := ∠ A B C
  let c := ∠ A C B
  let x := ∠ B A U
  let y := ∠ U A C
  have hau := h₄.left_ne_right
  have hsum : a+b+c = π := by
    have h := angle_add_angle_add_angle_eq_pi C hab
    rw [angle_comm C B A] at h
    exact (add_right_comm ..).trans h
  have hxy : x + y = a := angle_add_angle_eq_of_sbtw_of_sameRay h₃
    h₄.wbtw.sameRay_vsub_left hau.symm
  have hx₀ : 0 < x := angle_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.mp
    (s.cospherical.affineIndependent_of_mem_of_ne hb ha hu hab.symm hbu hau))
  have hy₀ : 0 < y := angle_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.mp
    (s.cospherical.affineIndependent_of_mem_of_ne hu ha hc hau.symm hcu.symm hac))
  change a ≤ b at h₁
  change a ≤ c at h₂
  have hb₀ : 0 < b-x := by linarith
  have hc₀ : 0 < c-y := by linarith
  have hbπ : b-x < π := by linarith
  have hcπ : c-y < π := by linarith
  have hba : ∡ B A U = (x : Real.Angle) := by
    apply oangle_eq_angle_of_sign_eq_one
    have e := h₃.oangle_sign_eq_of_sbtw h₄
    rw [← oangle_swap₂₃_sign B A U, ← oangle_swap₂₃_sign B A C, neg_inj] at e
    exact e.trans hs
  have hca : ∡ U A C = (y : Real.Angle) := by
    apply oangle_eq_angle_of_sign_eq_one
    have e := h₃.symm.oangle_sign_eq_of_sbtw h₄
    rw [oangle_rotate_sign A C U, oangle_rotate_sign A C B] at e
    rw [← oangle_rotate_sign, e, oangle_rotate_sign, hs]
  have hcb : ∡ C B A = (b : Real.Angle) := by
    rw [oangle_eq_angle_of_sign_eq_one (by rw [oangle_rotate_sign A C B, oangle_rotate_sign B A C, hs]),
      angle_comm]
  have hacb : ∡ A C B = (c : Real.Angle) :=
    oangle_eq_angle_of_sign_eq_one ((oangle_rotate_sign B A C).trans hs)
  obtain ⟨hxb, ex⟩ := reflection hab hau hbc hx he
  obtain ⟨hyc, ey⟩ := reflection hac hau hbc.symm hy hf
  have eb : d • ∡ C B X = d • ((b-x : ℝ) : Real.Angle) := by
    rw [oangle_rev X B C, smul_neg, ex, hba, oangle_rev C B A, hcb, Real.Angle.coe_sub,
      smul_sub, smul_neg]
    abel
  have ec : d • ∡ Y C B = d • ((c-y : ℝ) : Real.Angle) := by
    rw [ey, oangle_rev U A C, hca, hacb, Real.Angle.coe_sub, smul_sub, smul_neg]
    abel
  have htb : T ≠ B := by
    rintro rfl
    exact nonzero ec hc₀ hcπ (collinear_triple_of_mem_affineSpan_pair
      (right_mem_affineSpan_pair ℝ C Y) (left_mem_affineSpan_pair ℝ C Y) ht')
  have htc : T ≠ C := by
    rintro rfl
    exact nonzero eb hb₀ hbπ (collinear_triple_of_mem_affineSpan_pair ht
      (left_mem_affineSpan_pair ℝ B X) (right_mem_affineSpan_pair ℝ B X))
  have etb := collinear_triple_of_mem_affineSpan_pair ht (left_mem_affineSpan_pair ℝ B X)
    (right_mem_affineSpan_pair ℝ B X)
  have etc := collinear_triple_of_mem_affineSpan_pair ht' (left_mem_affineSpan_pair ℝ C Y)
    (right_mem_affineSpan_pair ℝ C Y)
  rw [← etb.two_zsmul_oangle_eq_right htb hxb] at eb
  rw [← etc.two_zsmul_oangle_eq_left htc hyc] at ec
  have et : d • ∡ B T C = d • ((2*a : ℝ) : Real.Angle) := by
    have h := oangle_add_oangle_add_oangle_eq_pi htb htc.symm hbc
    rw [add_assoc] at h
    rw [eq_sub_iff_add_eq.mpr h, smul_sub, smul_add, ec, eb, ← smul_add, ← smul_sub,
      ← Real.Angle.coe_add, ← Real.Angle.coe_sub, show π - (c-y + (b-x)) = 2*a by linarith]
  have e₁ := law_sin B T C
  have e₂ := law_sin C T B
  rw [angle_comm C T B, angle_comm B C T] at e₂
  rw [dist_comm C B] at e₁
  have t₀ : 0 < 2*a := by linarith
  have tπ : 2*a < π := by linarith
  rw [sine htb.symm htc.symm et t₀ tπ, sine hbc.symm htb eb hb₀ hbπ] at e₁
  rw [sine htb.symm htc.symm et t₀ tπ, sine htc hbc ec hc₀ hcπ] at e₂
  have eu : d • ∡ U B A = d • ((b+y : ℝ) : Real.Angle) := by
    rw [← oangle_add hbu.symm hbc.symm hab, smul_add,
      Sphere.two_zsmul_oangle_eq hu hb ha hc hbu hbc hau hac, hca, hcb,
      Real.Angle.coe_add, smul_add, add_comm]
  have e₃ := Sphere.dist_div_sin_oangle_eq_two_mul_radius hu hb ha hbu.symm hau.symm hab.symm
  have e₄ := Sphere.dist_div_sin_oangle_eq_two_mul_radius hb ha hc hab.symm hbc hac
  have ha₀ : 0 < a := by linarith
  have haπ : a < π := by linarith
  have hu₀ : 0 < b+y := by linarith
  have huπ : b+y < π := by linarith
  rw [dist_comm, Real.Angle.abs_sin_eq_of_two_zsmul_eq eu, Real.Angle.sin_coe,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu₀ huπ), div_eq_iff
      (Real.sin_pos_of_pos_of_lt_pi hu₀ huπ).ne'] at e₃
  rw [oangle_eq_angle_of_sign_eq_one hs, Real.Angle.sin_coe, abs_of_pos
    (Real.sin_pos_of_pos_of_lt_pi ha₀ haπ), div_eq_iff (Real.sin_pos_of_pos_of_lt_pi ha₀ haπ).ne'] at e₄
  have ee : Real.sin (b-x) + Real.sin (c-y) = 2 * Real.sin (b+y) * Real.cos a := by
    rw [show c-y = π - (b+y+a) by linarith, Real.sin_pi_sub, Real.sin_add_sin,
      show (b-x+(b+y+a))/2 = b+y by linarith,
      show (b-x-(b+y+a))/2 = -a by linarith, Real.cos_neg]
  apply mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi t₀ tπ).ne'
  rw [mul_add, e₂, e₁, ← add_mul, add_comm (Real.sin (c-y)), ee, Real.sin_two_mul, e₃, e₄]
  ring

end

snip end

problem imo1997_p2 [Fact (finrank ℝ V = 2)] (s : Sphere Pt) (A B C U X Y T : Pt)
    (ha : A ∈ s) (hb : B ∈ s) (hc : C ∈ s) (hu : U ∈ s) (hbc : B ≠ C)
    (h₁ : ∠ B A C ≤ ∠ A B C) (h₂ : ∠ B A C ≤ ∠ A C B)
    (harc : line[ℝ, B, C].SOppSide A U)
    (hx : X ∈ line[ℝ, A, U]) (hy : Y ∈ line[ℝ, A, U])
    (he : X ∈ AffineSubspace.perpBisector A B) (hf : Y ∈ AffineSubspace.perpBisector A C)
    (ht : T ∈ line[ℝ, B, X]) (ht' : T ∈ line[ℝ, C, Y]) :
    dist A U = dist T B + dist T C := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let : Module.Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  have hab : A ≠ B := by rintro rfl; exact harc.left_notMem (left_mem_affineSpan_pair ..)
  have hac : A ≠ C := by rintro rfl; exact harc.left_notMem (right_mem_affineSpan_pair ..)
  have hbu : B ≠ U := by rintro rfl; exact harc.right_notMem (left_mem_affineSpan_pair ..)
  have hcu : C ≠ U := by rintro rfl; exact harc.right_notMem (right_mem_affineSpan_pair ..)
  obtain ⟨H, hh, h₄⟩ := harc.exists_sbtw
  have hH := h₄.dist_lt_max_dist s.center
  rw [mem_sphere.mp ha, mem_sphere.mp hu, max_self] at hH
  have h₃ := (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ B C)
    hh (right_mem_affineSpan_pair ℝ B C)).sbtw_of_dist_eq_of_dist_lt
    (mem_sphere.mp hb) hH (mem_sphere.mp hc) hbc
  have hn : (∡ B A C).sign ≠ 0 := by
    rw [ne_eq, oangle_sign_eq_zero_iff_collinear]
    exact fun h ↦ harc.left_notMem (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbc)
  have hs : (∡ B A C).sign = 1 ∨ (∡ B A C).sign = -1 := by
    revert hn
    generalize (∡ B A C).sign = v
    cases v <;> decide
  rcases hs with hp|hp
  · exact positive ha hb hc hu hab hac hbc hbu hcu h₁ h₂ h₃ h₄ hx hy he hf ht ht' hp
  rw [angle_comm B A C] at h₁ h₂
  rw [add_comm]
  exact positive ha hc hb hu hac hab hbc.symm hcu hbu h₂ h₁ h₃.symm h₄ hy hx hf he ht' ht
    (by rw [oangle_rev, Real.Angle.sign_neg, hp, neg_neg])

end Imo1997P2
