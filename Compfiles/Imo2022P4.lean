/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2022, Problem 4

A convex pentagon ABCDE contains T with BC = DE, TB = TD, TC = TE
and ∠ABT = ∠TEA. Lines CD and CT meet AB at P and Q, in order P,B,A,Q.
Lines CD and DT meet AE at R and S, in order R,E,A,S.
Prove P,S,Q,R are concyclic.
-/

namespace Imo2022P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open AffineSubspace

/-- T and the other vertices lie strictly to the same side of AB. -/
def Side (A B C D E T : Pt) : Prop :=
  line[ℝ, A, B].SSameSide T C ∧ line[ℝ, A, B].SSameSide T D ∧
    line[ℝ, A, B].SSameSide T E

snip begin

-- Inspired by https://eulersolve.org/imo/2022/4/. We use intersecting
-- chords for C,Q,D,S, then directed angles for the second circle.

lemma between {l m : AffineSubspace ℝ Pt} {C T Q P A : Pt}
    (hp : P ∈ m) (hq : Q ∈ l) (hc : C ∈ m)
    (h : l.SSameSide T C) (k : m.SSameSide T A) (ho : Sbtw ℝ P A Q)
    (ht : Q ∈ line[ℝ, C, T]) : Sbtw ℝ C T Q := by
  have hk : m.SSameSide T Q := by
    obtain ⟨t, ht, he⟩ := ho.right_mem_image_Ioi
    rw [← he]
    exact k.trans (sSameSide_lineMap_right hp k.right_notMem (lt_trans zero_lt_one ht))
  have hn : Collinear ℝ ({C,T,Q} : Set Pt) := by
    rw [Set.pair_comm T Q, Set.insert_comm C Q]
    exact collinear_insert_of_mem_affineSpan_pair ht
  refine ⟨?_, fun e ↦ k.left_notMem (e.symm ▸ hc), fun e ↦ h.left_notMem (e.symm ▸ hq)⟩
  rcases hn.wbtw_or_wbtw_or_wbtw with ht | ht | ht
  · exact ht
  · exact (ht.wOppSide₁₃ hq |>.not_sSameSide h).elim
  exact (ht.wOppSide₁₃ hc |>.not_sSameSide hk.symm).elim

lemma base {A B T : Pt} (h : T ∉ line[ℝ, A, B]) (hne : A ≠ B) :
    ¬ Collinear ℝ ({A,T,B} : Set Pt) := fun hc ↦ h
  (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne)

lemma first_circle {B C D E Q S T : Pt} (h₁ : dist T B = dist T D)
    (h₂ : dist T C = dist T E) (hc : Sbtw ℝ C T Q) (hd : Sbtw ℝ D T S)
    (hn : ¬ Collinear ℝ ({C,T,D} : Set Pt)) (hn' : ¬ Collinear ℝ ({B,Q,T} : Set Pt))
    (ha : ∠ B Q T = ∠ T S E) (hb : ∠ Q B T = ∠ T E S) :
    Cospherical ({C,Q,D,S} : Set Pt) := by
  have h₃ := law_sin B Q T
  have h₄ := law_sin E S T
  rw [dist_comm Q T, angle_comm T B Q, hb] at h₃
  rw [angle_comm E S T, ← ha, dist_comm S T] at h₄
  apply cospherical_of_mul_dist_eq_mul_dist_of_angle_eq_pi _
    (angle_eq_pi_iff_sbtw.mpr hc) (angle_eq_pi_iff_sbtw.mpr hd) hn
  rw [dist_comm C T, dist_comm D T, ← h₁, h₂, dist_comm Q T, dist_comm S T]
  apply mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi (angle_pos_of_not_collinear hn')
    (angle_lt_pi_of_not_collinear hn')).ne'
  linear_combination dist T E * h₃ - dist T B * h₄

section

variable [Fact (finrank ℝ V = 2)] [ho : Oriented ℝ V (Fin 2)]
open scoped EuclideanGeometry

lemma next_sign {A B C T : Pt}
    (ha : line[ℝ, A, B].SSameSide T C) (hb : line[ℝ, B, C].SSameSide T A) :
    (∡ A T B).sign = (∡ B T C).sign := by
  rw [← ha.oangle_sign_eq (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B),
    ← hb.oangle_sign_eq (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)]
  exact oangle_rotate_sign B A C

lemma similar {A B C D E Q S T : Pt}
    (h₁ : dist T B = dist T D) (h₂ : dist T C = dist T E) (h₃ : dist B C = dist D E)
    (h₄ : ∠ A B T = ∠ T E A)
    (hs : (∡ B T C).sign = (∡ D T E).sign) (hs' : (∡ A T B).sign = (∡ E T A).sign)
    (hb : Sbtw ℝ B A Q) (he : Sbtw ℝ E A S) (hc : Sbtw ℝ C T Q) (hd : Sbtw ℝ D T S)
    (htb : T ≠ B) (hte : T ≠ E) : ∡ B Q T = ∡ T S E := by
  have heq : ∠ B T C = ∠ D T E := by
    have hx := law_cos B T C
    rw [h₃, dist_comm B T, h₁, dist_comm C T, h₂, dist_comm T D, dist_comm T E] at hx
    apply Real.injOn_cos ⟨angle_nonneg .., angle_le_pi ..⟩ ⟨angle_nonneg .., angle_le_pi ..⟩
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (dist_ne_zero.mpr hd.ne_left.symm))
      (dist_ne_zero.mpr hte.symm))
    linarith [law_cos D T E]
  have hat := oangle_eq_of_angle_eq_of_sign_eq heq hs
  have hat' : ∡ A B T = ∡ T E A := by
    apply oangle_eq_of_angle_eq_of_sign_eq h₄
    rw [oangle_rev T B A, oangle_rev A E T, Real.Angle.sign_neg, Real.Angle.sign_neg,
      oangle_rotate_sign A T B, ← oangle_rotate_sign A E T]
    exact congrArg Neg.neg hs'
  have h₅ := oangle_add_oangle_add_oangle_eq_pi hb.left_ne_right.symm hc.ne_right htb.symm
  have h₆ := oangle_add_oangle_add_oangle_eq_pi hd.right_ne he.left_ne_right hte
  rw [hc.symm.oangle_eq_add_pi_left htb.symm, oangle_rev B T C, hat,
    oangle_rev Q B T, ← hb.oangle_eq_left, hat'] at h₅
  rw [hd.symm.oangle_eq_add_pi_right hte.symm, oangle_rev D T E, oangle_rev T E S,
    ← he.oangle_eq_right] at h₆
  rw [add_right_comm] at h₆
  exact add_right_cancel (add_right_cancel (h₅.trans h₆.symm))

include ho in
lemma finish {B C D E P Q R S T : Pt} (hp : P ∈ line[ℝ, C, D]) (hr : R ∈ line[ℝ, C, D])
    (hb : Sbtw ℝ P B Q) (he : Sbtw ℝ R E S) (hc : Sbtw ℝ C T Q) (hd : Sbtw ℝ D T S)
    (h : Cospherical ({C,Q,D,S} : Set Pt)) (ha : ∡ B Q T = ∡ T S E)
    (hcd : C ≠ D) (hrd : R ≠ D) (hpr : P ≠ R) (hqs : Q ≠ S)
    (hn : ¬ Collinear ℝ ({P,Q,S} : Set Pt)) :
    Concyclic ({P,S,Q,R} : Set Pt) := by
  have h₁ : Collinear ℝ ({C,D,R} : Set Pt) := collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ C D) (right_mem_affineSpan_pair ℝ C D) hr
  have h₂ : Collinear ℝ ({D,R,P} : Set Pt) := collinear_triple_of_mem_affineSpan_pair
    (right_mem_affineSpan_pair ℝ C D) hr hp
  have hcq := h.two_zsmul_oangle_eq hc.left_ne_right.symm hqs hcd.symm hd.left_ne_right
  have hsum := oangle_add_oangle_add_oangle_eq_pi hd.left_ne_right.symm he.left_ne_right hrd.symm
  rw [oangle_rev D R S, add_right_comm, ← sub_eq_add_neg] at hsum
  have hs : (2 : ℤ) • (∡ D S R + ∡ R D S) = (2 : ℤ) • ∡ D R S := by
    rw [sub_eq_iff_eq_add.mp hsum, smul_add, Real.Angle.two_zsmul_coe_pi, zero_add]
  rw [Set.insert_comm S Q, Set.pair_comm S R]
  apply concyclic_of_two_zsmul_oangle_eq_of_not_collinear _ hn
  rw [← oangle_add hb.left_ne_right hc.left_ne_right hqs.symm,
    ← hb.symm.oangle_eq_left, ← hc.symm.oangle_eq_right, ha, hd.symm.oangle_eq_left,
    he.symm.oangle_eq_right, smul_add, hcq, h₁.two_zsmul_oangle_eq_left hcd hrd,
    ← smul_add, hs, h₂.two_zsmul_oangle_eq_left hrd.symm hpr]

end

snip end

problem imo2022_p4 [Fact (finrank ℝ V = 2)] (A B C D E T P Q R S : Pt)
    (hab : Side A B C D E T) (hbc : Side B C D E A T) (hcd : Side C D E A B T)
    (hde : Side D E A B C T) (hea : Side E A B C D T)
    (h₁ : dist B C = dist D E) (h₂ : dist T B = dist T D) (h₃ : dist T C = dist T E)
    (h₄ : ∠ A B T = ∠ T E A)
    (hp : P ∈ line[ℝ, C, D]) (hq : Q ∈ line[ℝ, C, T])
    (hr : R ∈ line[ℝ, C, D]) (hs : S ∈ line[ℝ, D, T])
    (hp' : Sbtw ℝ P B A) (hq' : Sbtw ℝ P A Q)
    (hr' : Sbtw ℝ R E A) (hs' : Sbtw ℝ R A S) :
    Concyclic ({P,S,Q,R} : Set Pt) := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let _ : Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  have hb := hq'.trans_left_right hp'
  have he := hs'.trans_left_right hr'
  have hP := hp'.left_mem_affineSpan
  have hQ : Q ∈ line[ℝ, A, B] := by rw [affineSpan_pair_comm]; exact hb.right_mem_affineSpan
  have hR : R ∈ line[ℝ, E, A] := by rw [affineSpan_pair_comm]; exact hr'.left_mem_affineSpan
  have hS := he.right_mem_affineSpan
  have hc := between hp hQ (left_mem_affineSpan_pair ℝ C D) hab.1 hcd.2.1 hq' hq
  have hd := between hr hS (right_mem_affineSpan_pair ℝ C D) hea.2.2 hcd.2.1 hs' hs
  have ht := left_mem_affineSpan_pair ℝ A B
  have hne : C ≠ D := fun e ↦ hbc.1.right_notMem (e ▸ right_mem_affineSpan_pair _ _ _)
  have htb : T ≠ B := fun e ↦ hab.1.left_notMem (e.symm ▸ right_mem_affineSpan_pair _ _ _)
  have hte : T ≠ E := fun e ↦ hea.1.left_notMem (e.symm ▸ left_mem_affineSpan_pair _ _ _)
  have hk := next_sign hab.1 hbc.2.2
  have hl := (next_sign hbc.1 hcd.2.2).trans (next_sign hcd.1 hde.2.2)
  have hm := next_sign hde.1 hea.2.2
  have heq := similar h₂ h₃ h₁ h₄ hl (hk.trans (hl.trans hm)) hb he hc hd htb hte
  have hn := base hcd.1.left_notMem hne
  have hn' : ¬ Collinear ℝ ({B,Q,T} : Set Pt) := by
    rw [Set.pair_comm Q T]
    exact base (fun h ↦ hab.1.left_notMem
      (affineSpan_pair_le_of_mem_of_mem (right_mem_affineSpan_pair ℝ A B) hQ h)) hb.left_ne_right
  have heq' : ∠ Q B T = ∠ T E S := by rw [← hb.angle_eq_left, ← he.angle_eq_right, h₄]
  have h := first_circle h₂ h₃ hc hd hn hn' (angle_eq_of_oangle_eq_of_not_collinear heq hn') heq'
  apply finish hp hr (hq'.trans_left hp') (hs'.trans_left hr') hc hd h heq hne
  · exact fun e ↦ hea.2.2.right_notMem (e ▸ hR)
  · intro e
    exact hab.2.2.right_notMem (affineSpan_pair_le_of_mem_of_mem (show R ∈ line[ℝ,A,B] by
      rwa [← e]) ht hr'.wbtw.mem_affineSpan)
  · intro e
    apply hn
    exact collinear_triple_of_mem_affineSpan_pair (hc.left_mem_affineSpan)
      (right_mem_affineSpan_pair ℝ Q T) (e.symm ▸ hd.left_mem_affineSpan)
  intro k
  have hx : S ∈ line[ℝ, A, B] := affineSpan_pair_le_of_mem_of_mem hP hQ
    (k.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hq'.left_ne_right)
  exact hab.2.2.right_notMem (affineSpan_pair_le_of_mem_of_mem hx ht he.left_mem_affineSpan)

end Imo2022P4
