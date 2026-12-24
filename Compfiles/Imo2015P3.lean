/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2015, Problem 3

Let ABC be an acute triangle with AB > AC, orthocenter H, altitude foot F
from A, and midpoint M of BC. Points Q and K on the circumcircle satisfy
∠HQA = ∠HKQ = 90°, with A, B, C, K, Q distinct and in this order.
Prove that the circumcircles of KQH and FKM are tangent.

The proof does not need acuteness or the cyclic order. The circumcircle
of KQH is written as the circle with diameter HQ, by Thales' theorem.
-/

namespace Imo2015P3

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

section

variable [Fact (finrank ℝ V = 2)]

lemma along {x u v : V} (hx : x ≠ 0) (hu : u ≠ 0) (h : ⟪x,u⟫ = 0) (h' : ⟪x,v⟫ = 0) :
    ∃ r : ℝ, v = r • u := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  obtain ⟨a,ha⟩ := (o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two.mp h).resolve_left hx
  obtain ⟨b,hb⟩ := (o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two.mp h').resolve_left hx
  have hn : a ≠ 0 := by rintro rfl; simp [hu.symm] at ha
  exact ⟨b/a, by rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ hn]⟩

set_option maxHeartbeats 500000 in
/-- With H as origin, take the orthogonal axes u = HK, v = KQ.
The two centers lie on one normal to the common tangent at K. -/
lemma normal (a f m p u v : V) (t : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (hf : f ≠ 0) (huv : ⟪u,v⟫ = 0)
    (hm : m = t • (u+v)) (haq : ⟪a-(u+v),u+v⟫ = 0)
    (hav : ⟪a+(2:ℝ) • m-(2:ℝ) • u-v,v⟫ = 0)
    (haf : ⟪f,a⟫ = 0) (hpf : ⟪f,(2:ℝ) • p-m⟫ = 0)
    (hpm : ⟪(2:ℝ) • p-m-u,u-m⟫ = 0) :
    ∃ r : ℝ, p-u = r • ((2:ℝ)⁻¹ • (u+v)-u) := by
  obtain ⟨r,hr⟩ := along hf ha haf hpf
  let w := ⟪v,v⟫ • u + ⟪u,u⟫ • v
  have hwu : ⟪w,u⟫ = ⟪v,v⟫ * ⟪u,u⟫ := by
    simp [w, inner_add_left, real_inner_smul_left, real_inner_comm u v, huv]
  have hwv : ⟪w,v⟫ = ⟪u,u⟫ * ⟪v,v⟫ := by
    simp [w, inner_add_left, real_inner_smul_left, huv]
  have hw : w ≠ 0 := by
    intro e
    rw [e, inner_zero_left] at hwu
    exact mul_ne_zero (mt inner_self_eq_zero.mp hv) (mt inner_self_eq_zero.mp hu) hwu.symm
  have hn : (2:ℝ)⁻¹ • (u+v)-u ≠ 0 := by
    intro e
    have h := congrArg (fun x ↦ ⟪u,x⟫) e
    simp only [inner_sub_right, real_inner_smul_right, inner_add_right, huv, inner_zero_right] at h
    exact hu (inner_self_eq_zero.mp (show ⟪u,u⟫ = 0 by linear_combination -2 * h))
  refine along hw hn ?_ ?_
  · rw [inner_sub_right, real_inner_smul_right, inner_add_right, hwu, hwv]
    ring
  have ep : (2:ℝ) • (p-u) = r • a + m - (2:ℝ) • u := by
    rw [← hr]
    module
  rw [hr, hm] at hpm
  rw [hm] at hav ep
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [← real_inner_smul_right, ep, mul_zero, real_inner_comm]
  unfold w
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v, huv] at haq hav hpm ⊢
  linear_combination 2 * ⟪v,v⟫ * hpm + r * (⟪u,u⟫ + ⟪v,v⟫) * hav -
    r * ⟪v,v⟫ * (1-2*t) * haq

variable {A B C F H K M O P Q : Pt}

omit [Fact (finrank ℝ V = 2)] in
lemma bisector (H : Pt) (h : dist O A = dist O B) :
    ⟪(2:ℝ) • (O -ᵥ H) - (A -ᵥ H) - (B -ᵥ H), B -ᵥ A⟫ = 0 := by
  have e := AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp
    (AffineSubspace.mem_perpBisector_iff_dist_eq.mpr h)
  rw [← vsub_sub_vsub_cancel_right O (midpoint ℝ A B) H, midpoint_vsub, invOf_eq_inv] at e
  rw [show (2:ℝ) • (O -ᵥ H) - (A -ᵥ H) - (B -ᵥ H) =
      (2:ℝ) • ((O -ᵥ H) - ((2:ℝ)⁻¹ • (A -ᵥ H) + (2:ℝ)⁻¹ • (B -ᵥ H))) by module,
    real_inner_smul_left, e, mul_zero]

omit [Fact (finrank ℝ V = 2)] in
lemma euler (t : Triangle ℝ Pt) (h₀ : t.points 0 = A) (h₁ : t.points 1 = B)
    (h₂ : t.points 2 = C) (hm : M = midpoint ℝ B C) (hh : H = t.orthocenter)
    (ho : O = t.circumcenter) : (2:ℝ) • (O -ᵥ H) = A -ᵥ H + (2:ℝ) • (M -ᵥ H) := by
  have e := t.orthocenter_vsub_circumcenter_eq_sum_vsub
  rw [Fin.sum_univ_three, h₀, h₁, h₂, ← hh, ← ho, ← neg_vsub_eq_vsub_rev O H,
    ← vsub_sub_vsub_cancel_right A O H, ← vsub_sub_vsub_cancel_right B O H,
    ← vsub_sub_vsub_cancel_right C O H] at e
  rw [hm, midpoint_vsub, invOf_eq_inv]
  linear_combination (norm := module) e

/-- M lies on QH, since both QM and QH are perpendicular to QA. -/
lemma center_line (haq : A ≠ Q) (hhq : H ≠ Q)
    (he : (2:ℝ) • (O -ᵥ H) = A -ᵥ H + (2:ℝ) • (M -ᵥ H))
    (heq : dist O Q = dist O A) (hr : ∠ H Q A = π / 2) :
    ∃ t : ℝ, M -ᵥ H = t • (Q -ᵥ H) := by
  have hp := bisector H heq
  rw [he, inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left] at hp
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← neg_vsub_eq_vsub_rev Q H, inner_neg_left, neg_eq_zero] at hr
  apply along (vsub_ne_zero.mpr haq) (vsub_ne_zero.mpr hhq.symm)
  · exact inner_eq_zero_symm.mp hr
  rw [real_inner_comm]
  linear_combination hp/2 + hr/2

lemma axis (haq : A ≠ Q) (hhq : H ≠ Q)
    (he : (2:ℝ) • (O -ᵥ H) = A -ᵥ H + (2:ℝ) • (M -ᵥ H))
    (ha : dist O Q = dist O A) (hk : dist O K = dist O Q)
    (hr : ∠ H Q A = π / 2) (hs : ∠ H K Q = π / 2)
    (hhk : H ≠ K) (hkq : K ≠ Q) (hfm : F ≠ M)
    (hfa : ⟪F -ᵥ M, A -ᵥ H⟫ = 0) (hff : ⟪F -ᵥ M, F -ᵥ H⟫ = 0)
    (hp : dist P M = dist P F) (hp' : dist P M = dist P K) :
    Collinear ℝ ({midpoint ℝ H Q,K,P} : Set Pt) := by
  obtain ⟨t, ht⟩ := center_line haq hhq he ha hr
  have hha : A ≠ H := by
    rintro rfl
    rw [angle_self_of_ne haq] at hr
    linarith [Real.pi_pos]
  have eq : (K -ᵥ H) + (Q -ᵥ K) = Q -ᵥ H := by rw [add_comm, vsub_add_vsub_cancel]
  have h₁ := bisector H hk
  rw [he, ← eq] at h₁
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← neg_vsub_eq_vsub_rev Q H, inner_neg_left, neg_eq_zero, real_inner_comm,
    ← vsub_sub_vsub_cancel_right A Q H] at hr
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← neg_vsub_eq_vsub_rev K H, inner_neg_left, neg_eq_zero] at hs
  have h₂ := bisector H hp
  rw [real_inner_comm, inner_sub_right] at h₂
  have h₃ := bisector H hp'
  rw [← vsub_sub_vsub_cancel_right K M H] at h₃
  obtain ⟨r, er⟩ := normal (A -ᵥ H) (F -ᵥ M) (M -ᵥ H) (P -ᵥ H) (K -ᵥ H) (Q -ᵥ K) t
    (vsub_ne_zero.mpr hhk.symm) (vsub_ne_zero.mpr hkq.symm) (vsub_ne_zero.mpr hha)
    (vsub_ne_zero.mpr hfm) hs (by rw [eq, ht]) (by rw [eq]; exact hr)
    (by convert h₁ using 2; module) hfa (by linear_combination h₂ + hff) h₃
  rw [eq, vsub_sub_vsub_cancel_right] at er
  apply collinear_triple_of_mem_affineSpan_pair (right_mem_affineSpan_pair ℝ K (midpoint ℝ H Q))
    (left_mem_affineSpan_pair ℝ K (midpoint ℝ H Q))
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨r, (vsub_left_injective K) ?_⟩
  dsimp only
  rw [AffineMap.lineMap_apply, vadd_vsub, ← vsub_sub_vsub_cancel_right (midpoint ℝ H Q) K H,
    midpoint_vsub_left, invOf_eq_inv, er]

end

snip end

problem imo2015_p3 [Fact (finrank ℝ V = 2)] (A B C H F M Q K : Pt)
    (h : AffineIndependent ℝ ![A,B,C]) (hab : dist A C < dist A B)
    (hh : H = Triangle.orthocenter (⟨_,h⟩ : Triangle ℝ Pt))
    (hf : F ∈ line[ℝ, B, C]) (hff : ⟪A -ᵥ F, C -ᵥ B⟫ = 0)
    (hm : M = midpoint ℝ B C)
    (hq : Q ∈ (⟨_,h⟩ : Triangle ℝ Pt).circumsphere)
    (hk : K ∈ (⟨_,h⟩ : Triangle ℝ Pt).circumsphere)
    (h₁ : ∠ H Q A = π / 2) (h₂ : ∠ H K Q = π / 2) (hhk : H ≠ K)
    (hi : Function.Injective ![A,B,C,K,Q]) :
    ∃ h' : AffineIndependent ℝ ![F,K,M],
      let s := Sphere.ofDiameter H Q
      let t := (⟨_,h'⟩ : Triangle ℝ Pt).circumsphere
      s ≠ t ∧ (s.IsExtTangentAt t K ∨ s.IsIntTangentAt t K ∨ t.IsIntTangentAt s K) := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  let O := t.circumcenter
  have ha : A ∈ t.circumsphere := t.mem_circumsphere 0
  have hb : B ∈ t.circumsphere := t.mem_circumsphere 1
  have hc : C ∈ t.circumsphere := t.mem_circumsphere 2
  have eq {U Z : Pt} (hu : U ∈ t.circumsphere) (hz : Z ∈ t.circumsphere) : dist O U = dist O Z :=
    by rw [dist_comm, dist_comm O]; exact (mem_sphere.mp hu).trans (mem_sphere.mp hz).symm
  have hbc : B ≠ C := hi.ne (by decide : (1 : Fin 5) ≠ 2)
  have hkq : K ≠ Q := hi.ne (by decide : (3 : Fin 5) ≠ 4)
  have haq : A ≠ Q := hi.ne (by decide : (0 : Fin 5) ≠ 4)
  have hhq : H ≠ Q := by
    rintro rfl
    rw [angle_self_of_ne hkq.symm] at h₂
    linarith [Real.pi_pos]
  have hfm : F ≠ M := by
    intro e
    apply hab.ne'
    rw [← AffineSubspace.mem_perpBisector_iff_dist_eq,
      AffineSubspace.mem_perpBisector_iff_inner_eq_zero, ← hm, ← e]
    exact hff
  have hin : M ∈ line[ℝ, B, C] := hm.symm ▸ (wbtw_midpoint ℝ B C).mem_affineSpan
  have out {U : Pt} (hu : U ∈ t.circumsphere) (hu' : B ≠ U) (hu'' : C ≠ U) :
      U ∉ line[ℝ, B, C] := fun e ↦ affineIndependent_iff_not_collinear_set.mp
    (t.circumsphere.cospherical.affineIndependent_of_mem_of_ne hb hc hu hbc hu' hu'')
      (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ B C)
        (right_mem_affineSpan_pair ℝ B C) e)
  have nk := out hk (by exact hi.ne (by decide : (1 : Fin 5) ≠ 3))
    (by exact hi.ne (by decide : (2 : Fin 5) ≠ 3))
  have nq := out hq (by exact hi.ne (by decide : (1 : Fin 5) ≠ 4))
    (by exact hi.ne (by decide : (2 : Fin 5) ≠ 4))
  have h' : AffineIndependent ℝ ![F,K,M] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro e
    apply nk
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hf hin hfm]
    exact e.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hfm
  refine ⟨h', ?_⟩
  let u : Triangle ℝ Pt := ⟨_, h'⟩
  have uf : F ∈ u.circumsphere := u.mem_circumsphere 0
  have uk : K ∈ u.circumsphere := u.mem_circumsphere 1
  have um : M ∈ u.circumsphere := u.mem_circumsphere 2
  have hp {Z : Pt} (hz : Z ∈ u.circumsphere) : dist u.circumcenter M = dist u.circumcenter Z :=
    by rw [dist_comm, dist_comm u.circumcenter]; exact (mem_sphere.mp um).trans (mem_sphere.mp hz).symm
  have he := euler t (A := A) rfl rfl rfl hm hh (O := O) rfl
  have h₀ : ⟪O -ᵥ M, C -ᵥ B⟫ = 0 := by
    rw [hm, ← AffineSubspace.mem_perpBisector_iff_inner_eq_zero,
      AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact eq hb hc
  have hfa : ⟪F -ᵥ M, A -ᵥ H⟫ = 0 := by
    have e : A -ᵥ H = (2:ℝ) • (O -ᵥ M) := by
      rw [← vsub_sub_vsub_cancel_right O M H]
      linear_combination (norm := module) -he
    rw [e, real_inner_smul_right, real_inner_comm]
    obtain ⟨r, hr⟩ := mem_vectorSpan_pair_rev.mp
      (direction_affineSpan ℝ ({B,C} : Set Pt) ▸ AffineSubspace.vsub_mem_direction hf hin)
    rw [← hr, real_inner_smul_right, h₀, mul_zero, mul_zero]
  have hfh : ⟪F -ᵥ M, F -ᵥ H⟫ = 0 := by
    have e : ⟪F -ᵥ M, A -ᵥ F⟫ = 0 := by
      obtain ⟨r, hr⟩ := mem_vectorSpan_pair_rev.mp
        (direction_affineSpan ℝ ({B,C} : Set Pt) ▸ AffineSubspace.vsub_mem_direction hf hin)
      rw [← hr, real_inner_smul_left, real_inner_comm, hff, mul_zero]
    rw [← vsub_add_vsub_cancel A F H, inner_add_right, e, zero_add] at hfa
    exact hfa
  have hn := axis haq hhq he (eq hq ha) (eq hk hq) h₁ h₂ hhk hkq hfm hfa hfh (hp uf) (hp uk)
  have hs := Sphere.isDiameter_ofDiameter H Q
  have hw := (Sphere.thales_theorem hs).mp h₂
  constructor
  · intro e
    have hms : M ∈ Sphere.ofDiameter H Q := by rw [e]; exact um
    have hmh : M ≠ H := by
      intro e'
      rw [← e', inner_self_eq_zero, vsub_eq_zero_iff_eq] at hfh
      exact hfm hfh
    have hmq : M ≠ Q := fun e' ↦ nq (e' ▸ hin)
    obtain ⟨r, hr⟩ := center_line haq hhq he (eq hq ha) h₁
    have hmem : M ∈ line[ℝ, H, Q] := by
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      exact ⟨r, by rw [AffineMap.lineMap_apply, ← hr, vsub_vadd]⟩
    exact affineIndependent_iff_not_collinear_set.mp
      ((Sphere.ofDiameter H Q).cospherical.affineIndependent_of_mem_of_ne hs.left_mem
        hs.right_mem hms hhq hmh.symm hmq.symm)
      (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ H Q)
        (right_mem_affineSpan_pair ℝ H Q) hmem)
  · rcases hn.wbtw_or_wbtw_or_wbtw with e|e|e
    · exact Or.inl ⟨hw, uk, e⟩
    · exact Or.inr (Or.inr ⟨uk, hw, e.symm⟩)
    · exact Or.inr (Or.inl ⟨hw, uk, e⟩)

end Imo2015P3
