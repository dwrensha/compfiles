/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2004, Problem 1

Let ABC be acute with AB ≠ AC. The circle with diameter BC cuts sides
AB and AC again at M and N. Write O for the midpoint of BC and R for
the intersection of the bisectors of ∠BAC and ∠MON. Show that the
circumcircles of BMR and CNR share a point of the segment BC.
-/

namespace Imo2004P1

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

open NormedSpace

variable {A B C M N O R S : Pt} {u v : V} {b c m n : ℝ}

lemma foot (h : Sbtw ℝ A M B) (hp : ∠ B M C = π / 2)
    (hu : ‖u‖ = 1) (hb : B -ᵥ A = b • u) (hm : M -ᵥ A = m • u)
    (hc : C -ᵥ A = c • v) : m = c * ⟪u,v⟫ := by
  have hn : b-m ≠ 0 := by
    intro e
    apply h.ne_right
    apply vsub_left_injective A
    exact hm.trans ((congrArg (· • u) (sub_eq_zero.mp e).symm).trans hb.symm)
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← vsub_sub_vsub_cancel_right B M A, ← vsub_sub_vsub_cancel_right C M A, hb, hm, hc,
    ← sub_smul, real_inner_smul_left, mul_eq_zero, or_iff_right hn, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hp
  linarith

lemma direction (h : Sbtw ℝ A M B) :
    M -ᵥ A = dist M A • normalize (B -ᵥ A) := by
  rw [← h.wbtw.sameRay_vsub_left.normalize_eq (vsub_ne_zero.mpr h.ne_left)
    (vsub_ne_zero.mpr h.left_ne_right.symm), dist_eq_norm_vsub V, norm_smul_normalize]

lemma proj (hab : A ≠ B) (hac : A ≠ C) (hr : ∠ B A R = ∠ R A C) :
    ⟪R -ᵥ A, normalize (B -ᵥ A)⟫ = ⟪R -ᵥ A, normalize (C -ᵥ A)⟫ := by
  rw [angle_comm B A R, angle, angle] at hr
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, InnerProductGeometry.angle_normalize_right,
    InnerProductGeometry.angle_normalize_right, hr, norm_normalize (vsub_ne_zero.mpr hab.symm),
    norm_normalize (vsub_ne_zero.mpr hac.symm)]

lemma off (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (hb : B -ᵥ A = b • u) (he : ⟪R -ᵥ A, u⟫ = ⟪R -ᵥ A, v⟫)
    (hr : R ≠ A) : R ∉ line[ℝ, A, B] := by
  intro h
  obtain ⟨r, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have e' : R -ᵥ A = (r*b) • u := by rw [← e, AffineMap.lineMap_apply, vadd_vsub, hb, mul_smul]
  have hn : r*b ≠ 0 := by
    intro hz
    rw [hz, zero_smul, vsub_eq_zero_iff_eq] at e'
    exact hr e'
  rw [e', real_inner_smul_left, real_inner_smul_left, mul_right_inj' hn, real_inner_self_eq_norm_sq,
    hu] at he
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hu, hv] at hp
  linarith

/-- The secants AB and AR have equal products of directed lengths. -/
lemma circle [Fact (finrank ℝ V = 2)] (h : Sbtw ℝ A M B) (hr : R ∉ line[ℝ, A, B])
    (hu : ‖u‖ = 1) (hb : B -ᵥ A = b • u) (hm : M -ᵥ A = m • u)
    (hs : ∃ z : ℝ, S -ᵥ A = z • (R -ᵥ A)) (he : ⟪R -ᵥ A, S -ᵥ A⟫ = b*m) :
    Concyclic ({B,M,R,S} : Set Pt) := by
  have hi : AffineIndependent ℝ ![B,M,R] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hc
    apply hr
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ A B)
      h.wbtw.mem_affineSpan h.ne_right.symm]
    exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.ne_right.symm
  let t : Triangle ℝ Pt := ⟨_, hi⟩
  let w := t.circumcenter -ᵥ A
  let p := t.circumradius^2 - ‖w‖^2
  have eq (X : Pt) : X ∈ t.circumsphere ↔
      ‖X -ᵥ A‖^2 - 2*⟪X -ᵥ A, w⟫ = p := by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (Sphere.radius_nonneg_of_mem (t.mem_circumsphere 0)),
      dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right X t.circumsphere.center A, norm_sub_sq_real]
    exact eq_sub_iff_add_eq.symm
  have h₁ := (eq B).mp (t.mem_circumsphere 0)
  have h₂ := (eq M).mp (t.mem_circumsphere 1)
  have h₃ := (eq R).mp (t.mem_circumsphere 2)
  rw [hb, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, real_inner_smul_left] at h₁
  rw [hm, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, real_inner_smul_left] at h₂
  have hn : b ≠ m := by
    rintro rfl
    exact h.ne_right ((vsub_left_injective A) (hm.trans hb.symm))
  have ep : p = -(b*m) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination m * h₁ - b * h₂
  have sm : S ∈ t.circumsphere := by
    obtain ⟨z, hz⟩ := hs
    rw [eq, hz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    rw [hz, real_inner_smul_right, real_inner_self_eq_norm_sq] at he
    linear_combination z * h₃ + (z-1)*he + (z-1)*ep
  refine ⟨cospherical_iff_exists_sphere.mpr ⟨t.circumsphere, ?_⟩, ?_⟩
  · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Sphere.mem_coe]
    exact ⟨t.mem_circumsphere 0,t.mem_circumsphere 1,t.mem_circumsphere 2,sm⟩
  · exact coplanar_of_fact_finrank_eq_two _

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

end

snip end

problem imo2004_p1 [Fact (finrank ℝ V = 2)] (A B C M N O R : Pt)
    (ht : AffineIndependent ℝ ![A,B,C]) (hne : dist A B ≠ dist A C)
    (ho : O = midpoint ℝ B C)
    (hm : Sbtw ℝ A M B) (hn : Sbtw ℝ A N C)
    (hm' : M ∈ Sphere.ofDiameter B C) (hn' : N ∈ Sphere.ofDiameter B C)
    (hr : ∠ B A R = ∠ R A C) (hr' : ∠ M O R = ∠ R O N) :
    ∃ S : Pt, Sbtw ℝ B S C ∧ Concyclic ({B,M,R,S} : Set Pt) ∧ Concyclic ({C,N,R,S} : Set Pt) := by
  let u := NormedSpace.normalize (B -ᵥ A)
  let v := NormedSpace.normalize (C -ᵥ A)
  let b := dist B A
  let c := dist C A
  let m := dist M A
  let n := dist N A
  have hbc : B ≠ C := ht.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hb : 0 < b := dist_pos.mpr hm.left_ne_right.symm
  have hc : 0 < c := dist_pos.mpr hn.left_ne_right.symm
  have hmp : 0 < m := dist_pos.mpr hm.ne_left
  have hnp : 0 < n := dist_pos.mpr hn.ne_left
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hm.left_ne_right.symm)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hn.left_ne_right.symm)
  have eb : B -ᵥ A = b • u := by
    unfold b u
    rw [dist_eq_norm_vsub V, NormedSpace.norm_smul_normalize]
  have ec : C -ᵥ A = c • v := by
    unfold c v
    rw [dist_eq_norm_vsub V, NormedSpace.norm_smul_normalize]
  have em : M -ᵥ A = m • u := direction hm
  have en : N -ᵥ A = n • v := direction hn
  have huv : u ≠ v := by
    intro e
    apply affineIndependent_iff_not_collinear_set.mp ht
    refine collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ A B) ?_
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨c/b, by rw [AffineMap.lineMap_apply, eb, e, smul_smul, div_mul_cancel₀ _ hb.ne',
      ← ec, vsub_vadd]⟩
  have dm := foot hm ((Sphere.thales_theorem (Sphere.isDiameter_ofDiameter B C)).mpr hm')
    hu eb em ec
  have dn := foot hn ((Sphere.thales_theorem (Sphere.isDiameter_ofDiameter B C).symm).mpr hn')
    hv ec en eb
  rw [real_inner_comm] at dn
  have hmn : m ≠ n := by
    intro e
    have hz : ⟪u,v⟫ ≠ 0 := by
      intro z
      rw [z, mul_zero] at dm
      exact hmp.ne' dm
    rw [dist_comm, dist_comm A C] at hne
    exact hne (mul_right_cancel₀ hz (dn.symm.trans (e.symm.trans dm)))
  have er : ⟪R -ᵥ A,u⟫ = ⟪R -ᵥ A,v⟫ := proj hm.left_ne_right hn.left_ne_right hr
  have hdist : dist R M = dist R N := by
    have e := law_cos R O M
    have f := law_cos R O N
    rw [← angle_comm M O R, hr'] at e
    rw [ho] at e f
    rw [show dist M (midpoint ℝ B C) = dist N (midpoint ℝ B C) from
      (mem_sphere.mp hm').trans (mem_sphere.mp hn').symm] at e
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq, sq]
    exact e.trans f.symm
  have sum : 2 * ⟪R -ᵥ A,u⟫ = m+n := by
    have e := congrArg (· ^ 2) hdist
    rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right R M A,
      ← vsub_sub_vsub_cancel_right R N A, em, en, norm_sub_sq_real, norm_sub_sq_real,
      norm_smul_of_nonneg hmp.le, norm_smul_of_nonneg hnp.le, hu, hv,
      real_inner_smul_right, real_inner_smul_right, ← er] at e
    apply mul_left_cancel₀ (sub_ne_zero.mpr hmn)
    linear_combination -e
  have hra : R ≠ A := by
    intro e
    rw [e, vsub_self, inner_zero_left] at sum
    linarith
  let S := AffineMap.lineMap B C (b/(b+c))
  have pos : 0 < b+c := by positivity
  have hs : Sbtw ℝ B S C := sbtw_lineMap_iff.mpr ⟨hbc, div_pos hb pos,
    (div_lt_one pos).mpr (by linarith)⟩
  have es : S -ᵥ A = (b*c/(b+c)) • (u+v) := by
    unfold S
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B A, ec, eb]
    have e := div_mul_cancel₀ b pos.ne'
    linear_combination (norm := module) -e • u
  have col : ∃ z : ℝ, S -ᵥ A = z • (R -ᵥ A) := by
    apply along (sub_ne_zero.mpr huv) (vsub_ne_zero.mpr hra)
    · rw [real_inner_comm, inner_sub_right, er, sub_self]
    rw [es, real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v]
    ring
  have power : ⟪R -ᵥ A,S -ᵥ A⟫ = b*m := by
    rw [es, real_inner_smul_right, inner_add_right, ← er, ← two_mul, sum, dm, dn]
    field_simp
    ring
  refine ⟨S, hs, circle hm (off hu hv huv eb er hra) hu eb em col power,
    circle hn (off hv hu huv.symm ec er.symm hra) hv ec en col ?_⟩
  rw [power, dm, dn]
  ring

end Imo2004P1
