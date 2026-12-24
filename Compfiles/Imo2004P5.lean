/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2004, Problem 5

In a convex quadrilateral ABCD the diagonal BD bisects neither ∠ABC
nor ∠CDA. An interior point P satisfies ∠PBC = ∠DBA and ∠PDC = ∠BDA.
Prove that ABCD is cyclic if and only if AP = CP.

We only require the side conditions on A, C and P used in the proof.
-/

namespace Imo2004P5

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

open scoped ComplexConjugate

set_option maxHeartbeats 800000 in
/-- Eliminate the coordinates w,s of P from the equations for BP and DP.
The remaining two factors test concyclicity and equality of distances. -/
lemma eliminate (x y u v w s l : ℝ) (hl : l ≠ 0)
    (ht : x*v + y*u ≠ 0) (ht' : (x-l)*v + y*(u-l) ≠ 0)
    (hb : (x*u-y*v)*s = (x*v+y*u)*w)
    (hd : ((x-l)*(u-l)-y*v)*s = ((x-l)*v+y*(u-l))*(w-l)) :
    (x*x + y*y - l*x)*v = (u*u + v*v - l*u)*y ↔
      (x-w)*(x-w)+(y-s)*(y-s) = (u-w)*(u-w)+(v-s)*(v-s) := by
  let r := x*u-y*v
  let t := x*v+y*u
  let r' := (x-l)*(u-l)-y*v
  let t' := (x-l)*v+y*(u-l)
  let d := r*t' - t*r'
  have hs : d*s = l*t*t' := by
    unfold d r t r' t'
    linear_combination ((x-l)*v+y*(u-l)) * hb - (x*v+y*u) * hd
  have hw : d*w = l*r*t' := by
    unfold d r t r' t'
    linear_combination ((x-l)*(u-l)-y*v) * hb - (x*u-y*v) * hd
  have hdn : d ≠ 0 := fun h ↦ (mul_ne_zero (mul_ne_zero hl ht) ht') (hs.symm.trans (by rw [h,zero_mul]))
  have hn : (x-u)^2 + (y+v)^2 ≠ 0 := by
    intro e
    have hx : x = u := by nlinarith [sq_nonneg (y+v)]
    have hy : y = -v := by nlinarith [sq_nonneg (x-u)]
    apply ht
    rw [hx, hy]
    ring
  rw [← sub_eq_zero, ← sub_eq_zero (a := (x-w)*(x-w)+(y-s)*(y-s)),
    ← mul_eq_zero_iff_right (mul_ne_zero hl hn)]
  conv_rhs => rw [← mul_eq_zero_iff_right hdn]
  apply iff_of_eq
  congr 1
  unfold d r t r' t' at *
  linear_combination 2 * (x-u) * hw + 2 * (y-v) * hs

lemma real_iff (z : ℂ) (hz : z ≠ 0) :
    z.im = 0 ↔ (2 : ℤ) • (z.arg : Real.Angle) = 0 := by
  rw [Real.Angle.two_zsmul_eq_zero_iff, ← Real.Angle.sin_eq_zero_iff, Real.Angle.sin_coe,
    Complex.sin_arg, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hz)]

lemma real_quotient (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * conj b).im = 0 ↔ (2 : ℤ) • (a.arg : Real.Angle) = (2 : ℤ) • (b.arg : Real.Angle) := by
  have hc := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hb
  rw [real_iff _ (mul_ne_zero ha hc), Complex.arg_mul_coe_angle ha hc,
    Complex.arg_conj_coe_angle, ← sub_eq_add_neg, smul_sub, sub_eq_zero]

section

variable [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {A B C D P : Pt}
local notation "o" => Module.Oriented.positiveOrientation

noncomputable def z (B D X : Pt) : ℂ := o.kahler (D -ᵥ B) (X -ᵥ B)

lemma zrev (B D X : Pt) : z D B X = (‖D -ᵥ B‖ : ℂ)^2 - z B D X := by
  unfold z
  rw [← neg_vsub_eq_vsub_rev D B, ← vsub_sub_vsub_cancel_right X D B, map_neg,
    LinearMap.neg_apply, map_sub, o.kahler_apply_self, neg_sub]

lemma ray (hbd : B ≠ D) (h : line[ℝ, B, D].SOppSide A C)
    (hp : line[ℝ, B, C].SSameSide D P)
    (hn : ∠ D B A ≠ ∠ D B C) (he : ∠ P B C = ∠ D B A) :
    (z B D A * z B D C).im ≠ 0 ∧ (z B D A * z B D C * conj (z B D P)).im = 0 := by
  have ha : A ≠ B := by rintro rfl; exact h.left_notMem (left_mem_affineSpan_pair ..)
  have hc : C ≠ B := by rintro rfl; exact h.right_notMem (left_mem_affineSpan_pair ..)
  have hb : P ≠ B := by rintro rfl; exact hp.right_notMem (left_mem_affineSpan_pair ..)
  have nz {X : Pt} (hx : X ≠ B) : z B D X ≠ 0 :=
    o.kahler_ne_zero (vsub_ne_zero.mpr hbd.symm) (vsub_ne_zero.mpr hx)
  have hsign : (∡ D B C).sign = (∡ A B D).sign := by
    have e := h.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ B D)
      (right_mem_affineSpan_pair ℝ B D)
    rwa [oangle_swap₁₂_sign, ← oangle_rotate_sign B C D, ← oangle_rotate_sign C D B] at e
  have hsign' : (∡ P B C).sign = (∡ D B C).sign := by
    have e := hp.oangle_sign_eq (right_mem_affineSpan_pair ℝ B C)
      (left_mem_affineSpan_pair ℝ B C)
    rwa [← oangle_rotate_sign C P B, ← oangle_rotate_sign C D B] at e
  have hne : (∡ D B C).sign ≠ 0 := by
    rw [Ne, oangle_sign_eq_zero_iff_collinear]
    exact fun e ↦ h.right_notMem (e.mem_affineSpan_of_mem_of_ne
      (by simp) (by simp) (by simp) hbd)
  rw [angle_comm D B A] at he hn
  have e := oangle_eq_of_angle_eq_of_sign_eq he (hsign'.trans hsign)
  have arg : ((z B D A * z B D C).arg : Real.Angle) = ∡ D B C - ∡ A B D := by
    rw [Complex.arg_mul_coe_angle (nz ha) (nz hc), oangle_rev D B A, sub_neg_eq_add, add_comm]
    rfl
  rw [Ne, real_iff _ (mul_ne_zero (nz ha) (nz hc)), real_quotient _ _ (mul_ne_zero (nz ha) (nz hc))
    (nz hb), arg, smul_sub]
  constructor
  · rw [sub_eq_zero, Real.Angle.two_zsmul_eq_iff_eq hne hsign]
    exact fun heq ↦ hn (angle_eq_of_oangle_eq heq.symm ha hbd.symm hbd.symm hc)
  · rw [← e, ← smul_sub, sub_eq_iff_eq_add.mpr (oangle_add hbd.symm hb hc).symm]
    rfl

lemma cyclic (hab : A ≠ B) (had : A ≠ D) (hcb : C ≠ B) (hcd : C ≠ D)
    (hbd : B ≠ D) (h : ¬Collinear ℝ ({B,A,D} : Set Pt)) :
    Concyclic ({A,B,C,D} : Set Pt) ↔
      (Complex.normSq (z B D A) - ‖D -ᵥ B‖^2 * (z B D A).re) * (z B D C).im =
      (Complex.normSq (z B D C) - ‖D -ᵥ B‖^2 * (z B D C).re) * (z B D A).im := by
  have e (X : Pt) :
      (‖X -ᵥ B‖ : ℂ)^2 - conj (z B D X) = z X B D := by
    unfold z
    rw [← o.kahler_swap, ← neg_vsub_eq_vsub_rev X B,
      ← vsub_sub_vsub_cancel_right D X B, map_neg, LinearMap.neg_apply, map_sub,
      o.kahler_apply_self, neg_sub]
  have hn : ‖D -ᵥ B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hbd.symm))
  rw [Set.insert_comm A B, show Concyclic ({B,A,C,D} : Set Pt) ↔
      (2 : ℤ) • ∡ B A D = (2 : ℤ) • ∡ B C D from
      ⟨fun hs ↦ hs.1.two_zsmul_oangle_eq hab had hcb hcd,
        fun he ↦ concyclic_of_two_zsmul_oangle_eq_of_not_collinear he h⟩]
  change (2 : ℤ) • ((z A B D).arg : Real.Angle) = (2 : ℤ) • ((z C B D).arg : Real.Angle) ↔ _
  rw [← real_quotient (z A B D) (z C B D) (o.kahler_ne_zero (vsub_ne_zero.mpr hab.symm)
      (vsub_ne_zero.mpr had.symm)) (o.kahler_ne_zero (vsub_ne_zero.mpr hcb.symm)
      (vsub_ne_zero.mpr hcd.symm)), ← e A, ← e C]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_im, Complex.conj_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg]
  rw [show Complex.normSq (z B D A) = _ from o.normSq_kahler (D -ᵥ B) (A -ᵥ B),
    show Complex.normSq (z B D C) = _ from o.normSq_kahler (D -ᵥ B) (C -ᵥ B)]
  constructor
  · intro e
    linear_combination -‖D -ᵥ B‖^2 * e
  · intro e
    apply mul_left_cancel₀ hn
    linear_combination -e

end

snip end

problem imo2004_p5 [Fact (finrank ℝ V = 2)] (A B C D P : Pt)
    (hbd : B ≠ D) (hs : line[ℝ, B, D].SOppSide A C)
    (hp : line[ℝ, B, C].SSameSide D P) (hq : line[ℝ, D, C].SSameSide B P)
    (hb : ∠ D B A ≠ ∠ D B C) (hd : ∠ B D A ≠ ∠ B D C)
    (he : ∠ P B C = ∠ D B A) (hf : ∠ P D C = ∠ B D A) :
    Concyclic ({A,B,C,D} : Set Pt) ↔ dist A P = dist C P := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let : Module.Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  have hab : A ≠ B := by rintro rfl; exact hs.left_notMem (left_mem_affineSpan_pair ..)
  have had : A ≠ D := by rintro rfl; exact hs.left_notMem (right_mem_affineSpan_pair ..)
  have hcb : C ≠ B := by rintro rfl; exact hs.right_notMem (left_mem_affineSpan_pair ..)
  have hcd : C ≠ D := by rintro rfl; exact hs.right_notMem (right_mem_affineSpan_pair ..)
  have hn : ¬Collinear ℝ ({B,A,D} : Set Pt) :=
    fun e ↦ hs.left_notMem (e.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbd)
  have hl : ‖D -ᵥ B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hbd.symm))
  have hnorm (X : Pt) :
      Complex.normSq (z B D X - z B D P) = ‖D -ᵥ B‖ ^ 2 * dist X P ^ 2 := by
    unfold z
    rw [← map_sub, vsub_sub_vsub_cancel_right,
      Module.Oriented.positiveOrientation.normSq_kahler, dist_eq_norm_vsub V]
  have eq : dist A P = dist C P ↔
      Complex.normSq (z B D A - z B D P) = Complex.normSq (z B D C - z B D P) := by
    rw [hnorm, hnorm, mul_right_inj' hl, sq_eq_sq₀ dist_nonneg dist_nonneg]
  obtain ⟨ha, hb'⟩ := ray hbd hs hp hb he
  rw [Set.pair_comm] at hs
  obtain ⟨hc, hd'⟩ := ray hbd.symm hs hq hd hf
  rw [zrev B D A, zrev B D C] at hc hd'
  rw [zrev B D P] at hd'
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_im, Complex.conj_re,
    Complex.sub_re, Complex.sub_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
    zero_sub] at ha hb' hc hd'
  rw [cyclic hab had hcb hcd hbd hn, eq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  apply eliminate _ _ _ _ _ _ _ hl ha
  · intro e
    apply hc
    linear_combination e
  · linear_combination -hb'
  · linear_combination hd'

end Imo2004P5
