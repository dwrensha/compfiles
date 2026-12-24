/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2014, Problem 3

In a convex quadrilateral ABCD with right angles at B and D, let H be
the foot of the perpendicular from A to BD. Points S and T on AB and AD
respectively satisfy ∠CHS − ∠CSB = ∠THC − ∠DTC = 90°, with H inside
triangle SCT. Show that BD is tangent to the circumcircle of TSH.
-/

namespace Imo2014P3

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

snip begin

/- Based on https://eulersolve.org/imo/2014/3/. Use H as the origin
and the vector from H to A as the first vector of a scaled orthogonal frame. -/

variable (o : Orientation ℝ V (Fin 2)) (x : V)

noncomputable def vec (a b : ℝ) := a • x + b • o.rightAngleRotation x

lemma dot (a b c d : ℝ) :
    ⟪vec o x a b, vec o x c d⟫ = (a*c + b*d) * ‖x‖^2 := by
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [
    o.inner_comp_rightAngleRotation,
    o.inner_rightAngleRotation_left,
    o.inner_rightAngleRotation_right, o.areaForm_apply_self, real_inner_self_eq_norm_sq]
  ring

lemma det (a b c d : ℝ) :
    o.areaForm (vec o x a b) (vec o x c d) = (a*d - b*c) * ‖x‖^2 := by
  simp only [vec, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    o.areaForm_comp_rightAngleRotation, o.areaForm_rightAngleRotation_left,
    o.areaForm_rightAngleRotation_right, o.areaForm_apply_self, real_inner_self_eq_norm_sq,
    smul_eq_mul]
  ring

lemma diff (a b c d : ℝ) :
    vec o x a b - vec o x c d = vec o x (a-c) (b-d) := by unfold vec; module

lemma coords (hx : x ≠ 0) (y : V) :
    y = vec o x (⟪x,y⟫/‖x‖^2) (o.areaForm x y/‖x‖^2) := by
  apply ext_inner_right ℝ
  intro z
  rw [vec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    o.inner_rightAngleRotation_left]
  have := norm_ne_zero_iff.mpr hx
  field_simp
  linear_combination -o.inner_mul_inner_add_areaForm_mul_areaForm x y z

lemma sin_area (u v : V) :
    |o.areaForm u v| = Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) := by
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (InnerProductGeometry.sin_angle_nonneg _ _)
    (by positivity))).mp
  rw [sq_abs, eq_sub_of_add_eq' (o.inner_sq_add_areaForm_sq u v),
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  linear_combination -(‖u‖ * ‖v‖)^2 *
    Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)

lemma angles (u v a b : V)
    (h : InnerProductGeometry.angle u v - InnerProductGeometry.angle a b = π/2) :
    ⟪u,v⟫ * ⟪a,b⟫ + |o.areaForm u v| * |o.areaForm a b| = 0 := by
  have he := congrArg Real.cos h
  rw [Real.cos_sub, Real.cos_pi_div_two] at he
  rw [sin_area, sin_area, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  linear_combination ‖u‖ * ‖v‖ * ‖a‖ * ‖b‖ * he

lemma corner {H S C B : Pt} {b d u : ℝ} (hx : x ≠ 0)
    (hB : B -ᵥ H = vec o x 0 b) (hS : S -ᵥ H = vec o x (1-u) (b*u))
    (hC : C -ᵥ H = vec o x (-b*d) (b-d)) (hu : u < 1)
    (hsign : 0 ≤ d*((1-u)*(b-d) - b*u*(-b*d))) (h : ∠ S H C - ∠ B S C = π/2) :
    b^2*u^2 - (b^2+d^2+b^2*d^2)*u + d^2 = 0 := by
  have e := angles o _ _ _ _ (show InnerProductGeometry.angle (S -ᵥ H) (C -ᵥ H) -
      InnerProductGeometry.angle (B -ᵥ S) (C -ᵥ S) = π/2 from h)
  rw [← vsub_sub_vsub_cancel_right B S H, ← vsub_sub_vsub_cancel_right C S H,
    hB, hC, hS, diff, diff, dot, dot, det, det, ← abs_mul] at e
  have hs : 0 ≤ ((1-u)*(b-d)-b*u*(-b*d))*‖x‖^2 *
      (((0-(1-u))*(b-d-b*u) - (b-b*u)*(-b*d-(1-u))) * ‖x‖^2) := by
    convert mul_nonneg (mul_nonneg hsign (sub_nonneg.mpr hu.le))
      (show 0 ≤ (1+b^2)*(‖x‖^2)^2 by positivity) using 1
    ring
  rw [abs_of_nonneg hs] at e
  have hp : 0 < (1-u)*(1+b^2)*(‖x‖^2)^2 := by
    have := sub_pos.mpr hu
    positivity
  apply mul_left_cancel₀ hp.ne'
  linear_combination -e

lemma sign {a c b d u v w : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hbd : 0 < b*d) (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1)
    (h₁ : a*(1-u) + c*(-b*d) + w*(1-v) = 0)
    (h₂ : a*(b*u) + c*(b-d) + w*(-d*v) = 0) :
    0 ≤ d*((1-u)*(b-d) - b*u*(-b*d)) := by
  have h : 0 ≤ w*(b*d*u*(1-v)+d^2*v*(1-u)) :=
    mul_nonneg hw.le (add_nonneg
      (mul_nonneg (mul_nonneg hbd.le hu.1) (sub_nonneg.mpr hv.2.le))
      (mul_nonneg (mul_nonneg (sq_nonneg d) hv.1) (sub_nonneg.mpr hu.2.le)))
  apply nonneg_of_mul_nonneg_right _ hc
  linear_combination h - d*(1-u)*h₂ + d*b*u*h₁

lemma algebra {b d u v : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) (hv : v ∈ Set.Ico (0:ℝ) 1)
    (hd : d ≠ 0) (h₁ : b^2*u^2 - (b^2+d^2+b^2*d^2)*u + d^2 = 0)
    (h₂ : (-d)^2*v^2 - ((-d)^2+(-b)^2+(-d)^2*(-b)^2)*v + (-b)^2 = 0) :
    b^2*u = (1-u)*(1-v) ∧ d^2*v = (1-u)*(1-v) := by
  have h : b^2*u = d^2*v := by
    have hlt : u*v < 1 := (mul_le_of_le_one_right hu.1 hv.2.le).trans_lt hu.2
    apply mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne)
    linear_combination v*h₁ - u*h₂
  have he : b^2*u = (1-u)*(1-v) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination -h₁ + (u-1)*h
  exact ⟨he,h.symm.trans he⟩

variable {A B C D H S T : Pt}

lemma right {b d : ℝ} (hx : x ≠ 0) (hA : A -ᵥ H = x)
    (hB : B -ᵥ H = vec o x 0 b) (hD : D -ᵥ H = vec o x 0 (-d)) (hBD : B ≠ D)
    (hab : ∠ A B C = π/2) (had : ∠ C D A = π/2) :
    C -ᵥ H = vec o x (-b*d) (b-d) := by
  have hn : b + d ≠ 0 := by
    intro h
    apply hBD
    exact vsub_left_cancel (hB.trans (by rw [hD,eq_neg_of_add_eq_zero_left h]))
  have ha : A -ᵥ H = vec o x 1 0 := by simp [hA,vec]
  obtain ⟨c,e,hc⟩ : ∃ c e, C -ᵥ H = vec o x c e := ⟨_,_,coords o x hx _⟩
  have f (P : Pt) (b : ℝ) (hp : P -ᵥ H = vec o x 0 b) (h : ∠ A P C = π/2) :
      c - b*(e-b) = 0 := by
    have z := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two
      (A -ᵥ P) (C -ᵥ P)).mpr h
    rw [← vsub_sub_vsub_cancel_right A P H, ← vsub_sub_vsub_cancel_right C P H,
      ha,hc,hp,diff,diff,dot] at z
    have hz := (mul_eq_zero.mp z).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    linear_combination hz
  have hr := f B b hB hab
  have hl := f D (-d) hD ((angle_comm A D C).trans had)
  have he : e = b-d := by
    apply mul_left_cancel₀ hn
    linear_combination hl - hr
  rw [he] at hr hc
  rw [hc, show c = -b*d by linear_combination hr]

lemma side {b : ℝ} (hA : A -ᵥ H = x) (hB : B -ᵥ H = vec o x 0 b)
    (hS : Wbtw ℝ A S B) (hs : S ≠ B) :
    ∃ u ∈ Set.Ico (0:ℝ) 1, S -ᵥ H = vec o x (1-u) (b*u) := by
  obtain ⟨u,hu,rfl⟩ := hS
  refine ⟨u, ⟨hu.1,lt_of_le_of_ne hu.2 (by rintro rfl; simp at hs)⟩, ?_⟩
  rw [← vsub_add_vsub_cancel _ A H, AffineMap.lineMap_vsub_left,
    ← vsub_sub_vsub_cancel_right B A H,hA,hB]
  unfold vec
  module

lemma weights {b d u v : ℝ} (hx : x ≠ 0) (hS : S -ᵥ H = vec o x (1-u) (b*u))
    (hC : C -ᵥ H = vec o x (-b*d) (b-d)) (hT : T -ᵥ H = vec o x (1-v) (-d*v))
    {h : AffineIndependent ℝ ![S,C,T]} (hH : H ∈ (⟨_,h⟩ : Triangle ℝ Pt).interior) :
    ∃ a c w : ℝ, 0 < a ∧ 0 < c ∧ 0 < w ∧
      a*(1-u) + c*(-b*d) + w*(1-v) = 0 ∧ a*(b*u) + c*(b-d) + w*(-d*v) = 0 := by
  obtain ⟨f,hf,hf',he⟩ := hH
  refine ⟨f 0,f 1,f 2,(hf' 0).1,(hf' 1).1,(hf' 2).1,?_⟩
  have h₀ : f 0 • (S -ᵥ H) + f 1 • (C -ᵥ H) + f 2 • (T -ᵥ H) = (0:V) := by
    have e := congrArg (fun P ↦ P -ᵥ H) he
    simp only [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hf H,
      vadd_vsub, Finset.weightedVSubOfPoint_apply,vsub_self] at e
    rw [Fin.sum_univ_three] at e
    exact e
  rw [hS,hC,hT] at h₀
  have h₁ := congrArg (fun y ↦ ⟪vec o x 1 0,y⟫) h₀
  have h₂ := congrArg (fun y ↦ ⟪vec o x 0 1,y⟫) h₀
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,dot] at h₁ h₂
  constructor <;> apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  · linear_combination h₁
  · linear_combination h₂

lemma radius {b u v : ℝ} (hS : S -ᵥ H = vec o x (1-u) (b*u))
    (h : b^2*u = (1-u)*(1-v)) :
    dist S (((1-u*v)/2) • x +ᵥ H) = dist H (((1-u*v)/2) • x +ᵥ H) := by
  let O := ((1-u*v)/2) • x +ᵥ H
  have hO : O -ᵥ H = vec o x ((1-u*v)/2) 0 := by simp [O,vec]
  change dist S O = dist H O
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_comm H O, dist_eq_norm_vsub V, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right S O H,
    hS,hO,diff,← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,dot,dot]
  linear_combination u*‖x‖^2*h

snip end

problem imo2014_p3 (A B C D H S T : Pt)
    (ha : A ∉ line[ℝ,B,D]) (hbd : B ≠ D)
    (hb : ∠ A B C = π/2) (hd : ∠ C D A = π/2)
    (hp : (orthogonalProjection line[ℝ,B,D] A : Pt) = H)
    (hs : Wbtw ℝ A S B) (ht : Wbtw ℝ A T D) (hsb : S ≠ B) (htd : T ≠ D)
    (h : AffineIndependent ℝ ![S,C,T]) (hi : H ∈ (⟨_,h⟩ : Triangle ℝ Pt).interior)
    (h₁ : ∠ C H S - ∠ C S B = π/2) (h₂ : ∠ T H C - ∠ D T C = π/2)
    (h' : AffineIndependent ℝ ![T,S,H]) :
    (⟨_,h'⟩ : Triangle ℝ Pt).circumsphere.IsTangentAt H line[ℝ,B,D] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  let x := A -ᵥ H
  obtain ⟨hm,ho⟩ := coe_orthogonalProjection_eq_iff_mem.mp hp
  have hx : x ≠ 0 := vsub_ne_zero.mpr (fun e ↦ ha (e.symm ▸ hm))
  have hor (P : Pt) (hP : P ∈ line[ℝ,B,D]) : ⟪x,P -ᵥ H⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp ho _ (AffineSubspace.vsub_mem_direction hP hm)
  have onLine (P : Pt) (hP : P ∈ line[ℝ,B,D]) : ∃ b, P -ᵥ H = vec o x 0 b := by
    have e := coords o x hx (P -ᵥ H)
    rw [hor P hP, zero_div] at e
    exact ⟨_,e⟩
  obtain ⟨b,hB⟩ := onLine B (left_mem_affineSpan_pair _ _ _)
  obtain ⟨d',hD'⟩ := onLine D (right_mem_affineSpan_pair _ _ _)
  let d := -d'
  have hD : D -ᵥ H = vec o x 0 (-d) := by simpa [d] using hD'
  have hC := right o x hx (show A -ᵥ H = x from rfl) hB hD hbd hb hd
  obtain ⟨u,hu,hS⟩ := side o x rfl hB hs hsb
  obtain ⟨v,hv,hT⟩ := side o x rfl hD ht htd
  obtain ⟨a,c,w,ha,hc,hw,he,hf⟩ := weights o x hx hS hC hT hi
  have hpos : 0 < b*d := by
    apply pos_of_mul_pos_right _ hc.le
    have h := add_pos (mul_pos ha (sub_pos.mpr hu.2)) (mul_pos hw (sub_pos.mpr hv.2))
    linarith
  have hsig := sign hc hw hpos hu hv he hf
  have hsig' := sign (a := w) (b := -d) (d := -b) hc ha (by nlinarith) hv hu
    (by linear_combination he) (by linear_combination hf)
  rw [angle_comm C H S, angle_comm C S B] at h₁
  have hu' := corner o x hx hB hS hC hu.2 hsig h₁
  have hv' := corner o x (d := -b) hx hD hT (by rw [hC]; congr 1 <;> ring) hv.2 hsig' h₂
  obtain ⟨e,f⟩ := algebra hu hv (right_ne_zero_of_mul hpos.ne') hu' hv'
  let O := ((1-u*v)/2) • x +ᵥ H
  let t : Triangle ℝ Pt := ⟨_,h'⟩
  have hO : O = t.circumcenter := by
    apply t.eq_circumcenter_of_dist_eq (r := dist H O)
    · rw [t.affineSpan_eq_top Fact.out]; trivial
    · intro i
      fin_cases i
      · change dist T O = _
        unfold O
        rw [mul_comm u v]
        exact radius o x hT (by rw [neg_sq, f, mul_comm])
      · exact radius o x hS e
      · rfl
  refine ⟨t.mem_circumsphere 2, hm, ?_⟩
  intro P hP
  rw [Sphere.mem_orthRadius_iff_inner_left]
  change ⟪P -ᵥ H, H -ᵥ t.circumcenter⟫ = 0
  rw [← hO, ← neg_vsub_eq_vsub_rev O H, show O -ᵥ H = ((1-u*v)/2) • x by simp [O],
    inner_neg_right, real_inner_smul_right, real_inner_comm, hor P hP, mul_zero,neg_zero]

end Imo2014P3
