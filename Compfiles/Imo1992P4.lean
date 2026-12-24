/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.Incenter
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1992, Problem 4

Let L be a tangent line to a circle C and M a fixed point on L.
Find all P for which C is the incircle of a triangle PQR with Q and R
on L and M the midpoint of QR.
-/

namespace Imo1992P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- The open ray from the antipode of T in direction MO. -/
determine solution {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace Pt] [NormedAddTorsor V Pt] (T M O : Pt) : Set Pt :=
  {P | ∃ t : ℝ, 0 < t ∧ P -ᵥ T = (2 : ℝ) • (O -ᵥ T) + t • (O -ᵥ M)}

snip begin

-- Coordinates along the tangent, as in https://eulersolve.org/imo/1992/4/.
-- We use the barycentric coordinates of the incenter in both directions.

lemma center {P Q R T O : Pt} (h : AffineIndependent ℝ ![P, Q, R]) :
    (⟨_, h⟩ : Triangle ℝ Pt).incenter = O ↔
      dist Q R • (P -ᵥ T) + dist P R • (Q -ᵥ T) + dist P Q • (R -ᵥ T) =
        (dist Q R + dist P R + dist P Q) • (O -ᵥ T) := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  have hf : ∀ i : Fin 3, (t.faceOpposite i).volume =
      dist (t.points (i.succAbove 0)) (t.points (i.succAbove 1)) := fun i ↦ by
    rw [Simplex.volume_eq_dist, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h0 : (t.faceOpposite 0).volume = dist Q R := hf 0
  have h1 : (t.faceOpposite 1).volume = dist P R := hf 1
  have h2 : (t.faceOpposite 2).volume = dist P Q := hf 2
  have hsum : ∑ i, (t.faceOpposite i).volume = dist Q R + dist P R + dist P Q :=
    (Fin.sum_univ_three _).trans (by rw [h0, h1, h2])
  have hp := dist_pos.mpr (show Q ≠ R from h.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hn : dist Q R + dist P R + dist P Q ≠ 0 := by positivity
  change t.incenter = O ↔ _
  rw [← (vsub_left_injective T).eq_iff, Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      t.excenterExists_empty.sum_excenterWeights_eq_one T, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Simplex.excenterWeights_eq_excenterWeightsFace_div,
    Simplex.excenterWeightsFace_empty, hsum, h0, h1, h2, div_eq_inv_mul, mul_smul,
    ← smul_add, inv_smul_eq_iff₀ hn]
  rfl

lemma circle {P Q R : Pt} {Γ : Sphere Pt} (h : AffineIndependent ℝ ![P, Q, R])
    (ht : Γ.IsTangent line[ℝ, Q, R]) (hi : (⟨_, h⟩ : Triangle ℝ Pt).incenter = Γ.center) :
    (⟨_, h⟩ : Triangle ℝ Pt).insphere = Γ := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  have hl : Set.range (t.faceOpposite 0).points = {Q, R} := by
    ext X
    rw [Set.mem_range, Fin.exists_fin_two, Simplex.faceOpposite_point_eq_point_succAbove,
      Simplex.faceOpposite_point_eq_point_succAbove, Set.mem_insert_iff, Set.mem_singleton_iff]
    change (Q = X ∨ R = X) ↔ X = Q ∨ X = R
    exact or_congr eq_comm eq_comm
  have hr := (t.isTangentAt_insphere_touchpoint 0).isTangent.infDist_eq_radius
  rw [hl, Simplex.insphere_center, show t.incenter = Γ.center from hi,
    ht.infDist_eq_radius] at hr
  exact Sphere.ext hi hr.symm

lemma length {X Y T : Pt} {u v : V} {x y z : ℝ}
    (hu : ‖u‖ = 1) (hv : ⟪u, v⟫ = 0)
    (hx : X -ᵥ T = x • u + z • v) (hy : Y -ᵥ T = y • u) :
    dist X Y ^ 2 = (x - y)^2 + z^2 * ‖v‖^2 := by
  rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right X Y T, hx, hy,
    add_sub_right_comm, ← sub_smul, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, hv, norm_smul, norm_smul, hu, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, sq_abs, mul_pow, sq_abs]
  ring

lemma solve {q r s x a b l : ℝ} (hl : l ≠ 0) (hs : 1 < s)
    (hs' : s*l = a+b) (hx : x*l = b*q+a*r) (hl' : l^2 = (q-r)^2)
    (he : a^2-b^2 = (x+q)^2-(x+r)^2) :
    x = (s-1)*((q+r)/2) := by
  have h₁ : l*(2*x-s*(q+r)) = (a-b)*(r-q) := by
    linear_combination 2 * hx - (q+r) * hs'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hl)
    (show 2*(s+1) ≠ 0 by linarith))
  linear_combination s*l * h₁ + (a-b)*(r-q)*hs' + (r-q)*he + (2*x+q+r)*hl'

lemma coord {T U X : Pt} (hne : U ≠ T) (hx : X ∈ line[ℝ, T, U]) :
    ∃ x : ℝ, X -ᵥ T = x • ((dist U T)⁻¹ • (U -ᵥ T)) := by
  have h : (X -ᵥ T) +ᵥ T ∈ line[ℝ, T, U] := by rwa [vsub_vadd]
  obtain ⟨r,hr⟩ := vadd_left_mem_affineSpan_pair.mp h
  exact ⟨r * dist U T, by rw [smul_smul, mul_inv_cancel_right₀ (dist_ne_zero.mpr hne),hr]⟩

lemma mid {T Q R : Pt} {u : V} {q r : ℝ} (hq : Q -ᵥ T = q • u) (hr : R -ᵥ T = r • u) :
    midpoint ℝ Q R -ᵥ T = ((q+r)/2) • u := by
  rw [← vsub_add_vsub_cancel (midpoint ℝ Q R) Q T, midpoint_vsub_left,
    ← vsub_sub_vsub_cancel_right R Q T, hq, hr, invOf_eq_inv]
  module

lemma forward {P Q R T U : Pt} {Γ : Sphere Pt} (hne : U ≠ T)
    (hu : ‖(dist U T)⁻¹ • (U -ᵥ T)‖ = 1)
    (hv : ⟪(dist U T)⁻¹ • (U -ᵥ T), Γ.center -ᵥ T⟫ = 0)
    (hq : Q ∈ line[ℝ,T,U]) (hr : R ∈ line[ℝ,T,U]) (h : AffineIndependent ℝ ![P,Q,R])
    (he : (⟨_,h⟩ : Triangle ℝ Pt).insphere = Γ) :
    P ∈ solution T (midpoint ℝ Q R) Γ.center := by
  obtain ⟨q,hq⟩ := coord hne hq
  obtain ⟨r,hr⟩ := coord hne hr
  let u := (dist U T)⁻¹ • (U -ᵥ T)
  let v := Γ.center -ᵥ T
  let l := dist Q R
  let a := dist P Q
  let b := dist P R
  let s := (a+b)/l
  let x := (b*q + a*r)/l
  have hl : 0 < l := dist_pos.mpr (h.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hs : 1 < s := by
    rw [show s = (a+b) / l from rfl, lt_div_iff₀ hl, one_mul, show a = dist Q P from dist_comm ..,
      dist_lt_dist_add_dist_iff]
    intro h'
    exact affineIndependent_iff_not_collinear_set.mp h (by
      rw [Set.insert_comm P Q]; exact h'.collinear)
  have hs' : s*l = a+b := div_mul_cancel₀ _ hl.ne'
  have hx : x*l = b*q+a*r := div_mul_cancel₀ _ hl.ne'
  have h₁ := (center (T := T) h).mp (show (⟨_,h⟩ : Triangle ℝ Pt).incenter = Γ.center by
    rw [← he]; rfl)
  rw [hq, hr] at h₁
  have hp : P -ᵥ T = (-x) • u + (1+s) • v := by
    apply smul_right_injective V hl.ne'
    dsimp only
    change l • (P -ᵥ T) + b • (q • u) + a • (r • u) = (l + b + a) • v at h₁
    rw [smul_add, smul_smul l (-x), smul_smul l (1+s), mul_neg, mul_comm l x, hx,
      mul_add l 1, mul_comm l s, hs']
    linear_combination (norm := module) h₁
  have ha := length hu hv hp hq
  have hb := length hu hv hp hr
  have h₃ : l^2 = (q-r)^2 := by
    rw [show l = dist Q R from rfl, dist_eq_norm_vsub V,
      ← vsub_sub_vsub_cancel_right Q R T, hq, hr, ← sub_smul, norm_smul, hu, mul_one,
      Real.norm_eq_abs, sq_abs]
  have h₄ : a^2-b^2 = (x+q)^2-(x+r)^2 := by
    unfold a b
    linear_combination ha - hb
  have h₅ := solve hl.ne' hs hs' hx h₃ h₄
  refine ⟨s-1, sub_pos.mpr hs, ?_⟩
  rw [hp, h₅, ← vsub_sub_vsub_cancel_right Γ.center (midpoint ℝ Q R) T, mid hq hr]
  unfold u v
  module

snip end

problem imo1992_p4 [Fact (finrank ℝ V = 2)] (T U M : Pt) (Γ : Sphere Pt)
    (hne : U ≠ T) (hΓ : 0 < Γ.radius) (ht : Γ.IsTangentAt T line[ℝ, T, U])
    (hm : M ∈ line[ℝ, T, U]) :
    {P : Pt | ∃ Q R : Pt, Q ∈ line[ℝ, T, U] ∧ R ∈ line[ℝ, T, U] ∧ M = midpoint ℝ Q R ∧
      ∃ h : AffineIndependent ℝ ![P,Q,R], (⟨_, h⟩ : Triangle ℝ Pt).insphere = Γ} =
    solution T M Γ.center := by
  let u := (dist U T)⁻¹ • (U -ᵥ T)
  let v := Γ.center -ᵥ T
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, ← dist_eq_norm_vsub, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (dist_pos.mpr hne)), inv_mul_cancel₀ (dist_ne_zero.mpr hne)]
  have hv : ⟪u, v⟫ = 0 := by
    unfold u v
    rw [real_inner_smul_left, ← neg_vsub_eq_vsub_rev T Γ.center, inner_neg_right,
      ht.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ T U), neg_zero, mul_zero]
  ext P
  constructor
  · rintro ⟨Q,R,hq,hr,rfl,h,he⟩
    exact forward hne hu hv hq hr h he
  rintro ⟨t,ht',he⟩
  obtain ⟨m,hm'⟩ := coord hne hm
  have hp : P -ᵥ T = (-t*m) • u + (2+t) • v := by
    rw [he, ← vsub_sub_vsub_cancel_right Γ.center M T, hm']
    unfold u v
    module
  have hv' : 0 < ‖v‖ := by
    unfold v
    rw [← dist_eq_norm_vsub, mem_sphere'.mp ht.mem_sphere]
    exact hΓ
  -- Choose d so that the two lateral sides have lengths (1+t)d ∓ m.
  let d := Real.sqrt (m^2 + (2+t)/t * ‖v‖^2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d^2 = m^2 + (2+t)/t * ‖v‖^2 := Real.sq_sqrt (by positivity)
  have hd'' : t * d^2 = t * m^2 + (2+t) * ‖v‖^2 := by rw [hd']; field_simp
  have hl : |m| < (1+t)*d := by
    have h : m^2 < d^2 := by rw [hd']; exact lt_add_of_pos_right _ (by positivity)
    exact lt_trans (by simpa [sq_lt_sq, abs_of_pos hd] using h : |m| < d)
      (by nlinarith)
  let Q := (m-d) • u +ᵥ T
  let R := (m+d) • u +ᵥ T
  have hq : Q -ᵥ T = (m-d) • u := vadd_vsub ..
  have hr : R -ᵥ T = (m+d) • u := vadd_vsub ..
  have hQ : Q ∈ line[ℝ,T,U] := vadd_left_mem_affineSpan_pair.mpr
    ⟨(m-d) * (dist U T)⁻¹, by rw [mul_smul]⟩
  have hR : R ∈ line[ℝ,T,U] := vadd_left_mem_affineSpan_pair.mpr
    ⟨(m+d) * (dist U T)⁻¹, by rw [mul_smul]⟩
  have hQR : dist Q R = 2*d := by
    rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right Q R T, hq, hr, ← sub_smul,
      norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hne' : Q ≠ R := dist_pos.mp (by rw [hQR]; positivity)
  have hl' := affineSpan_pair_eq_of_mem_of_mem_of_ne hQ hR hne'
  have h : AffineIndependent ℝ ![P,Q,R] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hc
    have hP := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
      (show P ∈ ({P,Q,R} : Set Pt) by simp) hne'
    rw [hl'] at hP
    obtain ⟨p,hp'⟩ := coord hne hP
    have h₁ : ⟪P -ᵥ T, v⟫ = 0 := by rw [hp', real_inner_smul_left, hv, mul_zero]
    change P -ᵥ T = p • u at hp'
    rw [hp, inner_add_left, real_inner_smul_left, hv, real_inner_smul_left, mul_zero, zero_add,
      real_inner_self_eq_norm_sq] at h₁
    exact (show 0 < (2+t)*‖v‖^2 by positivity).ne' h₁
  refine ⟨Q,R,hQ,hR,?_,h,circle h (by rw [hl']; exact ht.isTangent) ?_⟩
  · apply vsub_left_injective T
    dsimp only
    rw [hm', mid hq hr, show (m-d+(m+d))/2 = m by ring]
  have ha : dist P Q = (1+t)*d-m := by
    apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr ((le_abs_self _).trans hl.le))).mp
    rw [length hu hv hp hq]
    linear_combination -(2+t) * hd''
  have hb : dist P R = (1+t)*d+m := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith [neg_le_abs m])).mp
    rw [length hu hv hp hr]
    linear_combination -(2+t) * hd''
  rw [center (T := T) h, hp, hq, hr, ha, hb, hQR]
  unfold v
  module

end Imo1992P4
