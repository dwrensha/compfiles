/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Geometry.Euclidean.Angle.Incenter
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2010, Problem 2

Let I be the incenter of ABC and let AI meet its circumcircle again at D.
E lies on arc BDC and F on side BC with ∠BAF = ∠CAE < ∠BAC / 2.
Let G be the midpoint of IF. Show that EI and DG meet on the circumcircle.

The angle condition is written with directed angles, as F and E lie
between the rays AB and AC. With that convention we can drop the arc
condition and allow F anywhere on line BC.
-/

namespace Imo2010P2

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

variable {A B C D E F G I X : Pt} {s : Sphere Pt}

lemma chord (hd : D ∈ s) :
    X ∈ s ↔ ‖X -ᵥ D‖^2 = 2 * ⟪X -ᵥ D, s.center -ᵥ D⟫ := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (Sphere.radius_nonneg_of_mem hd),
    dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right X s.center D, norm_sub_sq_real,
    ← dist_eq_norm_vsub V s.center D, dist_comm, mem_sphere.mp hd]
  constructor <;> intro h <;> linarith

/-- The radical axis BC of the circumcircle and the circle centered at D through I. -/
lemma radical (hb : B ∈ s) (hc : C ∈ s) (hd : D ∈ s)
    (h₁ : dist D B = dist D I) (h₂ : dist D C = dist D I) (hf : F ∈ line[ℝ, B, C]) :
    2 * ⟪F -ᵥ D, s.center -ᵥ D⟫ = ‖I -ᵥ D‖^2 := by
  have h {Y : Pt} (hy : Y ∈ s) (he : dist D Y = dist D I) :
      2 * ⟪Y -ᵥ D, s.center -ᵥ D⟫ = ‖I -ᵥ D‖^2 := by
    rw [← (chord hd).mp hy, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm Y D,
      dist_comm I D, he]
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hf
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B D,
    inner_add_left, real_inner_smul_left, inner_sub_left]
  linear_combination r * h hc h₂ + (1-r) * h hb h₁

section

variable [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

local notation "o" => Module.Oriented.positiveOrientation

/-- For the second intersection X on DG, the product DX · 2DG equals
DA · DI + DI². This transfers the angle at A to an angle at X. -/
lemma transfer (i f : V) {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (h : r * ‖i + f‖^2 = (k+1) * ‖i‖^2) :
    o.oangle (-(r • (i+f))) (i - r • (i+f)) = o.oangle (f - k • i) (-(k • i)) := by
  have e : o.kahler (-(r • (i+f))) (i - r • (i+f)) =
      (r : ℂ) * ((k : ℂ) * ‖i‖^2 - o.kahler f i) := by
    have e' := congrArg Complex.ofReal h
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow] at e'
    rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_sub, map_smul,
      o.kahler_apply_self, map_add, LinearMap.add_apply, o.kahler_apply_self,
      Complex.real_smul, Complex.real_smul, e']
    ring
  have e' : o.kahler (f - k • i) (-(k • i)) =
      (k : ℂ) * ((k : ℂ) * ‖i‖^2 - o.kahler f i) := by
    rw [map_neg, map_smul, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      o.kahler_apply_self, Complex.real_smul, Complex.real_smul]
    ring
  rw [Orientation.oangle, Orientation.oangle, e, e', Complex.arg_ofReal_mul hr _,
    Complex.arg_ofReal_mul hk _]

lemma intersection (ha : A ∈ s) (hd : D ∈ s) (hi : Sbtw ℝ A I D)
    (hf : 2 * ⟪F -ᵥ D, s.center -ᵥ D⟫ = ‖I -ᵥ D‖^2) :
    ∃ X : Pt, X ∈ s ∧ X ∈ line[ℝ, D, midpoint ℝ I F] ∧ ∡ D X I = ∡ F A D := by
  let k := dist A D / dist I D
  have hk : 0 < k := div_pos (dist_pos.mpr hi.left_ne_right) (dist_pos.mpr hi.ne_right)
  have hak : A -ᵥ D = k • (I -ᵥ D) := by
    have h := hi.symm.wbtw.sameRay_vsub_left.norm_smul_eq
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at h
    unfold k
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ (dist_ne_zero.mpr hi.ne_right)]
  have e := (chord hd).mp ha
  rw [hak, norm_smul_of_nonneg hk.le, real_inner_smul_left] at e
  have ei : 2 * ⟪I -ᵥ D, s.center -ᵥ D⟫ = k * ‖I -ᵥ D‖^2 := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination -e
  let u := (I -ᵥ D) + (F -ᵥ D)
  have eu : 2 * ⟪u, s.center -ᵥ D⟫ = (k+1) * ‖I -ᵥ D‖^2 := by
    unfold u
    rw [inner_add_left]
    linear_combination ei + hf
  have hpos : 0 < (k+1) * ‖I -ᵥ D‖^2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hi.ne_right)))
  have hn : u ≠ 0 := by
    intro h
    rw [← eu, h, inner_zero_left, mul_zero] at hpos
    exact lt_irrefl _ hpos
  let r := (k+1) * ‖I -ᵥ D‖^2 / ‖u‖^2
  have h₀ := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hr : 0 < r := div_pos hpos h₀
  have er : r * ‖u‖^2 = (k+1) * ‖I -ᵥ D‖^2 := div_mul_cancel₀ _ h₀.ne'
  refine ⟨r • u +ᵥ D, ?_, ?_, ?_⟩
  · rw [chord hd, vadd_vsub, norm_smul_of_nonneg hr.le, real_inner_smul_left]
    linear_combination r * er - r * eu
  · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨2*r, ?_⟩
    rw [AffineMap.lineMap_apply, midpoint_vsub, invOf_eq_inv]
    congr 1
    unfold u
    module
  · rw [oangle, oangle, ← neg_vsub_eq_vsub_rev (r • u +ᵥ D) D,
      ← vsub_sub_vsub_cancel_right I (r • u +ᵥ D) D, vadd_vsub,
      ← vsub_sub_vsub_cancel_right F A D, ← neg_vsub_eq_vsub_rev A D, hak]
    exact transfer _ _ hk hr er

end

snip end

problem imo2010_p2 [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
    (A B C D E F G I : Pt) (h : AffineIndependent ℝ ![A,B,C])
    (hi : I = (⟨_,h⟩ : Triangle ℝ Pt).incenter)
    (hd : D = (⟨_,h⟩ : Triangle ℝ Pt).southPole 0)
    (he : E ∈ (⟨_,h⟩ : Triangle ℝ Pt).circumsphere) (hae : A ≠ E)
    (hf : F ∈ line[ℝ, B, C]) (hang : ∡ B A F = ∡ E A C) (hlt : ∠ C A E < ∠ B A C / 2)
    (hg : G = midpoint ℝ I F) :
    ∃ X : Pt, X ∈ (⟨_,h⟩ : Triangle ℝ Pt).circumsphere ∧ X ∈ line[ℝ, E, I] ∧
      X ∈ line[ℝ, D, G] := by
  let t : Triangle ℝ Pt := ⟨_, h⟩
  have p₀ : t.points 0 = A := rfl
  have p₁ : t.points 1 = B := rfl
  have p₂ : t.points 2 = C := rfl
  change I = t.incenter at hi
  change D = t.southPole 0 at hd
  have ha : A ∈ t.circumsphere := t.mem_circumsphere 0
  have hb : B ∈ t.circumsphere := t.mem_circumsphere 1
  have hc : C ∈ t.circumsphere := t.mem_circumsphere 2
  have hd' : D ∈ t.circumsphere := by rw [hd]; exact t.southPole_mem_circumsphere 0
  have hi' : dist I t.circumsphere.center < t.circumsphere.radius := by
    rw [hi]
    exact t.dist_lt_of_mem_interior_of_strictConvexSpace t.incenter_mem_interior
      (fun i ↦ (mem_sphere.mp (t.mem_circumsphere i)).le)
  have hid : Sbtw ℝ A I D := by
    rw [hd]
    rw [hi] at hi' ⊢
    exact Sphere.sbtw_secondInter ha hi'
  have hei : E ≠ I := fun e ↦ hi'.ne (e ▸ mem_sphere.mp he)
  have hde : D ≠ E := by
    intro e
    have heq : ∠ C A I = ∠ C A B / 2 := by
      rw [hi]
      have h0 := t.angle_incenter_eq_angle_div_two (by decide : (0 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 1) (by decide)
      rw [p₀, p₁, p₂] at h0
      exact h0
    rw [← e, ← hid.angle_eq_right, angle_comm B A C, heq] at hlt
    exact hlt.false
  have hfa : F ≠ A := by
    intro e
    rw [e] at hf
    exact affineIndependent_iff_not_collinear_set.mp h (collinear_triple_of_mem_affineSpan_pair
      hf (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C))
  have hbis : ∡ B A D = ∡ D A C := by
    rw [← hid.oangle_eq_left, ← hid.oangle_eq_right, hi]
    have h0 := t.oangle_incenter_eq (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide)
    rw [p₀, p₁, p₂] at h0
    exact h0
  have hab : A ≠ B := h.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hac : A ≠ C := h.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have had := hid.left_ne_right
  have hang' : ∡ F A D = ∡ D A E := by
    rw [← oangle_add hab.symm hfa had.symm,
      ← oangle_add had.symm hae.symm hac.symm, hang, add_comm] at hbis
    exact add_right_cancel hbis
  have hdB : dist D B = dist D I := by
    rw [hd, hi]
    exact t.dist_southPole_point_eq_dist_southPole_incenter (by decide : (0 : Fin 3) ≠ 1)
  have hdC : dist D C = dist D I := by
    rw [hd, hi]
    exact t.dist_southPole_point_eq_dist_southPole_incenter (by decide : (0 : Fin 3) ≠ 2)
  obtain ⟨X,hx,hx',ex⟩ := intersection ha hd' hid (radical hb hc hd' hdB hdC hf)
  rw [hang'] at ex
  refine ⟨X, hx, ?_, hg.symm ▸ hx'⟩
  have hn : ¬Collinear ℝ ({D,X,I} : Set Pt) := by
    rw [← oangle_eq_zero_or_eq_pi_iff_collinear, ex, oangle_eq_zero_or_eq_pi_iff_collinear]
    exact affineIndependent_iff_not_collinear_set.mp
      (t.circumsphere.cospherical.affineIndependent_of_mem_of_ne hd' ha he had.symm hde hae)
  have hxd := (ne₁₂_of_not_collinear hn).symm
  have hxi := ne₂₃_of_not_collinear hn
  rcases eq_or_ne X E with rfl|hxe
  · exact left_mem_affineSpan_pair ..
  have hangle := Sphere.two_zsmul_oangle_eq hd' hx ha he hxd hxe had hae
  rw [← ex, ← sub_eq_zero, ← smul_sub, oangle_sub_left hxd.symm hxi.symm hxe.symm,
    Real.Angle.two_zsmul_eq_zero_iff, oangle_eq_zero_or_eq_pi_iff_collinear] at hangle
  exact hangle.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hei

end Imo2010P2
