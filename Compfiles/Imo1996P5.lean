/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1996, Problem 5

A convex hexagon ABCDEF has AB ∥ DE, BC ∥ EF and CD ∥ FA.
The circumradii of FAB, BCD, DEF are Rₐ, R꜀, Rₑ respectively.
Prove that their sum is at least half the perimeter.
-/

namespace Imo1996P5

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

/-- Each oriented side has all four remaining vertices strictly on its left. -/
def ConvexHexagon (o : Orientation ℝ V (Fin 2)) (p : Polygon Pt 6) : Prop :=
  ∀ i j : Fin 6, j ≠ i → j ≠ i+1 →
    0 < o.areaForm (p (i+1) -ᵥ p i) (p j -ᵥ p i)

snip begin

-- The projection estimates follow https://eulersolve.org/imo/1996/5/.
-- We use closure to symmetrize the resulting sum directly.

open NormedSpace

variable (o : Orientation ℝ V (Fin 2))

noncomputable def side (A B : Pt) : V := normalize (B -ᵥ A)

lemma opposite {A B D E : Pt} (h : line[ℝ, A, B] ∥ line[ℝ, D, E])
    (hd : 0 < o.areaForm (B -ᵥ A) (D -ᵥ A)) (ha : 0 < o.areaForm (E -ᵥ D) (A -ᵥ D)) :
    side E D = side A B := by
  obtain ⟨r, hr⟩ := AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul'.mp h
  rw [Units.smul_def] at hr
  rw [← hr, map_smul, LinearMap.smul_apply, ← neg_vsub_eq_vsub_rev D A, map_neg,
    smul_eq_mul, mul_neg] at ha
  have hneg : (r : ℝ) < 0 := neg_pos.mp (by
    have : 0 < -(r : ℝ) * o.areaForm (B -ᵥ A) (D -ᵥ A) := by rw [neg_mul]; exact ha
    exact pos_of_mul_pos_left this hd.le)
  unfold side
  rw [← neg_vsub_eq_vsub_rev E D, ← hr, normalize_neg, normalize_smul_of_neg hneg, neg_neg]

lemma positive {A B F : Pt} (hp : 0 < o.areaForm (B -ᵥ A) (F -ᵥ A)) :
    0 < o.areaForm (side A B) (side A F) := by
  have hb : B -ᵥ A ≠ 0 := fun h ↦ by rw [h, map_zero, LinearMap.zero_apply] at hp; exact lt_irrefl _ hp
  have hf : F -ᵥ A ≠ 0 := fun h ↦ by rw [h, map_zero] at hp; exact lt_irrefl _ hp
  unfold side NormedSpace.normalize
  rw [map_smul o.areaForm, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hb))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hf)) hp)

/-- Project FB perpendicular to the third direction z and apply the sine rule at A. -/
lemma bound {F A B : Pt} (ht : AffineIndependent ℝ ![F, A, B])
    {x y z : V} (hx : side A B = x) (hy : side A F = y) (hz : ‖z‖ = 1)
    (hp : 0 < o.areaForm x y) :
    dist A B * o.areaForm z x + dist F A * o.areaForm y z ≤
      2 * (⟨_, ht⟩ : Triangle ℝ Pt).circumradius * o.areaForm x y := by
  have hn : ‖x‖ = 1 := by
    rw [← hx]
    exact norm_normalize (vsub_ne_zero.mpr (ht.injective.ne (by decide : (2 : Fin 3) ≠ 1)))
  have hm : ‖y‖ = 1 := by
    rw [← hy]
    exact norm_normalize (vsub_ne_zero.mpr (ht.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
  have ha : Real.sin (∠ F A B) = o.areaForm x y := by
    rw [angle_comm, angle, ← InnerProductGeometry.angle_normalize_left,
      ← InnerProductGeometry.angle_normalize_right]
    change Real.sin (InnerProductGeometry.angle (side A B) (side A F)) = _
    rw [hx, hy]
    apply (sq_eq_sq₀ (InnerProductGeometry.sin_angle_nonneg x y) hp.le).mp
    have h := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle x y)
    have h' := o.inner_sq_add_areaForm_sq x y
    rw [InnerProductGeometry.cos_angle, hn, hm, mul_one, div_one] at h
    rw [hn, hm] at h'
    linarith
  let T : Triangle ℝ Pt := ⟨_, ht⟩
  have hs : dist F B / Real.sin (∠ F A B) = 2 * T.circumradius :=
    T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
  rw [ha, div_eq_iff hp.ne'] at hs
  have h₁ : dist A B • x = B -ᵥ A := by
    rw [dist_comm, dist_eq_norm_vsub V, ← hx]
    exact norm_smul_normalize _
  have h₂ : dist F A • y = F -ᵥ A := by
    rw [dist_eq_norm_vsub V, ← hy]
    exact norm_smul_normalize _
  have h := o.areaForm_le z (B -ᵥ F)
  rw [hz, one_mul, ← dist_eq_norm_vsub, dist_comm, hs, ← vsub_sub_vsub_cancel_right B F A,
    ← h₁, ← h₂, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    o.areaForm_swap z y, mul_neg, sub_neg_eq_add] at h
  exact h

/-- Closure, projected onto two normals, cancels the antisymmetric part of
the three bounds. Clearing denominators leaves a sum of three squares. -/
lemma estimate {a b c d e f X Y Z ra rc re : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (h₁ : (a-d)*Z = (e-b)*X) (h₂ : (a-d)*Y = (c-f)*X)
    (hu : 0 ≤ a+d) (hv : 0 ≤ c+f) (hw : 0 ≤ e+b)
    (ha : a*Y + f*X ≤ 2*ra*Z) (hc : c*Z + b*Y ≤ 2*rc*X)
    (he : e*X + d*Z ≤ 2*re*Y) :
    (a+b+c+d+e+f)/2 ≤ ra+rc+re := by
  have cancel : (a-d)*X*(Y^2-Z^2) + (c-f)*Y*(Z^2-X^2) + (e-b)*Z*(X^2-Y^2) = 0 := by
    apply mul_left_cancel₀ hx.ne'
    linear_combination -Z*(X^2-Y^2)*h₁ - Y*(Z^2-X^2)*h₂
  apply le_of_mul_le_mul_left _ (show 0 < 4*X*Y*Z by positivity)
  linear_combination 2*X*Y*ha + 2*Y*Z*hc + 2*X*Z*he - cancel +
    mul_nonneg (mul_nonneg hu hx.le) (sq_nonneg (Y-Z)) +
    mul_nonneg (mul_nonneg hv hy.le) (sq_nonneg (Z-X)) +
    mul_nonneg (mul_nonneg hw hz.le) (sq_nonneg (X-Y))

snip end

problem imo1996_p5 (A B C D E F : Pt) (o : Orientation ℝ V (Fin 2))
    (h : ConvexHexagon o ⟨![A,B,C,D,E,F]⟩)
    (h₁ : line[ℝ, A, B] ∥ line[ℝ, D, E]) (h₂ : line[ℝ, B, C] ∥ line[ℝ, E, F])
    (h₃ : line[ℝ, C, D] ∥ line[ℝ, F, A])
    (ha : AffineIndependent ℝ ![F,A,B]) (hc : AffineIndependent ℝ ![B,C,D])
    (he : AffineIndependent ℝ ![D,E,F]) (P : ℝ)
    (hp : P = dist A B + dist B C + dist C D + dist D E + dist E F + dist F A) :
    (⟨_, ha⟩ : Triangle ℝ Pt).circumradius + (⟨_, hc⟩ : Triangle ℝ Pt).circumradius +
      (⟨_, he⟩ : Triangle ℝ Pt).circumradius ≥ P / 2 := by
  have h₄ := opposite o h₁ (h 0 3 (by decide) (by decide)) (h 3 0 (by decide) (by decide))
  have h₅ := opposite o h₂ (h 1 4 (by decide) (by decide)) (h 4 1 (by decide) (by decide))
  have h₆ := opposite o h₃ (h 2 5 (by decide) (by decide)) (h 5 2 (by decide) (by decide))
  let x := side A B
  let y := side C D
  let z := side E F
  have hx : ‖x‖ = 1 :=
    NormedSpace.norm_normalize (vsub_ne_zero.mpr (ha.injective.ne (by decide : (2 : Fin 3) ≠ 1)))
  have hy : ‖y‖ = 1 :=
    NormedSpace.norm_normalize (vsub_ne_zero.mpr (hc.injective.ne (by decide : (2 : Fin 3) ≠ 1)))
  have hz : ‖z‖ = 1 :=
    NormedSpace.norm_normalize (vsub_ne_zero.mpr (he.injective.ne (by decide : (2 : Fin 3) ≠ 1)))
  have hcb : side C B = z := by
    unfold z side
    rw [← neg_vsub_eq_vsub_rev C B, ← neg_vsub_eq_vsub_rev E F, normalize_neg, normalize_neg]
    exact congrArg Neg.neg h₅.symm
  have hX : 0 < o.areaForm y z := by
    rw [← hcb]
    exact positive o (h 2 1 (by decide) (by decide))
  have hY : 0 < o.areaForm z x := by
    rw [show x = side E D from h₄.symm]
    exact positive o (h 4 3 (by decide) (by decide))
  have hZ : 0 < o.areaForm x y := by
    rw [show y = side A F from h₆.symm]
    exact positive o (h 0 5 (by decide) (by decide))
  have close : (dist A B - dist D E) • x + (dist C D - dist F A) • y +
      (dist E F - dist B C) • z = 0 := by
    have s (X Y : Pt) : dist X Y • side X Y = Y -ᵥ X := by
      rw [dist_comm, dist_eq_norm_vsub V]
      exact NormedSpace.norm_smul_normalize _
    rw [sub_smul, sub_smul, sub_smul, show x = side A B from rfl, s, ← h₄, dist_comm D E, s,
      show y = side C D from rfl, s, ← h₆, dist_comm F A, s,
      show z = side E F from rfl, s, ← (show side C B = side E F from hcb), dist_comm B C, s,
      ← neg_vsub_eq_vsub_rev E D, ← neg_vsub_eq_vsub_rev A F, ← neg_vsub_eq_vsub_rev C B]
    simp only [sub_neg_eq_add]
    rw [← vsub_sub_vsub_cancel_right E D A,
      ← vsub_sub_vsub_cancel_right D C A, ← vsub_sub_vsub_cancel_right A F A,
      ← vsub_sub_vsub_cancel_right F E A, ← vsub_sub_vsub_cancel_right C B A, vsub_self]
    module
  have proj (w : V) := congrArg (o.areaForm w) close
  have h₇ := proj y
  have h₈ := proj z
  simp only [map_add, map_smul, smul_eq_mul, map_zero, o.areaForm_apply_self, mul_zero,
    o.areaForm_swap y x, o.areaForm_swap z y] at h₇ h₈
  rw [hp]
  exact estimate hX hY hZ (by linarith) (by linarith)
    (by positivity) (by positivity) (by positivity)
    (bound o ha rfl h₆ hz hZ) (bound o hc rfl hcb hx hX) (bound o he rfl h₄ hy hY)

end Imo1996P5
