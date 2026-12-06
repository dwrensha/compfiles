/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1999, Problem 5

Two circles G₁ and G₂ are contained inside the circle G, and are tangent to G
at the distinct points M and N, respectively. G₁ passes through the center of
G₂. The line passing through the two points of intersection of G₁ and G₂ meets
G at A and B. The lines MA and MB meet G₁ at C and D, respectively.

Prove that CD is tangent to G₂.
-/

namespace Imo1999P5

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
# Solution

Let `O`, `O₁`, `O₂` be the centres and `R`, `r₁`, `r₂` the radii of `G`, `G₁`, `G₂`, and let
`e = O₂ - O₁`, so `‖e‖ = r₁`. We show that `⟪C - O₁, e⟫ = ⟪D - O₁, e⟫ = r₁ (r₁ - r₂)`. The
point `T = O₁ + (1 - r₂ / r₁) e` of `G₂` satisfies the same equation, so `T` lies on the
line `CD`, and that line is perpendicular to the radius `O₂T`.

* Since `G₁` is tangent to `G` at `M`, we have `O₁ - O = t (M - O)` with `r₁ = (1 - t) R`.
  The homothety with centre `M` and ratio `1 - t` maps `G` to `G₁`, so
  `C - M = (1 - t) (A - M)`.
* A common point `X` of `G₁` and `G₂` has `⟪X - O₁, e⟫ = r₁² - r₂² / 2`, so the same is
  true of every point of the line through the two common points, in particular of `A`.
* Since `G₂` is tangent to `G`, we have `‖O₂ - O‖ = R - r₂`, that is,
  `t² R² + 2 t ⟪M - O, e⟫ + r₁² = (R - r₂)²`.

Combining these gives the claim.
-/

/-- The homothety at `M` maps `A` to `C`. -/
lemma chord_vec {d n : Pt} {s t : ℝ} (h1 : ‖d + n‖ = ‖n‖)
    (h2 : ‖s • d + (1 - t) • n‖ = ‖(1 - t) • n‖) (hs : s ≠ 0) (hd : d ≠ 0) : s = 1 - t := by
  have h1' := congrArg (· ^ 2) h1
  have h2' := congrArg (· ^ 2) h2
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm d n] at h1' h2'
  have hd' : inner ℝ d d ≠ 0 := fun h ↦ hd (inner_self_eq_zero.1 h)
  have h3 : s * inner ℝ d d * (s - (1 - t)) = 0 := by
    linear_combination h2' - s * (1 - t) * h1'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero hs hd'))

lemma chord {O O₁ M A C : Pt} {t : ℝ} (hO₁ : O₁ -ᵥ O = t • (M -ᵥ O))
    (hA : dist A O = dist M O) (hC : dist C O₁ = dist M O₁) (hCl : C ∈ line[ℝ, M, A])
    (hCM : C ≠ M) : C -ᵥ M = (1 - t) • (A -ᵥ M) := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hCl
  have hMO₁ : M -ᵥ O₁ = (1 - t) • (M -ᵥ O) := by
    rw [← vsub_sub_vsub_cancel_right M O₁ O, hO₁]
    module
  rw [AffineMap.lineMap_vsub_left]
  congr 1
  refine chord_vec (d := A -ᵥ M) (n := M -ᵥ O) ?_ ?_ ?_ ?_
  · rw [vsub_add_vsub_cancel, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hA]
  · rw [← hMO₁, ← AffineMap.lineMap_vsub_left, vsub_add_vsub_cancel, ← dist_eq_norm_vsub,
      ← dist_eq_norm_vsub, hC]
  · rintro rfl
    simp at hCM
  · intro h
    rw [vsub_eq_zero_iff_eq] at h
    subst h
    simp at hCM

/-- The main computation. -/
lemma core {n e a : Pt} {t R r₁ r₂ : ℝ} (hr : r₁ = (1 - t) * R)
    (hO : t ^ 2 * R ^ 2 + 2 * t * inner ℝ n e + r₁ ^ 2 = (R - r₂) ^ 2)
    (ha : inner ℝ a e = r₁ ^ 2 - r₂ ^ 2 / 2) :
    inner ℝ ((1 - t) • (a - (1 - t) • n) + (1 - t) • n) e = r₁ * (r₁ - r₂) := by
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  subst hr
  linear_combination (1 - t) * ha + ((1 - t) / 2) * hO

/-- In `ℝ²`, points whose displacements from `H` are orthogonal to a nonzero vector are
collinear. -/
lemma collinear_of_inner_eq_zero {X Y H w : Pt} (hw : w ≠ 0)
    (hX : inner ℝ (X -ᵥ H) w = 0) (hY : inner ℝ (Y -ᵥ H) w = 0) :
    Collinear ℝ ({X, Y, H} : Set Pt) := by
  have hle : vectorSpan ℝ ({X, Y, H} : Set Pt) ≤ (ℝ ∙ w)ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : H ∈ ({X, Y, H} : Set Pt)), Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rcases hp with rfl | rfl | rfl
    · exact hX
    · exact hY
    · simp
  have hrank : Module.finrank ℝ (ℝ ∙ w)ᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
    rw [finrank_span_singleton hw, finrank_euclideanSpace_fin] at h1
    lia
  exact collinear_iff_finrank_le_one.2 ((Submodule.finrank_mono hle).trans_eq hrank)

snip end

problem imo1999_p5 (Γ Γ₁ Γ₂ : EuclideanGeometry.Sphere Pt) (M N P Q A B C D : Pt)
    (hΓ₁ : Γ₁.IsIntTangentAt Γ M) (hΓ₂ : Γ₂.IsIntTangentAt Γ N) (_hMN : M ≠ N)
    (hO₂ : Γ₂.center ∈ Γ₁)
    (_hPQ : P ≠ Q) (hP₁ : P ∈ Γ₁) (hP₂ : P ∈ Γ₂) (hQ₁ : Q ∈ Γ₁) (hQ₂ : Q ∈ Γ₂)
    (hAB : A ≠ B) (hA : A ∈ Γ) (hB : B ∈ Γ)
    (hAl : A ∈ line[ℝ, P, Q]) (hBl : B ∈ line[ℝ, P, Q])
    (hC : C ∈ Γ₁) (hCl : C ∈ line[ℝ, M, A]) (hCM : C ≠ M)
    (hD : D ∈ Γ₁) (hDl : D ∈ line[ℝ, M, B]) (hDM : D ≠ M) :
    Γ₂.IsTangent line[ℝ, C, D] := by
  obtain ⟨t, ht, hO₁⟩ := hΓ₁.wbtw
  replace hO₁ : Γ₁.center -ᵥ Γ.center = t • (M -ᵥ Γ.center) := by
    rw [← hO₁, AffineMap.lineMap_vsub_left]
  have hd := hΓ₂.wbtw.dist_add_dist
  rw [EuclideanGeometry.mem_sphere] at hO₂ hP₁ hP₂ hQ₁ hQ₂ hA hB hC hD
  have hM := EuclideanGeometry.mem_sphere.1 hΓ₁.mem_right
  have hM₁ := EuclideanGeometry.mem_sphere.1 hΓ₁.mem_left
  have hN := EuclideanGeometry.mem_sphere.1 hΓ₂.mem_right
  have hN₂ := EuclideanGeometry.mem_sphere.1 hΓ₂.mem_left
  have hC' := chord hO₁ (hA.trans hM.symm) (hC.trans hM₁.symm) hCl hCM
  have hD' := chord hO₁ (hB.trans hM.symm) (hD.trans hM₁.symm) hDl hDM
  have hMO₁ : M -ᵥ Γ₁.center = (1 - t) • (M -ᵥ Γ.center) := by
    rw [← vsub_sub_vsub_cancel_right M Γ₁.center Γ.center, hO₁]
    module
  have hO₂O : Γ₂.center -ᵥ Γ.center = t • (M -ᵥ Γ.center) + (Γ₂.center -ᵥ Γ₁.center) := by
    rw [← hO₁, add_comm, vsub_add_vsub_cancel]
  rw [dist_comm Γ.center Γ₂.center, dist_comm Γ₂.center N, dist_comm Γ.center N, hN, hN₂,
    dist_eq_norm_vsub Pt, hO₂O] at hd
  rw [dist_eq_norm_vsub Pt] at hM hO₂
  rw [dist_eq_norm_vsub Pt, hMO₁, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), hM] at hM₁
  generalize Γ.radius = R at *
  generalize Γ₁.radius = r₁ at *
  generalize hr₂' : Γ₂.radius = r₂ at *
  have hr₁ : 0 < r₁ := by
    rw [← hO₂]
    refine norm_pos_iff.2 fun h ↦ hCM ?_
    rw [h, norm_zero] at hO₂
    rw [← hO₂, dist_eq_zero] at hC
    rw [← hO₂, mul_eq_zero] at hM₁
    rcases hM₁ with h1 | h1
    · rw [h1, zero_smul, vsub_eq_zero_iff_eq] at hMO₁
      rw [hC, hMO₁]
    · rw [h1, norm_eq_zero, vsub_eq_zero_iff_eq] at hM
      rw [hM, vsub_self, smul_zero, vsub_eq_zero_iff_eq] at hO₁
      rw [hC, hO₁, hM]
  have ht1 : 1 - t ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hM₁
    exact hr₁.ne hM₁
  have hr₂ : 0 ≤ r₂ := hP₂ ▸ dist_nonneg
  -- The radical axis of `G₁` and `G₂`.
  have hrad : ∀ X : Pt, dist X Γ₁.center = r₁ → dist X Γ₂.center = r₂ →
      inner ℝ (X -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center) = r₁ ^ 2 - r₂ ^ 2 / 2 := by
    intro X h1 h2
    rw [dist_eq_norm_vsub Pt] at h1
    rw [dist_eq_norm_vsub Pt, ← vsub_sub_vsub_cancel_right X Γ₂.center Γ₁.center] at h2
    have h3 := norm_sub_sq_real (X -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center)
    rw [h1, h2, hO₂] at h3
    linarith
  have hline : ∀ X ∈ line[ℝ, P, Q],
      inner ℝ (X -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center) = r₁ ^ 2 - r₂ ^ 2 / 2 := by
    intro X hX
    obtain ⟨l, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, inner_add_left, real_inner_smul_left,
      ← vsub_sub_vsub_cancel_right Q P Γ₁.center, inner_sub_left, hrad P hP₁ hP₂,
      hrad Q hQ₁ hQ₂]
    ring
  have hO : t ^ 2 * R ^ 2 + 2 * t * inner ℝ (M -ᵥ Γ.center) (Γ₂.center -ᵥ Γ₁.center) + r₁ ^ 2 =
      (R - r₂) ^ 2 := by
    have h3 := norm_add_sq_real (t • (M -ᵥ Γ.center)) (Γ₂.center -ᵥ Γ₁.center)
    rw [show ‖t • (M -ᵥ Γ.center) + (Γ₂.center -ᵥ Γ₁.center)‖ = R - r₂ by linarith, hO₂,
      norm_smul, hM, real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs] at h3
    linarith
  have key : ∀ X Y : Pt, Y -ᵥ M = (1 - t) • (X -ᵥ M) → X ∈ line[ℝ, P, Q] →
      inner ℝ (Y -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center) = r₁ * (r₁ - r₂) := by
    intro X Y hY hX
    rw [← vsub_add_vsub_cancel Y M Γ₁.center, hY, ← vsub_sub_vsub_cancel_right X M Γ₁.center,
      hMO₁]
    exact core hM₁.symm hO (hline X hX)
  have hCe := key A C hC' hAl
  have hDe := key B D hD' hBl
  have hCD : C ≠ D := by
    rintro rfl
    rw [hC'] at hD'
    exact hAB (vsub_left_cancel (smul_right_injective Pt ht1 hD'))
  -- The point of tangency.
  obtain ⟨T, hT⟩ : ∃ T : Pt, T = (1 - r₂ / r₁) • (Γ₂.center -ᵥ Γ₁.center) +ᵥ Γ₁.center :=
    ⟨_, rfl⟩
  have hTO₂ : T -ᵥ Γ₂.center = (-(r₂ / r₁)) • (Γ₂.center -ᵥ Γ₁.center) := by
    rw [hT, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev Γ₂.center Γ₁.center]
    module
  have hTe : inner ℝ (T -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center) = r₁ * (r₁ - r₂) := by
    rw [hT, vadd_vsub, real_inner_smul_left, real_inner_self_eq_norm_sq, hO₂]
    field_simp
  have he : Γ₂.center -ᵥ Γ₁.center ≠ 0 := norm_pos_iff.1 (hO₂ ▸ hr₁)
  have hsub : ∀ X : Pt, inner ℝ (X -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center) = r₁ * (r₁ - r₂) →
      inner ℝ (X -ᵥ T) (Γ₂.center -ᵥ Γ₁.center) = 0 := by
    intro X hX
    rw [← vsub_sub_vsub_cancel_right X T Γ₁.center, inner_sub_left, hX, hTe, sub_self]
  have horth : ∀ X : Pt, inner ℝ (X -ᵥ Γ₁.center) (Γ₂.center -ᵥ Γ₁.center) = r₁ * (r₁ - r₂) →
      X ∈ Γ₂.orthRadius T := by
    intro X hX
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, hTO₂, real_inner_smul_right,
      hsub X hX, mul_zero]
  have hcol : Collinear ℝ {T, D, C} := by
    refine collinear_of_inner_eq_zero he ?_ ?_
    · rw [← vsub_sub_vsub_cancel_right T C Γ₁.center, inner_sub_left, hTe, hCe, sub_self]
    · rw [← vsub_sub_vsub_cancel_right D C Γ₁.center, inner_sub_left, hDe, hCe, sub_self]
  refine ⟨T, ?_, hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCD,
    affineSpan_pair_le_of_mem_of_mem (horth C hCe) (horth D hDe)⟩
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub Pt, hTO₂, norm_smul, hO₂, norm_neg,
    Real.norm_of_nonneg (by positivity), hr₂']
  field_simp

end Imo1999P5
