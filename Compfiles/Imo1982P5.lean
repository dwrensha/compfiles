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
# International Mathematical Olympiad 1982, Problem 5

The diagonals AC and CE of the regular hexagon ABCDEF are divided by the inner
points M and N, respectively, so that AM/AC = CN/CE = r. Determine r if B, M
and N are collinear.
-/

open EuclideanGeometry

namespace Imo1982P5

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt]

snip begin

/-
# Solution

Let `e₁ = B - A`, `e₂ = C - B`, …, `e₆ = A - F` be the sides of the hexagon, each of
length `s`. Consecutive sides satisfy `⟪eᵢ, eᵢ₊₁⟫ = s² / 2`, and `e₁ + ⋯ + e₆ = 0`.

Setting `u = e₁ + e₃ + e₅` and `v = e₂ + e₄ + e₆`, we have `v = -u`, so
`‖u‖² = -⟪u, v⟫ = -3s² - ⟪e₁, e₄⟫ - ⟪e₂, e₅⟫ - ⟪e₃, e₆⟫`.
Combining this with `‖eᵢ + eᵢ₊₃‖² = 2s² + 2⟪eᵢ, eᵢ₊₃⟫` gives
`2‖u‖² + ‖e₁ + e₄‖² + ‖e₂ + e₅‖² + ‖e₃ + e₆‖² = 0`,
so `e₁ + e₄ = e₂ + e₅ = e₁ + e₃ + e₅ = 0`, and hence `e₄ = -e₁` and `e₃ = e₂ - e₁`.

Thus `M - B = (r - 1) e₁ + r e₂` and `N - B = -2r e₁ + (1 + r) e₂`. Since `e₁` and `e₂`
are linearly independent, `B`, `M`, `N` are collinear if and only if `N - B = t (M - B)`
for some `t`, i.e. `-2r = t(r - 1)` and `1 + r = tr`, which reduces to `3r² = 1`.
-/

/-- Consecutive sides of the hexagon. -/
lemma inner_of_angle {X Y Z : Pt} {s : ℝ} (h1 : dist X Y = s) (h2 : dist Y Z = s)
    (h : ∠ X Y Z = 2 * Real.pi / 3) : inner ℝ (Y -ᵥ X) (Z -ᵥ Y) = s ^ 2 / 2 := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h3 := InnerProductGeometry.cos_angle_mul_norm_mul_norm (X -ᵥ Y) (Z -ᵥ Y)
  rw [← EuclideanGeometry.angle, h, hc, ← dist_eq_norm_vsub V X Y, ← dist_eq_norm_vsub V Z Y,
    dist_comm Z Y, h1, h2, ← neg_vsub_eq_vsub_rev Y X, inner_neg_left] at h3
  linarith

/-- The sides of a regular hexagon satisfy `e₃ = e₂ - e₁` and `e₄ = -e₁`. -/
lemma hexagon {e₁ e₂ e₃ e₄ e₅ e₆ : V} {s : ℝ}
    (n₁ : ‖e₁‖ = s) (n₂ : ‖e₂‖ = s) (n₃ : ‖e₃‖ = s) (n₄ : ‖e₄‖ = s) (n₅ : ‖e₅‖ = s)
    (n₆ : ‖e₆‖ = s)
    (c₁ : inner ℝ e₁ e₂ = s ^ 2 / 2) (c₂ : inner ℝ e₂ e₃ = s ^ 2 / 2)
    (c₃ : inner ℝ e₃ e₄ = s ^ 2 / 2) (c₄ : inner ℝ e₄ e₅ = s ^ 2 / 2)
    (c₅ : inner ℝ e₅ e₆ = s ^ 2 / 2) (c₆ : inner ℝ e₆ e₁ = s ^ 2 / 2)
    (hsum : e₁ + e₂ + e₃ + e₄ + e₅ + e₆ = 0) : e₃ = e₂ - e₁ ∧ e₄ = -e₁ := by
  have hneg : e₂ + e₄ + e₆ = -(e₁ + e₃ + e₅) := eq_neg_of_add_eq_zero_right (by
    rw [← hsum]; abel)
  have hu : ‖e₁ + e₃ + e₅‖ ^ 2 = -inner ℝ (e₁ + e₃ + e₅) (e₂ + e₄ + e₆) := by
    rw [hneg, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_comm e₂ e₃, real_inner_comm e₄ e₅,
    real_inner_comm e₆ e₁, real_inner_comm e₂ e₅, c₁, c₂, c₃, c₄, c₅, c₆] at hu
  have h14 : ‖e₁ + e₄‖ ^ 2 = 2 * s ^ 2 + 2 * inner ℝ e₁ e₄ := by
    rw [norm_add_sq_real, n₁, n₄]; ring
  have h25 : ‖e₂ + e₅‖ ^ 2 = 2 * s ^ 2 + 2 * inner ℝ e₂ e₅ := by
    rw [norm_add_sq_real, n₂, n₅]; ring
  have h36 : ‖e₃ + e₆‖ ^ 2 = 2 * s ^ 2 + 2 * inner ℝ e₃ e₆ := by
    rw [norm_add_sq_real, n₃, n₆]; ring
  have h0 : 2 * ‖e₁ + e₃ + e₅‖ ^ 2 + ‖e₁ + e₄‖ ^ 2 + ‖e₂ + e₅‖ ^ 2 + ‖e₃ + e₆‖ ^ 2 = 0 := by
    linarith only [hu, h14, h25, h36]
  have s0 := sq_nonneg ‖e₁ + e₃ + e₅‖
  have s1 := sq_nonneg ‖e₁ + e₄‖
  have s2 := sq_nonneg ‖e₂ + e₅‖
  have s3 := sq_nonneg ‖e₃ + e₆‖
  have hu0 : e₁ + e₃ + e₅ = 0 :=
    norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by linarith only [h0, s0, s1, s2, s3]
  have h140 : e₁ + e₄ = 0 :=
    norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by linarith only [h0, s0, s1, s2, s3]
  have h250 : e₂ + e₅ = 0 :=
    norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by linarith only [h0, s0, s1, s2, s3]
  refine ⟨?_, eq_neg_of_add_eq_zero_right h140⟩
  rw [← sub_eq_zero, show e₃ - (e₂ - e₁) = (e₁ + e₃ + e₅) - (e₂ + e₅) by abel, hu0, h250, sub_zero]

/-- Two consecutive sides are linearly independent. -/
lemma indep {e₁ e₂ : V} {s : ℝ} (hs : s ≠ 0) (n₁ : ‖e₁‖ = s) (n₂ : ‖e₂‖ = s)
    (c₁ : inner ℝ e₁ e₂ = s ^ 2 / 2) {a b : ℝ} (h : a • e₁ + b • e₂ = 0) : a = 0 ∧ b = 0 := by
  have h1 : inner ℝ (a • e₁ + b • e₂) e₁ = 0 := by rw [h, inner_zero_left]
  have h2 : inner ℝ (a • e₁ + b • e₂) e₂ = 0 := by rw [h, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm e₁ e₂, n₁, n₂, c₁] at h1 h2
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have h1' : a + b / 2 = 0 := mul_left_cancel₀ hs2 (by linarith only [h1])
  have h2' : a / 2 + b = 0 := mul_left_cancel₀ hs2 (by linarith only [h2])
  exact ⟨by linarith only [h1', h2'], by linarith only [h1', h2']⟩

snip end

noncomputable determine solution : ℝ := √3 / 3

problem imo1982_p5 (A B C D E F M N : Pt) (r : ℝ)
    (hsides : dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D E ∧
      dist D E = dist E F ∧ dist E F = dist F A)
    (hangles : ∠ F A B = 2 * Real.pi / 3 ∧ ∠ A B C = 2 * Real.pi / 3 ∧
      ∠ B C D = 2 * Real.pi / 3 ∧ ∠ C D E = 2 * Real.pi / 3 ∧ ∠ D E F = 2 * Real.pi / 3 ∧
      ∠ E F A = 2 * Real.pi / 3)
    (hr : 0 < r ∧ r < 1)
    (hM : M = AffineMap.lineMap A C r) (hN : N = AffineMap.lineMap C E r) :
    Collinear ℝ {B, M, N} ↔ r = solution := by
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := hsides
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := hangles
  obtain ⟨s, hs⟩ : ∃ s, dist A B = s := ⟨_, rfl⟩
  have hBC : dist B C = s := by rw [← s₁, hs]
  have hCD : dist C D = s := by rw [← s₂, hBC]
  have hDE : dist D E = s := by rw [← s₃, hCD]
  have hEF : dist E F = s := by rw [← s₄, hDE]
  have hFA : dist F A = s := by rw [← s₅, hEF]
  have hs0 : s ≠ 0 := by
    rintro rfl
    obtain rfl := dist_eq_zero.1 hs
    rw [EuclideanGeometry.angle_self_left] at a₂
    linarith only [a₂, Real.pi_pos]
  have nrm : ∀ X Y : Pt, dist X Y = s → ‖Y -ᵥ X‖ = s := fun X Y h ↦ by
    rw [← dist_eq_norm_vsub V, dist_comm, h]
  obtain ⟨h3, h4⟩ := hexagon (nrm A B hs) (nrm B C hBC) (nrm C D hCD) (nrm D E hDE)
    (nrm E F hEF) (nrm F A hFA) (inner_of_angle hs hBC a₂) (inner_of_angle hBC hCD a₃)
    (inner_of_angle hCD hDE a₄) (inner_of_angle hDE hEF a₅) (inner_of_angle hEF hFA a₆)
    (inner_of_angle hFA hs a₁)
    (by rw [add_comm (B -ᵥ A), vsub_add_vsub_cancel, add_comm (C -ᵥ A), vsub_add_vsub_cancel,
      add_comm (D -ᵥ A), vsub_add_vsub_cancel, add_comm (E -ᵥ A), vsub_add_vsub_cancel,
      add_comm (F -ᵥ A), vsub_add_vsub_cancel, vsub_self])
  -- The vectors from `B` to `M` and `N`.
  have hMB : M -ᵥ B = (r - 1) • (B -ᵥ A) + r • (C -ᵥ B) := by
    rw [hM, AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_add_vsub_cancel C B A,
      ← neg_vsub_eq_vsub_rev B A]
    module
  have hNB : N -ᵥ B = (-2 * r) • (B -ᵥ A) + (1 + r) • (C -ᵥ B) := by
    rw [hN, AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_add_vsub_cancel E D C, h4, h3]
    module
  have n₁ := nrm A B hs
  have n₂ := nrm B C hBC
  have c₁ := inner_of_angle hs hBC a₂
  generalize B -ᵥ A = e₁ at *
  generalize C -ᵥ B = e₂ at *
  have hsol : r = solution ↔ 3 * r ^ 2 = 1 := by
    rw [solution, ← sq_eq_sq₀ hr.1.le (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    constructor <;> intro h <;> linarith only [h]
  have hMB_ne : M -ᵥ B ≠ 0 := by
    intro h
    rw [hMB] at h
    exact hr.1.ne' (indep hs0 n₁ n₂ c₁ h).2
  have hcoll : Collinear ℝ {B, M, N} ↔ ∃ t : ℝ, N -ᵥ B = t • (M -ᵥ B) := by
    rw [collinear_iff_of_mem (p₀ := B) (by simp)]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨tM, hM'⟩ := hv M (by simp)
      obtain ⟨tN, hN'⟩ := hv N (by simp)
      rw [eq_vadd_iff_vsub_eq] at hM' hN'
      have htM : tM ≠ 0 := by rintro rfl; exact hMB_ne (by simpa using hM')
      refine ⟨tN / tM, ?_⟩
      rw [hN', hM', smul_smul, div_mul_cancel₀ _ htM]
    · rintro ⟨t, ht⟩
      refine ⟨M -ᵥ B, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨t, (eq_vadd_iff_vsub_eq ..).2 ht⟩⟩
  rw [hcoll, hsol]
  constructor
  · rintro ⟨t, ht⟩
    have h0 : (-2 * r - t * (r - 1)) • e₁ + (1 + r - t * r) • e₂ = 0 := by
      rw [show (-2 * r - t * (r - 1)) • e₁ + (1 + r - t * r) • e₂ =
        (N -ᵥ B) - t • (M -ᵥ B) by rw [hNB, hMB]; module, ht, sub_self]
    obtain ⟨h1, h2⟩ := indep hs0 n₁ n₂ c₁ h0
    linear_combination -r * h1 + (r - 1) * h2
  · intro h
    refine ⟨(1 + r) / r, ?_⟩
    rw [hNB, hMB]
    have hr0 := hr.1.ne'
    match_scalars <;> field_simp
    linarith only [h]

end Imo1982P5
