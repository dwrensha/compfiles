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
# International Mathematical Olympiad 1995, Problem 1

Let A, B, C, D be four distinct points on a line, in that order. The circles with
diameters AC and BD intersect at X and Y. The line XY meets BC at Z. Let P be a
point on the line XY other than Z. The line CP intersects the circle with diameter
AC at C and M, and the line BP intersects the circle with diameter BD at B and N.
Prove that the lines AM, DN, XY are concurrent.
-/

namespace Imo1995P1

open EuclideanGeometry

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
# Solution

By Thales' theorem, a point `T` lies on the circle with diameter `AC` iff `⟪A - T, C - T⟫ = 0`.
Applying this to `X` and `Y` on both circles and subtracting gives
`⟪(A - B) + (C - D), Y - X⟫ = 0`. Since `A, B, C, D` lie in that order on the line,
`(A - B) + (C - D)` is a nonzero multiple of `C - B`, so `XY ⊥ AD`.

Because `XY ⊥ AD` and `Z = XY ∩ BC`, Thales' theorem at `X` gives
`⟪A - Z, C - Z⟫ = -‖X - Z‖² = ⟪B - Z, D - Z⟫`.
Define the point `Q ∈ XY` by
`Q = Z + (‖X - Z‖² / ‖P - Z‖²) (P - Z)`,
so that `⟪Q - Z, P - Z⟫ = ‖X - Z‖² = -⟪A - Z, C - Z⟫`.
Then `⟪Q - A, P - C⟫ = ⟪Q - Z, P - Z⟫ + ⟪A - Z, C - Z⟫ = 0`, i.e., `QA ⊥ PC`.
On the other hand, `M ∈ ω₁` gives `MA ⊥ MC`, and since `M ∈ CP` with `M ≠ C`, we have `MA ⊥ PC`.
In the plane, two lines through `A` perpendicular to `PC` coincide, so `Q ∈ AM`.
By the exact same argument with `D, B, N, ω₂`, we also have `Q ∈ DN`.
-/

/-- Thales' theorem, in terms of inner products. -/
lemma mem_iff_inner {s : Sphere Pt} {p₁ p₂ p₃ : Pt} (hd : s.IsDiameter p₁ p₃) :
    p₂ ∈ s ↔ inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) = 0 := by
  rw [← Sphere.thales_theorem hd, EuclideanGeometry.angle,
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]

lemma sbtw_vsub {A B C : Pt} (h : Sbtw ℝ A B C) :
    ∃ k : ℝ, 0 < k ∧ A -ᵥ B = (-k) • (C -ᵥ B) := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := h.mem_image_Ioo
  refine ⟨t / (1 - t), div_pos ht0 (sub_pos.2 ht1), ?_⟩
  have e : -(t / (1 - t)) * (1 - t) = -t := by
    have : 1 - t ≠ 0 := (sub_pos.2 ht1).ne'
    field_simp
  rw [AffineMap.left_vsub_lineMap, AffineMap.right_vsub_lineMap, smul_smul, e,
    ← neg_vsub_eq_vsub_rev C A, smul_neg, neg_smul]

/-- In `ℝ²`, any two vectors orthogonal to the same nonzero vector are collinear. -/
lemma exists_smul_of_inner_eq_zero {u v w : Pt} (hw : w ≠ 0) (hv : v ≠ 0)
    (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0) : ∃ t : ℝ, u = t • v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at huw hvw
  have hdet : u 0 * v 1 = u 1 * v 0 := by
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h; push Not at h; apply hw; ext i; fin_cases i <;> simp [h]
    rcases hw' with h0 | h1
    · exact mul_right_cancel₀ h0 (by linear_combination v 1 * huw - u 1 * hvw)
    · exact mul_right_cancel₀ h1 (by linear_combination u 0 * hvw - v 0 * huw)
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
  rcases hv' with h0 | h1
  · refine ⟨u 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp; field_simp; linarith
  · refine ⟨u 1 / v 1, ?_⟩
    ext i; fin_cases i
    · simp; field_simp; linarith
    · simp [div_mul_cancel₀ _ h1]

/-- Orthocenter criterion: if `Q, P` lie on the perpendicular to `AC` at `Z` with
`⟪Q - Z, P - Z⟫ = -⟪A - Z, C - Z⟫`, and `M ≠ C` is the second intersection of `CP` with the
circle on diameter `AC`, then `Q ∈ AM`. -/
lemma mem_line_of_orth {A C Z P M Q : Pt} {ω : Sphere Pt}
    (hd : ω.IsDiameter A C) (hM : M ∈ line[ℝ, C, P]) (hMω : M ∈ ω) (hMC : M ≠ C)
    (hPZ : P ≠ Z)
    (hAZ : inner ℝ (A -ᵥ Z) (P -ᵥ Z) = 0) (hCZ : inner ℝ (C -ᵥ Z) (P -ᵥ Z) = 0)
    (hQC : inner ℝ (Q -ᵥ Z) (C -ᵥ Z) = 0)
    (hQP : inner ℝ (Q -ᵥ Z) (P -ᵥ Z) = -inner ℝ (A -ᵥ Z) (C -ᵥ Z)) :
    Q ∈ line[ℝ, A, M] := by
  have hPZ_pos : inner ℝ (P -ᵥ Z) (P -ᵥ Z) ≠ 0 := inner_self_ne_zero.2 (vsub_ne_zero.2 hPZ)
  have hPC_PZ : inner ℝ (P -ᵥ C) (P -ᵥ Z) = inner ℝ (P -ᵥ Z) (P -ᵥ Z) := by
    rw [← vsub_sub_vsub_cancel_right P C Z, inner_sub_left, hCZ, sub_zero]
  have hPC_ne : P -ᵥ C ≠ 0 := fun h ↦ hPZ_pos (by rw [← hPC_PZ, h, inner_zero_left])
  have hQA_PC : inner ℝ (Q -ᵥ A) (P -ᵥ C) = 0 := by
    rw [← vsub_sub_vsub_cancel_right Q A Z, ← vsub_sub_vsub_cancel_right P C Z,
      inner_sub_left, inner_sub_right, inner_sub_right, hQC, hAZ, hQP]
    ring
  obtain ⟨μ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hM
  have hμ : μ ≠ 0 := fun h ↦ hMC (by rw [h, AffineMap.lineMap_apply_zero])
  have hMC_eq : AffineMap.lineMap C P μ -ᵥ C = μ • (P -ᵥ C) := AffineMap.lineMap_vsub_left C P μ
  have hMA_ne : AffineMap.lineMap C P μ -ᵥ A ≠ 0 := by
    intro h
    have hMA : AffineMap.lineMap C P μ = A := vsub_eq_zero_iff_eq.1 h
    have h1 : inner ℝ (A -ᵥ C) (P -ᵥ Z) = 0 := by
      rw [← vsub_sub_vsub_cancel_right A C Z, inner_sub_left, hAZ, hCZ, sub_zero]
    rw [← hMA, hMC_eq, real_inner_smul_left, hPC_PZ] at h1
    exact mul_ne_zero hμ hPZ_pos h1
  have hMA_PC : inner ℝ (AffineMap.lineMap C P μ -ᵥ A) (P -ᵥ C) = 0 := by
    have e := (mem_iff_inner hd).1 hMω
    rw [← neg_vsub_eq_vsub_rev (AffineMap.lineMap C P μ) A,
      ← neg_vsub_eq_vsub_rev (AffineMap.lineMap C P μ) C,
      inner_neg_left, inner_neg_right, neg_neg, hMC_eq, real_inner_smul_right] at e
    exact (mul_eq_zero.1 e).resolve_left hμ
  obtain ⟨t, ht⟩ := exists_smul_of_inner_eq_zero hPC_ne hMA_ne hQA_PC hMA_PC
  have hQ : Q = AffineMap.lineMap A (AffineMap.lineMap C P μ) t := by
    rw [AffineMap.lineMap_apply, ← ht, vsub_vadd]
  rw [hQ]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

snip end

problem imo1995_p1 (A B C D X Y Z P M N : Pt) (ω₁ ω₂ : Sphere Pt)
    (hABC : Sbtw ℝ A B C) (hBCD : Sbtw ℝ B C D)
    (hω₁ : ω₁.IsDiameter A C) (hω₂ : ω₂.IsDiameter B D)
    (hX₁ : X ∈ ω₁) (hX₂ : X ∈ ω₂) (hY₁ : Y ∈ ω₁) (hY₂ : Y ∈ ω₂) (_hXY : X ≠ Y)
    (hZ : Z ∈ line[ℝ, X, Y]) (hZ' : Z ∈ line[ℝ, B, C])
    (hP : P ∈ line[ℝ, X, Y]) (hPZ : P ≠ Z)
    (hM : M ∈ line[ℝ, C, P]) (hMω : M ∈ ω₁) (hMC : M ≠ C)
    (hN : N ∈ line[ℝ, B, P]) (hNω : N ∈ ω₂) (hNB : N ≠ B) :
    ∃ Q, Q ∈ line[ℝ, A, M] ∧ Q ∈ line[ℝ, D, N] ∧ Q ∈ line[ℝ, X, Y] := by
  obtain ⟨k₁, hk₁, hAB⟩ := sbtw_vsub hABC
  obtain ⟨k₂, hk₂, hDC⟩ := sbtw_vsub hBCD.symm
  -- First, show `XY ⊥ AD` by subtracting Thales' theorem at `X` and `Y` for both circles.
  have eX₁ := (mem_iff_inner hω₁).1 hX₁
  have eX₂ := (mem_iff_inner hω₂).1 hX₂
  have eY₁ := (mem_iff_inner hω₁).1 hY₁
  have eY₂ := (mem_iff_inner hω₂).1 hY₂
  have hrad : inner ℝ ((A -ᵥ B) + (C -ᵥ D)) (Y -ᵥ X) =
      (inner ℝ (A -ᵥ X) (C -ᵥ X) - inner ℝ (B -ᵥ X) (D -ᵥ X)) -
      (inner ℝ (A -ᵥ Y) (C -ᵥ Y) - inner ℝ (B -ᵥ Y) (D -ᵥ Y)) := by
    have hsub (U : Pt) : U -ᵥ Y = (U -ᵥ X) - (Y -ᵥ X) := (vsub_sub_vsub_cancel_right U Y X).symm
    have h1 : A -ᵥ B = (A -ᵥ X) - (B -ᵥ X) := (vsub_sub_vsub_cancel_right A B X).symm
    have h2 : C -ᵥ D = (C -ᵥ X) - (D -ᵥ X) := (vsub_sub_vsub_cancel_right C D X).symm
    rw [hsub A, hsub C, hsub B, hsub D, h1, h2]
    simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm (Y -ᵥ X)]
    ring
  have hCD : C -ᵥ D = (-k₂) • (C -ᵥ B) := by
    rw [← neg_vsub_eq_vsub_rev D C, hDC, ← neg_vsub_eq_vsub_rev C B, smul_neg, neg_neg]
  have hXY_orth : inner ℝ (C -ᵥ B) (Y -ᵥ X) = 0 := by
    rw [eX₁, eX₂, eY₁, eY₂, hAB, hCD, ← add_smul, real_inner_smul_left] at hrad
    simp only [sub_self] at hrad
    exact (mul_eq_zero.1 hrad).resolve_left (by linarith)
  -- Hence every vector along `BC` is orthogonal to every vector along `XY`.
  have orth {U V : Pt} (hU : U ∈ line[ℝ, B, C]) (hV : V ∈ line[ℝ, X, Y]) :
      inner ℝ (U -ᵥ Z) (V -ᵥ Z) = 0 := by
    obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hU
    obtain ⟨v, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hV
    obtain ⟨z₁, hz₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hZ'
    obtain ⟨z₂, hz₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hZ
    have hu : AffineMap.lineMap B C u -ᵥ Z = (u - z₁) • (C -ᵥ B) := by
      rw [← hz₁, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        vadd_vsub_vadd_cancel_right, ← sub_smul]
    have hv : AffineMap.lineMap X Y v -ᵥ Z = (v - z₂) • (Y -ᵥ X) := by
      rw [← hz₂, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
        vadd_vsub_vadd_cancel_right, ← sub_smul]
    rw [hu, hv, real_inner_smul_left, real_inner_smul_right, hXY_orth, mul_zero, mul_zero]
  have hA_mem : A ∈ line[ℝ, B, C] := by
    rw [show A = AffineMap.lineMap B C (-k₁) by rw [AffineMap.lineMap_apply, ← hAB, vsub_vadd]]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hB_mem : B ∈ line[ℝ, B, C] := left_mem_affineSpan_pair _ _ _
  have hC_mem : C ∈ line[ℝ, B, C] := right_mem_affineSpan_pair _ _ _
  have hD_mem : D ∈ line[ℝ, B, C] := by
    have hD_eq : D = AffineMap.lineMap B C (1 + k₂) := by
      rw [AffineMap.lineMap_apply, add_smul, one_smul, add_comm, add_vadd, vsub_vadd,
        ← neg_vsub_eq_vsub_rev B C, smul_neg, ← neg_smul, ← hDC, vsub_vadd]
    rw [hD_eq]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hX_mem : X ∈ line[ℝ, X, Y] := left_mem_affineSpan_pair _ _ _
  -- Define the concurrency point `Q` on `XY`.
  let Q := AffineMap.lineMap Z P (inner ℝ (X -ᵥ Z) (X -ᵥ Z) / inner ℝ (P -ᵥ Z) (P -ᵥ Z))
  have hQ_mem : Q ∈ line[ℝ, X, Y] :=
    affineSpan_pair_le_of_mem_of_mem hZ hP (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  have hQP : inner ℝ (Q -ᵥ Z) (P -ᵥ Z) = inner ℝ (X -ᵥ Z) (X -ᵥ Z) := by
    rw [AffineMap.lineMap_vsub_left, real_inner_smul_left,
      div_mul_cancel₀ _ (inner_self_ne_zero.2 (vsub_ne_zero.2 hPZ))]
  have hAC : inner ℝ (A -ᵥ Z) (C -ᵥ Z) = -inner ℝ (X -ᵥ Z) (X -ᵥ Z) := by
    rw [← vsub_sub_vsub_cancel_right A X Z, ← vsub_sub_vsub_cancel_right C X Z,
      inner_sub_left, inner_sub_right, inner_sub_right,
      orth hA_mem hX_mem, real_inner_comm (C -ᵥ Z) (X -ᵥ Z), orth hC_mem hX_mem] at eX₁
    linarith
  have hDB : inner ℝ (D -ᵥ Z) (B -ᵥ Z) = -inner ℝ (X -ᵥ Z) (X -ᵥ Z) := by
    rw [← vsub_sub_vsub_cancel_right B X Z, ← vsub_sub_vsub_cancel_right D X Z,
      inner_sub_left, inner_sub_right, inner_sub_right,
      orth hB_mem hX_mem, real_inner_comm (D -ᵥ Z) (X -ᵥ Z), orth hD_mem hX_mem,
      real_inner_comm (D -ᵥ Z) (B -ᵥ Z)] at eX₂
    linarith
  refine ⟨Q,
    mem_line_of_orth hω₁ hM hMω hMC hPZ
      (orth hA_mem hP) (orth hC_mem hP)
      (by rw [real_inner_comm]; exact orth hC_mem hQ_mem)
      (by rw [hQP, hAC, neg_neg]),
    mem_line_of_orth hω₂.symm hN hNω hNB hPZ
      (orth hD_mem hP) (orth hB_mem hP)
      (by rw [real_inner_comm]; exact orth hB_mem hQ_mem)
      (by rw [hQP, hDB, neg_neg]),
    hQ_mem⟩

end Imo1995P1
