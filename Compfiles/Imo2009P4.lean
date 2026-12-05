/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2009, Problem 4

Let ABC be a triangle with AB = AC. The angle bisectors of ∠CAB and ∠ABC
meet the sides BC and CA at D and E, respectively. Let K be the incenter of
triangle ADC. Suppose that ∠BEK = 45°. Find all possible values of ∠CAB.
-/

namespace Imo2009P4

open scoped EuclideanGeometry RealInnerProductSpace
open Real

snip begin

/-
# Solution

By the angle bisector theorem, `D` is the midpoint of `BC` and `E` divides `CA` in
the ratio `CB : AB`. The incenter `K` of `ADC` is the combination of `A`, `D`, `C`
with weights proportional to the lengths of the opposite sides.

So with `u = A - D` and `v = C - D`, which are orthogonal, the vectors `B - E` and
`K - E` are explicit combinations of `u` and `v`, with coefficients in
`g = |AD|`, `w = |DC|` and `s = |AC|`, where `s² = g² + w²`. Writing
`t = (s - g) / w`, so that `g = w (1 - t²) / (2t)` and `s = w (1 + t²) / (2t)`,
the condition `∠BEK = 45°` becomes `(t² - 4t + 1)(t² + 2t - 1) = 0`, that is,
`s = 2w` or `g = w`, that is, `∠CAB = 60°` or `∠CAB = 90°`.

All of these steps are equivalences, so both angles do occur.
-/

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The angle between nonzero vectors, in terms of their inner product. -/
lemma angle_eq_iff_inner {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ)
    (hπ : θ ≤ π) :
    InnerProductGeometry.angle x y = θ ↔ ⟪x, y⟫ = ‖x‖ * ‖y‖ * cos θ := by
  have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  constructor
  · rintro rfl
    linarith
  · intro h1
    refine injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨h0, hπ⟩ ?_
    exact mul_right_cancel₀ hpos.ne' (by linarith)

lemma angle_eq_pi_div_four_iff (x y : V) :
    InnerProductGeometry.angle x y = π / 4 ↔
      0 < ⟪x, y⟫ ∧ 2 * ⟪x, y⟫ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [InnerProductGeometry.angle_zero_left] at h
      linarith [pi_pos]
    have hy : y ≠ 0 := by
      rintro rfl
      rw [InnerProductGeometry.angle_zero_right] at h
      linarith [pi_pos]
    have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
    rw [h, cos_pi_div_four] at h1
    have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
    refine ⟨by rw [← h1]; positivity, ?_⟩
    rw [← h1]
    linear_combination 2 * (‖x‖ * ‖y‖) ^ 2 * h2
  · rintro ⟨h0, h1⟩
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h0
    have hy : y ≠ 0 := by
      rintro rfl
      simp at h0
    rw [angle_eq_iff_inner hx hy (by positivity) (by linarith [pi_pos]), cos_pi_div_four]
    refine (sq_eq_sq₀ h0.le (by positivity)).1 ?_
    rw [mul_pow, mul_pow, h2]
    linarith

/-- The angle bisector theorem and its converse: the point of the line `CA` with
parameter `τ` lies on the bisector of the angle `ABC` if and only if it divides
`CA` in the ratio `CB : AB`. -/
lemma angle_bisector_iff {A B C : P} (h : ¬Collinear ℝ {A, B, C}) (τ : ℝ) :
    ∠ A B (AffineMap.lineMap C A τ) = ∠ (AffineMap.lineMap C A τ) B C ↔
      τ * dist A B = (1 - τ) * dist C B := by
  have ha : A -ᵥ B ≠ 0 := vsub_ne_zero.2 (ne₁₂_of_not_collinear h)
  have hc : C -ᵥ B ≠ 0 := vsub_ne_zero.2 (ne₂₃_of_not_collinear h).symm
  have hac : ⟪A -ᵥ B, C -ᵥ B⟫ < ‖A -ᵥ B‖ * ‖C -ᵥ B‖ :=
    lt_of_le_of_ne (real_inner_le_norm _ _) fun h' ↦
      h (EuclideanGeometry.collinear_of_angle_eq_zero
        ((InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero ha hc).1 h'))
  have he : AffineMap.lineMap C A τ -ᵥ B = τ • (A -ᵥ B) + (1 - τ) • (C -ᵥ B) := by
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right A C B]
    module
  have he0 : AffineMap.lineMap C A τ -ᵥ B ≠ 0 := by
    rw [vsub_ne_zero]
    intro hE
    have h1 := AffineMap.lineMap_mem_affineSpan_pair τ C A
    rw [hE] at h1
    refine h ((collinear_insert_of_mem_affineSpan_pair h1).subset ?_)
    simp [Set.insert_subset_iff]
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
    angle_eq_iff_inner ha he0 (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _),
    InnerProductGeometry.cos_angle, dist_eq_norm_vsub V A B, dist_eq_norm_vsub V C B]
  have he1 := norm_pos_iff.2 he0
  rw [he] at he1 ⊢
  set a := A -ᵥ B
  set c := C -ᵥ B
  set e := τ • a + (1 - τ) • c with he'
  have key : ⟪a, e⟫ * ‖c‖ - ⟪e, c⟫ * ‖a‖ =
      (τ * ‖a‖ - (1 - τ) * ‖c‖) * (‖a‖ * ‖c‖ - ⟪a, c⟫) := by
    simp only [he', inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have ha1 := norm_pos_iff.2 ha
  have hc1 := norm_pos_iff.2 hc
  constructor
  · intro h1
    have h2 : ⟪a, e⟫ * ‖c‖ - ⟪e, c⟫ * ‖a‖ = 0 := by
      rw [h1]
      field_simp
      ring
    rw [key] at h2
    linarith [(mul_eq_zero.1 h2).resolve_right (sub_pos.2 hac).ne']
  · intro h1
    rw [show τ * ‖a‖ - (1 - τ) * ‖c‖ = 0 by linarith, zero_mul] at key
    field_simp
    linarith

/-- The incenter of a triangle is the combination of the vertices with weights
proportional to the lengths of the opposite sides. -/
lemma incenter_vsub {A D C : P} (h : AffineIndependent ℝ ![A, D, C]) :
    (⟨_, h⟩ : Affine.Triangle ℝ P).incenter -ᵥ D =
      (dist D C / (dist D C + dist A C + dist A D)) • (A -ᵥ D) +
        (dist A D / (dist D C + dist A C + dist A D)) • (C -ᵥ D) := by
  set t : Affine.Triangle ℝ P := ⟨_, h⟩
  have hf : ∀ i : Fin 3, (t.faceOpposite i).volume =
      dist (t.points (i.succAbove 0)) (t.points (i.succAbove 1)) := fun i ↦ by
    rw [Affine.Simplex.volume_eq_dist, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
      Affine.Simplex.faceOpposite_point_eq_point_succAbove]
    rfl
  have h0 : (t.faceOpposite 0).volume = dist D C := hf 0
  have h1 : (t.faceOpposite 1).volume = dist A C := hf 1
  have h2 : (t.faceOpposite 2).volume = dist A D := hf 2
  rw [Affine.Simplex.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      t.excenterExists_empty.sum_excenterWeights_eq_one D,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  have hsum : ∑ i, (t.faceOpposite i).volume = dist D C + dist A C + dist A D :=
    (Fin.sum_univ_three _).trans (by rw [h0, h1, h2])
  simp only [Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div,
    Affine.Simplex.excenterWeightsFace_empty, hsum, h0, h2]
  change _ • (A -ᵥ D) + _ • (D -ᵥ D) + _ • (C -ᵥ D) = _
  rw [vsub_self, smul_zero, add_zero]

/-- The algebraic core of the problem. -/
lemma heart {g w s τ : ℝ} (hg : 0 < g) (hw : 0 < w) (hs : 0 < s) (hs2 : s ^ 2 = g ^ 2 + w ^ 2)
    (hτ : τ * s = (1 - τ) * (2 * w)) :
    (0 < -τ * (w / (w + s + g) - τ) * g ^ 2 + (τ - 2) * (g / (w + s + g) - (1 - τ)) * w ^ 2 ∧
      2 * (-τ * (w / (w + s + g) - τ) * g ^ 2 +
          (τ - 2) * (g / (w + s + g) - (1 - τ)) * w ^ 2) ^ 2 =
        ((-τ) ^ 2 * g ^ 2 + (τ - 2) ^ 2 * w ^ 2) *
          ((w / (w + s + g) - τ) ^ 2 * g ^ 2 + (g / (w + s + g) - (1 - τ)) ^ 2 * w ^ 2)) ↔
      s = 2 * w ∨ g = w := by
  -- Parametrize by `t = (s - g) / w`.
  obtain ⟨t, ht0, ht1, rfl, rfl⟩ : ∃ t, 0 < t ∧ t < 1 ∧
      g = w * (1 - t ^ 2) / (2 * t) ∧ s = w * (1 + t ^ 2) / (2 * t) := by
    have h1 : g < s := by nlinarith
    have h2 : s < g + w := by nlinarith
    have h3 : 0 < s - g := sub_pos.2 h1
    refine ⟨(s - g) / w, by positivity, by rw [div_lt_one hw]; linarith, ?_, ?_⟩
    · field_simp
      linear_combination hs2
    · field_simp
      linear_combination hs2
  have hΔ : 0 < t ^ 2 + 4 * t + 1 := by positivity
  obtain rfl : τ = 4 * t / (t ^ 2 + 4 * t + 1) := by
    field_simp at hτ ⊢
    nlinarith
  have hk : w + w * (1 + t ^ 2) / (2 * t) + w * (1 - t ^ 2) / (2 * t) = w * (1 + t) / t := by
    field_simp
    ring
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hM : 0 < 2 * (2 * t ^ 3 + (1 - t) ^ 2) + (1 - t) ^ 2 * (t ^ 2 + 4 * t + 1) := by
    positivity
  rw [hk]
  have hX : -(4 * t / (t ^ 2 + 4 * t + 1)) * (w / (w * (1 + t) / t) - 4 * t / (t ^ 2 + 4 * t + 1)) *
        (w * (1 - t ^ 2) / (2 * t)) ^ 2 +
      (4 * t / (t ^ 2 + 4 * t + 1) - 2) * (w * (1 - t ^ 2) / (2 * t) / (w * (1 + t) / t) -
        (1 - 4 * t / (t ^ 2 + 4 * t + 1))) * w ^ 2 =
      4 * w ^ 2 * (1 + t) * (2 * t ^ 3 + (1 - t) ^ 2) / (t ^ 2 + 4 * t + 1) ^ 2 := by
    field_simp
    ring
  have hN : ((-(4 * t / (t ^ 2 + 4 * t + 1))) ^ 2 * (w * (1 - t ^ 2) / (2 * t)) ^ 2 +
        (4 * t / (t ^ 2 + 4 * t + 1) - 2) ^ 2 * w ^ 2) *
      ((w / (w * (1 + t) / t) - 4 * t / (t ^ 2 + 4 * t + 1)) ^ 2 *
          (w * (1 - t ^ 2) / (2 * t)) ^ 2 +
        (w * (1 - t ^ 2) / (2 * t) / (w * (1 + t) / t) -
          (1 - 4 * t / (t ^ 2 + 4 * t + 1))) ^ 2 * w ^ 2) =
      2 * (4 * w ^ 2 * (1 + t) * (2 * t ^ 3 + (1 - t) ^ 2) / (t ^ 2 + 4 * t + 1) ^ 2) ^ 2 +
        4 * w ^ 4 * (1 + t) ^ 2 *
          (2 * (2 * t ^ 3 + (1 - t) ^ 2) + (1 - t) ^ 2 * (t ^ 2 + 4 * t + 1)) *
          ((t ^ 2 - 4 * t + 1) * (t ^ 2 + 2 * t - 1)) / (t ^ 2 + 4 * t + 1) ^ 4 := by
    field_simp
    ring
  rw [hX, hN]
  have h60 : w * (1 + t ^ 2) / (2 * t) = 2 * w ↔ t ^ 2 - 4 * t + 1 = 0 := by
    rw [div_eq_iff (by positivity)]
    constructor <;> intro h <;> nlinarith
  have h90 : w * (1 - t ^ 2) / (2 * t) = w ↔ t ^ 2 + 2 * t - 1 = 0 := by
    rw [div_eq_iff (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [h60, h90, ← mul_eq_zero]
  have hc : 0 < 4 * w ^ 4 * (1 + t) ^ 2 *
      (2 * (2 * t ^ 3 + (1 - t) ^ 2) + (1 - t) ^ 2 * (t ^ 2 + 4 * t + 1)) /
        (t ^ 2 + 4 * t + 1) ^ 4 := by positivity
  constructor
  · rintro ⟨-, h⟩
    have h' : 4 * w ^ 4 * (1 + t) ^ 2 *
        (2 * (2 * t ^ 3 + (1 - t) ^ 2) + (1 - t) ^ 2 * (t ^ 2 + 4 * t + 1)) /
          (t ^ 2 + 4 * t + 1) ^ 4 * ((t ^ 2 - 4 * t + 1) * (t ^ 2 + 2 * t - 1)) = 0 := by
      rw [← sub_eq_zero] at h
      rw [← neg_eq_zero, ← h]
      ring
    exact (mul_eq_zero.1 h').resolve_left hc.ne'
  · intro h
    refine ⟨by positivity, ?_⟩
    rw [h]
    ring

/-- The main computation: in an isosceles triangle with `D`, `E`, `K` as in the problem,
`∠BEK = 45°` if and only if `∠CAB` is `60°` or `90°`. -/
theorem angle_BEK_iff {A B C D E K : P} (hAB : dist A B = dist A C)
    (hD : D = midpoint ℝ B C) {τ : ℝ} (hE : E = AffineMap.lineMap C A τ)
    (hτ : τ * dist A B = (1 - τ) * dist C B) (hADC : AffineIndependent ℝ ![A, D, C])
    (hK : K = (⟨_, hADC⟩ : Affine.Triangle ℝ P).incenter) :
    ∠ B E K = π / 4 ↔ ∠ C A B = π / 3 ∨ ∠ C A B = π / 2 := by
  have hBD : B -ᵥ D = -(C -ᵥ D) := by
    rw [hD, left_vsub_midpoint, right_vsub_midpoint, ← neg_vsub_eq_vsub_rev C B, smul_neg]
  have hCB : C -ᵥ B = (2 : ℝ) • (C -ᵥ D) := by
    rw [← vsub_sub_vsub_cancel_right C B D, hBD]
    module
  have huv : ⟪A -ᵥ D, C -ᵥ D⟫ = 0 := by
    have h1 := AffineSubspace.mem_perpBisector_iff_inner_eq_zero.1
      (AffineSubspace.mem_perpBisector_iff_dist_eq.2 hAB)
    rw [← hD, hCB, real_inner_smul_right] at h1
    linarith
  set u := A -ᵥ D
  set v := C -ᵥ D
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hg : 0 < ‖u‖ :=
    norm_pos_iff.2 (vsub_ne_zero.2 (hADC.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
  have hw : 0 < ‖v‖ :=
    norm_pos_iff.2 (vsub_ne_zero.2 (hADC.injective.ne (by decide : (2 : Fin 3) ≠ 1)))
  have hs : 0 < dist A C := dist_pos.2 (hADC.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have hAC : A -ᵥ C = u - v := (vsub_sub_vsub_cancel_right A C D).symm
  have hs2 : dist A C ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_eq_norm_vsub V, hAC, norm_sub_sq_real, huv]
    ring
  rw [hAB, dist_eq_norm_vsub V C B, hCB, norm_smul, norm_ofNat] at hτ
  -- Inner products of combinations of `u` and `v`.
  have hin : ∀ a b c d : ℝ, ⟪a • u + b • v, c • u + d • v⟫ = a * c * ‖u‖ ^ 2 + b * d * ‖v‖ ^ 2 := by
    intro a b c d
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huv, hvu, real_inner_self_eq_norm_sq]
    ring
  have hnorm : ∀ a b : ℝ, ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
    intro a b
    rw [← real_inner_self_eq_norm_sq, hin]
    ring
  -- The positions of `E` and `K`.
  have hED : E -ᵥ D = τ • u + (1 - τ) • v := by
    rw [hE, AffineMap.lineMap_apply, vadd_vsub_assoc, hAC]
    module
  have hKD : K -ᵥ D = (‖v‖ / (‖v‖ + dist A C + ‖u‖)) • u + (‖u‖ / (‖v‖ + dist A C + ‖u‖)) • v := by
    rw [hK, incenter_vsub hADC, dist_comm D C, dist_eq_norm_vsub V C D, dist_eq_norm_vsub V A D]
  have hx : B -ᵥ E = (-τ) • u + (τ - 2) • v := by
    rw [← vsub_sub_vsub_cancel_right B E D, hBD, hED]
    module
  have hy : K -ᵥ E = (‖v‖ / (‖v‖ + dist A C + ‖u‖) - τ) • u +
      (‖u‖ / (‖v‖ + dist A C + ‖u‖) - (1 - τ)) • v := by
    rw [← vsub_sub_vsub_cancel_right K E D, hKD, hED]
    module
  rw [EuclideanGeometry.angle, angle_eq_pi_div_four_iff, hx, hy, hin, hnorm, hnorm,
    heart hg hw hs hs2 hτ]
  -- The angle `CAB`.
  have hCA : C -ᵥ A = (-1 : ℝ) • u + (1 : ℝ) • v := by
    rw [← neg_vsub_eq_vsub_rev A C, hAC]
    module
  have hBA : B -ᵥ A = (-1 : ℝ) • u + (-1 : ℝ) • v := by
    rw [← vsub_sub_vsub_cancel_right B A D, hBD]
    module
  have hCA0 : C -ᵥ A ≠ 0 := vsub_ne_zero.2 (dist_pos.1 hs).symm
  have hBA0 : B -ᵥ A ≠ 0 := vsub_ne_zero.2 (dist_pos.1 (hAB ▸ hs)).symm
  have h60 : ∠ C A B = π / 3 ↔ dist A C = 2 * ‖v‖ := by
    rw [EuclideanGeometry.angle, angle_eq_iff_inner hCA0 hBA0 (by positivity)
      (by linarith [pi_pos]), cos_pi_div_three, ← dist_eq_norm_vsub V C A,
      ← dist_eq_norm_vsub V B A, dist_comm C A, dist_comm B A, hAB, hCA, hBA, hin]
    constructor <;> intro h <;> nlinarith
  have h90 : ∠ C A B = π / 2 ↔ ‖u‖ = ‖v‖ := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      hCA, hBA, hin]
    constructor <;> intro h <;> nlinarith
  rw [h60, h90]

/-- Every isosceles triangle whose apex angle is `60°` or `90°` gives a configuration
satisfying the conditions of the problem. -/
lemma exists_config {A B C : P} (hABC : AffineIndependent ℝ ![A, B, C])
    (hAB : dist A B = dist A C) (hα : ∠ C A B = π / 3 ∨ ∠ C A B = π / 2) :
    ∃ (D E K : P) (hADC : AffineIndependent ℝ ![A, D, C]),
      Sbtw ℝ B D C ∧ ∠ B A D = ∠ D A C ∧ Sbtw ℝ C E A ∧ ∠ A B E = ∠ E B C ∧
      K = (⟨_, hADC⟩ : Affine.Triangle ℝ P).incenter ∧ ∠ B E K = π / 4 := by
  have hcol := affineIndependent_iff_not_collinear_set.1 hABC
  have hBC : B ≠ C := ne₂₃_of_not_collinear hcol
  have hAC : A ≠ C := ne₁₃_of_not_collinear hcol
  have h1 : 0 < dist A B := dist_pos.2 (ne₁₂_of_not_collinear hcol)
  have h2 : 0 < dist C B := dist_pos.2 hBC.symm
  have hD : Sbtw ℝ B (midpoint ℝ B C) C := sbtw_midpoint_of_ne ℝ hBC
  have hADC : AffineIndependent ℝ ![A, midpoint ℝ B C, C] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hc
    have hB : B ∈ affineSpan ℝ {A, midpoint ℝ B C, C} :=
      affineSpan_mono ℝ (by simp [Set.insert_subset_iff])
        (hD.wbtw.left_mem_affineSpan_of_right_ne hD.ne_right.symm)
    refine hcol (((collinear_insert_iff_of_mem_affineSpan hB).2 hc).subset ?_)
    simp [Set.insert_subset_iff]
  set τ := dist C B / (dist A B + dist C B) with hτ'
  have hτ : τ * dist A B = (1 - τ) * dist C B := by
    rw [hτ']
    field_simp
    ring
  refine ⟨midpoint ℝ B C, AffineMap.lineMap C A τ, _, hADC, hD, ?_,
    sbtw_lineMap_iff.2 ⟨hAC.symm, by positivity, by rw [hτ', div_lt_one (by positivity)]; linarith⟩,
    (angle_bisector_iff hcol τ).2 hτ, rfl, (angle_BEK_iff hAB rfl rfl hτ hADC rfl).2 hα⟩
  rw [midpoint_comm, ← lineMap_one_half]
  refine (angle_bisector_iff (by rwa [Set.insert_comm]) _).2 ?_
  rw [dist_comm B A, dist_comm C A, hAB]
  ring

/-- An isosceles triangle with a given apex angle. -/
lemma exists_isosceles {α : ℝ} (h0 : 0 < α) (hπ : α < π) :
    ∃ A B C : EuclideanSpace ℝ (Fin 2),
      AffineIndependent ℝ ![A, B, C] ∧ dist A B = dist A C ∧ ∠ C A B = α := by
  have hB : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hC : ‖(!₂[cos α, sin α] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hang : ∠ (!₂[cos α, sin α] : EuclideanSpace ℝ (Fin 2)) 0 !₂[1, 0] = α := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      sub_zero, sub_zero, hB, hC]
    simp [PiLp.inner_apply, Fin.sum_univ_two, arccos_cos h0.le hπ.le]
  refine ⟨0, !₂[1, 0], !₂[cos α, sin α], ?_, by simp [hB, hC], hang⟩
  rw [affineIndependent_iff_not_collinear_set,
    show ({0, !₂[1, 0], !₂[cos α, sin α]} : Set (EuclideanSpace ℝ (Fin 2))) =
      {!₂[cos α, sin α], 0, !₂[1, 0]} by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
    EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, hang]
  rintro (h | h | h | h)
  · rw [h, norm_zero] at hC
    exact zero_ne_one hC
  · rw [h, norm_zero] at hB
    exact zero_ne_one hB
  · exact h0.ne' h
  · exact hπ.ne h

snip end

noncomputable determine solution_set : Set ℝ := {π / 3, π / 2}

problem imo2009_p4 :
    {α : ℝ | ∃ (A B C D E K : EuclideanSpace ℝ (Fin 2))
        (_hABC : AffineIndependent ℝ ![A, B, C]) (hADC : AffineIndependent ℝ ![A, D, C]),
        dist A B = dist A C ∧
        Sbtw ℝ B D C ∧ ∠ B A D = ∠ D A C ∧
        Sbtw ℝ C E A ∧ ∠ A B E = ∠ E B C ∧
        K = (⟨![A, D, C], hADC⟩ : Affine.Triangle ℝ _).incenter ∧
        ∠ B E K = π / 4 ∧ α = ∠ C A B} = solution_set := by
  ext α
  constructor
  · rintro ⟨A, B, C, D, E, K, hABC, hADC, hAB, hD, hAD, hE, hBE, hK, hBEK, rfl⟩
    have hcol := affineIndependent_iff_not_collinear_set.1 hABC
    -- `D` is the midpoint of `BC`.
    obtain ⟨σ, -, rfl⟩ := hD.symm.wbtw
    have hσ := (angle_bisector_iff (by rwa [Set.insert_comm]) σ).1 hAD
    rw [dist_comm B A, dist_comm C A, hAB] at hσ
    obtain rfl : σ = 1 / 2 := by
      have := dist_pos.2 (ne₁₃_of_not_collinear hcol)
      nlinarith
    -- `E` divides `CA` in the ratio `CB : AB`.
    obtain ⟨τ, -, rfl⟩ := hE.wbtw
    have hτ := (angle_bisector_iff hcol τ).1 hBE
    exact (angle_BEK_iff hAB (by rw [lineMap_one_half, midpoint_comm]) rfl hτ
      hADC hK).1 hBEK
  · intro hα
    obtain ⟨A, B, C, hABC, hAB, hang⟩ : ∃ A B C : EuclideanSpace ℝ (Fin 2),
        AffineIndependent ℝ ![A, B, C] ∧ dist A B = dist A C ∧ ∠ C A B = α := by
      rcases hα with rfl | rfl
      · exact exists_isosceles (by positivity) (by linarith [pi_pos])
      · exact exists_isosceles (by positivity) (by linarith [pi_pos])
    obtain ⟨D, E, K, hADC, hD, hAD, hE, hBE, hK, hBEK⟩ := exists_config hABC hAB (hang ▸ hα)
    exact ⟨A, B, C, D, E, K, hABC, hADC, hAB, hD, hAD, hE, hBE, hK, hBEK, hang.symm⟩

end Imo2009P4
