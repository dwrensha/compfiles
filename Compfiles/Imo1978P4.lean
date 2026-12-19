/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1978, Problem 4

In triangle ABC, AB = AC. A circle is tangent internally to the circumcircle
of triangle ABC and also to sides AB and AC at points P and Q, respectively.
Prove that the midpoint of segment PQ is the center of the incircle of
triangle ABC.
-/

namespace Imo1978P4

open scoped Affine RealInnerProductSpace

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-- Any vector in `ℝ²` expands in an orthonormal pair `(e₁, e₂)`. -/
lemma eq_inner_smul_add_inner_smul {e₁ e₂ : Pt}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (w : Pt) :
    w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  set r := w - (⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂)
  suffices r = 0 from sub_eq_zero.mp this
  by_contra hr
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have hr1 : ⟪r, e₁⟫ = 0 := by
    simp [r, inner_sub_left, inner_add_left, real_inner_smul_left, h1, h21]
  have hr2 : ⟪r, e₂⟫ = 0 := by
    simp [r, inner_sub_left, inner_add_left, real_inner_smul_left, h2, h12]
  have hli : LinearIndependent ℝ ![e₁, e₂, r] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : ∀ x : Pt, ⟪∑ j : Fin 3, c j • ![e₁, e₂, r] j, x⟫ = 0 := fun x => by
      rw [hc, inner_zero_left]
    fin_cases i
    · have := hdot e₁
      simp [Fin.sum_univ_three, inner_add_left, real_inner_smul_left, h1, h21, hr1] at this
      exact this
    · have := hdot e₂
      simp [Fin.sum_univ_three, inner_add_left, real_inner_smul_left, h2, h12, hr2] at this
      exact this
    · have := hdot r
      have h1r : ⟪e₁, r⟫ = 0 := by rw [real_inner_comm, hr1]
      have h2r : ⟪e₂, r⟫ = 0 := by rw [real_inner_comm, hr2]
      simp [Fin.sum_univ_three, inner_add_left, real_inner_smul_left, h1r, h2r] at this
      exact this.resolve_right hr
  have hcard := hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at hcard
  omega

/-- Squared norm of a linear combination of an orthonormal pair. -/
lemma norm_sq_orthonormal_comb {e₁ e₂ : Pt}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, h12]
  ring

/-- Circumcenter and circumradius of an isosceles triangle in its symmetry basis `(e₁, e₂)`. -/
lemma circumcenter_isosceles {A B C e₁ e₂ : Pt} {b h d : ℝ}
    (T : Affine.Triangle ℝ Pt) (hT : T.points = ![A, B, C])
    (hb_pos : 0 < b) (hh_pos : 0 < h) (hpyth : b ^ 2 = h ^ 2 + d ^ 2)
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) (he12 : ⟪e₁, e₂⟫ = 0)
    (hBA : B - A = h • e₁ + d • e₂) (hCA : C - A = h • e₁ - d • e₂) :
    T.circumcenter = A + (b ^ 2 / (2 * h)) • e₁ ∧ T.circumradius = b ^ 2 / (2 * h) := by
  have hT0 : T.points 0 = A := by simp [hT]
  have hT1 : T.points 1 = B := by simp [hT]
  have hT2 : T.points 2 = C := by simp [hT]
  set R : ℝ := b ^ 2 / (2 * h)
  have hR_pos : 0 < R := div_pos (sq_pos_of_pos hb_pos) (by linarith)
  have h2hR : 2 * h * R = b ^ 2 := by dsimp [R]; field_simp
  set O₀ : Pt := A + R • e₁
  have hO₀_dist : ∀ i : Fin 3, dist (T.points i) O₀ = R := fun i => by
    have hsq : dist (T.points i) O₀ ^ 2 = R ^ 2 := by
      fin_cases i
      · simp [hT0, O₀, dist_eq_norm, norm_smul, he1, Real.norm_of_nonneg hR_pos.le]
      · change dist (T.points 1) O₀ ^ 2 = R ^ 2
        have hdiff : B - O₀ = (h - R) • e₁ + d • e₂ := by
          calc B - O₀ = (B - A) - R • e₁ := by simp [O₀]; abel
            _ = (h • e₁ + d • e₂) - R • e₁ := by rw [hBA]
            _ = (h - R) • e₁ + d • e₂ := by module
        rw [hT1, dist_eq_norm, hdiff, norm_sq_orthonormal_comb he1 he2 he12]
        nlinarith [hpyth, h2hR]
      · change dist (T.points 2) O₀ ^ 2 = R ^ 2
        have hdiff : C - O₀ = (h - R) • e₁ + (-d) • e₂ := by
          calc C - O₀ = (C - A) - R • e₁ := by simp [O₀]; abel
            _ = (h • e₁ - d • e₂) - R • e₁ := by rw [hCA]
            _ = (h - R) • e₁ + (-d) • e₂ := by module
        rw [hT2, dist_eq_norm, hdiff, norm_sq_orthonormal_comb he1 he2 he12]
        nlinarith [hpyth, h2hR]
    nlinarith [dist_nonneg (x := T.points i) (y := O₀)]
  have hO₀_mem : O₀ ∈ affineSpan ℝ (Set.range T.points) := by
    have hA_mem : A ∈ affineSpan ℝ (Set.range T.points) := subset_affineSpan ℝ _ ⟨0, hT0⟩
    have hB_mem : B ∈ affineSpan ℝ (Set.range T.points) := subset_affineSpan ℝ _ ⟨1, hT1⟩
    have hC_mem : C ∈ affineSpan ℝ (Set.range T.points) := subset_affineSpan ℝ _ ⟨2, hT2⟩
    have hD_mem : midpoint ℝ B C ∈ affineSpan ℝ (Set.range T.points) :=
      affineSpan_le.mpr (Set.pair_subset hB_mem hC_mem)
        (AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) B C)
    have hDA : midpoint ℝ B C - A = h • e₁ := by
      have h1 : (2 : ℝ) • (midpoint ℝ B C - A) = (B - A) + (C - A) := by
        rw [midpoint_eq_smul_add, smul_sub, smul_smul, mul_invOf_self, one_smul, two_smul]; abel
      have h2 : (B - A) + (C - A) = (2 : ℝ) • (h • e₁) := by rw [hBA, hCA]; module
      rw [h2] at h1
      exact smul_right_injective Pt (by norm_num : (2 : ℝ) ≠ 0) h1
    have hline : O₀ = AffineMap.lineMap A (midpoint ℝ B C) (R / h) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hDA, smul_smul,
        div_mul_cancel₀ _ hh_pos.ne', add_comm]
    rw [hline]
    exact affineSpan_le.mpr (Set.pair_subset hA_mem hD_mem)
      (AffineMap.lineMap_mem_affineSpan_pair (R / h) A (midpoint ℝ B C))
  have hO_eq : T.circumcenter = O₀ :=
    (T.eq_circumcenter_of_dist_eq hO₀_mem hO₀_dist).symm
  refine ⟨hO_eq, ?_⟩
  have := T.dist_circumcenter_eq_circumradius 0
  rw [hO_eq, hO₀_dist 0] at this
  exact this.symm

/-- Incenter of an isosceles triangle in its symmetry basis `(e₁, e₂)`. -/
lemma incenter_isosceles {A B C e₁ e₂ : Pt} {b h d : ℝ}
    (T : Affine.Triangle ℝ Pt) (hT : T.points = ![A, B, C])
    (hAB : dist A B = b) (hAC : dist A C = b) (hBC : dist B C = 2 * d)
    (hb_pos : 0 < b) (hd_pos : 0 < d)
    (hBA : B - A = h • e₁ + d • e₂) (hCA : C - A = h • e₁ - d • e₂) :
    T.incenter - A = (b * h / (b + d)) • e₁ := by
  have hT0 : T.points 0 = A := by simp [hT]
  have hT1 : T.points 1 = B := by simp [hT]
  have hT2 : T.points 2 = C := by simp [hT]
  have hV0 := T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hV1 := T.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0)
    (by decide) (by decide) (by decide)
  have hV2 := T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  rw [hT1, hT2, hBC] at hV0
  rw [hT2, hT0, dist_comm C A, hAC] at hV1
  rw [hT0, hT1, hAB] at hV2
  have hV_pos : 0 < T.volume := by
    rw [hV0]; exact mul_pos (mul_pos (by norm_num) (T.height_pos 0)) (by linarith)
  have hh0_inv : (T.height 0)⁻¹ = d / T.volume := by
    have hh0_ne : T.height 0 ≠ 0 := (T.height_pos 0).ne'
    field_simp [hh0_ne, hV_pos.ne']; linarith
  have hh1_inv : (T.height 1)⁻¹ = b / (2 * T.volume) := by
    have hh1_ne : T.height 1 ≠ 0 := (T.height_pos 1).ne'
    field_simp [hh1_ne, hV_pos.ne']; linarith
  have hh2_inv : (T.height 2)⁻¹ = b / (2 * T.volume) := by
    have hh2_ne : T.height 2 ≠ 0 := (T.height_pos 2).ne'
    field_simp [hh2_ne, hV_pos.ne']; linarith
  have hsum_w : ∑ i : Fin 3, T.excenterWeightsUnnorm ∅ i = (b + d) / T.volume := by
    rw [Fin.sum_univ_three]
    simp only [Affine.Simplex.excenterWeightsUnnorm_empty_apply, hh0_inv, hh1_inv, hh2_inv]
    ring
  have hbd_ne : b + d ≠ 0 := by linarith
  have hw1 : T.excenterWeights ∅ 1 = b / (2 * (b + d)) := by
    rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_w,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply, hh1_inv]
    field_simp [hV_pos.ne', hbd_ne]
  have hw2 : T.excenterWeights ∅ 2 = b / (2 * (b + d)) := by
    rw [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul, hsum_w,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply, hh2_inv]
    field_simp [hV_pos.ne', hbd_ne]
  have hsum1 : ∑ i : Fin 3, T.excenterWeights ∅ i = 1 :=
    T.excenterExists_empty.sum_excenterWeights_eq_one
  rw [T.incenter_eq_affineCombination,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum1 A,
    vadd_eq_add, add_sub_cancel_right, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [hT0, hT1, hT2, vsub_eq_sub, sub_self, smul_zero, zero_add, hw1, hw2, hBA, hCA]
  have : (b / (2 * (b + d))) • (h • e₁ + d • e₂) + (b / (2 * (b + d))) • (h • e₁ - d • e₂) =
      (2 * (b / (2 * (b + d))) * h) • e₁ := by module
  rw [this]
  congr 1
  field_simp [hbd_ne]

/-- Given an isosceles triangle in its symmetry basis `(e₁, e₂)` and a circle `ω` tangent to
`AB` at `P`, to `AC` at `Q`, and internally tangent to the circumcircle `S(A + R • e₁, R)`,
we have `midpoint ℝ P Q - A = (b * h / (b + d)) • e₁`. -/
lemma midpoint_tangent_circle {A B C P Q e₁ e₂ : Pt} {b h d R : ℝ}
    (hb_pos : 0 < b) (hh_pos : 0 < h) (hd_pos : 0 < d) (hR_pos : 0 < R)
    (hAB : dist A B = b) (hAC : dist A C = b)
    (hpyth : b ^ 2 = h ^ 2 + d ^ 2) (h2hR : 2 * h * R = b ^ 2)
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) (he12 : ⟪e₁, e₂⟫ = 0)
    (hBA : B - A = h • e₁ + d • e₂) (hCA : C - A = h • e₁ - d • e₂)
    (ω : EuclideanGeometry.Sphere Pt) (hr : 0 < ω.radius)
    (hdist_centers : dist (A + R • e₁) ω.center + ω.radius = R)
    (hP_btw : Wbtw ℝ A P B) (hQ_btw : Wbtw ℝ A Q C)
    (hP_tan : ω.IsTangentAt P line[ℝ, A, B])
    (hQ_tan : ω.IsTangentAt Q line[ℝ, A, C]) :
    midpoint ℝ P Q - A = (b * h / (b + d)) • e₁ := by
  have hd_lt_b : d < b := by nlinarith only [hpyth, hb_pos, hh_pos, hd_pos]
  obtain ⟨t, ⟨ht0, _⟩, htP⟩ := hP_btw
  obtain ⟨s, ⟨hs0, _⟩, hsQ⟩ := hQ_btw
  have hPA_eq : P - A = t • (B - A) := by
    rw [← htP, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hQA_eq : Q - A = s • (C - A) := by
    rw [← hsQ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hdist_PQ : dist P A = dist Q A := by
    have hPsq : dist A P ^ 2 + ω.radius ^ 2 = dist A ω.center ^ 2 := by
      have h0 := hP_tan.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
      have hmem := hP_tan.mem_sphere
      rw [EuclideanGeometry.mem_sphere] at hmem
      have hsum : A - ω.center = (A - P) + (P - ω.center) := by abel
      have hsq := congr_arg (fun x : Pt => ‖x‖ ^ 2) hsum
      rw [norm_add_sq_real (A - P) (P - ω.center)] at hsq
      rw [vsub_eq_sub, vsub_eq_sub] at h0
      rw [h0, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hmem] at hsq
      linarith only [hsq]
    have hQsq : dist A Q ^ 2 + ω.radius ^ 2 = dist A ω.center ^ 2 := by
      have h0 := hQ_tan.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A C)
      have hmem := hQ_tan.mem_sphere
      rw [EuclideanGeometry.mem_sphere] at hmem
      have hsum : A - ω.center = (A - Q) + (Q - ω.center) := by abel
      have hsq := congr_arg (fun x : Pt => ‖x‖ ^ 2) hsum
      rw [norm_add_sq_real (A - Q) (Q - ω.center)] at hsq
      rw [vsub_eq_sub, vsub_eq_sub] at h0
      rw [h0, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hmem] at hsq
      linarith only [hsq]
    rw [dist_comm P A, dist_comm Q A]
    nlinarith only [hPsq, hQsq, dist_nonneg (x := A) (y := P), dist_nonneg (x := A) (y := Q)]
  have hts : s = t := by
    have hp : dist P A = t * b := by
      rw [dist_eq_norm, hPA_eq, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm, hAB]
    have hq : dist Q A = s * b := by
      rw [dist_eq_norm, hQA_eq, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm, dist_comm, hAC]
    rw [hp, hq] at hdist_PQ
    exact mul_right_cancel₀ hb_pos.ne' hdist_PQ.symm
  rw [hts] at hsQ hQA_eq
  have ht_pos : 0 < t := by
    by_contra ht_le
    have ht0' : t = 0 := le_antisymm (not_lt.mp ht_le) ht0
    have hPA0 : P = A := by rw [← htP, ht0', AffineMap.lineMap_apply_zero]
    have hQA0 : Q = A := by rw [← hsQ, ht0', AffineMap.lineMap_apply_zero]
    have h1 : ⟪B - A, A - ω.center⟫ = 0 := by
      have h' := hP_tan.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A B)
      rwa [hPA0, vsub_eq_sub, vsub_eq_sub] at h'
    have h2 : ⟪C - A, A - ω.center⟫ = 0 := by
      have h' := hQ_tan.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A C)
      rwa [hQA0, vsub_eq_sub, vsub_eq_sub] at h'
    have he1_dot : ⟪A - ω.center, e₁⟫ = 0 := by
      have hadd : ⟪(B - A) + (C - A), A - ω.center⟫ = 0 := by
        rw [inner_add_left, h1, h2, add_zero]
      rw [hBA, hCA] at hadd
      have h2h : (h • e₁ + d • e₂) + (h • e₁ - d • e₂) = (2 * h) • e₁ := by
        rw [mul_smul, two_smul]; abel
      rw [h2h, real_inner_smul_left, real_inner_comm] at hadd
      exact (mul_eq_zero.mp hadd).resolve_left (by linarith only [hh_pos])
    have he2_dot : ⟪A - ω.center, e₂⟫ = 0 := by
      have hsub : ⟪(B - A) - (C - A), A - ω.center⟫ = 0 := by
        rw [inner_sub_left, h1, h2, sub_zero]
      rw [hBA, hCA] at hsub
      have h2d : (h • e₁ + d • e₂) - (h • e₁ - d • e₂) = (2 * d) • e₂ := by
        rw [mul_smul, two_smul]; abel
      rw [h2d, real_inner_smul_left, real_inner_comm] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left (by linarith only [hd_pos])
    have hAw : A - ω.center = 0 := by
      rw [eq_inner_smul_add_inner_smul he1 he2 he12 (A - ω.center), he1_dot, he2_dot,
        zero_smul, zero_smul, add_zero]
    have hrad0 : ω.radius = 0 := by
      have hmem := hP_tan.mem_sphere
      rw [EuclideanGeometry.mem_sphere, hPA0, dist_eq_norm, hAw, norm_zero] at hmem
      exact hmem.symm
    exact hr.ne' hrad0
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = ⟪ω.center - A, e₁⟫ := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = ⟪ω.center - A, e₂⟫ := ⟨_, rfl⟩
  have hwc : ω.center - A = u • e₁ + v • e₂ := by
    rw [hu_def, hv_def]
    exact eq_inner_smul_add_inner_smul he1 he2 he12 (ω.center - A)
  have hPw : P - ω.center = (t * h - u) • e₁ + (t * d - v) • e₂ := by
    calc P - ω.center = (P - A) - (ω.center - A) := by abel
      _ = t • (h • e₁ + d • e₂) - (u • e₁ + v • e₂) := by rw [hPA_eq, hBA, hwc]
      _ = (t * h - u) • e₁ + (t * d - v) • e₂ := by
        rw [smul_add, smul_smul, smul_smul, sub_smul, sub_smul]; abel
  have hQw : Q - ω.center = (t * h - u) • e₁ + (-(t * d) - v) • e₂ := by
    calc Q - ω.center = (Q - A) - (ω.center - A) := by abel
      _ = t • (h • e₁ - d • e₂) - (u • e₁ + v • e₂) := by rw [hQA_eq, hCA, hwc]
      _ = (t * h - u) • e₁ + (-(t * d) - v) • e₂ := by
        rw [smul_sub, smul_smul, smul_smul, sub_smul, sub_smul, neg_smul]; abel
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he12]
  have hdotP : h * u + d * v = t * b ^ 2 := by
    have h0 := hP_tan.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
    have hAP : A - P = (-(t * h)) • e₁ + (-(t * d)) • e₂ := by
      calc A - P = -(P - A) := by abel
        _ = -(t • (h • e₁ + d • e₂)) := by rw [hPA_eq, hBA]
        _ = (-(t * h)) • e₁ + (-(t * d)) • e₂ := by
          rw [smul_add, smul_smul, smul_smul, neg_add, neg_smul, neg_smul]
    rw [vsub_eq_sub, vsub_eq_sub, hAP, hPw] at h0
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1, he2, he12, h21] at h0
    have : t * (h * u + d * v - t * (h ^ 2 + d ^ 2)) = 0 := by linarith only [h0]
    have hres := (mul_eq_zero.mp this).resolve_left ht_pos.ne'
    rw [← hpyth] at hres
    linarith only [hres]
  have hdotQ : h * u - d * v = t * b ^ 2 := by
    have h0 := hQ_tan.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A C)
    have hAQ : A - Q = (-(t * h)) • e₁ + (t * d) • e₂ := by
      calc A - Q = -(Q - A) := by abel
        _ = -(t • (h • e₁ - d • e₂)) := by rw [hQA_eq, hCA]
        _ = (-(t * h)) • e₁ + (t * d) • e₂ := by
          rw [smul_sub, smul_smul, smul_smul, neg_sub, sub_eq_add_neg, add_comm, neg_smul]
    rw [vsub_eq_sub, vsub_eq_sub, hAQ, hQw] at h0
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1, he2, he12, h21] at h0
    have : t * (h * u - d * v - t * (h ^ 2 + d ^ 2)) = 0 := by linarith only [h0]
    have hres := (mul_eq_zero.mp this).resolve_left ht_pos.ne'
    rw [← hpyth] at hres
    linarith only [hres]
  have hv0 : v = 0 := by
    have : d * v = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hd_pos.ne'
  have hu_eq : u = 2 * t * R := by
    have hhu : h * u = t * b ^ 2 := by linarith only [hdotP, hdotQ]
    have : h * (u - 2 * t * R) = 0 := by
      calc h * (u - 2 * t * R) = h * u - t * (2 * h * R) := by ring
        _ = t * b ^ 2 - t * b ^ 2 := by rw [hhu, h2hR]
        _ = 0 := sub_self _
    linarith only [(mul_eq_zero.mp this).resolve_left hh_pos.ne']
  have hrad_eq : ω.radius = 2 * t * (d / b) * R := by
    have hr_sq : ω.radius ^ 2 = (2 * t * (d / b) * R) ^ 2 := by
      have hmem := hP_tan.mem_sphere
      rw [EuclideanGeometry.mem_sphere, dist_eq_norm, hPw, hv0, sub_zero] at hmem
      rw [← hmem, norm_sq_orthonormal_comb he1 he2 he12]
      have hhu : h * u = t * b ^ 2 := by linarith
      have hhb : h ^ 2 * ((t * h - u) ^ 2 + (t * d) ^ 2) = h ^ 2 * (2 * t * (d / b) * R) ^ 2 := by
        have h1 : h * (t * h - u) = -(t * d ^ 2) := by
          calc h * (t * h - u) = t * h ^ 2 - h * u := by ring
            _ = t * h ^ 2 - t * b ^ 2 := by rw [hhu]
            _ = -(t * d ^ 2) := by rw [hpyth]; ring
        have h2 : h * (2 * t * (d / b) * R) = t * d * b := by
          field_simp [hb_pos.ne']; linarith only [h2hR]
        calc h ^ 2 * ((t * h - u) ^ 2 + (t * d) ^ 2)
            = (h * (t * h - u)) ^ 2 + (t * d * h) ^ 2 := by ring
          _ = (-(t * d ^ 2)) ^ 2 + (t * d * h) ^ 2 := by rw [h1]
          _ = t ^ 2 * d ^ 2 * (h ^ 2 + d ^ 2) := by ring
          _ = (t * d * b) ^ 2 := by rw [← hpyth]; ring
          _ = (h * (2 * t * (d / b) * R)) ^ 2 := by rw [h2]
          _ = h ^ 2 * (2 * t * (d / b) * R) ^ 2 := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hh_pos.ne') hhb
    have hrhs_pos : 0 < 2 * t * (d / b) * R := by positivity
    nlinarith only [hr_sq, hr, hrhs_pos]
  have hdist_Owc : dist (A + R • e₁) ω.center = |2 * t - 1| * R := by
    rw [dist_comm, dist_eq_norm]
    have hdiff : ω.center - (A + R • e₁) = ((2 * t - 1) * R) • e₁ := by
      calc ω.center - (A + R • e₁) = (ω.center - A) - R • e₁ := by abel
        _ = (2 * t * R) • e₁ - R • e₁ := by rw [hwc, hu_eq, hv0, zero_smul, add_zero]
        _ = ((2 * t - 1) * R) • e₁ := by rw [← sub_smul]; congr 1; ring
    rw [hdiff, norm_smul, he1, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hR_pos]
  have ht_val : t = b / (b + d) := by
    rw [hdist_Owc, hrad_eq] at hdist_centers
    have heq : |2 * t - 1| + 2 * t * (d / b) = 1 := by
      have : (|2 * t - 1| + 2 * t * (d / b) - 1) * R = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hR_pos.ne']
    rcases le_or_gt (2 * t - 1) 0 with hle | hgt
    · rw [abs_of_nonpos hle] at heq
      have h0 : 2 * t * (d - b) = 0 := by
        have h' := congr_arg (· * b) heq
        field_simp [hb_pos.ne'] at h'
        linarith only [h']
      exfalso
      nlinarith only [h0, ht_pos, hd_lt_b]
    · rw [abs_of_pos hgt] at heq
      have h' := congr_arg (· * b) heq
      field_simp [hb_pos.ne'] at h'
      have hbd : b + d ≠ 0 := by linarith only [hb_pos, hd_pos]
      field_simp [hbd]
      linarith only [h']
  have hmid : midpoint ℝ P Q - A = (t * h) • e₁ := by
    have h1 : (2 : ℝ) • (midpoint ℝ P Q - A) = (P - A) + (Q - A) := by
      rw [midpoint_eq_smul_add, smul_sub, smul_smul, mul_invOf_self, one_smul, two_smul]; abel
    have h2 : (P - A) + (Q - A) = (2 : ℝ) • ((t * h) • e₁) := by
      rw [hPA_eq, hQA_eq, hBA, hCA, smul_add, smul_sub, smul_smul, smul_smul, two_smul]; abel
    rw [h2] at h1
    exact smul_right_injective Pt (by norm_num : (2 : ℝ) ≠ 0) h1
  rw [hmid, ht_val, div_mul_eq_mul_div]

snip end

problem imo1978_p4
    (A B C P Q : Pt)
    (T : Affine.Triangle ℝ Pt) (hT : T.points = ![A, B, C])
    (hABAC : dist A B = dist A C)
    (ω : EuclideanGeometry.Sphere Pt) (hr : 0 < ω.radius)
    (hint : ω.IsIntTangent T.circumsphere)
    (hP_btw : Wbtw ℝ A P B) (hQ_btw : Wbtw ℝ A Q C)
    (hP_tan : ω.IsTangentAt P line[ℝ, A, B])
    (hQ_tan : ω.IsTangentAt Q line[ℝ, A, C]) :
    midpoint ℝ P Q = T.incenter := by
  have hT0 : T.points 0 = A := by simp [hT]
  have hT1 : T.points 1 = B := by simp [hT]
  have hT2 : T.points 2 = C := by simp [hT]
  have hBC_ne : B ≠ C := by
    rw [← hT1, ← hT2]; exact T.independent.injective.ne (by decide)
  have hAB_ne : A ≠ B := by
    rw [← hT0, ← hT1]; exact T.independent.injective.ne (by decide)
  -- Set up the symmetry axis through `A` and `D = midpoint ℝ B C`.
  let D : Pt := midpoint ℝ B C
  let b : ℝ := dist A B
  let h : ℝ := dist A D
  let d : ℝ := dist B D
  have hb_pos : 0 < b := dist_pos.mpr hAB_ne
  have hd_pos : 0 < d := by
    change 0 < dist B (midpoint ℝ B C)
    rw [dist_left_midpoint]
    exact mul_pos (by norm_num) (dist_pos.mpr hBC_ne)
  have hBC_eq : dist B C = 2 * d := by
    change dist B C = 2 * dist B (midpoint ℝ B C)
    rw [dist_left_midpoint]; norm_num; ring
  have hAD_ne : A ≠ D := by
    intro hAD
    have hD_mem : D ∈ line[ℝ, B, C] := AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) B C
    rw [← hAD] at hD_mem
    have hcol : Collinear ℝ ({A, B, C} : Set Pt) :=
      (collinear_insert_iff_of_mem_affineSpan hD_mem).mpr (collinear_pair ℝ B C)
    exact (affineIndependent_iff_not_collinear_set.mp (hT ▸ T.independent)) hcol
  have hh_pos : 0 < h := dist_pos.mpr hAD_ne
  have hCD_eq : C - D = -(B - D) := by
    have h1 : (2 : ℝ) • D = B + C := by
      rw [show D = midpoint ℝ B C from rfl, midpoint_eq_smul_add, smul_smul,
        mul_invOf_self, one_smul]
    rw [two_smul] at h1
    have : (C - D) + (B - D) = 0 := by
      calc (C - D) + (B - D) = (B + C) - (D + D) := by abel
        _ = 0 := by rw [← h1, sub_self]
    exact eq_neg_of_add_eq_zero_left this
  have hDA_perp : ⟪D - A, B - D⟫ = 0 := by
    have hnorm_eq : ‖B - A‖ ^ 2 = ‖C - A‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm B A, dist_comm C A, hABAC]
    have hB : B - A = (D - A) + (B - D) := by abel
    have hC : C - A = (D - A) - (B - D) := by
      calc C - A = (D - A) + (C - D) := by abel
        _ = (D - A) - (B - D) := by rw [hCD_eq]; abel
    rw [hB, hC, norm_add_sq_real (D - A) (B - D), norm_sub_sq_real (D - A) (B - D)] at hnorm_eq
    linarith
  have hpyth : b ^ 2 = h ^ 2 + d ^ 2 := by
    have hB : B - A = (D - A) + (B - D) := by abel
    have hsq := congr_arg (fun x : Pt => ‖x‖ ^ 2) hB
    rw [norm_add_sq_real (D - A) (B - D), hDA_perp, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_eq_norm, dist_comm B A, dist_comm D A] at hsq
    linarith
  let e₁ : Pt := h⁻¹ • (D - A)
  let e₂ : Pt := d⁻¹ • (B - D)
  have he1 : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), ← dist_eq_norm, dist_comm]
    exact inv_mul_cancel₀ hh_pos.ne'
  have he2 : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd_pos.ne'
  have he12 : ⟪e₁, e₂⟫ = 0 := by
    simp [e₁, e₂, real_inner_smul_left, real_inner_smul_right, hDA_perp]
  have hDA : D - A = h • e₁ := by simp [e₁, smul_smul, mul_inv_cancel₀ hh_pos.ne']
  have hBD : B - D = d • e₂ := by simp [e₂, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  have hBA : B - A = h • e₁ + d • e₂ := by
    calc B - A = (D - A) + (B - D) := by abel
      _ = h • e₁ + d • e₂ := by rw [hDA, hBD]
  have hCA : C - A = h • e₁ - d • e₂ := by
    calc C - A = (D - A) + (C - D) := by abel
      _ = (D - A) - (B - D) := by rw [hCD_eq]; abel
      _ = h • e₁ - d • e₂ := by rw [hDA, hBD]
  -- Combine circumcenter, incenter, and tangent circle formulas.
  let R : ℝ := b ^ 2 / (2 * h)
  have hR_pos : 0 < R := div_pos (sq_pos_of_pos hb_pos) (by linarith)
  have h2hR : 2 * h * R = b ^ 2 := by dsimp [R]; field_simp
  obtain ⟨hO_eq, hR_eq⟩ := circumcenter_isosceles T hT hb_pos hh_pos hpyth he1 he2 he12 hBA hCA
  have hinc := incenter_isosceles T hT rfl hABAC.symm hBC_eq hb_pos hd_pos hBA hCA
  have hdist_centers : dist (A + R • e₁) ω.center + ω.radius = R := by
    obtain ⟨K, hK1, hK2, α, ⟨hα0, hα1⟩, hα⟩ := hint
    rw [EuclideanGeometry.mem_sphere] at hK1 hK2
    rw [T.circumsphere_center, T.circumsphere_radius, hO_eq, hR_eq] at hK2
    rw [T.circumsphere_center, hO_eq] at hα
    have h1 : dist (A + R • e₁) ω.center = α * R := by
      rw [← hα, AffineMap.lineMap_apply, dist_comm, dist_eq_norm, vadd_eq_add, vsub_eq_sub,
        add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hα0, ← dist_eq_norm, hK2]
    have h2 : dist ω.center K = (1 - α) * R := by
      rw [← hα, AffineMap.lineMap_apply, dist_comm, dist_eq_norm, vadd_eq_add, vsub_eq_sub]
      have hdiff : K - (α • (K - (A + R • e₁)) + (A + R • e₁)) = (1 - α) • (K - (A + R • e₁)) := by
        module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hK2]
    rw [dist_comm] at h2
    rw [h1, ← hK1, h2]
    ring
  have hmid := midpoint_tangent_circle hb_pos hh_pos hd_pos hR_pos rfl hABAC.symm hpyth h2hR
    he1 he2 he12 hBA hCA ω hr hdist_centers hP_btw hQ_btw hP_tan hQ_tan
  exact sub_left_injective (hmid.trans hinc.symm)

end Imo1978P4
