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
# International Mathematical Olympiad 2013, Problem 4

Let ABC be an acute-angled triangle with orthocenter H, and let W be a point on the
side BC, lying strictly between B and C. The points M and N are the feet of the
altitudes from B and C, respectively. Denote by ω₁ the circumcircle of BWN, and
let X be the point on ω₁ such that WX is a diameter of ω₁. Analogously, denote by ω₂
the circumcircle of CWM, and let Y be the point on ω₂ such that WY is a diameter of ω₂.
Prove that X, Y and H are collinear.
-/

namespace Imo2013P4

open EuclideanGeometry

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
# Solution

We show that `XH ⊥ AW`; by symmetry `YH ⊥ AW` too, and so `X`, `Y`, `H` are collinear.

Since `WX` is a diameter of `ω₁`, Thales' theorem gives `⟪W - B, X - B⟫ = 0` and
`⟪W - N, X - N⟫ = 0`. Also `H - N ⊥ AB` and `H - A ⊥ BC`. Write all vectors relative to `N`,
and let `d = B - A`, so `A - N = -r d` and `B - N = (1 - r) d` where `r ≠ 1` because the angle
at `B` is not a right angle. Expanding these four relations and eliminating gives
`⟪X - H, W - A⟫ = 0`.
-/

section

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

/-- Thales' theorem, in terms of inner products. -/
lemma mem_iff_inner {s : Sphere P} {p₁ p₂ p₃ : P} (hd : s.IsDiameter p₁ p₃) :
    p₂ ∈ s ↔ inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂) = 0 := by
  rw [← Sphere.thales_theorem hd, EuclideanGeometry.angle,
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]

/-- A point of an altitude of a triangle, minus the vertex, is orthogonal to the opposite side. -/
lemma inner_of_mem_altitude (t : Affine.Triangle ℝ P) {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i)
    {p : P} (hp : p ∈ t.altitude i) : inner ℝ (p -ᵥ t.points i) (t.points j -ᵥ t.points k) = 0 := by
  rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk'] at hp
  exact Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_image_of_mem _ hj))
      (mem_affineSpan ℝ (Set.mem_image_of_mem _ hk))) hp.1

/-- The vector computation, with all vectors taken relative to `N`. -/
lemma core {x w h d : V} {r : ℝ} (hr : r ≠ 1)
    (h1 : inner ℝ (w - (1 - r) • d) (x - (1 - r) • d) = 0) (h2 : inner ℝ w x = 0)
    (h3 : inner ℝ h d = 0) (h4 : inner ℝ ((-r) • d - h) (w - (1 - r) • d) = 0) :
    inner ℝ (x - h) (w - (-r) • d) = 0 := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm d w, real_inner_comm d x, real_inner_comm d h, real_inner_comm w x,
    real_inner_comm w h] at *
  have h5 : inner ℝ d x = (1 - r) * inner ℝ d d - inner ℝ d w :=
    mul_left_cancel₀ (sub_ne_zero.2 hr.symm) (by linear_combination h2 - h1)
  linear_combination h2 + r * h5 + h4 - h3

include V in
/-- `XH ⊥ AW`. -/
lemma perp {A B C W N X H : P} {r s : ℝ} (hN : N = AffineMap.lineMap A B r) (hr : r ≠ 1)
    (hW : W = AffineMap.lineMap B C s)
    (hXB : inner ℝ (W -ᵥ B) (X -ᵥ B) = 0) (hXN : inner ℝ (W -ᵥ N) (X -ᵥ N) = 0)
    (hHN : inner ℝ (H -ᵥ N) (B -ᵥ A) = 0) (hAH : inner ℝ (H -ᵥ A) (B -ᵥ C) = 0) :
    inner ℝ (X -ᵥ H) (W -ᵥ A) = 0 := by
  have eB : B -ᵥ N = (1 - r) • (B -ᵥ A) := by rw [hN, AffineMap.right_vsub_lineMap]
  have eA : A -ᵥ N = (-r) • (B -ᵥ A) := by
    rw [hN, AffineMap.left_vsub_lineMap, ← neg_vsub_eq_vsub_rev B A, smul_neg, neg_smul]
  have h4 : inner ℝ (A -ᵥ H) (W -ᵥ B) = 0 := by
    rw [hW, AffineMap.lineMap_vsub_left, real_inner_smul_right, ← neg_vsub_eq_vsub_rev H A,
      ← neg_vsub_eq_vsub_rev B C, inner_neg_left, inner_neg_right, neg_neg, hAH, mul_zero]
  rw [← vsub_sub_vsub_cancel_right W B N, ← vsub_sub_vsub_cancel_right X B N, eB] at hXB
  rw [← vsub_sub_vsub_cancel_right A H N, ← vsub_sub_vsub_cancel_right W B N, eA, eB] at h4
  rw [← vsub_sub_vsub_cancel_right X H N, ← vsub_sub_vsub_cancel_right W A N, eA]
  exact core hr hXB hXN hHN h4

end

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

/-- The foot of the altitude from `p k` lies on the line through `p i` and `p j`, is not `p j`,
and its join with the orthocenter is perpendicular to that line. -/
lemma foot_props (t : Affine.Triangle ℝ Pt) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hB : ∠ (t.points i) (t.points j) (t.points k) < Real.pi / 2) :
    ∃ r : ℝ, t.altitudeFoot k = AffineMap.lineMap (t.points i) (t.points j) r ∧ r ≠ 1 ∧
      inner ℝ (t.orthocenter -ᵥ t.altitudeFoot k) (t.points j -ᵥ t.points i) = 0 := by
  have hN := t.altitudeFoot_mem_affineSpan_image_compl k
  have he : ({k}ᶜ : Set (Fin 3)) = {i, j} := by grind
  rw [he, Set.image_pair] at hN
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hN
  have hN2 : inner ℝ (t.altitudeFoot k -ᵥ t.points k) (t.points j -ᵥ t.points i) = 0 :=
    inner_of_mem_altitude t hjk hik (t.altitudeFoot_mem_altitude k)
  have hH2 : inner ℝ (t.orthocenter -ᵥ t.points k) (t.points j -ᵥ t.points i) = 0 :=
    inner_of_mem_altitude t hjk hik t.orthocenter_mem_altitude
  refine ⟨r, hr.symm, ?_, ?_⟩
  · rintro rfl
    rw [← hr, AffineMap.lineMap_apply_one] at hN2
    apply hB.ne
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      ← neg_vsub_eq_vsub_rev (t.points j) (t.points i),
      ← neg_vsub_eq_vsub_rev (t.points j) (t.points k), inner_neg_left, inner_neg_right,
      neg_neg, real_inner_comm, hN2]
  · rw [← vsub_sub_vsub_cancel_right _ _ (t.points k), inner_sub_left, hH2, hN2, sub_zero]

snip end

problem imo2013_p4 (A B C W X Y : Pt) (hABC : AffineIndependent ℝ ![A, B, C])
    (hacute : (⟨_, hABC⟩ : Affine.Triangle ℝ Pt).AcuteAngled)
    (hW : Sbtw ℝ B W C) (ω₁ ω₂ : Sphere Pt)
    (hB : B ∈ ω₁) (hN : (⟨_, hABC⟩ : Affine.Triangle ℝ Pt).altitudeFoot 2 ∈ ω₁)
    (hX : ω₁.IsDiameter W X)
    (hC : C ∈ ω₂) (hM : (⟨_, hABC⟩ : Affine.Triangle ℝ Pt).altitudeFoot 1 ∈ ω₂)
    (hY : ω₂.IsDiameter W Y) :
    Collinear ℝ {X, Y, Affine.Triangle.orthocenter (⟨_, hABC⟩ : Affine.Triangle ℝ Pt)} := by
  set t : Affine.Triangle ℝ Pt := ⟨_, hABC⟩
  obtain ⟨r, hNr, hr, hHN⟩ := foot_props t (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) (hacute 0 1 2 (by decide) (by decide) (by decide))
  obtain ⟨r', hMr, hr', hHM⟩ := foot_props t (i := 0) (j := 2) (k := 1) (by decide) (by decide)
    (by decide) (hacute 0 2 1 (by decide) (by decide) (by decide))
  change t.altitudeFoot 2 = AffineMap.lineMap A B r at hNr
  change t.altitudeFoot 1 = AffineMap.lineMap A C r' at hMr
  change inner ℝ (t.orthocenter -ᵥ t.altitudeFoot 2) (B -ᵥ A) = 0 at hHN
  change inner ℝ (t.orthocenter -ᵥ t.altitudeFoot 1) (C -ᵥ A) = 0 at hHM
  obtain ⟨s, -, hs⟩ := hW.wbtw
  have hs' : W = AffineMap.lineMap C B (1 - s) := by rw [AffineMap.lineMap_apply_one_sub, hs]
  have hAH : inner ℝ (t.orthocenter -ᵥ A) (B -ᵥ C) = 0 :=
    inner_of_mem_altitude t (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      t.orthocenter_mem_altitude
  have hAH' : inner ℝ (t.orthocenter -ᵥ A) (C -ᵥ B) = 0 :=
    inner_of_mem_altitude t (i := 0) (j := 2) (k := 1) (by decide) (by decide)
      t.orthocenter_mem_altitude
  -- Both `XH` and `YH` are perpendicular to `AW`.
  have hX1 : inner ℝ (X -ᵥ t.orthocenter) (W -ᵥ A) = 0 :=
    perp (V := Pt) hNr hr hs.symm ((mem_iff_inner hX).1 hB) ((mem_iff_inner hX).1 hN) hHN hAH
  have hY1 : inner ℝ (Y -ᵥ t.orthocenter) (W -ᵥ A) = 0 :=
    perp (V := Pt) hMr hr' hs' ((mem_iff_inner hY).1 hC) ((mem_iff_inner hY).1 hM) hHM hAH'
  have hWA : W -ᵥ A ≠ 0 := by
    rw [vsub_ne_zero]
    rintro rfl
    exact affineIndependent_iff_not_collinear_set.1 hABC
      (collinear_insert_of_mem_affineSpan_pair hW.wbtw.mem_affineSpan)
  by_cases hYH : Y = t.orthocenter
  · rw [hYH, Set.pair_eq_singleton]
    exact collinear_pair ℝ _ _
  · obtain ⟨c, hc⟩ := exists_smul_of_inner_eq_zero hWA (vsub_ne_zero.2 hYH) hX1 hY1
    apply collinear_insert_of_mem_affineSpan_pair
    rw [Set.pair_comm]
    have hXc : X = AffineMap.lineMap t.orthocenter Y c := by
      rw [AffineMap.lineMap_apply, ← hc, vsub_vadd]
    rw [hXc]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

end Imo2013P4
