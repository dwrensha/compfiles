/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 1995, Problem 3

Determine all integers n > 3 for which there exist n points A₁, ..., Aₙ in the plane,
no three collinear, and real numbers r₁, ..., rₙ such that for 1 ≤ i < j < k ≤ n, the
area of triangle AᵢAⱼAₖ is rᵢ + rⱼ + rₖ.
-/

namespace Imo1995P3

open scoped EuclideanGeometry

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
# Solution

For `n = 4` take the vertices of a unit square and `rᵢ = 1/6`.

Suppose there are five such points. By symmetry of the condition, we may permute them so that
`r₀ ≤ r₁ ≤ r₂ ≤ r₃ ≤ r₄`. Let `Dᵢⱼₖ` be twice the signed area of triangle `AᵢAⱼAₖ`, so
`Dᵢⱼₖ² = (2(rᵢ + rⱼ + rₖ))²` and `rᵢ + rⱼ + rₖ > 0`.

For any four points with `rₐ ≤ r_b ≤ r_c ≤ r_d`, the linear identity
`D_{bcd} - D_{acd} + D_{abd} - D_{abc} = 0` between signed areas forces either
`3 rₐ + r_b + r_c + r_d = 0` (when `Aₐ` lies inside `△A_b A_c A_d`) or
`rₐ + r_d = r_b + r_c` (when the four points form a convex quadrilateral).

Applying this dichotomy to `{1, 2, 3, 4}` rules out `3 r₁ + r₂ + r₃ + r₄ = 0` (since adding
`r₀ + r₁ + r₂`, `r₀ + r₁ + r₃`, `r₀ + r₁ + r₄ > 0` would give `r₀ > 0`), so `r₁ + r₄ = r₂ + r₃`.
Applying it to `{0, 2, 3, 4}`, `{0, 1, 2, 3}`, and `{0, 1, 2, 4}` then forces
`r₁ = r₂ = r₃ = r₄`. Hence all six triangles `A₀AᵢAⱼ` (`1 ≤ i < j ≤ 4`) have the same area
`r₀ + 2 r₁ > 0`, which contradicts the Grassmann–Plücker identity
`D₀₁₂ D₀₃₄ - D₀₁₃ D₀₂₄ + D₀₁₄ D₀₂₃ = 0`.
-/

/-- Twice the signed area of the triangle with vertices `p`, `q`, `s`. -/
def det (p q s : Pt) : ℝ := (q 0 - p 0) * (s 1 - p 1) - (s 0 - p 0) * (q 1 - p 1)

lemma det_sq_swap₁₂ (p q s : Pt) : det q p s ^ 2 = det p q s ^ 2 := by
  simp only [det]; ring

lemma det_sq_swap₂₃ (p q s : Pt) : det p s q ^ 2 = det p q s ^ 2 := by
  simp only [det]; ring

/-- Helper for `four_points` once the sign of the first determinant is fixed. -/
private lemma four_points_aux {ra rb rc rd d0 d1 d2 d3 : ℝ}
    (hab : ra ≤ rb) (hbc : rb ≤ rc) (hcd : rc ≤ rd) (pabc : 0 < ra + rb + rc)
    (hlin : d0 - d1 + d2 - d3 = 0)
    (hd0 : d0 = 2 * (rb + rc + rd))
    (hd1 : d1 = 2 * (ra + rc + rd) ∨ d1 = -(2 * (ra + rc + rd)))
    (hd2 : d2 = 2 * (ra + rb + rd) ∨ d2 = -(2 * (ra + rb + rd)))
    (hd3 : d3 = 2 * (ra + rb + rc) ∨ d3 = -(2 * (ra + rb + rc))) :
    3 * ra + rb + rc + rd = 0 ∨ ra + rd = rb + rc := by
  subst hd0
  rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;> rcases hd3 with rfl | rfl
  · right; linarith
  · exfalso; linarith
  · left; linarith
  · right; linarith
  · exfalso; linarith
  · exfalso; linarith
  · right; linarith
  · exfalso; linarith

/-- For any four points ordered by `r`, the linear relation between the signed areas of their
four triangles forces either `3 rₐ + r_b + r_c + r_d = 0` or `rₐ + r_d = r_b + r_c`. -/
lemma four_points (a b c d : Pt) (ra rb rc rd : ℝ)
    (hab : ra ≤ rb) (hbc : rb ≤ rc) (hcd : rc ≤ rd)
    (habc : det a b c ^ 2 = (2 * (ra + rb + rc)) ^ 2) (pabc : 0 < ra + rb + rc)
    (habd : det a b d ^ 2 = (2 * (ra + rb + rd)) ^ 2)
    (hacd : det a c d ^ 2 = (2 * (ra + rc + rd)) ^ 2)
    (hbcd : det b c d ^ 2 = (2 * (rb + rc + rd)) ^ 2) :
    3 * ra + rb + rc + rd = 0 ∨ ra + rd = rb + rc := by
  have hlin : det b c d - det a c d + det a b d - det a b c = 0 := by
    simp only [det]; ring
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hbcd with h0 | h0
  · exact four_points_aux hab hbc hcd pabc hlin h0
      (eq_or_eq_neg_of_sq_eq_sq _ _ hacd)
      (eq_or_eq_neg_of_sq_eq_sq _ _ habd)
      (eq_or_eq_neg_of_sq_eq_sq _ _ habc)
  · exact four_points_aux hab hbc hcd pabc
      (show -det b c d - -det a c d + -det a b d - -det a b c = 0 by linear_combination -hlin)
      (neg_eq_iff_eq_neg.mpr h0)
      (eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [neg_sq]; exact hacd))
      (eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [neg_sq]; exact habd))
      (eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [neg_sq]; exact habc))

/-- Three numbers of the same nonzero magnitude cannot satisfy `a - b + c = 0`. -/
private lemma not_sub_add_eq_zero_of_sq_eq {a b c t : ℝ} (ht : t ≠ 0)
    (ha : a ^ 2 = t ^ 2) (hb : b ^ 2 = t ^ 2) (hc : c ^ 2 = t ^ 2) (h : a - b + c = 0) :
    False := by
  have h2ac : 2 * a * c = -t ^ 2 := by
    linear_combination (a + b + c) * h - ha + hb - hc
  have h3 : 3 * t ^ 4 = 0 := by
    linear_combination -(4 * c ^ 2) * ha - (4 * t ^ 2) * hc + (2 * a * c - t ^ 2) * h2ac
  exact ht (eq_zero_of_pow_eq_zero (n := 4) (by linarith))

/-- There are no five points with the required property (ordered by `r`). -/
lemma no_five (P : Fin 5 → Pt) (r : Fin 5 → ℝ) (hr : Monotone r)
    (hT : ∀ i j k : Fin 5, i < j → j < k →
      det (P i) (P j) (P k) ^ 2 = (2 * (r i + r j + r k)) ^ 2 ∧ 0 < r i + r j + r k) :
    False := by
  have four (i j k l : Fin 5) (hij : i < j) (hjk : j < k) (hkl : k < l) :
      3 * r i + r j + r k + r l = 0 ∨ r i + r l = r j + r k :=
    four_points (P i) (P j) (P k) (P l) (r i) (r j) (r k) (r l)
      (hr hij.le) (hr hjk.le) (hr hkl.le)
      (hT i j k hij hjk).1 (hT i j k hij hjk).2
      (hT i j l hij (hjk.trans hkl)).1
      (hT i k l (hij.trans hjk) hkl).1
      (hT j k l hjk hkl).1
  have h01 : r 0 ≤ r 1 := hr (by decide)
  have h12 : r 1 ≤ r 2 := hr (by decide)
  have h23 : r 2 ≤ r 3 := hr (by decide)
  have h34 : r 3 ≤ r 4 := hr (by decide)
  have p012 := (hT 0 1 2 (by decide) (by decide)).2
  have p013 := (hT 0 1 3 (by decide) (by decide)).2
  have p014 := (hT 0 1 4 (by decide) (by decide)).2
  have e1234 : r 1 + r 4 = r 2 + r 3 := by
    rcases four 1 2 3 4 (by decide) (by decide) (by decide) with h | h
    · linarith
    · exact h
  have heq : r 1 = r 2 ∧ r 2 = r 3 ∧ r 3 = r 4 := by
    rcases four 0 2 3 4 (by decide) (by decide) (by decide) with h0234 | h0234
    · rcases four 0 1 2 3 (by decide) (by decide) (by decide) with h0123 | h0123
      · exact ⟨by linarith, by linarith, by linarith⟩
      · linarith
    · rcases four 0 1 2 3 (by decide) (by decide) (by decide) with h0123 | h0123
      · linarith
      · rcases four 0 1 2 4 (by decide) (by decide) (by decide) with h0124 | h0124
        · linarith
        · exact ⟨by linarith, by linarith, by linarith⟩
  rcases heq with ⟨e12, e23, e34⟩
  have GP : det (P 0) (P 1) (P 2) * det (P 0) (P 3) (P 4) -
      det (P 0) (P 1) (P 3) * det (P 0) (P 2) (P 4) +
      det (P 0) (P 1) (P 4) * det (P 0) (P 2) (P 3) = 0 := by
    simp only [det]; ring
  set s := 2 * (r 0 + 2 * r 1)
  have d0 (i j : Fin 5) (hi : 0 < i) (hij : i < j) (hri : r i = r 1) (hrj : r j = r 1) :
      det (P 0) (P i) (P j) ^ 2 = s ^ 2 := by
    rw [(hT 0 i j hi hij).1, hri, hrj, show r 0 + r 1 + r 1 = r 0 + 2 * r 1 by ring]
  have e2 : r 2 = r 1 := e12.symm
  have e3 : r 3 = r 1 := e23.symm.trans e2
  have e4 : r 4 = r 1 := e34.symm.trans e3
  have mul_sq {x y : ℝ} (hx : x ^ 2 = s ^ 2) (hy : y ^ 2 = s ^ 2) :
      (x * y) ^ 2 = (s ^ 2) ^ 2 := by
    rw [mul_pow, hx, hy, ← sq]
  refine not_sub_add_eq_zero_of_sq_eq (t := s ^ 2) (pow_ne_zero 2 (by linarith)) ?_ ?_ ?_ GP
  · exact mul_sq (d0 1 2 (by decide) (by decide) rfl e2) (d0 3 4 (by decide) (by decide) e3 e4)
  · exact mul_sq (d0 1 3 (by decide) (by decide) rfl e3) (d0 2 4 (by decide) (by decide) e2 e4)
  · exact mul_sq (d0 1 4 (by decide) (by decide) rfl e4) (d0 2 3 (by decide) (by decide) e2 e3)

/-- The area of a triangle in coordinates. -/
lemma two_mul_volume_sq (p₁ p₂ p₃ : Pt) (h : AffineIndependent ℝ ![p₁, p₂, p₃]) :
    (2 * (⟨_, h⟩ : Affine.Triangle ℝ Pt).volume) ^ 2 = det p₁ p₂ p₃ ^ 2 := by
  have hv := Affine.Triangle.volume_eq_mul_sin (⟨_, h⟩ : Affine.Triangle ℝ Pt)
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  change _ = 2⁻¹ * dist p₁ p₂ * dist p₂ p₃ * Real.sin (∠ p₁ p₂ p₃) at hv
  have L := EuclideanGeometry.law_cos p₁ p₂ p₃
  have S := Real.sin_sq_add_cos_sq (∠ p₁ p₂ p₃)
  have ha : dist p₁ p₂ ^ 2 = (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hc : dist p₂ p₃ ^ 2 = (p₂ 0 - p₃ 0) ^ 2 + (p₂ 1 - p₃ 1) ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hb : dist p₁ p₃ ^ 2 = (p₁ 0 - p₃ 0) ^ 2 + (p₁ 1 - p₃ 1) ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rw [dist_comm p₃ p₂] at L
  rw [hv]
  generalize dist p₁ p₂ = a at *
  generalize dist p₂ p₃ = c at *
  generalize dist p₁ p₃ = b at *
  generalize Real.sin (∠ p₁ p₂ p₃) = s at *
  generalize Real.cos (∠ p₁ p₂ p₃) = k at *
  have e : a ^ 2 * c ^ 2 * s ^ 2 = a ^ 2 * c ^ 2 - ((a ^ 2 + c ^ 2 - b ^ 2) / 2) ^ 2 := by
    linear_combination (a ^ 2 * c ^ 2) * S - ((a ^ 2 + c ^ 2 - b ^ 2) / 2 + a * c * k) / 2 * L
  rw [show (2 * (2⁻¹ * a * c * s)) ^ 2 = a ^ 2 * c ^ 2 * s ^ 2 by ring, e, ha, hc, hb]
  simp only [det]
  ring

lemma affineIndependent_of_det_ne_zero (p₁ p₂ p₃ : Pt) (h : det p₁ p₂ p₃ ≠ 0) :
    AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p₁) (by simp)).1 hc
  obtain ⟨r₂, h2⟩ := hv p₂ (by simp)
  obtain ⟨r₃, h3⟩ := hv p₃ (by simp)
  apply h
  rw [h2, h3]
  simp only [det, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

snip end

determine solution : Set ℕ := {4}

problem imo1995_p3 (n : ℕ) (hn : 3 < n) :
    n ∈ solution ↔ ∃ (A : Fin n → Pt) (r : Fin n → ℝ), ∀ i j k : Fin n, i < j → j < k →
      ∃ h : AffineIndependent ℝ ![A i, A j, A k],
        (⟨_, h⟩ : Affine.Triangle ℝ Pt).volume = r i + r j + r k := by
  constructor
  · rintro rfl
    -- The vertices of a unit square.
    have key : ∀ p₁ p₂ p₃ : Pt, det p₁ p₂ p₃ = 1 →
        ∃ h : AffineIndependent ℝ ![p₁, p₂, p₃],
          (⟨_, h⟩ : Affine.Triangle ℝ Pt).volume = 1 / 6 + 1 / 6 + 1 / 6 := by
      intro p₁ p₂ p₃ hd
      have hI := affineIndependent_of_det_ne_zero p₁ p₂ p₃ (by rw [hd]; norm_num)
      refine ⟨hI, ?_⟩
      have h4 := two_mul_volume_sq p₁ p₂ p₃ hI
      rw [hd] at h4
      have hp := (⟨_, hI⟩ : Affine.Triangle ℝ Pt).volume_pos
      have h0 : (2 * (⟨_, hI⟩ : Affine.Triangle ℝ Pt).volume - 1) *
          (2 * (⟨_, hI⟩ : Affine.Triangle ℝ Pt).volume + 1) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 h0 with h | h <;> linarith
    refine ⟨![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]], fun _ ↦ 1 / 6, ?_⟩
    intro i j k hij hjk
    apply key
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hij (by decide)
      | exact absurd hjk (by decide)
      | simp [det]
  · rintro ⟨A, r, h⟩
    by_contra hn4
    have h5 : 5 ≤ n := by
      have : n ≠ 4 := hn4
      lia
    have T : ∀ i j k : Fin n, i < j → j < k →
        det (A i) (A j) (A k) ^ 2 = (2 * (r i + r j + r k)) ^ 2 ∧ 0 < r i + r j + r k := by
      intro i j k hij hjk
      obtain ⟨hI, hv⟩ := h i j k hij hjk
      rw [← hv]
      exact ⟨(two_mul_volume_sq _ _ _ hI).symm, Affine.Simplex.volume_pos _⟩
    have T_symm : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        det (A i) (A j) (A k) ^ 2 = (2 * (r i + r j + r k)) ^ 2 ∧ 0 < r i + r j + r k := by
      have step : ∀ i j k : Fin n, i < j → i ≠ k → j ≠ k →
          det (A i) (A j) (A k) ^ 2 = (2 * (r i + r j + r k)) ^ 2 ∧ 0 < r i + r j + r k := by
        intro i j k hij hik hjk
        rcases lt_or_gt_of_ne hjk with hjk | hkj
        · exact T i j k hij hjk
        · rw [det_sq_swap₂₃, show r i + r j + r k = r i + r k + r j by ring]
          rcases lt_or_gt_of_ne hik with hik | hki
          · exact T i k j hik hkj
          · rw [det_sq_swap₁₂, show r i + r k + r j = r k + r i + r j by ring]
            exact T k i j hki hij
      intro i j k hij hik hjk
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact step i j k hij hik hjk
      · rw [det_sq_swap₁₂, show r i + r j + r k = r j + r i + r k by ring]
        exact step j i k hji hjk hik
    let f : Fin 5 → Fin n := Fin.castLE h5
    let σ : Equiv.Perm (Fin 5) := Tuple.sort (r ∘ f)
    refine no_five (fun k ↦ A (f (σ k))) (fun k ↦ r (f (σ k))) (Tuple.monotone_sort (r ∘ f)) ?_
    intro i j k hij hjk
    have hinj : Function.Injective (fun m ↦ f (σ m)) :=
      (Fin.castLE_injective h5).comp σ.injective
    exact T_symm _ _ _ (hinj.ne hij.ne) (hinj.ne (hij.trans hjk).ne) (hinj.ne hjk.ne)

end Imo1995P3
