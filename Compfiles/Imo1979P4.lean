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
# International Mathematical Olympiad 1979, Problem 4

Given a plane π, a point P in this plane, and a point Q not in π,
find all points R in π such that the ratio (QP + PR) / QR is a maximum.
-/

namespace Imo1979P4

open scoped RealInnerProductSpace

abbrev Pt := EuclideanSpace ℝ (Fin 3)

/-- The points `R` of `π` with `PR = PQ` such that the foot of the perpendicular
from `Q` to `π` lies on the ray from `P` through `R`. If that foot is not `P`,
this is a single point; otherwise it is a circle centered at `P`. -/
determine solution_set (π : AffineSubspace ℝ Pt) (P Q : Pt) : Set Pt :=
  { R | R ∈ π ∧ dist P R = dist P Q ∧
        ∃ t : ℝ, 0 ≤ t ∧ Q -ᵥ AffineMap.lineMap P R t ∈ π.directionᗮ }

snip begin

/-
# Solution

Let `v = Q - P`, let `D` be the direction of `π`, and let `h` be the orthogonal
projection of `v` onto `D`, so that `‖h‖ < ‖v‖`. For `R ∈ π`, put `w = R - P ∈ D`.
Then `⟪v, w⟫ = ⟪h, w⟫` and we have the identity

  `2‖v‖‖v - w‖² - (‖v‖ + ‖w‖)²(‖v‖ - ‖h‖)`
     `= (‖v‖ + ‖h‖)(‖v‖ - ‖w‖)² + 4‖v‖(‖h‖‖w‖ - ⟪h, w⟫)`.

The right-hand side is nonnegative, so the square of the ratio is at most
`2‖v‖ / (‖v‖ - ‖h‖)`, with equality iff `‖w‖ = ‖v‖` and `⟪h, w⟫ = ‖h‖‖w‖`,
that is, iff `‖w‖ = ‖v‖` and `h` is a nonnegative multiple of `w`.
-/

lemma key (D : Submodule ℝ Pt) (v h w : Pt) (hn : v - h ∈ Dᗮ) (hw : w ∈ D) :
    2 * ‖v‖ * ‖v - w‖ ^ 2 - (‖v‖ + ‖w‖) ^ 2 * (‖v‖ - ‖h‖) =
      (‖v‖ + ‖h‖) * (‖v‖ - ‖w‖) ^ 2 + 4 * ‖v‖ * (‖h‖ * ‖w‖ - ⟪h, w⟫) := by
  have h1 : ⟪v - h, w⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hw hn
  rw [inner_sub_left] at h1
  have h2 : ⟪v, w⟫ = ⟪h, w⟫ := by linarith
  rw [norm_sub_sq_real, h2]
  ring

snip end

problem imo1979_p4 (π : AffineSubspace ℝ Pt) (hπ : Module.finrank ℝ π.direction = 2)
    (P Q : Pt) (hP : P ∈ π) (hQ : Q ∉ π) :
    { R | R ∈ π ∧ IsMaxOn (fun X ↦ (dist Q P + dist P X) / dist Q X) π R } =
      solution_set π P Q := by
  set D := π.direction with hD
  set v := Q - P with hv
  obtain ⟨h, hhD, hn⟩ : ∃ h ∈ D, v - h ∈ Dᗮ :=
    ⟨D.starProjection v, D.starProjection_apply_mem v, D.sub_starProjection_mem_orthogonal v⟩
  have hvD : v ∉ D := fun hc ↦ hQ (by
    have := AffineSubspace.vadd_mem_of_mem_direction hc hP
    simpa [hv] using this)
  have hd : 0 < ‖v‖ := norm_pos_iff.mpr (fun h0 ↦ hvD (h0 ▸ D.zero_mem))
  have hah : ‖h‖ < ‖v‖ := by
    have h1 : ⟪v - h, h⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hhD hn
    have h2 : ‖v‖ ^ 2 = ‖h‖ ^ 2 + ‖v - h‖ ^ 2 := by
      have := norm_add_sq_real h (v - h)
      rw [real_inner_comm, h1] at this
      simpa using this
    have h3 : 0 < ‖v - h‖ := norm_pos_iff.mpr (fun h0 ↦ hvD (by rwa [sub_eq_zero.mp h0]))
    by_contra hc
    nlinarith [norm_nonneg h]
  have hf : ∀ X, (dist Q P + dist P X) / dist Q X =
      (‖v‖ + ‖X - P‖) / ‖v - (X - P)‖ := by
    intro X
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev P X]
    congr 2
    simp [hv]
  have hline : ∀ (t : ℝ) (R : Pt), Q -ᵥ AffineMap.lineMap P R t = v - t • (R - P) := by
    intro t R
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, vsub_eq_sub, hv]
    abel
  have hg0 : ∀ w, 0 ≤ (‖v‖ + ‖w‖) / ‖v - w‖ := fun w ↦ by positivity
  have hbound : ∀ w ∈ D, ((‖v‖ + ‖w‖) / ‖v - w‖) ^ 2 ≤ 2 * ‖v‖ / (‖v‖ - ‖h‖) ∧
      (((‖v‖ + ‖w‖) / ‖v - w‖) ^ 2 = 2 * ‖v‖ / (‖v‖ - ‖h‖) ↔
        ‖w‖ = ‖v‖ ∧ ⟪h, w⟫ = ‖h‖ * ‖w‖) := by
    intro w hw
    have hE := key D v h w hn hw
    have hpos : 0 < ‖v - w‖ :=
      norm_pos_iff.mpr (fun h0 ↦ hvD (by rwa [sub_eq_zero.mp h0]))
    have hpos' : 0 < ‖v‖ - ‖h‖ := sub_pos.mpr hah
    have n1 : 0 ≤ (‖v‖ + ‖h‖) * (‖v‖ - ‖w‖) ^ 2 := by positivity
    have n2 : 0 ≤ 4 * ‖v‖ * (‖h‖ * ‖w‖ - ⟪h, w⟫) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (real_inner_le_norm h w))
    rw [div_pow, div_le_div_iff₀ (by positivity) hpos', div_eq_div_iff (by positivity) hpos'.ne']
    refine ⟨by linarith, fun he ↦ ?_, fun ⟨e1, e2⟩ ↦ ?_⟩
    · have z1 : (‖v‖ + ‖h‖) * (‖v‖ - ‖w‖) ^ 2 = 0 := by linarith
      have z2 : 4 * ‖v‖ * (‖h‖ * ‖w‖ - ⟪h, w⟫) = 0 := by linarith
      have hvh : 0 < ‖v‖ + ‖h‖ := by positivity
      have z3 : ‖v‖ - ‖w‖ = 0 := by
        simpa [hvh.ne'] using z1
      have z4 : ‖h‖ * ‖w‖ - ⟪h, w⟫ = 0 := by
        simpa [hd.ne'] using z2
      exact ⟨by linarith, by linarith⟩
    · have z1 : (‖v‖ + ‖h‖) * (‖v‖ - ‖w‖) ^ 2 = 0 := by rw [e1]; ring
      have z2 : 4 * ‖v‖ * (‖h‖ * ‖w‖ - ⟪h, w⟫) = 0 := by rw [e2]; ring
      linarith
  ext R
  simp only [Set.mem_ofPred_eq, solution_set]
  constructor
  · rintro ⟨hR, hmax⟩
    have hw : R - P ∈ D := AffineSubspace.vsub_mem_direction hR hP
    obtain ⟨w0, hw0, hw0n, hw0i⟩ : ∃ w0 ∈ D, ‖w0‖ = ‖v‖ ∧ ⟪h, w0⟫ = ‖h‖ * ‖w0‖ := by
      by_cases hz : h = 0
      · have hDb : D ≠ ⊥ := by
          intro hb
          rw [hb] at hπ
          simp at hπ
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDb
        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        refine ⟨(‖v‖ / ‖x‖) • x, D.smul_mem _ hx, ?_, by simp [hz]⟩
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      · have hhn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        refine ⟨(‖v‖ / ‖h‖) • h, D.smul_mem _ hhD, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          field_simp
    have hS : w0 + P ∈ π := AffineSubspace.vadd_mem_of_mem_direction hw0 hP
    have hle : (‖v‖ + ‖w0‖) / ‖v - w0‖ ≤ (‖v‖ + ‖R - P‖) / ‖v - (R - P)‖ := by
      have := hmax hS
      simp only [Set.mem_ofPred_eq] at this
      rw [hf, hf] at this
      simpa using this
    have hsq := pow_le_pow_left₀ (hg0 w0) hle 2
    rw [((hbound w0 hw0).2).mpr ⟨hw0n, hw0i⟩] at hsq
    obtain ⟨e1, e2⟩ := ((hbound _ hw).2).mp (le_antisymm (hbound _ hw).1 hsq)
    refine ⟨hR, ?_, ‖h‖ / ‖v‖, by positivity, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, norm_sub_rev P R, norm_sub_rev P Q, e1]
    · rw [hline]
      have e3 := inner_eq_norm_mul_iff_real.mp e2
      rw [e1] at e3
      have : (‖h‖ / ‖v‖) • (R - P) = h := by
        rw [div_eq_inv_mul, mul_smul, ← e3, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      rw [this]
      exact hn
  · rintro ⟨hR, hdist, t, ht, hmem⟩
    refine ⟨hR, ?_⟩
    have hw : R - P ∈ D := AffineSubspace.vsub_mem_direction hR hP
    rw [hline] at hmem
    have e1 : ‖R - P‖ = ‖v‖ := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev P R, norm_sub_rev P Q] at hdist
      exact hdist
    have hx : h - t • (R - P) = 0 := by
      have m1 : h - t • (R - P) ∈ D := D.sub_mem hhD (D.smul_mem _ hw)
      have m2 : h - t • (R - P) ∈ Dᗮ := by
        have := Dᗮ.sub_mem hmem hn
        convert this using 1
        abel
      exact inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal m1 m2)
    have hx' : h = t • (R - P) := sub_eq_zero.mp hx
    have e2 : ⟪h, R - P⟫ = ‖h‖ * ‖R - P‖ := by
      rw [hx', real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht]
      ring
    have heq := ((hbound _ hw).2).mpr ⟨e1, e2⟩
    intro S hS
    simp only [Set.mem_ofPred_eq]
    rw [hf, hf]
    have hwS : S - P ∈ D := AffineSubspace.vsub_mem_direction hS hP
    refine (pow_le_pow_iff_left₀ (hg0 _) (hg0 _) two_ne_zero).mp ?_
    rw [heq]
    exact (hbound _ hwS).1

end Imo1979P4
