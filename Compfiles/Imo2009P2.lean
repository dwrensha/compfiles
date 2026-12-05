/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Geometry]
  solutionImportedFrom := "https://github.com/dwrensha/compfiles/pull/234"
}

/-!
# International Mathematical Olympiad 2009, Problem 2

Let ABC be a triangle with circumcenter O. The points P and Q are interior
points of the sides CA and AB respectively. Let K, L, M be the midpoints of
BP, CQ, PQ. Suppose that PQ is tangent to the circumcircle of △KLM.
Prove that OP = OQ.
-/

open scoped RealInnerProductSpace Affine

namespace Imo2009P2

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-- Squared distance in the Euclidean plane, coordinatewise. -/
lemma dist_sq (x y : Pt) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  congr 1 <;> rw [Real.dist_eq, sq_abs]

/-- Inner product in the Euclidean plane, coordinatewise. -/
lemma inner_plane (x y : Pt) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

/-- The problem with the hypotheses unpacked: `O` is equidistant from `A`, `B`, `C`,
and some circle through `K`, `L`, `M` has its radius at `M` perpendicular to `PQ`.
The conclusion is a polynomial identity in coordinates. -/
lemma aux
    (A B C O P Q K L M : Pt)
    (hO : dist O A = dist O B ∧ dist O B = dist O C)
    (hP : Sbtw ℝ C P A) (hQ : Sbtw ℝ A Q B)
    (hK : K = midpoint ℝ B P) (hL : L = midpoint ℝ C Q)
    (hM : M = midpoint ℝ P Q)
    (htan : ∃ s : EuclideanGeometry.Sphere Pt,
      K ∈ s ∧ L ∈ s ∧ M ∈ s ∧ ⟪s.center - M, P - Q⟫ = 0) :
    dist O P = dist O Q := by
  obtain ⟨hOAB, hOBC⟩ := hO
  -- Write `P = (1 - lam) • C + lam • A` and `Q = (1 - mu) • A + mu • B`.
  obtain ⟨hPw, hPC, -⟩ := hP
  obtain ⟨hQw, -, hQB⟩ := hQ
  have hPmem : P ∈ segment ℝ C A := mem_segment_iff_wbtw.mpr hPw
  have hQmem : Q ∈ segment ℝ A B := mem_segment_iff_wbtw.mpr hQw
  rw [segment_eq_image] at hPmem hQmem
  obtain ⟨lam, hlamI, rfl⟩ := hPmem
  obtain ⟨mu, hmuI, rfl⟩ := hQmem
  -- Interiority gives `lam ≠ 0` (else `P = C`) and `mu ≠ 1` (else `Q = B`).
  have hlam : lam ≠ 0 := by
    rintro rfl; simp at hPC
  have hmu : mu ≠ 1 := by
    rintro rfl; simp at hQB
  -- Unpack the tangency hypothesis.
  obtain ⟨s, hsK, hsL, hsM, hT⟩ := htan
  have dK : dist K s.center = s.radius := EuclideanGeometry.mem_sphere.mp hsK
  have dL : dist L s.center = s.radius := EuclideanGeometry.mem_sphere.mp hsL
  have dM : dist M s.center = s.radius := EuclideanGeometry.mem_sphere.mp hsM
  -- Metric relations, squared.
  have h1 : dist O A ^ 2 = dist O B ^ 2 := congrArg (· ^ 2) hOAB
  have h2 : dist O B ^ 2 = dist O C ^ 2 := congrArg (· ^ 2) hOBC
  have d2 : dist s.center K ^ 2 = dist s.center M ^ 2 := by
    rw [dist_comm s.center K, dK, dist_comm s.center M, dM]
  have d3 : dist s.center L ^ 2 = dist s.center M ^ 2 := by
    rw [dist_comm s.center L, dL, dist_comm s.center M, dM]
  -- Expand everything into coordinates.
  simp only [dist_sq] at h1 h2
  simp only [dist_sq, hK, hL, hM, midpoint_eq_smul_add, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at d2 d3
  rw [inner_plane] at hT
  simp only [hM, midpoint_eq_smul_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, invOf_eq_inv] at hT
  -- The key identity, a polynomial consequence of the five relations.
  have key : lam * (1 - mu) * (dist O ((1 - lam) • C + lam • A) ^ 2)
      = lam * (1 - mu) * (dist O ((1 - mu) • A + mu • B) ^ 2) := by
    simp only [dist_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      lam * (1 - mu) * (lam + mu - 1) * h1 - lam * (1 - lam) * (1 - mu) * h2
        - 4 * lam * (1 - mu) * hT + 4 * lam * mu * d2 - 4 * (1 - lam) * (1 - mu) * d3
  have hsq : dist O ((1 - lam) • C + lam • A) ^ 2
      = dist O ((1 - mu) • A + mu • B) ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero hlam (sub_ne_zero.mpr hmu.symm)) key
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hnn1 : (0:ℝ) ≤ dist O ((1 - lam) • C + lam • A) := dist_nonneg
    have hnn2 : (0:ℝ) ≤ dist O ((1 - mu) • A + mu • B) := dist_nonneg
    linarith

snip end

problem imo2009_p2 (A B C P Q K L M : Pt)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hP : Sbtw ℝ C P A) (hQ : Sbtw ℝ A Q B)
    (hK : K = midpoint ℝ B P) (hL : L = midpoint ℝ C Q) (hM : M = midpoint ℝ P Q)
    (ω : EuclideanGeometry.Sphere Pt) (hKω : K ∈ ω) (hLω : L ∈ ω) (hMω : M ∈ ω)
    (htan : ω.IsTangent line[ℝ, P, Q]) :
    dist (⟨_, hABC⟩ : Affine.Triangle ℝ Pt).circumcenter P =
      dist (⟨_, hABC⟩ : Affine.Triangle ℝ Pt).circumcenter Q := by
  set t : Affine.Triangle ℝ Pt := ⟨_, hABC⟩
  -- The circumcenter is equidistant from the vertices.
  have hOA : dist t.circumcenter A = t.circumradius := t.dist_circumcenter_eq_circumradius' 0
  have hOB : dist t.circumcenter B = t.circumradius := t.dist_circumcenter_eq_circumradius' 1
  have hOC : dist t.circumcenter C = t.circumradius := t.dist_circumcenter_eq_circumradius' 2
  -- `M` lies on the line `PQ`, so it is the point of tangency.
  have hMPQ : M ∈ line[ℝ, P, Q] := hM ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
  obtain ⟨X, hX⟩ := htan
  obtain rfl : M = X := hX.eq_of_mem_of_mem hMω hMPQ
  -- So the radius at `M` is perpendicular to `PQ`.
  have h1 : ⟪P - M, M - ω.center⟫ = 0 :=
    hX.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ P Q)
  have h2 : ⟪ω.center - M, P - Q⟫ = 0 := by
    have h3 : P - M = (⅟2 : ℝ) • (P - Q) := by rw [hM, left_sub_midpoint]
    rw [h3, inner_smul_left] at h1
    have h4 : ⟪P - Q, M - ω.center⟫ = 0 := by simpa using h1
    rw [← neg_sub, inner_neg_left, real_inner_comm, h4, neg_zero]
  exact aux A B C _ P Q K L M ⟨hOA.trans hOB.symm, hOB.trans hOC.symm⟩ hP hQ hK hL hM
    ⟨ω, hKω, hLω, hMω, h2⟩

end Imo2009P2
