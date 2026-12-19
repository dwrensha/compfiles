/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1967, Problem 2

Prove that if one and only one edge of a tetrahedron is greater than 1,
then its volume is ≤ 1/8.
-/

namespace Imo1967P2

abbrev Pt := EuclideanSpace ℝ (Fin 3)

snip begin

/-- The height of a simplex from vertex `i` is at most the distance from that vertex
to any point in the affine span of the opposite face. -/
lemma height_le_dist_of_mem {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ Pt n)
    (i : Fin (n + 1)) {M : Pt} (hM : M ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points)) :
    s.height i ≤ dist (s.points i) M := by
  have hsq := EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
    (s.points i) hM
  rw [dist_comm M (s.points i)] at hsq
  have hle : dist (s.points i) (EuclideanGeometry.orthogonalProjection
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)) ^ 2 ≤
      dist (s.points i) M ^ 2 := by
    nlinarith [sq_nonneg (dist M (EuclideanGeometry.orthogonalProjection
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i) : Pt))]
  change dist (s.points i) (EuclideanGeometry.orthogonalProjection
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i)) ≤ dist (s.points i) M
  nlinarith [dist_nonneg (x := s.points i) (y := M),
    dist_nonneg (x := s.points i) (y := (EuclideanGeometry.orthogonalProjection
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) (s.points i) : Pt))]

/-- Apollonius / parallelogram bound: if `dist P C ≤ 1` and `dist P D ≤ 1`, then
`dist P (midpoint ℝ C D) ^ 2 ≤ 1 - dist C D ^ 2 / 4`. -/
lemma dist_midpoint_sq_le {P C D : Pt} (hC : dist P C ≤ 1) (hD : dist P D ≤ 1) :
    dist P (midpoint ℝ C D) ^ 2 ≤ 1 - dist C D ^ 2 / 4 := by
  have hpar := parallelogram_law_with_norm ℝ (P - C) (P - D)
  have hsum : (P - C) + (P - D) = (2 : ℝ) • (P - midpoint ℝ C D) := by
    rw [midpoint_eq_smul_add, smul_sub, smul_smul, mul_invOf_self, one_smul, two_smul]
    abel
  have hsub : (P - C) - (P - D) = D - C := by abel
  rw [hsum, hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    mul_pow, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm D C] at hpar
  have hC2 : dist P C ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := P) (y := C)]
  have hD2 : dist P D ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := P) (y := D)]
  linarith

/-- If the five edges other than `(0, 1)` of a tetrahedron have length at most `1`,
then its volume is at most `1 / 8`. -/
lemma volume_le_of_edges_le_one (T : Affine.Simplex ℝ Pt 3)
    (h02 : dist (T.points 0) (T.points 2) ≤ 1)
    (h03 : dist (T.points 0) (T.points 3) ≤ 1)
    (h12 : dist (T.points 1) (T.points 2) ≤ 1)
    (h13 : dist (T.points 1) (T.points 3) ≤ 1)
    (h23 : dist (T.points 2) (T.points 3) ≤ 1) :
    T.volume ≤ 1 / 8 := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let D := T.points 3
  let M := midpoint ℝ C D
  let x := dist C D
  have hx0 : 0 ≤ x := dist_nonneg
  have hx1 : x ≤ 1 := h23
  -- Express `T.volume = (1/6) * h_A * h_B * x` using the recursive height formula twice.
  let F := T.faceOpposite 0
  let E := F.faceOpposite 0
  have hE0 : E.points 0 = C := by
    simp [E, F, C, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hE1 : E.points 1 = D := by
    simp [E, F, D, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hF0 : F.points 0 = B := by
    simp [F, B, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hF1 : F.points 1 = C := by
    simp [F, C, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hF2 : F.points 2 = D := by
    simp [F, D, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have hvol : T.volume = 6⁻¹ * T.height 0 * F.height 0 * x := by
    rw [T.volume_eq 0, F.volume_eq 0, E.volume_eq_dist, hE0, hE1]
    push_cast
    ring
  -- `M` lies in the affine span of both `F` (face `BCD`) and `E` (edge `CD`).
  have hM_pair : M ∈ affineSpan ℝ ({C, D} : Set Pt) :=
    AffineMap.lineMap_mem_affineSpan_pair (⅟2 : ℝ) C D
  have hC_E : C ∈ affineSpan ℝ (Set.range E.points) :=
    subset_affineSpan ℝ _ ⟨0, hE0⟩
  have hD_E : D ∈ affineSpan ℝ (Set.range E.points) :=
    subset_affineSpan ℝ _ ⟨1, hE1⟩
  have hM_E : M ∈ affineSpan ℝ (Set.range E.points) :=
    affineSpan_le.mpr (Set.pair_subset hC_E hD_E) hM_pair
  have hC_F : C ∈ affineSpan ℝ (Set.range F.points) :=
    subset_affineSpan ℝ _ ⟨1, hF1⟩
  have hD_F : D ∈ affineSpan ℝ (Set.range F.points) :=
    subset_affineSpan ℝ _ ⟨2, hF2⟩
  have hM_F : M ∈ affineSpan ℝ (Set.range F.points) :=
    affineSpan_le.mpr (Set.pair_subset hC_F hD_F) hM_pair
  -- Bound both heights by `√(1 - x^2 / 4)`.
  have hA_le : T.height 0 ≤ dist A M := height_le_dist_of_mem T 0 hM_F
  have hB_le : F.height 0 ≤ dist B M := hF0 ▸ height_le_dist_of_mem F 0 hM_E
  have hA_nonneg : 0 ≤ T.height 0 := by rw [Affine.Simplex.height]; exact dist_nonneg
  have hB_nonneg : 0 ≤ F.height 0 := by rw [Affine.Simplex.height]; exact dist_nonneg
  have hA_sq : T.height 0 ^ 2 ≤ 1 - x ^ 2 / 4 :=
    le_trans (pow_le_pow_left₀ hA_nonneg hA_le 2) (dist_midpoint_sq_le h02 h03)
  have hB_sq : F.height 0 ^ 2 ≤ 1 - x ^ 2 / 4 :=
    le_trans (pow_le_pow_left₀ hB_nonneg hB_le 2) (dist_midpoint_sq_le h12 h13)
  rw [hvol]
  generalize T.height 0 = hA at hA_nonneg hA_sq
  generalize F.height 0 = hB at hB_nonneg hB_sq
  generalize x = t at hx0 hx1 hA_sq hB_sq
  have ht_pos : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith
  have hAB : hA * hB ≤ 1 - t ^ 2 / 4 := by
    have hmul : (hA * hB) ^ 2 ≤ (1 - t ^ 2 / 4) ^ 2 := by
      rw [mul_pow, sq (1 - t ^ 2 / 4)]
      exact mul_le_mul hA_sq hB_sq (sq_nonneg _) ht_pos
    nlinarith
  have hcubic : t * (1 - t ^ 2 / 4) ≤ 3 / 4 := by
    have hfact : 3 / 4 - t * (1 - t ^ 2 / 4) = (1 - t) * (3 - t - t ^ 2) / 4 := by ring
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : 0 ≤ 3 - t - t ^ 2 := by nlinarith
    have h3 : 0 ≤ (1 - t) * (3 - t - t ^ 2) / 4 := by nlinarith
    linarith
  have hstep : 6⁻¹ * hA * hB * t ≤ 6⁻¹ * (1 - t ^ 2 / 4) * t := by
    have : hA * hB * t ≤ (1 - t ^ 2 / 4) * t := mul_le_mul_of_nonneg_right hAB hx0
    linarith
  linarith

snip end

problem imo1967_p2
    (T : Affine.Simplex ℝ Pt 3)
    (h : ∃ a b : Fin 4, a ≠ b ∧
      1 < dist (T.points a) (T.points b) ∧
      ∀ i j : Fin 4, ({i, j} : Finset (Fin 4)) ≠ {a, b} → dist (T.points i) (T.points j) ≤ 1) :
    T.volume ≤ 1 / 8 := by
  obtain ⟨a, b, hab, _, hle⟩ := h
  -- Reindex `T` so that vertices `a` and `b` become `0` and `1`.
  obtain ⟨e, he0, he1⟩ : ∃ e : Fin 4 ≃ Fin 4, e 0 = a ∧ e 1 = b := by
    let e₁ : Fin 4 ≃ Fin 4 := Equiv.swap 0 a
    let b' : Fin 4 := e₁.symm b
    have hb'0 : b' ≠ 0 := by
      intro h0
      have : b = a := by
        have := congr_arg e₁ h0
        simpa [b', e₁] using this
      exact hab this.symm
    let e₂ : Fin 4 ≃ Fin 4 := Equiv.swap 1 b'
    refine ⟨e₂.trans e₁, ?_, ?_⟩
    · simp [e₂, e₁, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hb'0.symm]
    · simp [e₂, b']
  have hpair : ∀ i j : Fin 4, ({i, j} : Finset (Fin 4)) ≠ {0, 1} →
      ({e i, e j} : Finset (Fin 4)) ≠ {a, b} := by
    intro i j hne heq
    apply hne
    ext k
    have hk : e k ∈ ({e i, e j} : Finset (Fin 4)) ↔ e k ∈ ({a, b} : Finset (Fin 4)) := by
      rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← he0, ← he1,
      e.injective.eq_iff] at hk
    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
  have hvol := T.volume_reindex e.symm
  rw [← hvol]
  refine volume_le_of_edges_le_one (T.reindex e.symm) ?_ ?_ ?_ ?_ ?_ <;>
    exact hle _ _ (hpair _ _ (by decide))

end Imo1967P2
