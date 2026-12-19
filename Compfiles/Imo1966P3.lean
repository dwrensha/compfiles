/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1966, Problem 3

Prove that the sum of the distances from the center of the circumscribed
sphere of a regular tetrahedron to its four vertices is less than the sum
of the distances from any other point in space to the four vertices.
-/

namespace Imo1966P3

open scoped RealInnerProductSpace

abbrev Pt := EuclideanSpace ℝ (Fin 3)

snip begin

/-- If `‖x‖ * ‖y‖ = ⟪x, y⟫`, then `‖y‖ • x = ‖x‖ • y`. -/
lemma norm_smul_eq_of_inner_eq_norm_mul {x y : Pt} (h : ⟪x, y⟫ = ‖x‖ * ‖y‖) :
    ‖y‖ • x = ‖x‖ • y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hsq : ‖‖y‖ • x - ‖x‖ • y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), real_inner_smul_left, real_inner_smul_right, h]
    ring
  exact sq_eq_zero_iff.mp hsq

snip end

problem imo1966_p3
    (T : Affine.Simplex ℝ Pt 3) (s : ℝ)
    (hreg : ∀ i j, i ≠ j → dist (T.points i) (T.points j) = s)
    (P : Pt) (hP : P ≠ T.circumcenter) :
    ∑ i, dist T.circumcenter (T.points i) < ∑ i, dist P (T.points i) := by
  let A : Fin 4 → Pt := T.points
  let O : Pt := T.circumcenter
  let R : ℝ := T.circumradius
  have hs : 0 < s := by
    rw [← hreg 0 1 (by decide)]
    exact dist_pos.mpr (T.independent.injective.ne (by decide))
  have hO : ∀ i, dist O (A i) = R := fun i => by
    rw [dist_comm]
    exact T.dist_circumcenter_eq_circumradius i
  have hPO : P ≠ O := hP
  let v : Fin 4 → Pt := fun i => A i - O
  have hv_norm : ∀ i, ‖v i‖ = R := fun i => by
    rw [← dist_eq_norm, dist_comm, hO i]
  have hv_dist : ∀ i j, i ≠ j → ‖v i - v j‖ = s := fun i j hij => by
    have : v i - v j = A i - A j := by simp [v]
    rw [this, ← dist_eq_norm, hreg i j hij]
  have hR_pos : 0 < R := by
    have htri := norm_sub_le (v 0) (v 1)
    rw [hv_dist 0 1 (by decide), hv_norm 0, hv_norm 1] at htri
    linarith
  -- Pairwise inner products are all equal to `c = R^2 - s^2 / 2`.
  let c : ℝ := R ^ 2 - s ^ 2 / 2
  have hv_inner : ∀ i j, i ≠ j → ⟪v i, v j⟫ = c := fun i j hij => by
    have hsq := norm_sub_sq_real (v i) (v j)
    rw [hv_dist i j hij, hv_norm i, hv_norm j] at hsq
    dsimp [c]
    linarith
  -- Four vectors in `ℝ³` are linearly dependent; symmetry forces `∑ i, v i = 0`.
  have hsum_v : ∑ i : Fin 4, v i = 0 := by
    have hdep : ¬ LinearIndependent ℝ v := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [finrank_euclideanSpace_fin, Fintype.card_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨t, ht_sum, i₀, hi₀⟩ := hdep
    have ht_eq : ∀ j : Fin 4, t j = t i₀ := by
      have hdot : ∀ j : Fin 4, (R ^ 2 - c) * t j + c * ∑ i, t i = 0 := fun j => by
        have h0 : ⟪∑ i : Fin 4, t i • v i, v j⟫ = 0 := by rw [ht_sum, inner_zero_left]
        rw [sum_inner] at h0
        have hterm : ∀ i : Fin 4, ⟪t i • v i, v j⟫ =
            t i * c + if i = j then t j * (R ^ 2 - c) else 0 := fun i => by
          rw [inner_smul_left, conj_trivial]
          by_cases hij : i = j
          · subst hij; rw [real_inner_self_eq_norm_sq, hv_norm i]; simp; ring
          · rw [hv_inner i j hij, ite_eq_right hij, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, ← Finset.sum_mul] at h0
        linarith
      intro j
      have hdiff : (R ^ 2 - c) * (t j - t i₀) = 0 := by linarith [hdot j, hdot i₀]
      have hRc : R ^ 2 - c ≠ 0 := by dsimp [c]; nlinarith
      linarith [(mul_eq_zero.mp hdiff).resolve_left hRc]
    have hsmul : t i₀ • ∑ i : Fin 4, v i = 0 := by
      rw [Finset.smul_sum]
      simpa [ht_eq] using ht_sum
    exact (smul_eq_zero.mp hsmul).resolve_left hi₀
  -- Hence `c = -R^2 / 3`.
  have hc_val : c = -(R ^ 2) / 3 := by
    have h0 : ⟪∑ i : Fin 4, v i, v 0⟫ = 0 := by rw [hsum_v, inner_zero_left]
    rw [sum_inner, Fin.sum_univ_four, real_inner_self_eq_norm_sq, hv_norm 0,
      hv_inner 1 0 (by decide), hv_inner 2 0 (by decide), hv_inner 3 0 (by decide)] at h0
    linarith
  -- Apply Cauchy-Schwarz to `⟪v i, A i - P⟫ ≤ R * dist P (A i)` and sum over `i`.
  let u : Pt := O - P
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hPO.symm
  have hdist_P : ∀ i, dist P (A i) = ‖v i + u‖ := fun i => by
    rw [dist_comm, dist_eq_norm]
    congr 1; simp [v, u]
  have hcs : ∀ i : Fin 4, ⟪v i, v i + u⟫ ≤ R * ‖v i + u‖ := fun i => by
    simpa [hv_norm i] using real_inner_le_norm (v i) (v i + u)
  have hsum_lhs : ∑ i : Fin 4, ⟪v i, v i + u⟫ = 4 * R ^ 2 := by
    have hterm : ∀ i : Fin 4, ⟪v i, v i + u⟫ = R ^ 2 + ⟪v i, u⟫ := fun i => by
      rw [inner_add_right, real_inner_self_eq_norm_sq, hv_norm i]
    simp_rw [hterm, Finset.sum_add_distrib, ← sum_inner, hsum_v, inner_zero_left, add_zero]
    simp
  have hsum_le : 4 * R ^ 2 ≤ R * ∑ i : Fin 4, ‖v i + u‖ := by
    rw [Finset.mul_sum, ← hsum_lhs]
    exact Finset.sum_le_sum fun i _ => hcs i
  -- Strict inequality: equality would force `R • u` to be parallel to both `v 0` and `v 1`.
  have hsum_lt : 4 * R ^ 2 < R * ∑ i : Fin 4, ‖v i + u‖ := by
    refine lt_of_le_of_ne hsum_le fun heq => ?_
    have hcs_eq : ∀ i : Fin 4, ⟪v i, v i + u⟫ = R * ‖v i + u‖ := by
      have hdiff : ∑ i : Fin 4, (R * ‖v i + u‖ - ⟪v i, v i + u⟫) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_lhs, ← heq, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hcs i)).mp hdiff
      intro i
      linarith [h0 i (Finset.mem_univ i)]
    have hpar : ∀ i : Fin 4, R • u = (‖v i + u‖ - R) • v i := fun i => by
      have h1 := norm_smul_eq_of_inner_eq_norm_mul (x := v i) (y := v i + u)
        (by rw [hv_norm i]; exact hcs_eq i)
      rw [hv_norm i, smul_add] at h1
      rw [sub_smul]
      calc R • u = R • v i + R • u - R • v i := by abel
        _ = ‖v i + u‖ • v i - R • v i := by rw [← h1]
    set k₀ : ℝ := ‖v 0 + u‖ - R
    set k₁ : ℝ := ‖v 1 + u‖ - R
    have hk_eq : k₀ • v 0 = k₁ • v 1 := (hpar 0).symm.trans (hpar 1)
    have hk₁_ne : k₁ ≠ 0 := by
      intro hk₁
      have hRu : R • u = 0 := by
        rw [hpar 1]; change k₁ • v 1 = 0; rw [hk₁, zero_smul]
      exact (smul_eq_zero.mp hRu).elim (ne_of_gt hR_pos) hu_ne
    have hnorm_eq : k₀ ^ 2 * R ^ 2 = k₁ ^ 2 * R ^ 2 := by
      have h := congr_arg (fun x : Pt => ‖x‖ ^ 2) hk_eq
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv_norm 0, hv_norm 1] at h
      exact h
    have hinner_eq : k₀ * R ^ 2 = k₁ * c := by
      have h := congr_arg (fun x : Pt => ⟪x, v 0⟫) hk_eq
      simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hv_norm 0,
        hv_inner 1 0 (by decide)] at h
      exact h
    have hk0_val : k₀ = -k₁ / 3 := by
      have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hR_pos)
      rw [hc_val] at hinner_eq
      have : (k₀ + k₁ / 3) * R ^ 2 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hR2]
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hR_pos)
    have : k₁ ^ 2 * R ^ 2 = 0 := by
      rw [hk0_val] at hnorm_eq
      linarith
    exact hk₁_ne (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_right hR2))
  have hO_sum : ∑ i : Fin 4, dist O (A i) = 4 * R := by
    simp [hO]
  change ∑ i : Fin 4, dist O (A i) < ∑ i : Fin 4, dist P (A i)
  simp_rw [hdist_P, hO_sum]
  nlinarith

end Imo1966P3
