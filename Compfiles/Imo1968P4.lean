/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1968, Problem 4

Prove that in every tetrahedron there is a vertex such that the three edges
meeting there have lengths which are the sides of a triangle.
-/

namespace Imo1968P4

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

/-- Move the last vertex along a sphere from one end of a diameter to
the other. Strict triangle inequalities exclude a collinear result. -/
lemma realize (O : P) (hd : 1 < Module.rank ℝ V) {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < c + a) (hca : c < a + b) :
    ∃ t : Affine.Triangle ℝ P, dist (t.points 0) (t.points 1) = a ∧
      dist (t.points 1) (t.points 2) = b ∧ dist (t.points 2) (t.points 0) = c := by
  have : Nontrivial V := by
    by_contra! h
    simp at hd
  obtain ⟨u, hu⟩ := exists_norm_eq V (show (0 : ℝ) ≤ 1 by norm_num)
  have h (r : ℝ) : ‖r • u‖ = |r| := by simp [norm_smul,hu]
  have h₁ : c • u ∈ Metric.sphere (0 : V) c := by simp [h, abs_of_pos hc]
  have h₂ : (-c) • u ∈ Metric.sphere (0 : V) c := by simp [h, abs_of_pos hc]
  have hd' (r : ℝ) : dist (a • u) (r • u) = |a-r| := by
    rw [dist_eq_norm, ← sub_smul, h]
  obtain ⟨v,hv,he⟩ := (isPreconnected_sphere hd 0 c).intermediate_value h₁ h₂
    (f := dist (a • u)) (by fun_prop) (show b ∈ Set.Icc _ _ from by
      rw [hd', hd', sub_neg_eq_add, abs_of_pos (add_pos ha hc)]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩)
  let X := a • u +ᵥ O
  let Y := v +ᵥ O
  have hx : dist O X = a := by rw [dist_vadd_right, h, abs_of_pos ha]
  have hy : dist Y O = c := by simpa [Y] using hv
  have hxy : dist X Y = b := by rw [dist_vadd_cancel_right, he]
  refine ⟨⟨![O,X,Y], affineIndependent_iff_not_collinear_set.mpr ?_⟩, hx, hxy, hy⟩
  intro hn
  rcases hn.wbtw_or_wbtw_or_wbtw with h' | h' | h' <;>
    linarith [h'.dist_add_dist, dist_comm O X, dist_comm X Y, dist_comm Y O]

lemma strict {T : Affine.Simplex ℝ P 3} (i j k : Fin 4)
    (h : Function.Injective ![i,k,j]) :
    dist (T.points i) (T.points j) < dist (T.points i) (T.points k) +
      dist (T.points j) (T.points k) := by
  have hi : AffineIndependent ℝ ![T.points i,T.points k,T.points j] := by
    convert T.independent.comp_embedding (⟨_, h⟩ : Fin 3 ↪ Fin 4) using 1
    funext x
    fin_cases x <;> rfl
  rw [dist_comm (T.points j), dist_lt_dist_add_dist_iff]
  exact fun hb => affineIndependent_iff_not_collinear_set.mp hi hb.collinear

snip end

problem imo1968_p4 (T : Affine.Simplex ℝ P 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (t : Affine.Triangle ℝ P),
      dist (T.points (σ 0)) (T.points (σ 1)) = dist (t.points 0) (t.points 1) ∧
      dist (T.points (σ 0)) (T.points (σ 2)) = dist (t.points 1) (t.points 2) ∧
      dist (T.points (σ 0)) (T.points (σ 3)) = dist (t.points 2) (t.points 0) := by
  -- At one end of a longest edge the other two lengths sum to more than it.
  obtain ⟨σ, -, hmax⟩ := Finset.univ.exists_max_image
    (fun σ : Equiv.Perm (Fin 4) => dist (T.points (σ 0)) (T.points (σ 1)))
    Finset.univ_nonempty
  let p := T.points ∘ σ
  have hi : Function.Injective p := T.independent.injective.comp σ.injective
  have hd : 1 < Module.rank ℝ V := by
    apply lt_of_lt_of_le _ (vectorSpan ℝ (Set.range T.points)).rank_le
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [T.independent.finrank_vectorSpan (n := 3) (by simp)]
    decide
  have pick (τ : Equiv.Perm (Fin 4))
      (h : dist (p (τ 0)) (p (τ 1)) < dist (p (τ 0)) (p (τ 2)) +
        dist (p (τ 0)) (p (τ 3))) (he : dist (p 0) (p 1) = dist (p (τ 0)) (p (τ 1))) :
      ∃ t : Affine.Triangle ℝ P,
        dist (p (τ 0)) (p (τ 1)) = dist (t.points 0) (t.points 1) ∧
        dist (p (τ 0)) (p (τ 2)) = dist (t.points 1) (t.points 2) ∧
        dist (p (τ 0)) (p (τ 3)) = dist (t.points 2) (t.points 0) := by
    have pos (i : Fin 4) (hne : 0 ≠ i) : 0 < dist (p (τ 0)) (p (τ i)) :=
      dist_pos.mpr ((hi.comp τ.injective).ne hne)
    have mx (i : Fin 4) (hne : i ≠ 0) : dist (p (τ 0)) (p (τ i)) ≤ dist (p (τ 0)) (p (τ 1)) := by
      rw [← he]
      simpa [p, Equiv.swap_apply_def, hne.symm] using
        hmax (σ * τ * Equiv.swap 1 i) (Finset.mem_univ _)
    obtain ⟨t,ha,hb,hc⟩ := realize (p 0) hd (pos 1 (by decide))
      (pos 3 (by decide)) h (by linarith [mx 2 (by decide), pos 3 (by decide)])
      (by linarith [mx 3 (by decide), pos 2 (by decide)])
    exact ⟨t,ha.symm,hb.symm,hc.symm⟩
  by_cases h : dist (p 0) (p 1) < dist (p 0) (p 2) + dist (p 0) (p 3)
  · exact ⟨σ, pick 1 h rfl⟩
  have tri (k : Fin 4) (hk : Function.Injective ![(0 : Fin 4),k,1]) :
      dist (p 0) (p 1) < dist (p 0) (p k) + dist (p 1) (p k) := by
    apply strict (T := T)
    convert σ.injective.comp hk using 1
    funext i
    fin_cases i <;> rfl
  have h' : dist (p 1) (p 0) < dist (p 1) (p 2) + dist (p 1) (p 3) := by
    linarith [tri 2 (by decide), tri 3 (by decide), dist_comm (p 0) (p 1)]
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  refine ⟨τ.trans σ, pick τ ?_ ?_⟩
  · simpa [τ, Equiv.swap_apply_def] using h'
  · simp [τ, dist_comm]

end Imo1968P4
