/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1973, Problem 1

Point O lies on a line g. The unit vectors OP₁, …, OPₙ lie in a plane
containing g with all their endpoints on the same side of g. Prove that
if n is odd, the length of their sum is at least 1.

We use the closed half-plane convention. In any ambient dimension,
`WSameSide` already requires the two points to lie in a common half-plane
bounded by the line.
-/

namespace Imo1973P1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open scoped RealInnerProductSpace

/-- Write each vector as a signed component along the line and an orthogonal
component. The same-side hypothesis makes the latter all lie on one ray. -/
lemma components {g : AffineSubspace ℝ P} (hg : Module.finrank ℝ g.direction = 1)
    {O : P} (ho : O ∈ g) {n : ℕ} (p : Fin n → P)
    (hs : ∀ i j, g.WSameSide (p i) (p j)) :
    ∃ x y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ i j,
      ⟪p i -ᵥ O, p j -ᵥ O⟫ = x i * x j + y i * y j := by
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ g.direction by omega)
  have : Nontrivial g.direction :=
    Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ g.direction)
  obtain ⟨e, he⟩ := exists_norm_eq g.direction (show (0 : ℝ) ≤ 1 by norm_num)
  let u : V := e
  have hu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖u‖ = 1 from he]; norm_num
  let f : V →ₗ[ℝ] V := LinearMap.id - (innerₗ V u).smulRight u
  have hf (v) : f v = v - ⟪u,v⟫ • u := rfl
  have h0 {v : V} (hv : v ∈ g.direction) : f v = 0 := by
    have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
    have hm : (⟨v,hv⟩ : g.direction) ∈ Submodule.span ℝ {e} := by
      rw [(finrank_eq_one_iff_of_ne_zero e hn).mp hg]
      trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
    have hv' : t • u = v := congrArg Subtype.val ht
    rw [← hv', map_smul, hf, hu, one_smul, sub_self, smul_zero]
  have proj (a : P) {b : P} (hb : b ∈ g) : f (a -ᵥ b) = f (a -ᵥ O) := by
    rw [← vsub_add_vsub_cancel a b O, map_add, h0 (AffineSubspace.vsub_mem_direction hb ho),
      add_zero]
  refine ⟨fun i => ⟪u,p i -ᵥ O⟫, fun i => ‖f (p i -ᵥ O)‖, fun _ => norm_nonneg _, ?_⟩
  intro i j
  obtain ⟨a,ha,b,hb,h⟩ := hs i j
  have hh := (h.map f).norm_add
  rw [proj _ ha, proj _ hb] at hh
  have e' := norm_add_sq_real (f (p i -ᵥ O)) (f (p j -ᵥ O))
  rw [hh, hf, hf, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hu,
    real_inner_comm u (p i -ᵥ O)] at e'
  simp only [hf]
  linarith

/-- On the upper unit semicircle, the inner product of two points is at
least the smaller horizontal coordinate. -/
lemma lower {x y a b : ℝ} (hy : 0 ≤ y) (hb : 0 ≤ b)
    (h : x^2 + y^2 = 1) (h' : a^2 + b^2 = 1) (hx : x ≤ a) :
    x ≤ x*a + y*b := by
  have ha : a ≤ 1 := by nlinarith [sq_nonneg b]
  rcases le_total x 0 with h0 | h0
  · nlinarith [mul_nonneg hy hb]
  have he : b ≤ y := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right he hb]

/-- Remove the two extreme vectors. Their sum has nonnegative inner product
with each remaining vector, so removing them cannot increase the length. -/
lemma odd_sum {n : ℕ} (v : Fin n → V) (hv : ∀ i, ‖v i‖ = 1)
    (x y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (h : ∀ i j, ⟪v i,v j⟫ = x i*x j + y i*y j)
    (s : Finset (Fin n)) (hs : Odd s.card) : 1 ≤ ‖∑ i ∈ s, v i‖ := by
  obtain ⟨m, hm⟩ := hs
  induction m generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    simp [hv]
  | succ m ih =>
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image x (Finset.card_pos.mp (by omega))
    have hs' := Finset.card_erase_of_mem hi
    obtain ⟨j, hj, hmax⟩ := (s.erase i).exists_max_image x (Finset.card_pos.mp (by omega))
    let t := (s.erase i).erase j
    have ht : t.card = 2*m + 1 := by rw [Finset.card_erase_of_mem hj]; omega
    have hunit (k) : x k ^ 2 + y k ^ 2 = 1 := by
      simpa [real_inner_self_eq_norm_sq, hv, sq] using (h k k).symm
    have hinner : 0 ≤ ⟪∑ k ∈ t, v k, v j + v i⟫ := by
      rw [sum_inner]
      apply Finset.sum_nonneg
      intro k hk
      have hk' := (Finset.mem_erase.mp hk).2
      have lo := hmin k (Finset.mem_erase.mp hk').2
      have hi' := hmax k hk'
      have hneg := lower (x := -x k) (a := -x i) (hy k) (hy i)
        (by simpa using hunit k) (by simpa using hunit i) (neg_le_neg lo)
      rw [inner_add_right,h,h]
      linarith [lower (hy k) (hy j) (hunit k) (hunit j) hi']
    rw [← s.sum_erase_add v hi, ← (s.erase i).sum_erase_add v hj, add_assoc]
    have he := norm_add_sq_real (∑ k ∈ t, v k) (v j + v i)
    change 1 ≤ ‖(∑ k ∈ t, v k) + (v j + v i)‖
    nlinarith [ih t ht, sq_nonneg ‖v j + v i‖, norm_nonneg ((∑ k ∈ t, v k) + (v j + v i))]

snip end

problem imo1973_p1 (g : AffineSubspace ℝ P) (hg : Module.finrank ℝ g.direction = 1)
    (O : P) (ho : O ∈ g) (n : ℕ) (hn : Odd n) (p : Fin n → P)
    (hu : ∀ i, ‖p i -ᵥ O‖ = 1) (hs : ∀ i j, g.WSameSide (p i) (p j)) :
    1 ≤ ‖∑ i, (p i -ᵥ O)‖ := by
  obtain ⟨x,y,hy,h⟩ := components hg ho p hs
  exact odd_sum (fun i => p i -ᵥ O) hu x y hy h Finset.univ (by simpa)

end Imo1973P1
