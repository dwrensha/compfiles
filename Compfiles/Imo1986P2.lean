/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1986, Problem 2

A triangle A₁A₂A₃ and a point P₀ are given in the plane. Repeat the sequence
of vertices periodically. Obtain Pₖ₊₁ by rotating Pₖ clockwise by 120° about
Aₖ₊₁. Prove that if P₁₉₈₆ = P₀, then the triangle is equilateral.
-/

namespace Imo1986P2

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

variable [Fact (Module.finrank ℝ V = 2)]

open Real

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

lemma third_turn (o : Orientation ℝ V (Fin 2)) :
    let R := o.rotation (↑(-(2 * π / 3) : ℝ))
    (∀ x, R (R (R x)) = x) ∧ ∀ x, R x = x → x = 0 := by
  constructor
  · intro x
    rw [o.rotation_rotation, o.rotation_rotation, ← Real.Angle.coe_add,
      ← Real.Angle.coe_add, show -(2*π/3) + -(2*π/3) + -(2*π/3) = -(2*π) by ring,
      Real.Angle.coe_neg, Real.Angle.coe_two_pi, neg_zero, o.rotation_zero]
    rfl
  · intro x hx
    apply (o.rotation_eq_self_iff _ _ |>.mp hx).resolve_right
    intro he
    have h : 0 < sin (2 * π / 3) :=
      sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    have := congrArg Real.Angle.sin he
    simp at this
    exact h.ne' this

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The displacement over one period is (R - 1) applied to R(A-B) + (A-C).
If it vanishes then rotation takes each oriented side vector to the preceding one. -/
lemma sides (R : V ≃ₗᵢ[ℝ] V) (h₃ : ∀ x, R (R (R x)) = x)
    (hfix : ∀ x, R x = x → x = 0) (a b c : V) (h : a + b + c = 0)
    (hzero : R (R a) + R b + c = 0) : ‖a‖ = ‖c‖ ∧ ‖a‖ = ‖b‖ := by
  have cycle (v : V) : R (R v) + R v + v = 0 := by
    apply hfix
    rw [map_add, map_add, h₃]
    abel
  have e : R a - c = 0 := by
    apply hfix
    have he := congrArg R h
    rw [map_add, map_add, map_zero] at he
    rw [map_sub]
    linear_combination (norm := abel) hzero - he
  have ea := sub_eq_zero.mp e
  have eb : R b = a := by
    rw [← ea] at hzero
    linear_combination (norm := abel) hzero - cycle a
  exact ⟨by rw [← ea, R.norm_map], by rw [← eb, R.norm_map]⟩

snip end

problem imo1986_p2 (o : Orientation ℝ V (Fin 2)) (T : Affine.Triangle ℝ P)
    (p : ℕ → P) (h : ∀ k : ℕ,
      let A := T.points (Fin.ofNat 3 k)
      p (k + 1) -ᵥ A = o.rotation (↑(-(2 * π / 3) : ℝ)) (p k -ᵥ A))
    (hp : p 1986 = p 0) : T.Equilateral := by
  let R := o.rotation (↑(-(2 * π / 3) : ℝ))
  obtain ⟨h₃, hfix⟩ := third_turn o
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  let v := R (R (A -ᵥ B)) + R (B -ᵥ C) + (C -ᵥ A)
  have step (n : ℕ) : p (3 * n + 3) -ᵥ A = (p (3 * n) -ᵥ A) + v := by
    have ha : p (3 * n + 1) -ᵥ A = R (p (3 * n) -ᵥ A) := by
      simpa only [show Fin.ofNat 3 (3 * n) = 0 by ext; simp, A, R] using h (3 * n)
    have hb : p (3 * n + 2) -ᵥ B = R (p (3 * n + 1) -ᵥ B) := by
      simpa only [show Fin.ofNat 3 (3 * n + 1) = 1 by ext; simp [Nat.add_mod], B, R]
        using h (3 * n + 1)
    have hc : p (3 * n + 3) -ᵥ C = R (p (3 * n + 2) -ᵥ C) := by
      simpa only [show Fin.ofNat 3 (3 * n + 2) = 2 by ext; simp [Nat.add_mod], C, R]
        using h (3 * n + 2)
    rw [← vsub_add_vsub_cancel (p (3 * n + 3)) C A, hc,
      ← vsub_add_vsub_cancel (p (3 * n + 2)) B C, hb,
      ← vsub_add_vsub_cancel (p (3 * n + 1)) A B, ha]
    unfold v R
    simp only [map_add, h₃]
    abel
  have iter (n : ℕ) : p (3 * n) -ᵥ A = (p 0 -ᵥ A) + n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, step, ih, succ_nsmul, add_assoc]
  have he := iter 662
  rw [show 3 * 662 = 1986 by decide, hp, eq_comm, add_eq_left] at he
  have hv : v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at he
    exact he.resolve_left (by norm_num)
  have hs := sides R h₃ hfix (A -ᵥ B) (B -ᵥ C) (C -ᵥ A)
    (by rw [vsub_add_vsub_cancel, vsub_add_vsub_cancel, vsub_self]) hv
  rw [Affine.Triangle.equilateral_iff_dist_eq_and_dist_eq (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide), dist_comm (T.points 0) (T.points 2)]
  simpa only [dist_eq_norm_vsub] using hs

end Imo1986P2
