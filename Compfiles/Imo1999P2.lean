/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5, via Claude Code)
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra, .Inequality] }

/-!
# International Mathematical Olympiad 1999, Problem 2

Let n ≥ 2 be a fixed integer.

(a) Find the least constant C such that

  ∑_{i < j} xᵢxⱼ(xᵢ² + xⱼ²) ≤ C (∑ i, xᵢ)⁴

for all non-negative real numbers x₁, ..., xₙ.

(b) For this constant C, determine when equality holds.
-/

namespace Imo1999P2

noncomputable determine C : ℝ := 1 / 8

determine equality_set (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0}

snip begin

open Finset

variable {n : ℕ}

/-- Collect the coefficient of each weight yᵢ by summing over all its partners.
Weights 1 and xᵢ² give the two pair sums in the proof. -/
lemma sum_pairs (x y : Fin n → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, x i * x j * (y i + y j) =
      ∑ i, x i * y i * ((∑ j, x j) - x i) := by
  have transpose : ∑ i, ∑ j ∈ Ioi i, x i * x j * y j =
      ∑ j, ∑ i ∈ Iio j, x j * x i * y j := by
    calc
      _ = ∑ j, ∑ i ∈ Iio j, x i * x j * y j := sum_comm' (by simp)
      _ = _ := by simp_rw [mul_comm (x _) (x _)]
  simp_rw [mul_add, sum_add_distrib]
  rw [transpose, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_disjUnion (disjoint_Ioi_Iio i), Ioi_disjUnion_Iio,
    ← sum_compl_add_sum {i} x, sum_singleton, add_sub_cancel_right, mul_sum]
  exact sum_congr rfl fun j _ => mul_right_comm _ _ _

lemma sq_sum_eq (x : Fin n → ℝ) :
    (∑ i, x i) ^ 2 = (∑ i, x i ^ 2) + 2 * ∑ i, ∑ j ∈ Ioi i, x i * x j := by
  have h := sum_pairs x (fun _ => 1)
  simp only [mul_one, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul] at h
  simp only [sq, two_mul]
  linarith only [h]

lemma sum_eq_pair {x : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → x k = 0) : ∑ k, x k = x i + x j :=
  sum_eq_add_of_mem i j (mem_univ i) (mem_univ j) hij fun k _ hk => h k hk.1 hk.2

/-- Choose the pair with largest sum of squares B. If P is the sum of pairwise
products, the left side is at most BP. Equality requires both B = 2P and
vanishing of the sum R of squares outside the chosen pair. -/
lemma bound (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i, ∑ j ∈ Ioi i, x i * x j * (x i ^ 2 + x j ^ 2)) ≤ C * (∑ i, x i) ^ 4 ∧
    ((∑ i, ∑ j ∈ Ioi i, x i * x j * (x i ^ 2 + x j ^ 2)) = C * (∑ i, x i) ^ 4 →
      x ∈ equality_set n) := by
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := exists_max_image (univ : Finset (Fin n)).offDiag
    (fun p => x p.1 ^ 2 + x p.2 ^ 2) ⟨(⟨0, by lia⟩, ⟨1, by lia⟩), by simp⟩
  have hne : i ≠ j := (mem_offDiag.mp hij).2.2
  let B := x i ^ 2 + x j ^ 2
  let P := ∑ i, ∑ j ∈ Ioi i, x i * x j
  let R := ∑ k ∈ ({i, j} : Finset (Fin n))ᶜ, x k ^ 2
  have hsum : (∑ i, x i) ^ 2 = B + R + 2 * P := by
    rw [sq_sum_eq, ← sum_add_sum_compl {i, j} (fun k => x k ^ 2), sum_pair hne]
  have hle : (∑ i, ∑ j ∈ Ioi i, x i * x j * (x i ^ 2 + x j ^ 2)) ≤ P * B := by
    unfold P
    simp_rw [sum_mul]
    refine sum_le_sum fun p _ => sum_le_sum fun q hq =>
      mul_le_mul_of_nonneg_left (hmax (p, q) ?_) (mul_nonneg (hx p) (hx q))
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_Ioi.mp hq).ne⟩
  have hR : 0 ≤ R := sum_nonneg fun k _ => sq_nonneg _
  have hP : 0 ≤ P := sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg (hx p) (hx q)
  have hBP : 0 ≤ B + 2 * P := by unfold B; positivity
  have hgap : P * B + ((B - 2 * P) ^ 2 + R ^ 2) / 8 ≤ C * (∑ i, x i) ^ 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hsum, C]
    linarith only [mul_nonneg hR hBP]
  constructor
  · exact hle.trans ((le_add_of_nonneg_right (by positivity)).trans hgap)
  · intro heq
    have hvanish := hgap.trans (heq.symm.le.trans hle)
    rw [add_le_iff_nonpos_right] at hvanish
    have hr : R = 0 := by nlinarith only [hvanish, sq_nonneg (B - 2 * P)]
    have hb : B = 2 * P := by nlinarith only [hvanish, sq_nonneg R]
    have hzero : ∀ k, k ≠ i → k ≠ j → x k = 0 := by
      intro k hki hkj
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).mp
        hr k (by simp [hki, hkj]))
    refine ⟨i, j, hne, ?_, hzero⟩
    rw [sum_eq_pair hne hzero, hr, ← hb] at hsum
    unfold B at hsum
    nlinarith only [hsum]

lemma eq_of_mem_equality_set {x : Fin n → ℝ} (h : x ∈ equality_set n) :
    ∑ i, ∑ j ∈ Ioi i, x i * x j * (x i ^ 2 + x j ^ 2) = C * (∑ i, x i) ^ 4 := by
  obtain ⟨i, j, hij, heq, hzero⟩ := h
  rw [sum_pairs x (fun i => x i ^ 2), sum_eq_pair hij hzero, sum_eq_pair hij, heq, C]
  · ring
  · intro k hki hkj
    simp [hzero k hki hkj]

snip end

problem imo1999_p2 (n : ℕ) (hn : 2 ≤ n) :
    IsLeast
      {c : ℝ | ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) ≤
          c * (∑ i, x i) ^ 4}
      C ∧
    ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) =
          C * (∑ i, x i) ^ 4 ↔
        x ∈ equality_set n) := by
  refine ⟨⟨fun x hx => (bound hn hx).1, ?_⟩,
    fun x hx => ⟨(bound hn hx).2, eq_of_mem_equality_set⟩⟩
  -- Test any admissible constant on two ones, an equality case.
  intro c hc
  let i : Fin n := ⟨0, by lia⟩
  let j : Fin n := ⟨1, by lia⟩
  have hij : i ≠ j := by simp [i, j]
  let y : Fin n → ℝ := fun k => if k = i ∨ k = j then 1 else 0
  have hy : ∀ k, k ≠ i → k ≠ j → y k = 0 := fun k hi hj => by simp [y, hi, hj]
  have heq : y ∈ equality_set n := ⟨i, j, hij, by simp [y], hy⟩
  have h := hc y (by intro k; unfold y; positivity)
  rw [eq_of_mem_equality_set heq, sum_eq_pair hij hy] at h
  exact le_of_mul_le_mul_right h (by norm_num [y])

end Imo1999P2
