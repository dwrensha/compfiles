/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# USA Mathematical Olympiad 2005, Problem 4

Legs L₁, L₂, L₃, L₄ of a square table each have length n, where n is a positive
integer. For how many ordered 4-tuples (k₁, k₂, k₃, k₄) of nonnegative integers
can we cut a piece of length kᵢ from the end of leg Lᵢ (i = 1, 2, 3, 4) and
still have a stable table? (The table is stable if it can be placed so that
all four of the leg ends touch the floor. Note that a cut leg of length 0 is
permitted.)
-/

namespace Usa2005P4

/-- In coordinates with the square above (0,0), (1,0), (1,1), (0,1),
the floor through the four tips must be a plane z = ax + by + c.
A vertical plane cannot contain all four projections. -/
def Stable (n : ℕ) (k : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ a b c : ℝ, (n : ℝ) - k.1 = c ∧ (n : ℝ) - k.2.1 = a + c ∧
    (n : ℝ) - k.2.2.1 = a + b + c ∧ (n : ℝ) - k.2.2.2 = b + c

determine solution (n : ℕ) : ℕ := (n + 1) * (2 * n ^ 2 + 4 * n + 3) / 3

snip begin

/-!
### Reduction to a counting problem

Put the table upside down, so that the tabletop rests on the floor and the
truncated legs point vertically upwards from the corners of a square, with
lengths `n - kᵢ`. The table is stable iff the four leg endpoints are coplanar.
Four points directly above the corners of a square are coplanar iff they form
a parallelogram, i.e. iff `(n - k₁) + (n - k₃) = (n - k₂) + (n - k₄)`, or
equivalently `k₁ + k₃ = k₂ + k₄`. Hence the answer is the number of 4-tuples
`(k₁, k₂, k₃, k₄)` of natural numbers with `kᵢ ≤ n` and `k₁ + k₃ = k₂ + k₄`.
We count them below for every `n : ℕ`; the formula also gives the correct
value `1` for `n = 0`.
-/

/-- The admissible 4-tuples, as a `Finset`. -/
def tuples (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1)).filter fun k => k.1 + k.2.2.1 = k.2.1 + k.2.2.2

/-- `pairCount n r` counts pairs `(a, b)` of natural numbers with `a, b ≤ n`
and `a + b = r`. -/
def pairCount (n r : ℕ) : ℕ :=
  (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p => p.1 + p.2 = r).card

/-- For `r ≤ n`, the constraint `a, b ≤ n` is automatic from `a + b = r`. -/
lemma pairCount_eq_of_le {n r : ℕ} (hr : r ≤ n) : pairCount n r = r + 1 := by
  unfold pairCount
  rw [← Finset.Nat.card_antidiagonal r]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_antidiagonal]
  lia

/-- The symmetry `(a, b) ↦ (n - a, n - b)` shows `pairCount n r = pairCount n (2 * n - r)`. -/
lemma pairCount_symm {n r : ℕ} (hr : r ≤ 2 * n) : pairCount n r = pairCount n (2 * n - r) := by
  unfold pairCount
  apply Finset.card_bij' (fun p _ => (n - p.1, n - p.2)) (fun p _ => (n - p.1, n - p.2))
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
    lia
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
    lia
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    show (n - (n - a), n - (n - b)) = (a, b)
    rw [Prod.mk.injEq]
    exact ⟨by lia, by lia⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    show (n - (n - a), n - (n - b)) = (a, b)
    rw [Prod.mk.injEq]
    exact ⟨by lia, by lia⟩

/-- The number of admissible 4-tuples is `∑ r, (pairCount n r)^2`: group the
4-tuples according to the common value `r` of `k₁ + k₃ = k₂ + k₄`. -/
lemma tuples_card_eq_sum (n : ℕ) :
    (tuples n).card = ∑ r ∈ Finset.range (2 * n + 1), (pairCount n r) ^ 2 := by
  have h1 : (tuples n).card =
      ((((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) ×ˢ
          ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
        fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2).card := by
    apply Finset.card_bij' (fun k _ => ((k.1, k.2.2.1), (k.2.1, k.2.2.2)))
      (fun x _ => (x.1.1, x.2.1, x.1.2, x.2.2))
    case hi =>
      rintro ⟨a, b, c, d⟩ h
      simp only [tuples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
      tauto
    case hj =>
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
      simp only [tuples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
      tauto
    case left_inv =>
      rintro ⟨a, b, c, d⟩ _
      rfl
    case right_inv =>
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
      rfl
  rw [h1]
  set F := ((((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) ×ˢ
      ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2) with hF
  have hmaps : (F : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 + x.1.2)
      (↑(Finset.range (2 * n + 1)) : Set ℕ) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [hF, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h
    simp only [Finset.coe_range, Set.mem_Iio]
    lia
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl ?_
  intro r _
  have hfib : F.filter (fun x => x.1.1 + x.1.2 = r) =
      (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
        fun p => p.1 + p.2 = r) ×ˢ
      (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
        fun p => p.1 + p.2 = r) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    lia
  rw [hfib, Finset.card_product, pow_two]
  rfl

/-- Evaluating the sum: the values of `pairCount n r` for `r = 0, …, 2n` are
`1, 2, …, n, n + 1, n, …, 1`. -/
lemma sum_pairCount_sq (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n + 1), (pairCount n r) ^ 2 =
      2 * (∑ i ∈ Finset.range (n + 1), i ^ 2) + (n + 1) ^ 2 := by
  have h1 : ∑ r ∈ Finset.range (2 * n + 1), (pairCount n r) ^ 2 =
      ∑ r ∈ Finset.range n, (pairCount n r) ^ 2 +
        ∑ r ∈ Finset.Ico n (2 * n + 1), (pairCount n r) ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ (show n ≤ 2 * n + 1 by lia)]
  have h2 : ∑ r ∈ Finset.Ico n (2 * n + 1), (pairCount n r) ^ 2 =
      (pairCount n n) ^ 2 + ∑ r ∈ Finset.Ico (n + 1) (2 * n + 1), (pairCount n r) ^ 2 := by
    rw [← Finset.sum_Ico_consecutive _ (show n ≤ n + 1 by lia)
        (show n + 1 ≤ 2 * n + 1 by lia),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  have h3 : ∑ r ∈ Finset.range n, (pairCount n r) ^ 2 =
      ∑ i ∈ Finset.range n, (i + 1) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [pairCount_eq_of_le (show i ≤ n by lia)]
  have h4 : ∑ r ∈ Finset.Ico (n + 1) (2 * n + 1), (pairCount n r) ^ 2 =
      ∑ i ∈ Finset.range n, (i + 1) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect (fun i => (i + 1) ^ 2) n]
    refine Finset.sum_congr (by rw [two_mul, add_assoc, Nat.add_sub_cancel]) fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [pairCount_symm (by lia),
      Nat.sub_add_eq, Nat.sub_add_eq, two_mul, Nat.add_sub_cancel,
      pairCount_eq_of_le (by rw [Nat.sub_sub]; exact Nat.sub_le _ _)]
  rw [h1, h2, h3, h4, pairCount_eq_of_le (le_refl n), Finset.sum_range_succ']
  ring

/-- Three times the count equals `(n + 1) * (2 * n ^ 2 + 4 * n + 3)`. -/
lemma key_arith (n : ℕ) :
    3 * (2 * (∑ i ∈ Finset.range (n + 1), i ^ 2) + (n + 1) ^ 2) =
      (n + 1) * (2 * n ^ 2 + 4 * n + 3) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : 3 * (2 * ((∑ i ∈ Finset.range (k + 1), i ^ 2) + (k + 1) ^ 2) + (k + 1 + 1) ^ 2) =
        3 * (2 * (∑ i ∈ Finset.range (k + 1), i ^ 2) + (k + 1) ^ 2) +
          3 * ((k + 1) ^ 2 + (k + 1 + 1) ^ 2) := by ring
    rw [h, ih]
    ring

lemma stable_iff (n : ℕ) (k : ℕ × ℕ × ℕ × ℕ) :
    Stable n k ↔ k.1 + k.2.2.1 = k.2.1 + k.2.2.2 := by
  rcases k with ⟨p, q, r, s⟩
  simp only [Stable]
  constructor
  · rintro ⟨a,b,c,h₁,h₂,h₃,h₄⟩
    exact_mod_cast (show (p : ℝ) + r = q + s by linarith)
  · intro h
    have h' : (p : ℝ) + r = q + s := by exact_mod_cast h
    exact ⟨p - (q : ℝ), p - (s : ℝ), n - (p : ℝ), rfl, by ring, by linarith, by ring⟩

snip end

problem usa2005_p4 (n : ℕ) :
    {k : ℕ × ℕ × ℕ × ℕ | k.1 ≤ n ∧ k.2.1 ≤ n ∧ k.2.2.1 ≤ n ∧ k.2.2.2 ≤ n ∧
      Stable n k}.ncard = solution n := by
  simp only [stable_iff]
  have hset : {k : ℕ × ℕ × ℕ × ℕ | k.1 ≤ n ∧ k.2.1 ≤ n ∧ k.2.2.1 ≤ n ∧ k.2.2.2 ≤ n ∧
        k.1 + k.2.2.1 = k.2.1 + k.2.2.2} = ↑(tuples n) := by
    ext ⟨a, b, c, d⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, tuples, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    lia
  rw [hset, Set.ncard_coe_finset, tuples_card_eq_sum n, sum_pairCount_sq n]
  show 2 * (∑ i ∈ Finset.range (n + 1), i ^ 2) + (n + 1) ^ 2 =
    (n + 1) * (2 * n ^ 2 + 4 * n + 3) / 3
  have h3 := key_arith n
  lia

end Usa2005P4
