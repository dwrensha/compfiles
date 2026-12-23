/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5, via Claude Code), Kimi K3
-/

module

public import Mathlib.Tactic
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics, .Inequality] }

/-!
# International Mathematical Olympiad 1997, Problem 6

For each positive integer n, let f(n) denote the number of ways of representing n
as a sum of powers of 2 with non-negative integer exponents. Representations
which differ only in the ordering of their summands are considered to be the
same. For example, f(4) = 4, because 4 can be represented as 4, 2 + 2, 2 + 1 + 1
or 1 + 1 + 1 + 1. Prove that for any integer n ≥ 3,
2^(n²/4) < f(2^n) < 2^(n²/2).
-/

namespace Imo1997P6

/-- The representations of `n` as a sum of powers of two, up to reordering. -/
def representations (n : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ a ∈ s, ∃ k : ℕ, a = 2 ^ k) ∧ s.sum = n}

noncomputable def f (n : ℕ) : ℕ := (representations n).ncard

snip begin

lemma representations_zero : representations 0 = {0} := by
  ext s
  simp only [representations, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, hsum⟩
    refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
    obtain ⟨k, rfl⟩ := hs a ha
    have h1 := Multiset.le_sum_of_mem ha
    have h2 : 0 < 2 ^ k := by positivity
    lia
  · rintro rfl
    simp

/-- In the absence of ones, lower each exponent by one. -/
lemma exists_double {s : Multiset ℕ} (hs : ∀ a ∈ s, ∃ k : ℕ, a = 2 ^ k) (h : 1 ∉ s) :
    ∃ t : Multiset ℕ, (∀ a ∈ t, ∃ k : ℕ, a = 2 ^ k) ∧ t.map (2 * ·) = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at hs
    rw [Multiset.mem_cons, not_or] at h
    obtain ⟨t, ht, rfl⟩ := ih hs.2 h.2
    obtain ⟨k, rfl⟩ := hs.1
    cases k with
    | zero => exact absurd rfl h.1
    | succ k =>
      refine ⟨2 ^ k ::ₘ t, Multiset.forall_mem_cons.mpr ⟨⟨k, rfl⟩, ht⟩, ?_⟩
      rw [Multiset.map_cons, pow_succ']

/-- Split the representations of `n + 1` according to whether they contain a one.
Delete one copy if present. Otherwise halve every summand. -/
lemma representations_succ (n : ℕ) :
    representations (n + 1) = Multiset.cons 1 '' representations n ∪
      if (n + 1) % 2 = 0 then Multiset.map (2 * ·) '' representations ((n + 1) / 2) else ∅ := by
  ext s
  constructor
  · rintro ⟨hs, hsum⟩
    by_cases h1 : 1 ∈ s
    · left
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h1
      rw [Multiset.sum_cons] at hsum
      exact ⟨t, ⟨(Multiset.forall_mem_cons.mp hs).2, by lia⟩, rfl⟩
    · right
      obtain ⟨t, ht, rfl⟩ := exists_double hs h1
      rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hsum
      rw [ite_eq_left (by lia)]
      exact ⟨t, ⟨ht, by lia⟩, rfl⟩
  · rintro (⟨t, ⟨ht, hsum⟩, rfl⟩ | h)
    · exact ⟨Multiset.forall_mem_cons.mpr ⟨⟨0, rfl⟩, ht⟩,
        by rw [Multiset.sum_cons, hsum, add_comm]⟩
    · split_ifs at h
      · obtain ⟨t, ⟨ht, hsum⟩, rfl⟩ := h
        refine ⟨Multiset.forall_mem_map_iff.mpr fun b hb => ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := ht b hb
          exact ⟨k + 1, (pow_succ' 2 k).symm⟩
        · rw [Multiset.sum_map_mul_left, Multiset.map_id', hsum]
          lia
      · exact absurd h (Set.notMem_empty _)

lemma representations_finite (n : ℕ) : (representations n).Finite := by
  induction n using Nat.case_strong_induction_on with
  | zero =>
    rw [representations_zero]
    exact Set.finite_singleton 0
  | succ n ih =>
    rw [representations_succ]
    refine ((ih n le_rfl).image _).union ?_
    split_ifs
    · exact (ih _ (by lia)).image _
    · exact Set.finite_empty

/-- The classical recurrence for `f`. -/
lemma f_succ (n : ℕ) :
    f (n + 1) = f n + if (n + 1) % 2 = 0 then f ((n + 1) / 2) else 0 := by
  have hcons : (Multiset.cons 1 '' representations n).ncard = f n :=
    Set.ncard_image_of_injective _ fun _ _ => (Multiset.cons_inj_right 1).mp
  rw [f, representations_succ]
  split_ifs with h
  · rw [Set.ncard_union_eq ?_ ((representations_finite _).image _)
      ((representations_finite _).image _), hcons,
      Set.ncard_image_of_injective _
        (Multiset.map_injective (mul_right_injective₀ (two_ne_zero' ℕ)))]
    · rfl
    · rw [Set.disjoint_left]
      rintro _ ⟨t, _, rfl⟩ ⟨u, _, hu⟩
      have h1 : 1 ∈ Multiset.map (2 * ·) u := hu ▸ Multiset.mem_cons_self 1 t
      obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h1
      lia
  · rw [Set.union_empty, hcons, add_zero]

/-- Passing from one even number to the next adds exactly the new half-size term. -/
lemma f_step (m : ℕ) : f (2 * (m + 1)) = f (2 * m) + f (m + 1) := by
  have hodd : f (2 * m + 1) = f (2 * m) := by
    rw [f_succ, ite_eq_right (by lia), add_zero]
  rw [mul_add, mul_one, f_succ (2 * m + 1), hodd, ite_eq_left (by lia),
    show (2 * m + 1 + 1) / 2 = m + 1 by lia]

lemma f_mono : Monotone f := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [f_succ]
  exact Nat.le_add_right _ _

lemma f_zero : f 0 = 1 := by
  rw [f, representations_zero, Set.ncard_singleton]

lemma f_two : f 2 = 2 := by
  have h₁ : f 1 = 1 := by rw [f_succ 0, f_zero]; rfl
  rw [f_step 0, h₁, f_zero]

lemma f_four : f 4 = 4 := by
  rw [f_step 1, f_two]

open Finset

lemma f_sum (m : ℕ) : f (2 * m) = ∑ i ∈ range (m + 1), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [f_step, ih]
    conv_rhs => rw [sum_range_succ]

/-- Since f(0) + f(1) = f(2), the sum for f(2m) has just m terms
after combining the first two. Each is at most f(m). -/
lemma f_upper_step (m : ℕ) (hm : 2 ≤ m) : f (2 * m) ≤ m * f m := by
  induction m, hm using Nat.le_induction with
  | base => rw [f_four, f_two]
  | succ m _ ih =>
    rw [f_step, add_mul, one_mul]
    exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul_left m (f_mono (by lia)))) _

/-- Moving the two indices apart can only increase the sum. The increments
at k + 1 and 2r + 1 - k either both vanish or compare by monotonicity. -/
lemma f_pair_ge (r k : ℕ) (hk : k ≤ r) :
    2 * f r ≤ f k + f (2 * r + 1 - k) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [two_mul (f r)]
    exact Nat.add_le_add_left (f_mono (by lia)) _
  | of_succ k hk ih =>
    rw [show 2 * r + 1 - (k + 1) = 2 * r - k by lia, f_succ k] at ih
    rw [show 2 * r + 1 - k = 2 * r - k + 1 by lia, f_succ (2 * r - k)]
    have := f_mono (show (k + 1) / 2 ≤ (2 * r - k + 1) / 2 by lia)
    split_ifs at * <;> lia

/-- Pair the first and last terms of f(1) + ... + f(2r), then work inwards.
The extra term f(0) makes the inequality strict. -/
lemma f_lower_step (r : ℕ) : 2 * r * f r < f (2 * (2 * r)) := by
  rw [f_sum, sum_range_succ', f_zero, Nat.lt_succ_iff, two_mul r, sum_range_add]
  rw [← sum_range_reflect (fun j => f (r + j + 1)) r, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range r, 2 * f r := by simp [two_mul, add_mul, mul_add]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show r + (r - 1 - i) + 1 = 2 * r + 1 - (i + 1) by lia]
      exact f_pair_ge r (i + 1) hi'

/-- From n to n + 2 the exponent n²/4 increases by exactly n + 1,
matching the factor in `f_lower_step`. -/
lemma f_gt_lower (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) < (f (2 ^ n) : ℝ) := by
  obtain _ | n := n
  · lia
  clear hn
  induction n using Nat.twoStepInduction with
  | zero =>
    norm_num [f_two]
    exact Real.rpow_lt_self_of_one_lt (by norm_num) (by norm_num)
  | one => norm_num [f_four]
  | more n ih _ =>
    calc
      _ = (2 : ℝ) ^ (n + 2) * 2 ^ (((n + 1 : ℕ) : ℝ) ^ 2 / 4) := by
        rw [← Real.rpow_natCast 2 (n + 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      _ < (2 : ℝ) ^ (n + 2) * f (2 ^ (n + 1)) := by gcongr
      _ < _ := by
        norm_cast
        rw [pow_succ' 2 (n + 2), pow_succ' 2 (n + 1)]
        exact f_lower_step _

/-- From m to m + 1 the exponent m²/2 increases by m + 1/2.
The factor 2^m in `f_upper_step` therefore gives a strict bound. -/
lemma f_lt_upper (n : ℕ) (hn : 3 ≤ n) :
    (f (2 ^ n) : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) := by
  suffices step : ∀ m : ℕ, 2 ≤ m → (f (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 2) →
      (f (2 ^ (m + 1)) : ℝ) < (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) ^ 2 / 2) by
    induction n, hn using Nat.le_induction with
    | base => exact step 2 le_rfl (by norm_num [f_four, Real.rpow_ofNat])
    | succ n hn ih => exact step n (by lia) ih.le
  intro m hm ih
  calc
    _ ≤ (2 : ℝ) ^ m * f (2 ^ m) := by
      rw [pow_succ']
      exact_mod_cast f_upper_step (2 ^ m) (hm.trans Nat.lt_two_pow_self.le)
    _ ≤ (2 : ℝ) ^ m * 2 ^ ((m : ℝ) ^ 2 / 2) := by gcongr
    _ < _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      push_cast
      linarith

snip end

problem imo1997_p6 (n : ℕ) (hn : 3 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) < (f (2 ^ n) : ℝ) ∧
      (f (2 ^ n) : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) :=
  ⟨f_gt_lower n (by lia), f_lt_upper n hn⟩
