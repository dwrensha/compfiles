/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benpigchu
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 1985, Problem 4

Given a set M of 1985 distinct positive integers, none of which has a prime
divisor greater than 23, prove that M contains a subset of 4 elements
whose product is the 4th power of an integer.
-/

namespace Imo1985P4

snip begin

/- Record the exponents of the nine primes up to 23. There are 512 parity patterns.
We can take 513 disjoint pairs with matching parity, since even after removing
512 pairs we still have 961 numbers. Divide each pair's exponent sum by two.
Two of these 513 vectors agree in parity, so the four original vectors have
coordinate sums divisible by four. -/

open Finset

variable {α ι : Type*} [Fintype ι]

-- There are only 2^d parity patterns for vectors with d coordinates.
lemma even_sum_pair (v : α → ι → ℕ) {s : Finset α} (hs : 2 ^ Fintype.card ι < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ∀ i, 2 ∣ v x i + v y i := by
  classical
  let parity (x : α) (i : ι) := Fin.ofNat 2 (v x i)
  have h : (univ : Finset (ι → Fin 2)).card < s.card := by simpa using hs
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h
    (f := parity) (fun _ _ ↦ mem_univ _)
  refine ⟨x, hx, y, hy, hxy, fun i ↦ ?_⟩
  have hi : v x i % 2 = v y i % 2 := congrArg Fin.val (congrFun heq i)
  omega

-- Remove each pair before looking for the next one, so all pairs are disjoint.
lemma disjoint_even_pairs [DecidableEq α] (v : α → ι → ℕ) (n : ℕ) {s : Finset α}
    (hs : 2 ^ Fintype.card ι + 2 * n ≤ s.card + 1) :
    ∃ T : Finset (Finset α), T.card = n ∧ (T : Set (Finset α)).PairwiseDisjoint id ∧
      ∀ t ∈ T, t ⊆ s ∧ t.card = 2 ∧ ∀ i, 2 ∣ ∑ x ∈ t, v x i := by
  induction n generalizing s with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, y, hy, hxy, hsum⟩ := even_sum_pair v (s := s) (by omega)
    have hsub : {x, y} ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨T, hT, hd, hp⟩ := ih (s := s \ {x, y}) (by
      rw [card_sdiff_of_subset hsub, card_pair hxy]
      omega)
    have hsep (t) (ht : t ∈ T) := subset_sdiff.mp (hp t ht).1
    have hnew : {x, y} ∉ T := fun h ↦
      disjoint_left.mp (hsep _ h).2 (mem_insert_self ..) (mem_insert_self ..)
    refine ⟨insert {x, y} T, by rw [card_insert_of_notMem hnew, hT], ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hd, fun t ht _ ↦ (hsep t ht).2.symm⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨hsub, card_pair hxy, by simpa only [sum_pair hxy] using hsum⟩
      · exact ⟨(hsep t ht).1, (hp t ht).2⟩

-- Apply the same parity argument to the half-sums of the pairs.
lemma four_dvd_sum [DecidableEq α] (v : α → ι → ℕ) {s : Finset α}
    (hs : 3 * 2 ^ Fintype.card ι < s.card) :
    ∃ t ⊆ s, t.card = 4 ∧ ∀ i, 4 ∣ ∑ x ∈ t, v x i := by
  obtain ⟨T, hT, hd, hp⟩ := disjoint_even_pairs v (2 ^ Fintype.card ι + 1) (s := s) (by omega)
  let half (t : Finset α) (i : ι) := (∑ x ∈ t, v x i) / 2
  obtain ⟨u, hu, w, hw, hne, heven⟩ := even_sum_pair half (s := T) (by omega)
  have hdisj : Disjoint u w := hd hu hw hne
  obtain ⟨hus, huc, hue⟩ := hp u hu
  obtain ⟨hws, hwc, hwe⟩ := hp w hw
  refine ⟨u ∪ w, union_subset hus hws, by rw [card_union_of_disjoint hdisj, huc, hwc], ?_⟩
  intro i
  rw [sum_union hdisj, ← Nat.mul_div_cancel' (hue i), ← Nat.mul_div_cancel' (hwe i), ← mul_add]
  exact Nat.mul_dvd_mul_left 2 (heven i)

snip end

problem imo1985_p4 (M : Finset ℕ) (Mcard : M.card = 1985) (Mpos : ∀ m ∈ M, 0 < m)
    (Mdivisors : ∀ m ∈ M, ∀ n, n ∈ m.primeFactors → n ≤ 23)
    : ∃ M' : Finset ℕ, M' ⊆ M ∧ M'.card = 4 ∧ ∃ k, M'.prod id = k^4 := by
  let P := (Finset.Iic 23).filter Nat.Prime
  have hP : P.card = 9 := by decide
  let v (m : ℕ) (p : P) := m.factorization p
  obtain ⟨s, hs, hcard, hsum⟩ := four_dvd_sum v (s := M) (by
    rw [Fintype.card_coe, hP, Mcard]
    decide)
  -- Expand every selected number over the same nine primes, then collect like bases.
  have factor (m : ℕ) (hm : m ∈ s) : m = ∏ p : P, (p : ℕ) ^ v m p := by
    have hsub : m.primeFactors ⊆ P := fun p hp ↦
      mem_filter.mpr ⟨mem_Iic.mpr (Mdivisors m (hs hm) p hp), Nat.prime_of_mem_primeFactors hp⟩
    refine (Nat.prod_factorization_pow_eq_self (Mpos m (hs hm)).ne').symm.trans ?_
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun p _ ↦ pow_zero p)]
    exact (prod_coe_sort P (fun p ↦ p ^ m.factorization p)).symm
  refine ⟨s, hs, hcard, ∏ p : P, (p : ℕ) ^ ((∑ m ∈ s, v m p) / 4), ?_⟩
  calc
    s.prod id = ∏ m ∈ s, ∏ p : P, (p : ℕ) ^ v m p := prod_congr rfl factor
    _ = _ := by
      rw [prod_comm, ← prod_pow]
      refine prod_congr rfl fun p _ ↦ ?_
      rw [prod_pow_eq_pow_sum, ← pow_mul, Nat.div_mul_cancel (hsum p)]

end Imo1985P4
