/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 1972, Problem 1

Prove that from a set of ten distinct two-digit numbers (in
decimal), it is possible to select two nonempty disjoint subsets whose
members have the same sum.
-/

namespace Imo1972P1

problem imo1972_p1 (S : Finset ℕ)
    (Scard : S.card = 10)
    (Sdigits : ∀ n ∈ S, (Nat.digits 10 n).length = 2) :
    ∃ S1 S2 : Finset ℕ, S1 ⊆ S ∧ S2 ⊆ S ∧
       S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧ ∑ n ∈ S1, n = ∑ n ∈ S2, n := by
  -- https://prase.cz/kalva/imo/isoln/isoln721.html
  replace Sdigits : S ⊆ Finset.Ico 10 100 := by
    have one_lt_ten : 1 < 10 := by norm_num
    intro n hn
    have h2 := Sdigits n hn
    have h3 : n < 10 ^ ((Nat.digits 10 n).length) :=
      Nat.lt_base_pow_length_digits one_lt_ten

    have h4 : n ≠ 0 := by rintro rfl; norm_num at h2
    have h5 := Nat.base_pow_length_digits_le _ n one_lt_ten h4
    rw [h2] at h3 h5
    rw [sq] at h5
    have h6 : 10 ≤ n := by lia
    rw [Finset.mem_Ico]
    exact ⟨h6, h3⟩
  have h2 := Finset.card_powerset S
  rw [Scard] at h2
  have h3 : ∀ s ∈ Finset.powerset S, ∑ n ∈ s, n ∈ Finset.range 991 := by
    intro s hs
    have h4 : ∀ n ∈ s, n ≤ 99 := by
      intro n hn
      have h5 : n ∈ Finset.Ico 10 100 := by
        rw [Finset.mem_powerset] at hs
        exact Sdigits (hs hn)
      rw [Finset.mem_Ico] at h5
      lia

    have h5 : ∑ n ∈ s, n ≤ ∑ n ∈ s, 99 := Finset.sum_le_sum h4
    simp only [Finset.sum_const, smul_eq_mul] at h5
    have h6 : s.card ≤ S.card := by
      rw [Finset.mem_powerset] at hs
      exact Finset.card_le_card hs
    rw [Finset.mem_range]
    lia
  let t : Finset ℕ := Finset.range 991
  have h7 : t.card = 991 := Finset.card_range _
  have h8 : t.card < S.powerset.card := by lia
  replace h3 : Set.MapsTo _ _ _ := h3
  have h9 := Finset.exists_ne_map_eq_of_card_lt_of_maps_to h8 h3
  obtain ⟨A, hA, B, hB, hAB1, hAB2⟩ := h9
  let C := A ∩ B
  let A' := A \ C
  let B' := B \ C
  have ha : A' ⊆ S := Finset.sdiff_subset.trans (Finset.mem_powerset.mp hA)
  have hb : B' ⊆ S := Finset.sdiff_subset.trans (Finset.mem_powerset.mp hB)
  have heq : ∑ n ∈ A', n = ∑ n ∈ B', n := by
    have h₁ := Finset.sum_sdiff (f := id) (show C ⊆ A from Finset.inter_subset_left)
    have h₂ := Finset.sum_sdiff (f := id) (show C ⊆ B from Finset.inter_subset_right)
    unfold A' B'
    dsimp at h₁ h₂
    lia
  have zero {T : Finset ℕ} (ht : T ⊆ S) (hz : ∑ n ∈ T, n = 0) : T = ∅ := by
    by_contra h
    apply (ne_of_gt ?_) hz
    exact Finset.sum_pos (fun n hn ↦
      lt_of_lt_of_le (by decide : 0 < 10) (Finset.mem_Ico.mp (Sdigits (ht hn))).1)
      (Finset.ne_empty_iff_nonempty.mp h)
  have hne : ∑ n ∈ A', n ≠ 0 := by
    intro h
    have h₁ := Finset.sdiff_eq_empty_iff_subset.mp (zero ha h)
    have h₂ := Finset.sdiff_eq_empty_iff_subset.mp (zero hb (heq.symm.trans h))
    exact hAB1 (Finset.Subset.antisymm (h₁.trans Finset.inter_subset_right)
      (h₂.trans Finset.inter_subset_left))
  refine ⟨A', B', ha, hb, Finset.ne_empty_iff_nonempty.mp ?_,
    Finset.ne_empty_iff_nonempty.mp ?_, ?_, heq⟩
  · intro h
    exact hne (by rw [h, Finset.sum_empty])
  · intro h
    exact hne (by rw [heq, h, Finset.sum_empty])
  · simp [Finset.disjoint_left, A', B', C]
    grind

end Imo1972P1
