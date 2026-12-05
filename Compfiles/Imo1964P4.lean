/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Aesop
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith

public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
  videos := ["http://youtu.be/TOzS4aC_K1g"]
}

/-!
# International Mathematical Olympiad 1964, Problem 4

Seventeen people correspond by mail with one another -- each one with
all the rest. In their letters only three different topics are
discussed. Each pair of correspondents deals with only one of the topics.
Prove that there are at least three people who write to each other
about the same topic.

-/

namespace Imo1964P4

snip begin

/-
We prove the general statement for `k` topics by induction on `k`:
among more than `bound k` people there are three who all write to each
other about the same topic, where `bound 0 = 1` and
`bound (k + 1) = (k + 1) * bound k + 1`. In particular `bound 3 = 16`.

For the inductive step, choose a person `p`. By the pigeonhole principle
there is a topic `t` that `p` discusses with more than `bound k` other people.
If two of those people discuss `t` with each other, they form a triple with `p`.
Otherwise they only use the remaining `k` topics among themselves, and we are
done by induction.

Working with finsets of people and of topics, rather than with subtypes,
means that the inductive hypothesis applies directly.
-/

def bound : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * bound k + 1

theorem generalized {Person Topic : Type} [DecidableEq Person] [DecidableEq Topic]
    (discusses : Person → Person → Topic)
    (discussion_sym : ∀ p1 p2 : Person, discusses p1 p2 = discusses p2 p1)
    (k : ℕ) (C : Finset Topic) (hC : C.card = k) (S : Finset Person)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → discusses p q ∈ C)
    (hS : bound k < S.card) :
    ∃ t : Topic, ∃ s : Finset Person,
      2 < s.card ∧
        ∀ p1 ∈ s, ∀ p2 ∈ s, p1 ≠ p2 → discusses p1 p2 = t := by
  induction k generalizing C S with
  | zero =>
    -- Two distinct people would need a topic, but there are none.
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hS
    have h := hcol p hp q hq hpq
    rw [Finset.card_eq_zero.mp hC] at h
    exact absurd h (Finset.notMem_empty _)
  | succ k ih =>
    obtain ⟨p, hp⟩ : ∃ p, p ∈ S := Finset.card_pos.mp (by lia)
    have h1 : C.card * bound k < (S.erase p).card := by
      rw [Finset.card_erase_of_mem hp, hC]
      simp only [bound] at hS
      lia
    -- Some topic `t` is discussed by `p` with more than `bound k` people.
    obtain ⟨t, ht, hα⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := discusses p)
      (fun q hq ↦ hcol p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm) h1
    set α := {q ∈ S.erase p | discusses p q = t} with hαdef
    have hmem : ∀ q ∈ α, q ∈ S ∧ p ≠ q ∧ discusses p q = t := by
      intro q hq
      simp only [hαdef, Finset.mem_filter, Finset.mem_erase] at hq
      exact ⟨hq.1.2, hq.1.1.symm, hq.2⟩
    by_cases h : ∃ q ∈ α, ∃ r ∈ α, q ≠ r ∧ discusses q r = t
    · -- Then `p`, `q`, `r` all discuss `t`.
      obtain ⟨q, hq, r, hr, hqr, hqrt⟩ := h
      obtain ⟨-, hpq, hpqt⟩ := hmem q hq
      obtain ⟨-, hpr, hprt⟩ := hmem r hr
      refine ⟨t, {p, q, r}, ?_, ?_⟩
      · rw [Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩]
        norm_num
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact absurd rfl hab | assumption | rwa [discussion_sym]
    · -- Otherwise the people in `α` do not use the topic `t` among themselves.
      push Not at h
      refine ih (C.erase t) (by rw [Finset.card_erase_of_mem ht, hC]; rfl) α
        (fun q hq r hr hqr ↦ ?_) hα
      exact Finset.mem_erase.mpr
        ⟨h q hq r hr hqr, hcol q (hmem q hq).1 r (hmem r hr).1 hqr⟩

snip end

problem imo1964_p4
    (Person Topic : Type)
    [Fintype Person] [DecidableEq Person]
    [Fintype Topic] [DecidableEq Topic]
    (card_person : Fintype.card Person = 17)
    (card_topic : Fintype.card Topic = 3)
    (discusses : Person → Person → Topic)
    (discussion_sym : ∀ p1 p2 : Person, discusses p1 p2 = discusses p2 p1) :
    ∃ t : Topic, ∃ s : Finset Person,
      2 < s.card ∧
        ∀ p1 ∈ s, ∀ p2 ∈ s, p1 ≠ p2 → discusses p1 p2 = t := by
  refine generalized discusses discussion_sym 3 Finset.univ card_topic Finset.univ
    (fun _ _ _ _ _ ↦ Finset.mem_univ _) ?_
  rw [Finset.card_univ, card_person]
  decide

end Imo1964P4
