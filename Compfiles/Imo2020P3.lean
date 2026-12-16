/-
Copyright (c) 2025 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers, Kimi K3
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
}

/-!
# International Mathematical Olympiad 2020, Problem 3

There are 4n pebbles of weights 1,2,3,...,4n. Each pebble is colored
in one of n colors and there are four pebbles of each color. Show
that we can arrange the pebbles into two piles such that the total
weights of both piles are the same, and each pile contains two
pebbles of each color.
-/

namespace Imo2020P3

open scoped Finset

snip begin

/-- Multiplicity of vertex `x` as an endpoint of edge `e` in a pseudograph `(a, b)`. -/
private def mult {V E : Type*} [DecidableEq V] (a b : E → V) (e : E) (x : V) : ℕ :=
  (if a e = x then 1 else 0) + (if b e = x then 1 else 0)

/-- Every even-degree pseudograph admits an Eulerian orientation (equal in-degree and out-degree
at every vertex), proved by induction on the number of edges via edge-rewiring. -/
private lemma euler_orient {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (E : Finset ι) (a b : ι → V)
    (heven : ∀ v : V, Even (∑ e ∈ E, mult a b e v)) :
    ∃ src dst : ι → V,
      (∀ e ∈ E, (src e = a e ∧ dst e = b e) ∨ (src e = b e ∧ dst e = a e)) ∧
      (∀ v : V, #{e ∈ E | src e = v} = #{e ∈ E | dst e = v}) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E a b with
  | _ n ih =>
    by_cases hE : E = ∅
    · subst hE; exact ⟨a, b, by simp, by simp⟩
    obtain ⟨e₁, he₁⟩ := Finset.nonempty_of_ne_empty hE
    by_cases hloop : a e₁ = b e₁
    · -- Self-loop `e₁`: orient it arbitrarily and recurse on `E.erase e₁`.
      let E' := E.erase e₁
      have hcard' : E'.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem he₁
      have heven' : ∀ v : V, Even (∑ e ∈ E', mult a b e v) := fun v ↦ by
        have hsplit := Finset.add_sum_erase E (fun e ↦ mult a b e v) he₁
        have hm1 : mult a b e₁ v = if a e₁ = v then 2 else 0 := by
          simp only [mult, hloop]; split_ifs <;> omega
        obtain ⟨k, hk⟩ := heven v
        rw [hm1, hk] at hsplit
        refine ⟨k - (if a e₁ = v then 1 else 0), ?_⟩
        dsimp only [E']
        by_cases hv : a e₁ = v <;> simp [hv] at hsplit ⊢ <;> omega
      obtain ⟨src', dst', hor', hbal'⟩ := ih E'.card hcard' E' a b heven' rfl
      refine ⟨Function.update src' e₁ (a e₁), Function.update dst' e₁ (b e₁), ?_, ?_⟩
      · intro e he
        by_cases h : e = e₁
        · subst h; left; simp
        · simp only [Function.update_of_ne h]
          exact hor' e (Finset.mem_erase.mpr ⟨h, he⟩)
      · intro v
        have h1 : #{e ∈ E | Function.update src' e₁ (a e₁) e = v} =
            (if a e₁ = v then 1 else 0) + #{e ∈ E' | src' e = v} := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ he₁]
          simp only [Function.update_self, add_right_inj]
          exact Finset.sum_congr rfl fun e he ↦ by
            simp [Function.update_of_ne (Finset.mem_erase.mp he).1]
        have h2 : #{e ∈ E | Function.update dst' e₁ (b e₁) e = v} =
            (if b e₁ = v then 1 else 0) + #{e ∈ E' | dst' e = v} := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ he₁]
          simp only [Function.update_self, add_right_inj]
          exact Finset.sum_congr rfl fun e he ↦ by
            simp [Function.update_of_ne (Finset.mem_erase.mp he).1]
        rw [h1, h2, hloop, hbal' v]
    · -- Non-loop `e₁ = (v, w)`: parity gives another edge `e₂` incident to `v`.
      -- Delete `e₂` and rewire `e₁` to connect the other endpoint `u` of `e₂` to `w`.
      set v := a e₁
      set w := b e₁
      have he₂_ex : ∃ e₂ ∈ E.erase e₁, mult a b e₂ v ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hsum := Finset.add_sum_erase E (fun e ↦ mult a b e v) he₁
        have hm1 : mult a b e₁ v = 1 := by simp [mult, v]; exact Ne.symm hloop
        obtain ⟨k, hk⟩ := heven v
        rw [Finset.sum_eq_zero hnone, add_zero, hm1, hk] at hsum
        omega
      obtain ⟨e₂, he₂_er, he₂_nz⟩ := he₂_ex
      have hne12 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂_er).1
      have he₂ : e₂ ∈ E := Finset.mem_of_mem_erase he₂_er
      set u := if a e₂ = v then b e₂ else a e₂
      have he₂_end : (a e₂ = v ∧ b e₂ = u) ∨ (a e₂ = u ∧ b e₂ = v) := by
        by_cases h : a e₂ = v
        · left; exact ⟨h, by simp [u, h]⟩
        · right
          have hb : b e₂ = v := by
            by_contra hb; simp [mult, h, hb] at he₂_nz
          exact ⟨by simp [u, h], hb⟩
      let E' := E.erase e₂
      have he₁' : e₁ ∈ E' := Finset.mem_erase.mpr ⟨hne12.symm, he₁⟩
      let a' := Function.update a e₁ u
      have hcard' : E'.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem he₂
      have hdeg_rel (x : V) :
          ∑ e ∈ E, mult a b e x = 2 * (if v = x then 1 else 0) + ∑ e ∈ E', mult a' b e x := by
        rw [← Finset.add_sum_erase E _ he₂, ← Finset.add_sum_erase E' _ he₁',
          ← Finset.add_sum_erase E' _ he₁']
        have hrest : ∑ e ∈ E'.erase e₁, mult a b e x = ∑ e ∈ E'.erase e₁, mult a' b e x :=
          Finset.sum_congr rfl fun e he ↦ by simp [mult, a', Function.update_of_ne (Finset.mem_erase.mp he).1]
        rw [hrest]
        have hm1 : mult a' b e₁ x = (if u = x then 1 else 0) + (if w = x then 1 else 0) := by
          simp [mult, a', w]
        have hm2 : mult a b e₂ x = (if v = x then 1 else 0) + (if u = x then 1 else 0) := by
          rcases he₂_end with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [mult, h1, h2, add_comm]
        simp only [mult, v, w] at hm1 hm2 ⊢
        omega
      have heven' : ∀ x : V, Even (∑ e ∈ E', mult a' b e x) := fun x ↦ by
        obtain ⟨k, hk⟩ := heven x
        have := hdeg_rel x
        exact ⟨k - (if v = x then 1 else 0), by split_ifs at this ⊢ <;> omega⟩
      obtain ⟨src', dst', hor', hbal'⟩ := ih E'.card hcard' E' a' b heven' rfl
      have hcard_upd (f : ι → V) (p q x : V) :
          #{e ∈ E | Function.update (Function.update f e₁ p) e₂ q e = x} =
            (if p = x then 1 else 0) + (if q = x then 1 else 0) +
              #{e ∈ E'.erase e₁ | f e = x} := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₂,
          ← Finset.add_sum_erase E' _ he₁']
        simp only [Function.update_self, Function.update_of_ne hne12.symm]
        have hrest : ∑ e ∈ E'.erase e₁,
              (if Function.update (Function.update f e₁ p) e₂ q e = x then 1 else 0) =
            ∑ e ∈ E'.erase e₁, (if f e = x then 1 else 0) :=
          Finset.sum_congr rfl fun e he ↦ by
            have h1 : e ≠ e₁ := (Finset.mem_erase.mp he).1
            have h2 : e ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
            simp [Function.update_of_ne h2, Function.update_of_ne h1]
        rw [hrest]; omega
      have hcard_E' (f : ι → V) (x : V) :
          #{e ∈ E' | f e = x} = (if f e₁ = x then 1 else 0) + #{e ∈ E'.erase e₁ | f e = x} := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E' _ he₁']
      rcases hor' e₁ he₁' with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩
      · -- `e₁` oriented `u → w` in `E'`: orient `e₂` as `u → v` and `e₁` as `v → w`.
        simp only [a', Function.update_self] at hs1
        refine ⟨Function.update (Function.update src' e₁ v) e₂ u,
                Function.update (Function.update dst' e₁ w) e₂ v, ?_, ?_⟩
        · intro e he
          by_cases h2 : e = e₂
          · subst h2; simp only [Function.update_self]
            rcases he₂_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
            · exact Or.inl ⟨h1.symm, h2.symm⟩
          · by_cases h1 : e = e₁
            · subst h1; simp [Function.update_of_ne hne12.symm, v, w]
            · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
              simpa [a', Function.update_of_ne h1] using hor' e (Finset.mem_erase.mpr ⟨h2, he⟩)
        · intro x
          rw [hcard_upd, hcard_upd]
          have h := hbal' x
          rw [hcard_E', hcard_E', hs1, hd1] at h
          dsimp only [w] at *
          omega
      · -- `e₁` oriented `w → u` in `E'`: orient `e₁` as `w → v` and `e₂` as `v → u`.
        simp only [a', Function.update_self] at hd1
        refine ⟨Function.update (Function.update src' e₁ w) e₂ v,
                Function.update (Function.update dst' e₁ v) e₂ u, ?_, ?_⟩
        · intro e he
          by_cases h2 : e = e₂
          · subst h2; simp only [Function.update_self]
            rcases he₂_end with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1.symm, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
          · by_cases h1 : e = e₁
            · subst h1; simp [Function.update_of_ne hne12.symm, v, w]
            · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
              simpa [a', Function.update_of_ne h1] using hor' e (Finset.mem_erase.mpr ⟨h2, he⟩)
        · intro x
          rw [hcard_upd, hcard_upd]
          have h := hbal' x
          rw [hcard_E', hcard_E', hs1, hd1] at h
          dsimp only [w] at *
          omega

/-- Every bipartite multigraph whose vertices all have degree `0` or `2` admits a red/blue
edge-coloring in which every vertex sees half its edges in red. -/
private lemma bipartite_two_factor {L R ι : Type*} [DecidableEq L] [DecidableEq R] [DecidableEq ι]
    (E : Finset ι) (l : ι → L) (r : ι → R)
    (hL : ∀ u : L, #{e ∈ E | l e = u} = 0 ∨ #{e ∈ E | l e = u} = 2)
    (hR : ∀ w : R, #{e ∈ E | r e = w} = 0 ∨ #{e ∈ E | r e = w} = 2) :
    ∃ red : ι → Bool,
      (∀ u : L, #{e ∈ E | l e = u ∧ red e = true} = #{e ∈ E | l e = u} / 2) ∧
      (∀ w : R, #{e ∈ E | r e = w ∧ red e = true} = #{e ∈ E | r e = w} / 2) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E l r with
  | _ n ih =>
    by_cases hE : E = ∅
    · subst hE; exact ⟨fun _ ↦ false, by simp, by simp⟩
    obtain ⟨e₁, he₁⟩ := Finset.nonempty_of_ne_empty hE
    set u := l e₁
    set w₁ := r e₁
    have hdeg_u : #{e ∈ E | l e = u} = 2 := by
      have hpos : 0 < #{e ∈ E | l e = u} := Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁, rfl⟩⟩
      rcases hL u with h | h <;> omega
    have he₂_ex : ∃ e₂ ∈ E, e₂ ≠ e₁ ∧ l e₂ = u := by
      have he₁f : e₁ ∈ E.filter (fun e ↦ l e = u) := Finset.mem_filter.mpr ⟨he₁, rfl⟩
      have hne : ((E.filter (fun e ↦ l e = u)).erase e₁).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem he₁f, hdeg_u]; omega
      obtain ⟨e₂, he₂⟩ := hne
      obtain ⟨hne12, he₂f⟩ := Finset.mem_erase.mp he₂
      exact ⟨e₂, (Finset.mem_filter.mp he₂f).1, hne12, (Finset.mem_filter.mp he₂f).2⟩
    obtain ⟨e₂, he₂, hne21, hl₂⟩ := he₂_ex
    set w₂ := r e₂
    by_cases hw : w₁ = w₂
    · -- Parallel edges `e₁, e₂` between `u` and `w₁`: remove both, color one red and one blue.
      let E' := (E.erase e₁).erase e₂
      have he₂' : e₂ ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne21, he₂⟩
      have hcard' : E'.card < n := by
        rw [← hn]
        exact (Finset.card_erase_lt_of_mem he₂').trans (Finset.card_erase_lt_of_mem he₁)
      have hsplit_L (x : L) : #{e ∈ E | l e = x} = (if u = x then 2 else 0) + #{e ∈ E' | l e = x} := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₁,
          ← Finset.add_sum_erase (E.erase e₁) _ he₂']
        dsimp only [E']; simp only [u, hl₂]; split_ifs <;> omega
      have hsplit_R (y : R) : #{e ∈ E | r e = y} = (if w₁ = y then 2 else 0) + #{e ∈ E' | r e = y} := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₁,
          ← Finset.add_sum_erase (E.erase e₁) _ he₂']
        dsimp only [E']; simp only [w₁, ← hw, w₂]; split_ifs <;> omega
      have hL' : ∀ x : L, #{e ∈ E' | l e = x} = 0 ∨ #{e ∈ E' | l e = x} = 2 := fun x ↦ by
        have := hsplit_L x; rcases hL x with h | h <;> split_ifs at this <;> omega
      have hR' : ∀ y : R, #{e ∈ E' | r e = y} = 0 ∨ #{e ∈ E' | r e = y} = 2 := fun y ↦ by
        have := hsplit_R y; rcases hR y with h | h <;> split_ifs at this <;> omega
      obtain ⟨red', hredL', hredR'⟩ := ih E'.card hcard' E' l r hL' hR' rfl
      let red : ι → Bool := fun e ↦ if e = e₁ then true else if e = e₂ then false else red' e
      refine ⟨red, fun x ↦ ?_, fun y ↦ ?_⟩
      · have h1 : #{e ∈ E | l e = x ∧ red e = true} =
            (if u = x then 1 else 0) + #{e ∈ E' | l e = x ∧ red' e = true} := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₁,
            ← Finset.add_sum_erase (E.erase e₁) _ he₂']
          have hrest : ∑ e ∈ E', (if l e = x ∧ red e = true then 1 else 0) =
              ∑ e ∈ E', (if l e = x ∧ red' e = true then 1 else 0) :=
            Finset.sum_congr rfl fun e he ↦ by
              have h2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
              have h1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
              simp [red, h1, h2]
          rw [hrest]
          simp [red, hne21, u, hl₂]
        rw [h1, hredL' x, hsplit_L x]
        have := hL' x; split_ifs <;> omega
      · have h1 : #{e ∈ E | r e = y ∧ red e = true} =
            (if w₁ = y then 1 else 0) + #{e ∈ E' | r e = y ∧ red' e = true} := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₁,
            ← Finset.add_sum_erase (E.erase e₁) _ he₂']
          have hrest : ∑ e ∈ E', (if r e = y ∧ red e = true then 1 else 0) =
              ∑ e ∈ E', (if r e = y ∧ red' e = true then 1 else 0) :=
            Finset.sum_congr rfl fun e he ↦ by
              have h2 : e ≠ e₂ := (Finset.mem_erase.mp he).1
              have h1 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
              simp [red, h1, h2]
          rw [hrest]
          simp [red, hne21, w₁, ← hw, w₂]
        rw [h1, hredR' y, hsplit_R y]
        have := hR' y; split_ifs <;> omega
    · -- `w₁ ≠ w₂`: find the other edge `e₃ = (u', w₁)` at `w₁`, delete `e₂, e₃`,
      -- and rewire `e₁` to `(u', w₂)`.
      have hdeg_w₁ : #{e ∈ E | r e = w₁} = 2 := by
        have hpos : 0 < #{e ∈ E | r e = w₁} := Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁, rfl⟩⟩
        rcases hR w₁ with h | h <;> omega
      have he₃_ex : ∃ e₃ ∈ E, e₃ ≠ e₁ ∧ r e₃ = w₁ := by
        have he₁f : e₁ ∈ E.filter (fun e ↦ r e = w₁) := Finset.mem_filter.mpr ⟨he₁, rfl⟩
        have hne : ((E.filter (fun e ↦ r e = w₁)).erase e₁).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem he₁f, hdeg_w₁]; omega
        obtain ⟨e₃, he₃⟩ := hne
        obtain ⟨hne13, he₃f⟩ := Finset.mem_erase.mp he₃
        exact ⟨e₃, (Finset.mem_filter.mp he₃f).1, hne13, (Finset.mem_filter.mp he₃f).2⟩
      obtain ⟨e₃, he₃, hne31, hr₃⟩ := he₃_ex
      have hne32 : e₃ ≠ e₂ := fun h ↦ hw (hr₃.symm.trans (h ▸ rfl))
      set u' := l e₃
      let E' := (E.erase e₂).erase e₃
      have he₃' : e₃ ∈ E.erase e₂ := Finset.mem_erase.mpr ⟨hne32, he₃⟩
      have he₁' : e₁ ∈ E' := Finset.mem_erase.mpr ⟨hne31.symm, Finset.mem_erase.mpr ⟨hne21.symm, he₁⟩⟩
      let l' := Function.update l e₁ u'
      let r' := Function.update r e₁ w₂
      have hcard' : E'.card < n := by
        rw [← hn]
        exact (Finset.card_erase_lt_of_mem he₃').trans (Finset.card_erase_lt_of_mem he₂)
      have hsplit_L (x : L) : #{e ∈ E | l e = x} = (if u = x then 2 else 0) + #{e ∈ E' | l' e = x} := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₂,
          ← Finset.add_sum_erase (E.erase e₂) _ he₃', ← Finset.add_sum_erase E' _ he₁',
          ← Finset.add_sum_erase E' _ he₁']
        have hrest : ∑ e ∈ E'.erase e₁, (if l e = x then 1 else 0) =
            ∑ e ∈ E'.erase e₁, (if l' e = x then 1 else 0) :=
          Finset.sum_congr rfl fun e he ↦ by simp [l', Function.update_of_ne (Finset.mem_erase.mp he).1]
        rw [hrest]
        simp only [l', Function.update_self, u, u', hl₂]
        split_ifs <;> omega
      have hsplit_R (y : R) : #{e ∈ E | r e = y} = (if w₁ = y then 2 else 0) + #{e ∈ E' | r' e = y} := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₂,
          ← Finset.add_sum_erase (E.erase e₂) _ he₃', ← Finset.add_sum_erase E' _ he₁',
          ← Finset.add_sum_erase E' _ he₁']
        have hrest : ∑ e ∈ E'.erase e₁, (if r e = y then 1 else 0) =
            ∑ e ∈ E'.erase e₁, (if r' e = y then 1 else 0) :=
          Finset.sum_congr rfl fun e he ↦ by simp [r', Function.update_of_ne (Finset.mem_erase.mp he).1]
        rw [hrest]
        simp only [r', Function.update_self, w₁, w₂, hr₃]
        split_ifs <;> omega
      have hL' : ∀ x : L, #{e ∈ E' | l' e = x} = 0 ∨ #{e ∈ E' | l' e = x} = 2 := fun x ↦ by
        have := hsplit_L x; rcases hL x with h | h <;> split_ifs at this <;> omega
      have hR' : ∀ y : R, #{e ∈ E' | r' e = y} = 0 ∨ #{e ∈ E' | r' e = y} = 2 := fun y ↦ by
        have := hsplit_R y; rcases hR y with h | h <;> split_ifs at this <;> omega
      obtain ⟨red', hredL', hredR'⟩ := ih E'.card hcard' E' l' r' hL' hR' rfl
      set c := red' e₁
      let red : ι → Bool := fun e ↦ if e = e₁ then !c else if e = e₂ ∨ e = e₃ then c else red' e
      refine ⟨red, fun x ↦ ?_, fun y ↦ ?_⟩
      · have h1 : #{e ∈ E | l e = x ∧ red e = true} =
            (if u = x then 1 else 0) + #{e ∈ E' | l' e = x ∧ red' e = true} := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₂,
            ← Finset.add_sum_erase (E.erase e₂) _ he₃', ← Finset.add_sum_erase E' _ he₁',
            ← Finset.add_sum_erase E' _ he₁']
          have hrest : ∑ e ∈ E'.erase e₁, (if l e = x ∧ red e = true then 1 else 0) =
              ∑ e ∈ E'.erase e₁, (if l' e = x ∧ red' e = true then 1 else 0) :=
            Finset.sum_congr rfl fun e he ↦ by
              have h1 : e ≠ e₁ := (Finset.mem_erase.mp he).1
              have h3 : e ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
              have h2 : e ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))).1
              simp [red, l', h1, h2, h3]
          rw [hrest]
          simp only [red, l', Function.update_self, ite_true, hne21, hne31, ite_false,
            or_true, true_or, u, u', hl₂, c]
          cases red' e₁ <;> by_cases hux : l e₁ = x <;> by_cases hu'x : l e₃ = x <;>
            simp [hux, hu'x]
        rw [h1, hredL' x, hsplit_L x]
        have := hL' x; split_ifs <;> omega
      · have h1 : #{e ∈ E | r e = y ∧ red e = true} =
            (if w₁ = y then 1 else 0) + #{e ∈ E' | r' e = y ∧ red' e = true} := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase E _ he₂,
            ← Finset.add_sum_erase (E.erase e₂) _ he₃', ← Finset.add_sum_erase E' _ he₁',
            ← Finset.add_sum_erase E' _ he₁']
          have hrest : ∑ e ∈ E'.erase e₁, (if r e = y ∧ red e = true then 1 else 0) =
              ∑ e ∈ E'.erase e₁, (if r' e = y ∧ red' e = true then 1 else 0) :=
            Finset.sum_congr rfl fun e he ↦ by
              have h1 : e ≠ e₁ := (Finset.mem_erase.mp he).1
              have h3 : e ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
              have h2 : e ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))).1
              simp [red, r', h1, h2, h3]
          rw [hrest]
          simp only [red, r', Function.update_self, ite_true, hne21, hne31, ite_false,
            or_true, true_or, w₁, w₂, hr₃, c]
          cases red' e₁ <;> by_cases hw1y : r e₁ = y <;> by_cases hw2y : r e₂ = y <;>
            simp [hw1y, hw2y]
        rw [h1, hredR' y, hsplit_R y]
        have := hR' y; split_ifs <;> omega

/-- Petersen's 2-factor theorem for 4-regular pseudographs: orient the edges so every vertex
has in-degree = out-degree = 2, then 2-color the resulting 2-regular bipartite graph. -/
private theorem two_factor {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (a b : E → V) (hdeg : ∀ x, (∑ e : E, mult a b e x) = 4) :
    ∃ red : E → Bool, ∀ x : V, (∑ e : E, if red e then mult a b e x else 0) = 2 := by
  obtain ⟨src, dst, hor, hbal⟩ := euler_orient Finset.univ a b fun x ↦ by
    rw [hdeg x]; exact ⟨2, rfl⟩
  have hmult_sd (e : E) (x : V) : mult a b e x = mult src dst e x := by
    rcases hor e (Finset.mem_univ e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [mult, h1, h2, add_comm]
  have hdeg2 (x : V) : #{e : E | src e = x} = 2 ∧ #{e : E | dst e = x} = 2 := by
    have h4 := hdeg x
    simp_rw [hmult_sd, mult] at h4
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter] at h4
    have := hbal x
    omega
  obtain ⟨red, hredL, hredR⟩ := bipartite_two_factor Finset.univ src dst
    (fun x ↦ Or.inr (hdeg2 x).1) (fun x ↦ Or.inr (hdeg2 x).2)
  refine ⟨red, fun x ↦ ?_⟩
  have h1 := hredL x
  have h2 := hredR x
  rw [(hdeg2 x).1] at h1
  rw [(hdeg2 x).2] at h2
  have hsum : (∑ e : E, if red e then mult a b e x else 0) =
      #{e : E | src e = x ∧ red e = true} + #{e : E | dst e = x ∧ red e = true} := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hmult_sd, mult]
    cases red e <;> simp
  rw [hsum, h1, h2]

/-! ### Complementary pebble pairing -/

private def apeb {n : ℕ} (k : Fin (2 * n)) : Fin (4 * n) := ⟨k.val, by omega⟩
private def bpeb {n : ℕ} (k : Fin (2 * n)) : Fin (4 * n) := ⟨4 * n - 1 - k.val, by omega⟩

private lemma apeb_ne_bpeb {n : ℕ} (k₁ k₂ : Fin (2 * n)) : apeb k₁ ≠ bpeb k₂ := fun h ↦ by
  have := congrArg Fin.val h; simp [apeb, bpeb] at this; omega

private lemma apeb_inj {n : ℕ} : Function.Injective (@apeb n) := fun k₁ k₂ h ↦
  Fin.ext (by simpa [apeb] using congrArg Fin.val h)

private lemma bpeb_inj {n : ℕ} : Function.Injective (@bpeb n) := fun k₁ k₂ h ↦ by
  have := congrArg Fin.val h; simp [bpeb] at this; exact Fin.ext (by omega)

private lemma pairwiseDisjoint_pairs {n : ℕ} :
    (Set.univ : Set (Fin (2 * n))).PairwiseDisjoint
      (fun k ↦ ({apeb k, bpeb k} : Finset (Fin (4 * n)))) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro j hj1 hj2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
  rcases hj1 with rfl | rfl <;> rcases hj2 with h | h
  · exact hne (apeb_inj h)
  · exact apeb_ne_bpeb k₁ k₂ h
  · exact apeb_ne_bpeb k₂ k₁ h.symm
  · exact hne (bpeb_inj h)

private lemma biUnion_pairs_univ (n : ℕ) :
    (Finset.univ : Finset (Fin (2 * n))).biUnion (fun k ↦ ({apeb k, bpeb k} : Finset (Fin (4 * n)))) =
      Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, iff_true]
  by_cases hj : j.val < 2 * n
  · exact ⟨⟨j.val, hj⟩, Or.inl (Fin.ext rfl)⟩
  · exact ⟨⟨4 * n - 1 - j.val, by omega⟩, Or.inr (Fin.ext (by simp [bpeb]; omega))⟩

snip end

problem imo2020_p3 {n : ℕ} {c : Fin (4 * n) → Fin n} (h : ∀ i, #{j | c j = i} = 4) :
    ∃ S : Finset (Fin (4 * n)), ∑ i ∈ S, ((i : ℕ) + 1) = ∑ i ∈ Sᶜ, ((i : ℕ) + 1) ∧
      ∀ i, #{j ∈ S | c j = i} = 2 := by
  -- Pair pebble `k` with `4n - 1 - k` (total weight `4n + 1`) to form a 4-regular
  -- pseudograph on the `n` colors.
  let a : Fin (2 * n) → Fin n := fun k ↦ c (apeb k)
  let b : Fin (2 * n) → Fin n := fun k ↦ c (bpeb k)
  have hdisj (T : Finset (Fin (2 * n))) :
      (T : Set (Fin (2 * n))).PairwiseDisjoint (fun k ↦ ({apeb k, bpeb k} : Finset (Fin (4 * n)))) :=
    pairwiseDisjoint_pairs.subset (Set.subset_univ _)
  have hdeg : ∀ x : Fin n, (∑ e : Fin (2 * n), mult a b e x) = 4 := fun x ↦ by
    have h4 := h x
    rw [Finset.card_filter, ← biUnion_pairs_univ n, Finset.sum_biUnion (hdisj _)] at h4
    simpa [mult, a, b, Finset.sum_pair (apeb_ne_bpeb _ _)] using h4
  obtain ⟨red, hred⟩ := two_factor a b hdeg
  let R := Finset.univ.filter (fun k : Fin (2 * n) ↦ red k = true)
  let B := Finset.univ.filter (fun k : Fin (2 * n) ↦ red k = false)
  let S := R.biUnion (fun k ↦ ({apeb k, bpeb k} : Finset (Fin (4 * n))))
  have hSc : Sᶜ = B.biUnion (fun k ↦ ({apeb k, bpeb k} : Finset (Fin (4 * n)))) := by
    have hunion : S ∪ B.biUnion (fun k ↦ {apeb k, bpeb k}) = Finset.univ := by
      dsimp only [S]
      rw [← Finset.union_biUnion]
      have : R ∪ B = Finset.univ := by ext k; cases red k <;> simp [R, B]
      rw [this, biUnion_pairs_univ]
    have hdj : Disjoint S (B.biUnion (fun k ↦ {apeb k, bpeb k})) := by
      rw [Finset.disjoint_biUnion_left]
      intro k₁ hk₁
      rw [Finset.disjoint_biUnion_right]
      intro k₂ hk₂
      have hne : k₁ ≠ k₂ := fun h ↦ by
        subst h; simp only [R, B, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        simp [hk₁] at hk₂
      exact pairwiseDisjoint_pairs (Set.mem_univ _) (Set.mem_univ _) hne
    ext j
    simp only [Finset.mem_compl]
    constructor
    · intro hj
      have : j ∈ S ∪ B.biUnion (fun k ↦ {apeb k, bpeb k}) := by rw [hunion]; exact Finset.mem_univ j
      exact (Finset.mem_union.mp this).resolve_left hj
    · intro hj hS
      exact Finset.disjoint_left.mp hdj hS hj
  have hweight (T : Finset (Fin (2 * n))) :
      ∑ j ∈ T.biUnion (fun k ↦ ({apeb k, bpeb k} : Finset (Fin (4 * n)))), (j.val + 1) =
        T.card * (4 * n + 1) := by
    rw [Finset.sum_biUnion (hdisj T)]
    refine Finset.sum_const_nat fun k _ ↦ ?_
    rw [Finset.sum_pair (apeb_ne_bpeb k k)]
    simp only [apeb, bpeb]
    omega
  have hRcard : R.card = n := by
    have h1 : ∑ x : Fin n, (∑ e : Fin (2 * n), if red e then mult a b e x else 0) = 2 * n := by
      simp [hred]; ring
    rw [Finset.sum_comm] at h1
    have h2 : ∀ e : Fin (2 * n), (∑ x : Fin n, if red e then mult a b e x else 0) =
        if red e then 2 else 0 := fun e ↦ by
      cases red e <;> simp [mult, Finset.sum_add_distrib]
    simp_rw [h2] at h1
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero] at h1
    change R.card * 2 = 2 * n at h1
    omega
  have hBcard : B.card = n := by
    have htot : R.card + B.card = 2 * n := by
      have : R.card + B.card = (R ∪ B).card :=
        (Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2)).symm
      have hRB : R ∪ B = Finset.univ := by ext k; cases red k <;> simp [R, B]
      rw [this, hRB, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨S, ?_, fun i ↦ ?_⟩
  · rw [hSc, hweight R, hweight B, hRcard, hBcard]
  · rw [Finset.card_filter, Finset.sum_biUnion (hdisj R)]
    have hsum : ∑ k ∈ R, ∑ j ∈ ({apeb k, bpeb k} : Finset (Fin (4 * n))),
          (if c j = i then 1 else 0) =
        ∑ k : Fin (2 * n), if red k then mult a b k i else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases red k <;> simp [mult, a, b, Finset.sum_pair (apeb_ne_bpeb k k)]
    rw [hsum, hred i]

end Imo2020P3
