/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 2006, Problem 2

In a regular 2006-gon a side or diagonal is good when the two boundary
arcs between its endpoints both have an odd number of sides. Among
triangulations by 2003 noncrossing diagonals, what is the largest number
of isosceles triangles with two good sides?
-/

namespace Imo2006P2

open scoped Real Classical

/-- A triangulation of the region between a chord and an arc of k consecutive
sides. For k = 1 the region is empty. Otherwise the unique triangle on the
chord splits the arc into two smaller arcs, each independently triangulated.
This describes all noncrossing triangulations exactly once with a fixed
starting edge. The whole 2006-gon corresponds to k = 2005. -/
inductive Triangulation : ℕ → Type
  | side : Triangulation 1
  | join {a b : ℕ} (left : Triangulation a) (right : Triangulation b) :
      Triangulation (a+b)

/-- Length of a chord spanning k sides, for circumradius one. -/
noncomputable def chord (k : ℕ) : ℝ :=
  2 * Real.sin (π / 2006 * (min k (2006-k) : ℕ))

def Good (k : ℕ) : Prop := Odd k ∧ Odd (2006-k)

/-- The three arcs between successive vertices have sizes a,b,c. -/
def Counted (a b c : ℕ) : Prop :=
  (chord a = chord b ∨ chord b = chord c ∨ chord c = chord a) ∧
  ((Good a ∧ Good b) ∨ (Good b ∧ Good c) ∨ (Good c ∧ Good a))

noncomputable def count : {k : ℕ} → Triangulation k → ℕ
  | _, .side => 0
  | _, @Triangulation.join a b L R =>
    count L + count R + if Counted a b (2006-(a+b)) then 1 else 0

determine solution : ℕ := 1003

snip begin

-- Adapted from https://eulersolve.org/imo/2006/2/. A simultaneous induction
-- for short and long arcs avoids choosing a triangle containing the center.

lemma equal_arcs {a b : ℕ} (hab : a+b < 2006) (h : chord a = chord b) : a = b := by
  have mem (k : ℕ) : π / 2006 * (min k (2006-k) : ℕ) ∈ Set.Icc (-(π / 2)) (π / 2) := by
    have hk : ((min k (2006-k) : ℕ) : ℝ) ≤ 1003 := by
      exact_mod_cast (by omega : min k (2006-k) ≤ 1003)
    constructor
    · exact le_trans (by linarith [Real.pi_pos] : -(π / 2) ≤ 0) (by positivity)
    · linarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
  unfold chord at h
  have h' := Real.strictMonoOn_sin.injOn (mem a) (mem b)
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)
  have h'' := mul_left_cancel₀ (by positivity : π / 2006 ≠ 0) h'
  norm_cast at h''
  omega

lemma legs {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a+b+c = 2006) (h : Counted a b c) :
    (a = b ∧ Odd a) ∨ (b = c ∧ Odd b) ∨ (c = a ∧ Odd c) := by
  simp only [Counted, Good, Nat.odd_iff] at h
  simp only [Nat.odd_iff]
  obtain ⟨h | h | h,hg⟩ := h
  all_goals have := equal_arcs (by omega) h
  all_goals omega

def bound (k : ℕ) : ℕ := if k ≤ 1003 then k/2 else (k+1)/2

lemma step {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : a+b < 2006) :
    bound a + bound b + (if Counted a b (2006-(a+b)) then 1 else 0) ≤ bound (a+b) := by
  split
  · rename_i h
    have hm := legs ha hb (by omega) (by omega) h
    simp only [Nat.odd_iff] at hm
    unfold bound
    split_ifs <;> omega
  · unfold bound
    split_ifs <;> omega

lemma positive {k : ℕ} (T : Triangulation k) : 0 < k := by
  induction T <;> omega

lemma upper {k : ℕ} (T : Triangulation k) (hk : k < 2006) : count T ≤ bound k := by
  induction T with
  | side => simp [count]
  | join L R ihL ihR =>
    rw [count]
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add (ihL (by omega)) (ihR (by omega))) _)
      (step (positive L) (positive R) hk)

/-- Cut off ears in pairs of consecutive sides and triangulate the
remaining region by a fan. -/
lemma ears (m : ℕ) : ∃ T : Triangulation (2*(m+1)), m+1 ≤ count T := by
  have ear : count (.join .side .side) = 1 := by
    have h : Counted 1 1 (2006-(1+1)) := ⟨Or.inl rfl, Or.inl (by norm_num [Good,Nat.odd_iff])⟩
    rw [count, ite_eq_left h, count]
  induction m with
  | zero => exact ⟨(@Triangulation.join 1 1 .side .side), ear.ge⟩
  | succ m ih =>
    obtain ⟨T,hT⟩ := ih
    rw [Nat.mul_add 2 (m+1) 1, Nat.mul_one]
    refine ⟨@Triangulation.join _ 2 T (@Triangulation.join 1 1 .side .side), ?_⟩
    rw [count, ear]
    omega

snip end

problem imo2006_p2 : IsGreatest (Set.range (count (k := 2005))) solution := by
  constructor
  · obtain ⟨T,hT⟩ := ears 1001
    refine ⟨.join T .side, le_antisymm (upper _ (by decide)) ?_⟩
    have h : Counted (2*(1001+1)) 1 (2006-(2*(1001+1)+1)) :=
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl (by norm_num [Good,Nat.odd_iff]))⟩
    rw [count, ite_eq_left h, count, solution]
    omega
  · rintro _ ⟨T,rfl⟩
    exact upper T (by decide)

end Imo2006P2
