/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Dist

public import ProblemExtraction

public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2018, Problem 3

An anti-Pascal triangle is an equilateral triangular array of numbers such that,
except for the numbers in the bottom row, each number is the absolute value
of the difference of the two numbers immediately below it. For example,
the following array is an anti-Pascal triangle with four rows
which contains every integer from 1 to 10:

                  4
                2   6
              5   7   1
            8   3  10   9

Does there exist an anti-Pascal triangle with 2018 rows which contains every
integer from 1 to 1 + 2 + ... + 2018?
-/

namespace Imo2018P3

structure Coords where
(row : ℕ) (col : ℕ)
deriving DecidableEq

def left_child (c : Coords) : Coords :=
 ⟨c.row.succ, c.col⟩

def right_child (c : Coords) : Coords :=
  ⟨c.row.succ, c.col.succ⟩

/--
antipascal triangle with n rows
-/
structure antipascal_triangle (n : ℕ) where
(f : Coords → ℕ)
(antipascal : ∀ x : Coords, x.row + 1 < n ∧ x.col ≤ x.row →
  f x = Nat.dist (f (left_child x)) (f (right_child x)))

def exists_desired_triangle : Prop :=
   ∃ t : antipascal_triangle 2018,
     ∀ n, 1 ≤ n → n ≤ ∑ i ∈ Finset.range 2018, (i + 1) →
         ∃ r, r < 2018 ∧ ∃ c, c ≤ r ∧ t.f ⟨r,c⟩ = n

end Imo2018P3
end

snip begin

namespace Imo2018P3

open Finset

/- Follow the larger child at each step. The bottom entry is the sum of the
starting entry and all the smaller siblings passed on the way down. We do this
twice, from the apex and from a corner region missed by the first path.
Together the two sums contain 3026 distinct entries. Even 0 + ⋯ + 3025
exceeds twice the largest available entry. -/

private def tri (n : ℕ) : Finset Coords :=
  (range n).biUnion fun r ↦ (range (r + 1)).image (Coords.mk r)

variable {n : ℕ}

private lemma mem_tri {x : Coords} : x ∈ tri n ↔ x.row < n ∧ x.col ≤ x.row := by
  obtain ⟨r, c⟩ := x
  simp [tri]

private lemma card_tri (n : ℕ) : (tri n).card = ∑ i ∈ range n, (i + 1) := by
  rw [tri, card_biUnion]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [card_image_of_injective _ (fun a b h ↦ by simpa using h), card_range]
  · intro i _ j _ hij
    simp only [disjoint_left, mem_image]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    exact hij (Coords.mk.inj h).1.symm

private lemma card_tri_formula (n : ℕ) : (tri n).card = n * (n - 1) / 2 + n := by
  rw [card_tri, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, mul_one]

-- Compared with {0, …, k-1}, a set of size k replaces missing terms by terms ≥ k.
private lemma min_sum (s : Finset ℕ) : ∑ i ∈ range s.card, i ≤ ∑ x ∈ s, x := by
  let r := range s.card
  rw [← sum_inter_add_sum_sdiff r s, ← sum_inter_add_sum_sdiff s r, inter_comm]
  apply Nat.add_le_add_left
  calc
    _ ≤ (r \ s).card • s.card :=
      sum_le_card_nsmul _ _ _ fun _ hx ↦ (mem_range.mp (mem_sdiff.mp hx).1).le
    _ = (s \ r).card • s.card := by rw [card_sdiff_comm (card_range s.card)]
    _ ≤ _ := card_nsmul_le_sum _ _ _ fun _ hx ↦
      le_of_not_gt fun h ↦ (mem_sdiff.mp hx).2 (mem_range.mpr h)

variable (t : antipascal_triangle n)

-- The triangle has exactly as many cells as required values.
private lemma labeling
    (hsurj : ∀ v, 1 ≤ v → v ≤ ∑ i ∈ range n, (i + 1) →
      ∃ r, r < n ∧ ∃ c, c ≤ r ∧ t.f ⟨r, c⟩ = v) :
    Set.InjOn t.f (tri n) ∧ ∀ x ∈ tri n, t.f x ≤ (tri n).card := by
  have himage : Icc 1 (tri n).card = (tri n).image t.f := by
    refine eq_of_subset_of_card_le ?_ (by simpa using (card_image_le (s := tri n) (f := t.f)))
    intro v hv
    rw [mem_Icc, card_tri] at hv
    obtain ⟨r, hr, c, hc, heq⟩ := hsurj v hv.1 hv.2
    exact mem_image.mpr ⟨⟨r, c⟩, mem_tri.mpr ⟨hr, hc⟩, heq⟩
  refine ⟨injOn_of_card_image_eq (by rw [← himage]; simp), fun x hx ↦ ?_⟩
  have h := mem_image_of_mem t.f hx
  rw [← himage, mem_Icc] at h
  exact h.2

private def child (x y : Coords) : Prop :=
  y.row = x.row + 1 ∧ x.col ≤ y.col ∧ y.col ≤ x.col + 1

-- Moving to the larger child increases the value by the smaller child's value.
private lemma step (x : Coords) (hx : x.col ≤ x.row) (h : x.row + 1 < n) :
    ∃ b y, child x b ∧ child x y ∧ t.f b = t.f x + t.f y := by
  have hl : child x (left_child x) := ⟨rfl, le_rfl, Nat.le_succ _⟩
  have hr : child x (right_child x) := ⟨rfl, Nat.le_succ _, le_rfl⟩
  have heq := t.antipascal x ⟨h, hx⟩
  unfold Nat.dist at heq
  rcases le_total (t.f (left_child x)) (t.f (right_child x)) with hle | hle
  · exact ⟨_, _, hr, hl, by omega⟩
  · exact ⟨_, _, hl, hr, by omega⟩

-- A cell b is reachable from a exactly when neither distance to a side decreases.
private def below (a b : Coords) : Prop :=
  a.col ≤ b.col ∧ a.row - a.col ≤ b.row - b.col

/-- After k steps the endpoint value is the sum of k+1 cells, the start and the
siblings we passed. Distances from the two sides (col and row - col) never
decrease along the path. A sibling can be one unit farther away. -/
private lemma path (a : Coords) (ha : a.col ≤ a.row) (k : ℕ) (hk : a.row + k < n) :
    ∃ b ∈ tri n, b.row = a.row + k ∧ below a b ∧
      ∃ s ⊆ tri n, s.card = k + 1 ∧ ∑ x ∈ s, t.f x = t.f b ∧
        ∀ x ∈ s, x.row ≤ b.row ∧ below a x ∧
          x.col ≤ b.col + 1 ∧ x.row - x.col ≤ b.row - b.col + 1 := by
  induction k with
  | zero =>
    have h : a ∈ tri n := mem_tri.mpr ⟨hk, ha⟩
    exact ⟨a, h, rfl, ⟨le_rfl, le_rfl⟩, {a}, singleton_subset_iff.mpr h, by simp [below]; omega⟩
  | succ k ih =>
    obtain ⟨b, hb, hr, hab, s, hs, hcard, hsum, hbounds⟩ := ih (by omega)
    rw [mem_tri] at hb
    obtain ⟨c, y, hc, hy, heq⟩ := step t b hb.2 (by omega)
    unfold child at hc hy
    unfold below at hab hbounds ⊢
    have hnew : y ∉ s := by
      intro h
      have := (hbounds y h).1
      omega
    refine ⟨c, mem_tri.mpr (by omega), by omega, by omega,
      insert y s, insert_subset (mem_tri.mpr (by omega)) hs,
      by rw [card_insert_of_notMem hnew, hcard], ?_, ?_⟩
    · rw [sum_insert hnew, hsum, add_comm, heq]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · have := hbounds x hx
        omega

-- Avoid expanding all 2018 rows during unification.
attribute [local irreducible] tri

private lemma not_exists_desired : ¬ exists_desired_triangle := by
  rintro ⟨t, hsurj⟩
  obtain ⟨hinj, upper⟩ := labeling t hsurj
  -- Start at the apex, then choose a second path in the opposite bottom corner.
  obtain ⟨b, hb, hr, _, s, hs, hsc, hsum, hbounds⟩ :=
    path t ⟨0, 0⟩ le_rfl 2017 (by decide)
  -- The endpoint is at most 1008 columns from one side. Every summand is
  -- then at most 1009 columns from that side. Start 1010 columns away.
  have hcorner : ∃ a : Coords, a.row = 1010 ∧ a.col ≤ a.row ∧
      (b.col + 1 < a.col ∨ b.row - b.col + 1 < a.row - a.col) := by
    change b.row = 2017 at hr
    by_cases h : b.col ≤ 1008
    · exact ⟨⟨1010, 1010⟩, rfl, le_rfl, Or.inl (Nat.succ_lt_succ (Nat.lt_succ_of_le h))⟩
    · refine ⟨⟨1010, 0⟩, rfl, Nat.zero_le _, Or.inr ?_⟩
      change b.row - b.col + 1 < 1010
      omega
  obtain ⟨a, ha, hac, hsep⟩ := hcorner
  obtain ⟨d, hd, _, _, u, hu, huc, husum, hubounds⟩ :=
    path t a hac 1007 (by omega)
  have hdisj : Disjoint s u := by
    refine disjoint_left.mpr fun x hx hx' ↦ ?_
    have h₁ := hbounds x hx
    have h₂ := hubounds x hx'
    unfold below at h₂
    omega
  -- The sum of 3026 distinct values exceeds the sum of any two entries.
  have hi := hinj.mono (coe_subset.mpr (union_subset hs hu))
  have hmin := min_sum ((s ∪ u).image t.f)
  rw [card_image_of_injOn hi, card_union_of_disjoint hdisj, hsc, huc, sum_range_id,
    sum_image hi, sum_union hdisj, hsum, husum] at hmin
  have hmax := Nat.add_le_add (upper b hb) (upper d hd)
  exact absurd (hmin.trans hmax) (by rw [card_tri_formula]; decide)

end Imo2018P3

snip end

public section

namespace Imo2018P3

determine does_exist : Bool := false

problem imo2018_p3 : does_exist ↔ exists_desired_triangle := by
  simp only [Bool.false_eq_true, false_iff]
  exact not_exists_desired

end Imo2018P3
