/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers, Kimi K3
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.IntervalCases
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
  problemImportedFrom :=
    "https://github.com/jsm28/IMOLean/blob/main/IMO/IMO2022P6.lean"
}

/-!
# International Mathematical Olympiad 2022, Problem 6

Let n be a positive integer. A Nordic square is an n×n board containing
all the integers from 1 to n² so that each cell contains exactly one
number. Two different cells are considered adjacent if they share a
common side. Every cell that is adjacent only to cells containing larger
numbers is called a valley. An uphill path is a sequence of one or more
cells such that:

  (1) the first cell in the sequence is a valley,
  (2) each subsequent cell in the sequence is adjacent to the
      previous cell, and
  (3) the numbers written in the cells in the sequence are in
      increasing order.

Find, as a function of n, the smallest possible total number of uphill
paths in a Nordic square.
-/

open scoped Cardinal

namespace Imo2022P6

/-- A cell of the board. -/
abbrev Cell (n : ℕ) : Type := Fin n × Fin n

/-- A Nordic square. -/
abbrev NordicSquare (n : ℕ) : Type := Cell n ≃ Finset.Icc 1 (n ^ 2)

/-- Whether two cells are adjacent. -/
def Adjacent {n : ℕ} (x y : Cell n) : Prop :=
  Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1

/-- The definition of a valley from the problem. -/
def NordicSquare.Valley {n : ℕ} (ns : NordicSquare n) (c : Cell n) : Prop :=
  ∀ c' : Cell n, Adjacent c c' → (ns c : ℕ) < (ns c' : ℕ)

/-- The definition of an uphill path from the problem. -/
structure NordicSquare.UphillPath {n : ℕ} (ns : NordicSquare n) where
  /-- The cells on the path. -/
  cells : List (Cell n)
  nonempty : cells ≠ []
  first_valley : ns.Valley (cells.head nonempty)
  adjacent : cells.IsChain Adjacent
  increasing : cells.IsChain fun x y ↦ (ns x : ℕ) < (ns y : ℕ)

snip begin

/-! ### Basic properties of adjacency, valleys, and uphill paths -/

instance {n : ℕ} (x y : Cell n) : Decidable (Adjacent x y) :=
  inferInstanceAs (Decidable (Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1))

instance {n : ℕ} (ns : NordicSquare n) (c : Cell n) : Decidable (ns.Valley c) :=
  inferInstanceAs (Decidable (∀ c' : Cell n, Adjacent c c' → (ns c : ℕ) < (ns c' : ℕ)))

theorem Adjacent.symm {n : ℕ} {x y : Cell n} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  rwa [Nat.dist_comm y.1 x.1, Nat.dist_comm y.2 x.2]

theorem Adjacent.ne {n : ℕ} {x y : Cell n} (h : Adjacent x y) : x ≠ y := by
  rintro rfl
  simp [Adjacent, Nat.dist_self] at h

theorem NordicSquare.value_ne_of_adjacent {n : ℕ} (ns : NordicSquare n) {x y : Cell n}
    (h : Adjacent x y) : (ns x : ℕ) ≠ (ns y : ℕ) :=
  fun heq ↦ h.ne (ns.injective (Subtype.ext heq))

theorem NordicSquare.UphillPath.ext {n : ℕ} {ns : NordicSquare n} {p q : ns.UphillPath}
    (h : p.cells = q.cells) : p = q := by
  cases p; cases q; congr

/-- An increasing chain of cells has no duplicates. -/
theorem NordicSquare.isChain_nodup {n : ℕ} (ns : NordicSquare n) (l : List (Cell n))
    (h : l.IsChain fun x y ↦ (ns x : ℕ) < (ns y : ℕ)) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.isChain_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ ?_, ih h2⟩
    have hr := List.IsChain.rel_cons (List.isChain_cons.2 ⟨h1, h2⟩) ha
    simp at hr

/-- Every uphill path has length at most `n ^ 2`. -/
theorem NordicSquare.uphillPath_length_le {n : ℕ} (ns : NordicSquare n) (p : ns.UphillPath) :
    p.cells.length ≤ n ^ 2 := by
  have h1 := (ns.isChain_nodup p.cells p.increasing).length_le_card
  rwa [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h1

/-- There are finitely many uphill paths. -/
instance (n : ℕ) (ns : NordicSquare n) : Finite ns.UphillPath :=
  Finite.of_injective (β := Fin (n ^ 2) → Option (Cell n)) (fun p i ↦ p.cells[i]?) fun a b h ↦ by
    apply NordicSquare.UphillPath.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n ^ 2
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (le_trans (ns.uphillPath_length_le a) (by omega)),
        List.getElem?_eq_none (le_trans (ns.uphillPath_length_le b) (by omega))]

noncomputable instance (n : ℕ) (ns : NordicSquare n) : Fintype ns.UphillPath := Fintype.ofFinite _

theorem mk_uphillPath (n : ℕ) (ns : NordicSquare n) :
    #ns.UphillPath = (Nat.card ns.UphillPath : Cardinal) := Nat.cast_card.symm

/-!
### Counting uphill paths by their last cell

Let `N(c)` be the number of uphill paths ending at `c`, and let `smaller(c)` be the
set of neighbours of `c` with a smaller value. Removing the last cell of a path gives:
* `N(c) = 1` if `c` is a valley,
* `N(c) = ∑ c' ∈ smaller(c), N(c')` otherwise.

Hence `N(c) ≥ 1` for all `c`, so `N(c) ≥ |smaller(c)| + [c is a valley]`. Summing over `c`
and using that `∑ |smaller(c)| = 2 * n * (n - 1)` gives the lower bound `2 * n * (n - 1) + 1`.
-/

/-- The neighbours of a cell with a smaller value. -/
def NordicSquare.smaller {n : ℕ} (ns : NordicSquare n) (c : Cell n) : Finset (Cell n) :=
  Finset.univ.filter fun c' ↦ Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)

theorem NordicSquare.mem_smaller {n : ℕ} {ns : NordicSquare n} {c c' : Cell n} :
    c' ∈ ns.smaller c ↔ Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ) := by
  simp [NordicSquare.smaller]

theorem NordicSquare.smaller_eq_empty_iff {n : ℕ} {ns : NordicSquare n} {c : Cell n} :
    ns.smaller c = ∅ ↔ ns.Valley c := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h c' hadj ↦ ?_, fun hv c' hc' ↦ ?_⟩
  · by_contra hlt
    exact h c' (ns.mem_smaller.mpr ⟨hadj, lt_of_le_of_ne (not_lt.1 hlt)
      (ns.value_ne_of_adjacent hadj).symm⟩)
  · obtain ⟨hadj, hlt⟩ := ns.mem_smaller.mp hc'
    exact absurd (hv c' hadj) (lt_asymm hlt)

/-- The last cell of an uphill path. -/
def NordicSquare.UphillPath.last {n : ℕ} {ns : NordicSquare n} (p : ns.UphillPath) : Cell n :=
  p.cells.getLast p.nonempty

/-- The uphill paths ending at a given cell. -/
noncomputable def NordicSquare.pathsTo {n : ℕ} (ns : NordicSquare n) (c : Cell n) :
    Finset ns.UphillPath :=
  Finset.univ.filter fun p ↦ p.last = c

theorem NordicSquare.mem_pathsTo {n : ℕ} {ns : NordicSquare n} {c : Cell n}
    {p : ns.UphillPath} : p ∈ ns.pathsTo c ↔ p.last = c := by
  simp [NordicSquare.pathsTo]

/-- The uphill path consisting of a single valley. -/
def NordicSquare.singletonPath {n : ℕ} (ns : NordicSquare n) (c : Cell n) (h : ns.Valley c) :
    ns.UphillPath where
  cells := [c]
  nonempty := by simp
  first_valley := by simpa using h
  adjacent := List.isChain_singleton _
  increasing := List.isChain_singleton _

/-- Dropping the last cell of an uphill path of length at least 2. -/
def NordicSquare.UphillPath.dropLast {n : ℕ} {ns : NordicSquare n} (p : ns.UphillPath)
    (h : 2 ≤ p.cells.length) : ns.UphillPath where
  cells := p.cells.dropLast
  nonempty := by rw [List.ne_nil_iff_length_pos, List.length_dropLast]; omega
  first_valley := by rw [List.head_dropLast]; exact p.first_valley
  adjacent := p.adjacent.dropLast
  increasing := p.increasing.dropLast

/-- Extending a nonempty chain by one element related to its last element. -/
lemma isChain_concat {α : Type*} {R : α → α → Prop} {l : List α} {c : α}
    (hl : l ≠ []) (hc : l.IsChain R) (h : R (l.getLast hl) c) : (l ++ [c]).IsChain R :=
  hc.append (List.isChain_singleton _) fun _ hx _ hy ↦ by
    rw [(List.getLast_eq_iff_getLast?_eq_some hl).mp rfl, Option.mem_some] at hx
    rw [List.head?_singleton, Option.mem_some] at hy
    rwa [← hx, ← hy]

/-- Extending an uphill path by a larger neighbour of its last cell. -/
def NordicSquare.UphillPath.snoc {n : ℕ} {ns : NordicSquare n} (p : ns.UphillPath) (c : Cell n)
    (hadj : Adjacent p.last c) (hlt : (ns p.last : ℕ) < (ns c : ℕ)) : ns.UphillPath where
  cells := p.cells ++ [c]
  nonempty := by simp
  first_valley := by rw [List.head_append_of_ne_nil p.nonempty]; exact p.first_valley
  adjacent := isChain_concat p.nonempty p.adjacent hadj
  increasing := isChain_concat p.nonempty p.increasing hlt

/-- Exactly one uphill path ends at a valley. -/
theorem NordicSquare.card_pathsTo_of_valley {n : ℕ} {ns : NordicSquare n} {c : Cell n}
    (h : ns.Valley c) : (ns.pathsTo c).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨ns.singletonPath c h, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p hp ↦ ?_⟩⟩
  · simp [NordicSquare.mem_pathsTo, NordicSquare.UphillPath.last, NordicSquare.singletonPath]
  · have hp' : p.cells.getLast p.nonempty = c := ns.mem_pathsTo.mp hp
    apply NordicSquare.UphillPath.ext
    have hlen : p.cells.length = 1 := by
      by_contra hne
      have hpos := List.length_pos_iff_ne_nil.2 p.nonempty
      have hne' : p.cells.dropLast ≠ [] := by
        rw [List.ne_nil_iff_length_pos, List.length_dropLast]; omega
      have hadj := p.adjacent.rel_getLast_dropLast hne'
      have hlt := p.increasing.rel_getLast_dropLast hne'
      rw [hp'] at hadj hlt
      exact absurd (h _ hadj.symm) (lt_asymm hlt)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
    simp only [ha, List.getLast_singleton] at hp'
    change p.cells = [c]
    rw [ha, hp']

/-- The paths ending at a non-valley correspond to paths ending at its smaller neighbours. -/
theorem NordicSquare.card_pathsTo_of_not_valley {n : ℕ} {ns : NordicSquare n} {c : Cell n}
    (h : ¬ ns.Valley c) :
    (ns.pathsTo c).card = ∑ c' ∈ ns.smaller c, (ns.pathsTo c').card := by
  classical
  have hlen : ∀ p ∈ ns.pathsTo c, 2 ≤ p.cells.length := fun p hp ↦ by
    by_contra hlt
    have hpos := List.length_pos_iff_ne_nil.2 p.nonempty
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (by omega : p.cells.length = 1)
    have hlast : a = c := by simpa [NordicSquare.UphillPath.last, ha] using ns.mem_pathsTo.mp hp
    have hfv := p.first_valley
    simp only [ha, List.head_singleton, hlast] at hfv
    exact h hfv
  have hmem : ∀ q ∈ (ns.smaller c).biUnion ns.pathsTo,
      Adjacent q.last c ∧ (ns q.last : ℕ) < (ns c : ℕ) := fun q hq ↦ by
    obtain ⟨c', hc', hqc'⟩ := Finset.mem_biUnion.mp hq
    rw [← ns.mem_pathsTo.mp hqc'] at hc'
    have h' := ns.mem_smaller.mp hc'
    exact ⟨h'.1.symm, h'.2⟩
  have hbij : (ns.pathsTo c).card = ((ns.smaller c).biUnion ns.pathsTo).card := by
    refine Finset.card_bij' (fun p hp ↦ p.dropLast (hlen p hp))
      (fun q hq ↦ q.snoc c (hmem q hq).1 (hmem q hq).2) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.cells.getLast p.nonempty = c := ns.mem_pathsTo.mp hp
      have hne' : p.cells.dropLast ≠ [] := (p.dropLast (hlen p hp)).nonempty
      have hadj := p.adjacent.rel_getLast_dropLast hne'
      have hlt := p.increasing.rel_getLast_dropLast hne'
      rw [hp'] at hadj hlt
      exact Finset.mem_biUnion.mpr ⟨(p.dropLast (hlen p hp)).last,
        ns.mem_smaller.mpr ⟨hadj.symm, hlt⟩, ns.mem_pathsTo.mpr rfl⟩
    · intro q _
      exact ns.mem_pathsTo.mpr (List.getLast_append_singleton _)
    · intro p hp
      apply NordicSquare.UphillPath.ext
      change p.cells.dropLast ++ [c] = p.cells
      rw [← ns.mem_pathsTo.mp hp]
      exact List.dropLast_append_getLast p.nonempty
    · intro q _
      apply NordicSquare.UphillPath.ext
      exact List.dropLast_concat
  rw [hbij, Finset.card_biUnion]
  intro c₁ _ c₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((ns.mem_pathsTo.mp hp₁).symm.trans (ns.mem_pathsTo.mp hp₂))

/-- The total number of uphill paths, partitioned by last cell. -/
theorem NordicSquare.card_uphillPath {n : ℕ} (ns : NordicSquare n) :
    Nat.card ns.UphillPath = ∑ c : Cell n, (ns.pathsTo c).card := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun p : ns.UphillPath ↦ p.last)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rfl

/-- Every cell is the end of at least one uphill path. -/
theorem NordicSquare.one_le_card_pathsTo {n : ℕ} (ns : NordicSquare n) (c : Cell n) :
    1 ≤ (ns.pathsTo c).card := by
  suffices H : ∀ k (c : Cell n), (ns c : ℕ) = k → 1 ≤ (ns.pathsTo c).card from H _ c rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c hk
    by_cases hv : ns.Valley c
    · rw [ns.card_pathsTo_of_valley hv]
    · rw [ns.card_pathsTo_of_not_valley hv]
      have hne : (ns.smaller c).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp (mt ns.smaller_eq_empty_iff.mp hv)
      obtain ⟨c', hc'⟩ := hne
      calc 1 ≤ (ns.pathsTo c').card := ih _ (hk ▸ (ns.mem_smaller.mp hc').2) c' rfl
        _ ≤ _ := Finset.single_le_sum (f := fun c' ↦ (ns.pathsTo c').card)
            (fun _ _ ↦ Nat.zero_le _) hc'

/-! ### Counting adjacent pairs -/

/-- In `Fin n`, there are `2 * (n - 1)` ordered pairs at distance `1`. -/
lemma sum_dist_one (n : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n, (if Nat.dist a.1 b.1 = 1 then 1 else 0) = 2 * (n - 1) := by
  have hstep : ∑ a : Fin n, ∑ b : Fin n, (if a.1 + 1 = b.1 then 1 else 0) = n - 1 := by
    cases n with
    | zero => simp
    | succ m =>
      have hinner (a : Fin (m + 1)) :
          ∑ b : Fin (m + 1), (if a.1 + 1 = b.1 then 1 else 0) = if a = Fin.last m then 0 else 1 := by
        by_cases ha : a = Fin.last m
        · rw [ite_eq_left ha]
          exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (by subst ha; have := b.2; simp; omega)
        · have hlt : a.1 + 1 < m + 1 := by
            have := a.2; have hne : a.1 ≠ m := fun h ↦ ha (Fin.ext h); omega
          rw [ite_eq_right ha, Finset.sum_eq_single ⟨a.1 + 1, hlt⟩]
          · simp
          · intro b _ hb; exact ite_eq_right fun h ↦ hb (Fin.ext h.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
  have hsplit (a b : Fin n) :
      (if Nat.dist a.1 b.1 = 1 then 1 else 0) =
      (if a.1 + 1 = b.1 then 1 else 0) + (if b.1 + 1 = a.1 then 1 else 0) := by
    unfold Nat.dist; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hstep, Finset.sum_comm, hstep]
  omega

/-- The total number of smaller-neighbour incidences equals `2 * n * (n - 1)`, the number of
unordered adjacent pairs on the `n × n` grid. -/
theorem NordicSquare.sum_card_smaller {n : ℕ} (ns : NordicSquare n) :
    ∑ c : Cell n, (ns.smaller c).card = 2 * n * (n - 1) := by
  have hadj_total : ∑ x : Cell n, ∑ y : Cell n, (if Adjacent x y then 1 else 0) =
      4 * n * (n - 1) := by
    have hcell (r c : Fin n) :
        ∑ y : Cell n, (if Adjacent (r, c) y then 1 else 0) =
        (∑ c' : Fin n, if Nat.dist c.1 c'.1 = 1 then 1 else 0) +
        (∑ r' : Fin n, if Nat.dist r.1 r'.1 = 1 then 1 else 0) := by
      have hsplit : ∀ y : Cell n,
          (if Adjacent (r, c) y then 1 else 0) =
          (if r = y.1 ∧ Nat.dist c.1 y.2.1 = 1 then 1 else 0) +
          (if c = y.2 ∧ Nat.dist r.1 y.1.1 = 1 then 1 else 0) := fun ⟨r', c'⟩ ↦ by
        by_cases hr : r = r' <;> by_cases hc : c = c'
        · simp [Adjacent, Nat.dist, hr, hc]
        · simp [Adjacent, Nat.dist, hr, hc]
        · simp [Adjacent, Nat.dist, hr, hc]
        · have h1 : 1 ≤ Nat.dist r.1 r'.1 := by
            have : r.1 ≠ r'.1 := fun h ↦ hr (Fin.ext h); unfold Nat.dist; omega
          have h2 : 1 ≤ Nat.dist c.1 c'.1 := by
            have : c.1 ≠ c'.1 := fun h ↦ hc (Fin.ext h); unfold Nat.dist; omega
          have hna : ¬ Adjacent (r, c) (r', c') := by unfold Adjacent; dsimp; omega
          simp [hna, hr, hc]
      simp_rw [hsplit, Finset.sum_add_distrib, Fintype.sum_prod_type]
      congr 1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hr h.1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_congr rfl fun r' _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc; exact ite_eq_right fun h ↦ hc h.1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fintype.sum_prod_type]
    simp_rw [hcell, Finset.sum_add_distrib, sum_dist_one]
    rw [Finset.sum_comm (f := fun (r : Fin n) (_ : Fin n) ↦
      ∑ r' : Fin n, if Nat.dist r.1 r'.1 = 1 then 1 else 0)]
    simp_rw [sum_dist_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    have hmul : n * (2 * (n - 1)) = 2 * n * (n - 1) := by rw [← mul_assoc, mul_comm n 2]
    rw [hmul, ← two_mul, ← mul_assoc, ← mul_assoc]
    rfl
  have hsym : ∑ x : Cell n, ∑ y : Cell n, (if Adjacent x y then 1 else 0) =
      2 * ∑ c : Cell n, (ns.smaller c).card := by
    have hpart (x y : Cell n) :
        (if Adjacent x y then 1 else 0) =
        (if Adjacent x y ∧ (ns y : ℕ) < (ns x : ℕ) then 1 else 0) +
        (if Adjacent y x ∧ (ns x : ℕ) < (ns y : ℕ) then 1 else 0) := by
      by_cases hadj : Adjacent x y
      · rcases lt_or_gt_of_ne (ns.value_ne_of_adjacent hadj) with h | h <;>
          simp [hadj, hadj.symm, h, lt_asymm h]
      · simp [hadj, show ¬ Adjacent y x from fun h ↦ hadj h.symm]
    simp_rw [hpart, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y ↦ if Adjacent y x ∧ (ns x : ℕ) < (ns y : ℕ) then 1 else 0)]
    simp_rw [← Finset.card_filter]
    change ∑ x, (ns.smaller x).card + ∑ x, (ns.smaller x).card = _
    omega
  have h4 : 4 * n * (n - 1) = 2 * (2 * n * (n - 1)) := by
    rw [← mul_assoc, ← mul_assoc]; rfl
  omega

/-- **Lower bound**: every Nordic square on an `n × n` board has at least
`2 * n * (n - 1) + 1` uphill paths. -/
theorem lower_bound {n : ℕ} (hn : 1 ≤ n) (ns : NordicSquare n) :
    2 * n * (n - 1) + 1 ≤ Nat.card ns.UphillPath := by
  have : Nonempty (Cell n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  obtain ⟨v, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun c : Cell n ↦ (ns c : ℕ))
    Finset.univ_nonempty
  have hv : ns.Valley v := ns.smaller_eq_empty_iff.mp <|
    Finset.filter_eq_empty_iff.mpr fun c' _ ⟨_, hlt⟩ ↦
      absurd (hmin c' (Finset.mem_univ _)) (not_le.mpr hlt)
  have h1 : 1 ≤ ∑ c : Cell n, (if ns.Valley c then 1 else 0) := by
    have h := Finset.single_le_sum (f := fun c : Cell n ↦ if ns.Valley c then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    rwa [ite_eq_left hv] at h
  have hle : ∀ c : Cell n,
      (ns.smaller c).card + (if ns.Valley c then 1 else 0) ≤ (ns.pathsTo c).card := by
    intro c
    by_cases hvc : ns.Valley c
    · simp [ns.smaller_eq_empty_iff.mpr hvc, hvc, ns.card_pathsTo_of_valley hvc]
    · rw [ite_eq_right hvc, add_zero, ns.card_pathsTo_of_not_valley hvc, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun c' _ ↦ ns.one_le_card_pathsTo c'
  calc 2 * n * (n - 1) + 1
      ≤ ∑ c : Cell n, (ns.smaller c).card + ∑ c : Cell n, (if ns.Valley c then 1 else 0) := by
        rw [ns.sum_card_smaller]; omega
    _ = ∑ c : Cell n, ((ns.smaller c).card + (if ns.Valley c then 1 else 0)) :=
        Finset.sum_add_distrib.symm
    _ ≤ ∑ c : Cell n, (ns.pathsTo c).card := Finset.sum_le_sum fun c _ ↦ hle c
    _ = Nat.card ns.UphillPath := ns.card_uphillPath.symm

/-!
### Abstract construction from an induced rooted tree

To achieve equality `2 * n * (n - 1) + 1`, it suffices to partition the `n × n` grid into:
* a subset `T` whose induced subgraph is a rooted tree (captured by a parent relation
  `isParent` with a strictly decreasing `depth`), and
* its complement `Tᶜ`, which is an independent set (every cell outside `T` has at least one
  neighbour, and all its neighbours lie in `T`).

Ordering `T` before `Tᶜ`, ordered by `depth` within `T` (breaking ties arbitrarily), produces
a Nordic square in which `N(c) = 1` for every `c ∈ T`, and `N(c) = |smaller(c)|` for every
`c ∉ T`, yielding exactly `2 * n * (n - 1) + 1` uphill paths.
-/

/-- An induced rooted tree in the `n × n` grid whose complement is an independent set. -/
structure TreeLayout (n : ℕ) where
  inTree : Cell n → Bool
  root : Cell n
  isParent : Cell n → Cell n → Prop
  depth : Cell n → ℕ
  root_inTree : inTree root = true
  root_no_parent : ∀ y, ¬ isParent root y
  indep : ∀ {x y}, inTree x = false → Adjacent x y → inTree y = true
  parent_adj : ∀ {x y}, isParent x y → Adjacent x y
  parent_exists : ∀ {x}, inTree x = true → x ≠ root →
    ∃ y, isParent x y ∧ inTree y = true
  parent_unique : ∀ {x y z}, isParent x y → isParent x z → y = z
  parent_depth : ∀ {x y}, inTree x = true → inTree y = true → isParent x y → depth y < depth x
  adj_parent : ∀ {x y}, inTree x = true → inTree y = true → Adjacent x y →
    isParent x y ∨ isParent y x

/-- Lexicographic key placing tree cells before non-tree cells, ordered by depth within the tree,
with coordinates breaking ties. -/
def TreeLayout.key {n : ℕ} (L : TreeLayout n) (c : Cell n) :
    Bool ×ₗ ℕ ×ₗ Fin n ×ₗ Fin n :=
  toLex (!L.inTree c, toLex (L.depth c, toLex c))

lemma TreeLayout.key_injective {n : ℕ} (L : TreeLayout n) : Function.Injective L.key := by
  intro x y h
  simp only [TreeLayout.key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact h.2.2

lemma TreeLayout.key_lt_of_inTree {n : ℕ} (L : TreeLayout n) {x y : Cell n}
    (hx : L.inTree x = true) (hy : L.inTree y = false) : L.key x < L.key y :=
  Prod.Lex.left _ _ (by simp [hx, hy])

lemma TreeLayout.key_lt_of_depth {n : ℕ} (L : TreeLayout n) {x y : Cell n}
    (hT : L.inTree x = L.inTree y) (hd : L.depth x < L.depth y) : L.key x < L.key y := by
  unfold TreeLayout.key
  rw [hT]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ hd)

/-- Order isomorphism from the image of `L.key` to `Fin (n ^ 2)`. -/
noncomputable def TreeLayout.keyIso {n : ℕ} (L : TreeLayout n) :
    ↥(Finset.univ.image L.key) ≃o Fin (n ^ 2) :=
  ((Finset.univ.image L.key).orderIsoOfFin <| by
    rw [Finset.card_image_of_injective _ L.key_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, pow_two]).symm

/-- The Nordic square obtained by ranking all cells according to `L.key`. -/
noncomputable def TreeLayout.toNordicSquare {n : ℕ} (L : TreeLayout n) : NordicSquare n :=
  let e₁ : Cell n ≃ ↥(Finset.univ.image L.key) := Equiv.ofBijective
    (fun c ↦ ⟨L.key c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩)
    ⟨fun _ _ h ↦ L.key_injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨c, rfl⟩⟩
  let e₃ : Fin (n ^ 2) ≃ Finset.Icc 1 (n ^ 2) :=
    { toFun := fun k ↦ ⟨k.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      invFun := fun y ↦ ⟨y.1 - 1, by have := Finset.mem_Icc.mp y.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by have := Finset.mem_Icc.mp y.2; simp; omega) }
  e₁.trans (L.keyIso.toEquiv.trans e₃)

lemma TreeLayout.toNordicSquare_lt_iff {n : ℕ} (L : TreeLayout n) (x y : Cell n) :
    (L.toNordicSquare x : ℕ) < (L.toNordicSquare y : ℕ) ↔ L.key x < L.key y := by
  show (L.keyIso ⟨L.key x, _⟩).1 + 1 < (L.keyIso ⟨L.key y, _⟩).1 + 1 ↔ L.key x < L.key y
  rw [Nat.add_lt_add_iff_right, ← Fin.lt_def, L.keyIso.lt_iff_lt]
  rfl

/-- Any `TreeLayout` yields a Nordic square with exactly `2 * n * (n - 1) + 1` uphill paths. -/
theorem TreeLayout.card_uphillPath {n : ℕ} (L : TreeLayout n) :
    Nat.card L.toNordicSquare.UphillPath = 2 * n * (n - 1) + 1 := by
  set ns := L.toNordicSquare
  have hroot_valley : ns.Valley L.root := by
    intro y hadj
    rw [L.toNordicSquare_lt_iff]
    cases hy : L.inTree y
    · exact L.key_lt_of_inTree L.root_inTree hy
    · rcases L.adj_parent L.root_inTree hy hadj with hp | hp
      · exact absurd hp (L.root_no_parent y)
      · exact L.key_lt_of_depth (by rw [L.root_inTree, hy])
          (L.parent_depth hy L.root_inTree hp)
  have htree_smaller : ∀ x, L.inTree x = true → x ≠ L.root →
      ∃ y, ns.smaller x = {y} ∧ L.inTree y = true := by
    intro x hx hne
    obtain ⟨y, hp, hy⟩ := L.parent_exists hx hne
    refine ⟨y, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun z hz ↦ ?_⟩, hy⟩
    · exact ns.mem_smaller.mpr ⟨L.parent_adj hp, (L.toNordicSquare_lt_iff y x).mpr
        (L.key_lt_of_depth (by rw [hy, hx]) (L.parent_depth hx hy hp))⟩
    · obtain ⟨hadj_z, hlt_z⟩ := ns.mem_smaller.mp hz
      rw [L.toNordicSquare_lt_iff] at hlt_z
      have hzT : L.inTree z = true := by
        cases h : L.inTree z
        · exact absurd (L.key_lt_of_inTree hx h) (lt_asymm hlt_z)
        · rfl
      rcases L.adj_parent hx hzT hadj_z with hxz | hzx
      · exact L.parent_unique hxz hp
      · exact absurd (L.key_lt_of_depth (by rw [hx, hzT]) (L.parent_depth hzT hx hzx))
          (lt_asymm hlt_z)
  have htree_paths : ∀ x, L.inTree x = true → (ns.pathsTo x).card = 1 := by
    suffices H : ∀ k x, (ns x : ℕ) = k → L.inTree x = true → (ns.pathsTo x).card = 1 from
      fun x hx ↦ H _ x rfl hx
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hx
      by_cases hxr : x = L.root
      · exact hxr ▸ ns.card_pathsTo_of_valley hroot_valley
      · obtain ⟨y, hsm, hy⟩ := htree_smaller x hx hxr
        have hnv : ¬ ns.Valley x := mt ns.smaller_eq_empty_iff.mpr (by rw [hsm]; simp)
        have hlt : (ns y : ℕ) < (ns x : ℕ) :=
          (ns.mem_smaller.mp (hsm ▸ Finset.mem_singleton_self y)).2
        rw [ns.card_pathsTo_of_not_valley hnv, hsm, Finset.sum_singleton]
        exact ih _ (hk ▸ hlt) y rfl hy
  have hcell : ∀ x, (ns.pathsTo x).card = (ns.smaller x).card + if x = L.root then 1 else 0 := by
    intro x
    by_cases hxr : x = L.root
    · subst hxr
      simp [ns.smaller_eq_empty_iff.mpr hroot_valley, ns.card_pathsTo_of_valley hroot_valley]
    · rw [ite_eq_right hxr, add_zero]
      cases hx : L.inTree x
      · -- Since `x ≠ L.root`, the board has side at least 2, so `x` has an adjacent cell.
        have hn2 : 2 ≤ n := by
          by_contra hlt
          have hx1 := x.1.2
          have hn1 : n = 1 := by omega
          subst hn1
          exact hxr (Subsingleton.elim x L.root)
        obtain ⟨y, hadj⟩ : ∃ y : Cell n, Adjacent x y := by
          by_cases hi : x.1.1 = 0
          · exact ⟨(⟨1, by omega⟩, x.2), by simp [Adjacent, Nat.dist, hi]⟩
          · exact ⟨(⟨x.1.1 - 1, by omega⟩, x.2), by
              simp only [Adjacent, Nat.dist, Nat.sub_self, Nat.add_zero]; omega⟩
        have hnv : ¬ ns.Valley x := fun hv ↦
          lt_asymm ((L.toNordicSquare_lt_iff _ _).mp (hv y hadj))
            (L.key_lt_of_inTree (L.indep hx hadj) hx)
        rw [ns.card_pathsTo_of_not_valley hnv, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun y hy ↦
          htree_paths y (L.indep hx (ns.mem_smaller.mp hy).1)
      · obtain ⟨y, hsm, -⟩ := htree_smaller x hx hxr
        rw [htree_paths x hx, hsm, Finset.card_singleton]
  rw [ns.card_uphillPath, Finset.sum_congr rfl fun x _ ↦ hcell x,
    Finset.sum_add_distrib, ns.sum_card_smaller, Finset.sum_ite_eq']
  simp

/-!
### Concrete tree layout: the comb-strip construction

For all `m ≥ 1`, we use the standard 6-column-periodic comb-strip pattern (shifted by 1 column
when `m % 3 = 1` so no comb tooth falls on the right boundary without its backbone; this also
handles `m = 1` uniformly since `(0, 0)` lands at pattern column `1`):

```
j mod 6:  0   1   2 | 3   4   5
r = 0:    . ← . ← . ← .   #   . ←
              ↑       ↑       ↓
r = 1:    #   .   #   . ← . ← .
              ↑           ↑
r = 2:    . → . ← .   #   .   #
              ↑           ↑
r = 3:    #   .   #   . → . ← .
```

Here `.` denotes tree cells (`isTreeJ`), `#` denotes non-tree cells (an independent set),
arrows show `parentDir`, and `depthJ` is the exact distance to `(0, 0)` along the arrows.
-/

/-- Column offset ensuring that no right-boundary column has pattern residue `0 (mod 3)`. -/
def pOffset (m : ℕ) : ℕ := if m % 3 = 1 then 1 else 0

/-- Whether pattern column residue `jm6` and row `r` is in the tree. -/
def isTreeJ (jm6 r : ℕ) : Bool :=
  match jm6 with
  | 1 => true
  | 4 => decide (1 ≤ r)
  | 0 | 2 => decide (r % 2 = 0)
  | _ => decide (r % 2 = 1 ∨ r = 0)

/-- The four cardinal directions for parent pointers. -/
inductive Dir
  | left | right | up | down
  deriving DecidableEq

/-- Direction from a tree cell `(r, j)` to its parent in the comb-strip tree. -/
def parentDir (jm6 r : ℕ) : Dir :=
  match jm6, r with
  | 0, 0 => .left
  | 0, _ => .right
  | 1, 0 => .left
  | 1, _ => .up
  | 2, _ => .left
  | 3, 0 => .left
  | 3, 1 => .up
  | 3, _ => .right
  | 4, 1 => .left
  | 4, _ => .up
  | 5, 0 => .down
  | 5, _ => .left
  | _, _ => .left

/-- Exact tree depth of a cell at pattern column `j` and row `r`. -/
def depthJ (j r : ℕ) : ℕ :=
  8 * (j / 6) +
  match j % 6, r with
  | 0, 0 => 0
  | 1, r => 1 + r
  | 2, 0 => 2
  | 0, r | 2, r => 2 + r
  | 3, 0 => 3
  | 3, 1 => 4
  | 4, r => 4 + r
  | 5, 1 => 6
  | 5, 0 => 7
  | 3, r | 5, r => 5 + r
  | _, _ => 0

/-- `IsDir d x y` means `y` is the neighbour of `x` in direction `d`. -/
def IsDir {m : ℕ} (d : Dir) (x y : Cell m) : Prop :=
  match d with
  | .left  => y.1.1 = x.1.1 ∧ y.2.1 + 1 = x.2.1
  | .right => y.1.1 = x.1.1 ∧ y.2.1 = x.2.1 + 1
  | .up    => y.2.1 = x.2.1 ∧ y.1.1 + 1 = x.1.1
  | .down  => y.2.1 = x.2.1 ∧ y.1.1 = x.1.1 + 1

lemma IsDir.unique {m : ℕ} {d : Dir} {x y z : Cell m} (hy : IsDir d x y) (hz : IsDir d x z) :
    y = z := by
  cases d <;> exact Prod.ext (Fin.ext (by simp only [IsDir] at hy hz; omega))
    (Fin.ext (by simp only [IsDir] at hy hz; omega))

lemma IsDir.adjacent {m : ℕ} {d : Dir} {x y : Cell m} (h : IsDir d x y) : Adjacent x y := by
  cases d <;> simp only [IsDir, Adjacent, Nat.dist] at h ⊢ <;> omega

lemma adjacent_iff_isDir {m : ℕ} {x y : Cell m} :
    Adjacent x y ↔ IsDir .left x y ∨ IsDir .right x y ∨ IsDir .up x y ∨ IsDir .down x y := by
  simp only [Adjacent, Nat.dist, IsDir]
  omega

lemma isTreeJ_of_false_horiz {j r : ℕ} (h : isTreeJ (j % 6) r = false) :
    isTreeJ ((j + 1) % 6) r = true ∧ (1 ≤ j → isTreeJ ((j - 1) % 6) r = true) := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  refine ⟨?_, fun hj1 ↦ ?_⟩
  · rw [show (j + 1) % 6 = (j % 6 + 1) % 6 by omega]
    interval_cases j % 6 <;> simp [isTreeJ] at h ⊢ <;> omega
  · rw [show (j - 1) % 6 = (j % 6 + 5) % 6 by omega]
    interval_cases j % 6 <;> simp [isTreeJ] at h ⊢ <;> omega

lemma isTreeJ_of_false_vert {j r : ℕ} (h : isTreeJ (j % 6) r = false) :
    isTreeJ (j % 6) (r + 1) = true ∧ (1 ≤ r → isTreeJ (j % 6) (r - 1) = true) := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases j % 6 <;> simp [isTreeJ] at h ⊢ <;> omega

lemma parentDir_left_spec {j r : ℕ} (hT : isTreeJ (j % 6) r = true)
    (hd : parentDir (j % 6) r = .left) :
    (j ≤ 1 → r = 0) ∧ (1 ≤ j → isTreeJ ((j - 1) % 6) r = true ∧ depthJ (j - 1) r < depthJ j r) := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases hj : j % 6 <;> rcases r with _ | _ | r <;>
    simp only [isTreeJ, parentDir, decide_eq_true_eq] at hT hd <;>
    try contradiction
  all_goals
    refine ⟨by omega, fun hj1 ↦ ?_⟩
    have hm : (j - 1) % 6 = (j % 6 + 5) % 6 := by omega
    rw [hj] at hm
    first
    | (have hq : (j - 1) / 6 = j / 6 - 1 := by omega
       simp [isTreeJ, depthJ, hm, hj, hq]; omega)
    | (have hq : (j - 1) / 6 = j / 6 := by omega
       simp [isTreeJ, depthJ, hm, hj, hq])

lemma parentDir_right_spec {j r : ℕ} (hT : isTreeJ (j % 6) r = true)
    (hd : parentDir (j % 6) r = .right) :
    j % 3 = 0 ∧ isTreeJ ((j + 1) % 6) r = true ∧ depthJ (j + 1) r < depthJ j r := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases hj : j % 6 <;> rcases r with _ | _ | r <;>
    simp only [isTreeJ, parentDir, decide_eq_true_eq] at hT hd <;>
    try contradiction
  all_goals
    have hm : (j + 1) % 6 = j % 6 + 1 := by omega
    have hq : (j + 1) / 6 = j / 6 := by omega
    rw [hj] at hm
    simp [isTreeJ, depthJ, hm, hj, hq]
    omega

lemma parentDir_up_spec {j r : ℕ} (hT : isTreeJ (j % 6) r = true)
    (hd : parentDir (j % 6) r = .up) :
    1 ≤ r ∧ isTreeJ (j % 6) (r - 1) = true ∧ depthJ j (r - 1) < depthJ j r := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases hj : j % 6 <;> rcases r with _ | _ | r <;>
    simp only [isTreeJ, parentDir, decide_eq_true_eq] at hT hd <;>
    try contradiction
  all_goals
    simp [isTreeJ, depthJ, hj]

lemma parentDir_down_spec {j r : ℕ} (hT : isTreeJ (j % 6) r = true)
    (hd : parentDir (j % 6) r = .down) :
    j % 6 = 5 ∧ r = 0 ∧ isTreeJ (j % 6) (r + 1) = true ∧ depthJ j (r + 1) < depthJ j r := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases hj : j % 6 <;> rcases r with _ | _ | r <;>
    simp only [isTreeJ, parentDir, decide_eq_true_eq] at hT hd <;>
    try contradiction
  simp [isTreeJ, depthJ, hj]

lemma tree_edge_horiz {j r : ℕ} (h1 : isTreeJ (j % 6) r = true)
    (h2 : isTreeJ ((j + 1) % 6) r = true) :
    parentDir (j % 6) r = .right ∨ parentDir ((j + 1) % 6) r = .left := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases hj : j % 6
  all_goals
    have hm : (j + 1) % 6 = (j % 6 + 1) % 6 := by omega
    rw [hm, hj] at h2 ⊢
    rcases r with _ | _ | r <;>
      simp [isTreeJ, parentDir] at h1 h2 ⊢
  all_goals omega

lemma tree_edge_vert {j r : ℕ} (h1 : isTreeJ (j % 6) r = true)
    (h2 : isTreeJ (j % 6) (r + 1) = true) :
    parentDir (j % 6) r = .down ∨ parentDir (j % 6) (r + 1) = .up := by
  have h6 : j % 6 < 6 := Nat.mod_lt j (by omega)
  interval_cases hj : j % 6 <;> rcases r with _ | _ | r <;>
    simp [isTreeJ, parentDir] at h1 h2 ⊢
  all_goals omega

/-- The comb-strip `TreeLayout` on an `m × m` board for every `m ≥ 1`. -/
def combTreeLayout (m : ℕ) (hm : 1 ≤ m) : TreeLayout m where
  inTree x := isTreeJ ((x.2.1 + pOffset m) % 6) x.1.1
  root := (⟨0, hm⟩, ⟨0, hm⟩)
  isParent x y := IsDir (parentDir ((x.2.1 + pOffset m) % 6) x.1.1) x y
  depth x := depthJ (x.2.1 + pOffset m) x.1.1
  root_inTree := by dsimp only; unfold pOffset; split_ifs <;> decide
  root_no_parent y hp := by
    have hdir : parentDir ((0 + pOffset m) % 6) 0 = .left := by
      unfold pOffset; split_ifs <;> decide
    dsimp only at hp
    rw [hdir] at hp
    simp only [IsDir] at hp
    omega
  indep {x y} hx hadj := by
    rcases adjacent_iff_isDir.mp hadj with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
    · rw [hr, show y.2.1 + pOffset m = (x.2.1 + pOffset m) - 1 by omega]
      exact (isTreeJ_of_false_horiz hx).2 (by omega)
    · rw [hr, show y.2.1 + pOffset m = (x.2.1 + pOffset m) + 1 by omega]
      exact (isTreeJ_of_false_horiz hx).1
    · rw [hc, show y.1.1 = x.1.1 - 1 by omega]
      exact (isTreeJ_of_false_vert hx).2 (by omega)
    · rw [hc, hr]
      exact (isTreeJ_of_false_vert hx).1
  parent_adj hp := IsDir.adjacent hp
  parent_exists {x} hx hne := by
    have hoff : pOffset m ≤ 1 := by unfold pOffset; split_ifs <;> omega
    cases hdir : parentDir ((x.2.1 + pOffset m) % 6) x.1.1
    · have hspec := parentDir_left_spec hx hdir
      have hc : 1 ≤ x.2.1 := by
        by_contra h0
        have hr0 : x.1.1 = 0 := hspec.1 (by omega)
        exact hne (Prod.ext (Fin.ext hr0) (Fin.ext (by dsimp; omega)))
      refine ⟨(x.1, ⟨x.2.1 - 1, by omega⟩), ⟨rfl, by dsimp; omega⟩, ?_⟩
      dsimp only
      rw [show x.2.1 - 1 + pOffset m = x.2.1 + pOffset m - 1 by omega]
      exact (hspec.2 (by omega)).1
    · have hspec := parentDir_right_spec hx hdir
      have hc : x.2.1 + 1 < m := by
        have hx2 := x.2.2
        unfold pOffset at hspec
        split_ifs at hspec <;> omega
      refine ⟨(x.1, ⟨x.2.1 + 1, hc⟩), ⟨rfl, rfl⟩, ?_⟩
      dsimp only
      rw [show x.2.1 + 1 + pOffset m = x.2.1 + pOffset m + 1 by omega]
      exact hspec.2.1
    · have hspec := parentDir_up_spec hx hdir
      exact ⟨(⟨x.1.1 - 1, by omega⟩, x.2), ⟨rfl, by dsimp; omega⟩, hspec.2.1⟩
    · have hspec := parentDir_down_spec hx hdir
      have hx2 := x.2.2
      exact ⟨(⟨x.1.1 + 1, by omega⟩, x.2), ⟨rfl, rfl⟩, hspec.2.2.1⟩
  parent_unique hy hz := IsDir.unique hy hz
  parent_depth {x y} hx _ hp := by
    cases hdir : parentDir ((x.2.1 + pOffset m) % 6) x.1.1 <;> rw [hdir] at hp
    · obtain ⟨hr, hc⟩ := hp
      rw [hr, show y.2.1 + pOffset m = x.2.1 + pOffset m - 1 by omega]
      exact ((parentDir_left_spec hx hdir).2 (by omega)).2
    · obtain ⟨hr, hc⟩ := hp
      rw [hr, show y.2.1 + pOffset m = x.2.1 + pOffset m + 1 by omega]
      exact (parentDir_right_spec hx hdir).2.2
    · obtain ⟨hc, hr⟩ := hp
      rw [hc, show y.1.1 = x.1.1 - 1 by omega]
      exact (parentDir_up_spec hx hdir).2.2
    · obtain ⟨hc, hr⟩ := hp
      rw [hc, hr]
      exact (parentDir_down_spec hx hdir).2.2.2
  adj_parent {x y} hx hy hadj := by
    have hhoriz : ∀ {a b : Cell m},
        isTreeJ ((a.2.1 + pOffset m) % 6) a.1.1 = true →
        isTreeJ ((b.2.1 + pOffset m) % 6) b.1.1 = true →
        IsDir .right a b →
        IsDir (parentDir ((a.2.1 + pOffset m) % 6) a.1.1) a b ∨
        IsDir (parentDir ((b.2.1 + pOffset m) % 6) b.1.1) b a := by
      intro a b ha hb ⟨hr, hc⟩
      have hb' : isTreeJ ((a.2.1 + pOffset m + 1) % 6) a.1.1 = true := by
        rwa [← hr, show a.2.1 + pOffset m + 1 = b.2.1 + pOffset m by omega]
      rcases tree_edge_horiz ha hb' with h | h
      · exact Or.inl (by rw [h]; exact ⟨hr, hc⟩)
      · rw [show a.2.1 + pOffset m + 1 = b.2.1 + pOffset m by omega] at h
        exact Or.inr (by rw [hr, h]; exact ⟨hr.symm, hc.symm⟩)
    have hvert : ∀ {a b : Cell m},
        isTreeJ ((a.2.1 + pOffset m) % 6) a.1.1 = true →
        isTreeJ ((b.2.1 + pOffset m) % 6) b.1.1 = true →
        IsDir .down a b →
        IsDir (parentDir ((a.2.1 + pOffset m) % 6) a.1.1) a b ∨
        IsDir (parentDir ((b.2.1 + pOffset m) % 6) b.1.1) b a := by
      intro a b ha hb ⟨hc, hr⟩
      have hb' : isTreeJ ((a.2.1 + pOffset m) % 6) (a.1.1 + 1) = true := by rwa [← hc, ← hr]
      rcases tree_edge_vert ha hb' with h | h
      · exact Or.inl (by rw [h]; exact ⟨hc, hr⟩)
      · exact Or.inr (by rw [hc, hr, h]; exact ⟨hc.symm, hr.symm⟩)
    rcases adjacent_iff_isDir.mp hadj with ⟨hr, hc⟩ | h | ⟨hc, hr⟩ | h
    · exact (hhoriz hy hx ⟨hr.symm, hc.symm⟩).symm
    · exact hhoriz hx hy h
    · exact (hvert hy hx ⟨hc.symm, hr.symm⟩).symm
    · exact hvert hx hy h

snip end

determine answer : ℕ+ → ℕ := fun n ↦ 2 * n.val ^ 2 - 2 * n.val + 1

snip begin

/-- The answer expressed as `2 * n * (n - 1) + 1`. -/
theorem answer_val (n : ℕ+) : answer n = 2 * (n : ℕ) * ((n : ℕ) - 1) + 1 := by
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hsq : (n : ℕ) ^ 2 = (n : ℕ) * ((n : ℕ) - 1) + (n : ℕ) := by
    calc (n : ℕ) ^ 2 = (n : ℕ) * (n : ℕ) := sq _
      _ = (n : ℕ) * (((n : ℕ) - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = (n : ℕ) * ((n : ℕ) - 1) + (n : ℕ) := by rw [mul_add, mul_one]
  dsimp only [answer]
  rw [hsq, mul_add, ← mul_assoc]
  omega

snip end

problem imo2022_p6 {n : ℕ+} :
    IsLeast {k : ℕ | ∃ ns : NordicSquare n, #ns.UphillPath = k} (answer n) := by
  refine ⟨⟨(combTreeLayout n n.pos).toNordicSquare, ?_⟩, fun k ⟨ns, hns⟩ ↦ ?_⟩
  · rw [mk_uphillPath, (combTreeLayout n n.pos).card_uphillPath, answer_val]
  · rw [mk_uphillPath] at hns
    have hk : Nat.card ns.UphillPath = k := mod_cast hns
    rw [answer_val, ← hk]
    exact lower_bound n.pos ns

end Imo2022P6
