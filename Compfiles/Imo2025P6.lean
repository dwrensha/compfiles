/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
  problemImportedFrom :=
    "https://github.com/jsm28/IMOLean/blob/main/IMO/IMO2025P6.lean"
}

/-!
# International Mathematical Olympiad 2025, Problem 6

Consider a 2025 × 2025 grid of unit squares. Matilda wishes to place
on the grid some rectangular tiles, possibly of different sizes,
such that each side of every tile lies on a grid line and
every unit square is covered by at most one tile.
Determine the minimum number of tiles Matilda needs to place
so that each row and each column of the grid has exactly one unit square
that is not covered by any tile.
-/

open scoped Finset Function

namespace Imo2025P6

/-- A cell of the grid. -/
abbrev Cell : Type := Fin 2025 × Fin 2025

/-- A rectangular tile on the grid, given by two corners. -/
structure Tile where
  /-- The lower left corner. -/
  lowerLeft : Cell
  /-- The upper right corner. -/
  upperRight : Cell
  below_left : lowerLeft ≤ upperRight

/-- The cells of a rectangle. -/
def Tile.cells (t : Tile) : Set Cell := Set.Icc t.lowerLeft t.upperRight

snip begin

open Finset Function

/-!
# Solution

Call the uncovered squares black. We show that at least
`2025 + 2 * 45 - 3 = 2112` tiles are needed, and give a tiling with `2112` tiles.

## Lower bound

By the Erdős–Szekeres theorem there are a longest increasing chain `u` and a longest
decreasing chain `v` of black squares with `|u| * |v| ≥ 2025`, hence `|u| + |v| ≥ 90`.
Every black square is weakly south-east or weakly north-west of a point of `u`, and
weakly south-west or weakly north-east of a point of `v`.

A black square that is south-east of `u` and south-west of `v` (so, below both chains)
puts a label on the square just below it; similarly for the other three combinations,
using the squares to the left, above and to the right. Counting gives at least
`2025 + |u| + |v| + |u ∩ v| - 4` labels, and a tile never contains two labelled squares.
If `u` and `v` are disjoint, there is in addition a white square, between consecutive
points of `u` and consecutive points of `v`, whose tile contains no label at all.
-/

/-!
The Erdős–Szekeres result below is adapted from
`Archive.Wiedijk100Theorems.AscendingDescendingSequences`, by Bhavik Mehta.
-/

section ErdosSzekeres

variable {α β : Type*} [Fintype α] [LinearOrder α] [LinearOrder β]
variable {f : α → β} {i : α}

private noncomputable def incSequencesTo (f : α → β) (i : α) : Finset ℕ :=
  open scoped Classical in
  image card {t : Finset α | IsGreatest t i ∧ StrictMonoOn f t}

private noncomputable def decSequencesTo (f : α → β) (i : α) : Finset ℕ :=
  open scoped Classical in
  image card {t : Finset α | IsGreatest t i ∧ StrictAntiOn f t}

private lemma one_mem_incSequencesTo : 1 ∈ incSequencesTo f i := mem_image.2 ⟨{i}, by simp⟩

private lemma one_mem_decSequencesTo : 1 ∈ decSequencesTo f i :=
  one_mem_incSequencesTo (β := βᵒᵈ)

private lemma incSequencesTo_nonempty : (incSequencesTo f i).Nonempty :=
  ⟨1, one_mem_incSequencesTo⟩

private lemma decSequencesTo_nonempty : (decSequencesTo f i).Nonempty :=
  ⟨1, one_mem_decSequencesTo⟩

private noncomputable def maxIncSequencesTo (f : α → β) (i : α) : ℕ :=
  max' (incSequencesTo f i) incSequencesTo_nonempty

private noncomputable def maxDecSequencesTo (f : α → β) (i : α) : ℕ :=
  max' (decSequencesTo f i) decSequencesTo_nonempty

private lemma one_le_maxIncSequencesTo : 1 ≤ maxIncSequencesTo f i :=
  le_max' _ _ one_mem_incSequencesTo

private lemma one_le_maxDecSequencesTo : 1 ≤ maxDecSequencesTo f i :=
  le_max' _ _ one_mem_decSequencesTo

private lemma maxIncSequencesTo_mem : maxIncSequencesTo f i ∈ incSequencesTo f i :=
  max'_mem _ incSequencesTo_nonempty

private lemma maxDecSequencesTo_mem : maxDecSequencesTo f i ∈ decSequencesTo f i :=
  max'_mem _ decSequencesTo_nonempty

private lemma maxIncSequencesTo_lt {i j : α} (hij : i < j) (hfij : f i < f j) :
    maxIncSequencesTo f i < maxIncSequencesTo f j := by
  rw [Nat.lt_iff_add_one_le]
  refine le_max' _ _ ?_
  have : maxIncSequencesTo f i ∈ incSequencesTo f i := max'_mem _ incSequencesTo_nonempty
  simp only [incSequencesTo, mem_image, mem_filter, mem_univ, true_and, and_assoc] at this
  obtain ⟨t, hti, ht₁, ht₂⟩ := this
  simp only [incSequencesTo, mem_image, mem_filter, mem_univ, true_and, and_assoc]
  have : ∀ x ∈ t, x < j := by
    intro x hx
    exact (hti.2 hx).trans_lt hij
  refine ⟨insert j t, ?_, ?_, ?_⟩
  next =>
    convert hti.insert j
    next => simp
    next => rw [max_eq_left hij.le]
  next =>
    simp only [coe_insert]
    rw [strictMonoOn_insert_iff_of_forall_le]
    · refine ⟨?_, ht₁⟩
      intro x hx hxj
      exact (ht₁.monotoneOn hx hti.1 (hti.2 hx)).trans_lt hfij
    · exact fun x hx ↦ (this x hx).le
  have : j ∉ t := fun hj ↦ lt_irrefl _ (this _ hj)
  simp [this, ht₂]

private lemma maxDecSequencesTo_gt {i j : α} (hij : i < j) (hfij : f j < f i) :
    maxDecSequencesTo f i < maxDecSequencesTo f j :=
  maxIncSequencesTo_lt (β := βᵒᵈ) hij hfij

private noncomputable def paired (f : α → β) (i : α) : ℕ × ℕ :=
  (maxIncSequencesTo f i, maxDecSequencesTo f i)

private lemma paired_injective (hf : Injective f) : Injective (paired f) := by
  apply Injective.of_lt_imp_ne
  intro i j hij q
  cases lt_or_gt_of_ne (hf.ne hij.ne)
  case inl h => exact (maxIncSequencesTo_lt hij h).ne congr($q.1)
  case inr h => exact (maxDecSequencesTo_gt hij h).ne congr($q.2)

private theorem erdos_szekeres {r s : ℕ} {f : α → β}
    (hn : r * s < Fintype.card α) (hf : Injective f) :
    (∃ t : Finset α, r < #t ∧ StrictMonoOn f t) ∨
      ∃ t : Finset α, s < #t ∧ StrictAntiOn f t := by
  rsuffices ⟨i, hi⟩ : ∃ i, r < maxIncSequencesTo f i ∨ s < maxDecSequencesTo f i
  · refine Or.imp ?_ ?_ hi
    on_goal 1 =>
      have : maxIncSequencesTo f i ∈ image card _ := maxIncSequencesTo_mem
    on_goal 2 =>
      have : maxDecSequencesTo f i ∈ image card _ := maxDecSequencesTo_mem
    all_goals
      intro hi
      obtain ⟨t, ht₁, ht₂⟩ := mem_image.1 this
      refine ⟨t, by rwa [ht₂], ?_⟩
      classical
      rw [mem_filter] at ht₁
      exact ht₁.2.2
  by_contra! q
  have : Set.MapsTo (paired f) (univ : Finset α) (Icc 1 r ×ˢ Icc 1 s : Finset _) := by
    simp [paired, one_le_maxIncSequencesTo, one_le_maxDecSequencesTo, Set.MapsTo, *]
  refine hn.not_ge ?_
  simpa using card_le_card_of_injOn (paired f) this (paired_injective hf).injOn

end ErdosSzekeres

section LowerBound

/-- The column of a cell. -/
abbrev px (p : Cell) : ℕ := p.1.val
/-- The row of a cell. -/
abbrev py (p : Cell) : ℕ := p.2.val

/-- Membership in a tile, in terms of natural-number coordinates. -/
def Tile.has (m : Tile) (x y : ℕ) : Prop :=
  m.lowerLeft.1 ≤ x ∧ x ≤ m.upperRight.1 ∧ m.lowerLeft.2 ≤ y ∧ y ≤ m.upperRight.2

lemma Tile.mem_cells (m : Tile) (p : Cell) : p ∈ m.cells ↔ m.has (px p) (py p) := by
  simp only [Tile.cells, Set.mem_Icc, Prod.le_def, Fin.le_def, Tile.has]
  tauto

lemma px_lt (p : Cell) : px p < 2025 := p.1.2
lemma py_lt (p : Cell) : py p < 2025 := p.2.2

variable {B : Finset Cell}

/-- `p` is weakly south-east of a point of `s`. -/
def SE (s : Finset Cell) (p : Cell) : Prop := ∃ q ∈ s, px q ≤ px p ∧ py p ≤ py q
/-- `p` is weakly north-west of a point of `s`. -/
def NW (s : Finset Cell) (p : Cell) : Prop := ∃ q ∈ s, px p ≤ px q ∧ py q ≤ py p
/-- `p` is weakly south-west of a point of `s`. -/
def SW (s : Finset Cell) (p : Cell) : Prop := ∃ q ∈ s, px p ≤ px q ∧ py p ≤ py q
/-- `p` is weakly north-east of a point of `s`. -/
def NE (s : Finset Cell) (p : Cell) : Prop := ∃ q ∈ s, px q ≤ px p ∧ py q ≤ py p

/-- An increasing chain `u` and a decreasing chain `v` of black squares, each of which
cannot be extended. -/
structure Chains (B : Finset Cell) where
  u : Finset (Cell)
  v : Finset (Cell)
  hx : ∀ p ∈ B, ∀ q ∈ B, px p = px q → p = q
  hy : ∀ p ∈ B, ∀ q ∈ B, py p = py q → p = q
  hu : u ⊆ B
  hv : v ⊆ B
  u_inc : ∀ p ∈ u, ∀ q ∈ u, px p < px q → py p < py q
  v_dec : ∀ p ∈ v, ∀ q ∈ v, px p < px q → py q < py p
  u_cover : ∀ p ∈ B, SE u p ∨ NW u p
  v_cover : ∀ p ∈ B, SW v p ∨ NE v p

namespace Chains

variable (c : Chains B)

include c in
lemma bcmp {a b : Cell} (ha : a ∈ B) (hb : b ∈ B) : px a = px b ↔ py a = py b :=
  ⟨fun h ↦ by rw [c.hx a ha b hb h], fun h ↦ by rw [c.hy a ha b hb h]⟩

lemma ucmp {a b : Cell} (ha : a ∈ c.u) (hb : b ∈ c.u) :
    (px a < px b ↔ py a < py b) ∧ (px b < px a ↔ py b < py a) := by
  have h1 := c.u_inc a ha b hb
  have h2 := c.u_inc b hb a ha
  have h3 := c.bcmp (c.hu ha) (c.hu hb)
  lia

lemma vcmp {a b : Cell} (ha : a ∈ c.v) (hb : b ∈ c.v) :
    (px a < px b ↔ py b < py a) ∧ (px b < px a ↔ py a < py b) := by
  have h1 := c.v_dec a ha b hb
  have h2 := c.v_dec b hb a ha
  have h3 := c.bcmp (c.hv ha) (c.hv hb)
  lia

end Chains

/-- The four kinds of label: on the square below, to the left of, above, or to the
right of a black square. -/
inductive Dir | D | L | U | R
  deriving DecidableEq, Fintype

/-- The black squares that get a label of the given kind. -/
def reg (c : Chains B) : Dir → Cell → Prop
  | .D, p => SE c.u p ∧ SW c.v p
  | .L, p => NW c.u p ∧ SW c.v p
  | .U, p => NW c.u p ∧ NE c.v p
  | .R, p => SE c.u p ∧ NE c.v p

/-- The labelled square. -/
def cell : Dir → Cell → ℕ × ℕ
  | .D, p => (px p, py p - 1)
  | .L, p => (px p - 1, py p)
  | .U, p => (px p, py p + 1)
  | .R, p => (px p + 1, py p)

/-- The labelled square is inside the grid. -/
def ok : Dir → Cell → Prop
  | .D, p => 0 < py p
  | .L, p => 0 < px p
  | .U, p => py p + 1 < 2025
  | .R, p => px p + 1 < 2025

/-- A tile contains at most one labelled square. -/
lemma label_unique (c : Chains B) (m : Tile) (hm : ∀ p ∈ B, ¬ m.has (px p) (py p))
    {d₁ d₂ : Dir} {p₁ p₂ : Cell}
    (hp₁ : p₁ ∈ B) (hp₂ : p₂ ∈ B) (hr₁ : reg c d₁ p₁) (hr₂ : reg c d₂ p₂)
    (hc₁ : m.has (cell d₁ p₁).1 (cell d₁ p₁).2) (hc₂ : m.has (cell d₂ p₂).1 (cell d₂ p₂).2) :
    d₁ = d₂ ∧ p₁ = p₂ := by
  have h1 := hm p₁ hp₁
  have h2 := hm p₂ hp₂
  have hb := c.bcmp hp₁ hp₂
  by_contra hne
  have hne' : d₁ = d₂ → px p₁ ≠ px p₂ := by
    rintro rfl h
    exact hne ⟨rfl, c.hx _ hp₁ _ hp₂ h⟩
  cases d₁ <;> cases d₂ <;>
    obtain ⟨⟨q₁, hq₁, _, _⟩, r₁, hr₁, _, _⟩ := hr₁ <;>
    obtain ⟨⟨q₂, hq₂, _, _⟩, r₂, hr₂, _, _⟩ := hr₂ <;>
    have := c.ucmp hq₁ hq₂ <;> have := c.vcmp hr₁ hr₂ <;>
    simp only [Tile.has, cell, reduceCtorEq, forall_const, IsEmpty.forall_iff] at * <;>
    omega

/-- The labels. -/
noncomputable def labels (c : Chains B) : Finset (Σ _ : Dir, Cell) :=
  open Classical in univ.sigma fun d ↦ {p ∈ B | reg c d p ∧ ok d p}

lemma mem_labels (c : Chains B) {l : Σ _ : Dir, Cell} :
    l ∈ labels c ↔ l.2 ∈ B ∧ reg c l.1 l.2 ∧ ok l.1 l.2 := by
  simp [labels]

lemma card_labels (c : Chains B) (hB : B.card = 2025) :
    2025 + c.u.card + c.v.card + (c.u ∩ c.v).card ≤ (labels c).card + 4 := by
  classical
  -- Each kind of label is lost for at most one black square, at the boundary.
  have h1 (d : Dir) : #{p ∈ B | reg c d p} ≤ #{p ∈ B | reg c d p ∧ ok d p} + 1 := by
    have hsub : {p ∈ B | reg c d p} ⊆ {p ∈ B | reg c d p ∧ ok d p} ∪ {p ∈ B | ¬ ok d p} := by
      intro p hp
      simp only [mem_union, mem_filter] at hp ⊢
      tauto
    have hle : #{p ∈ B | ¬ ok d p} ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter] at ha hb
      have := px_lt a
      have := py_lt a
      have := px_lt b
      have := py_lt b
      cases d <;> simp only [ok] at ha hb
      · exact c.hy a ha.1 b hb.1 (by lia)
      · exact c.hx a ha.1 b hb.1 (by lia)
      · exact c.hy a ha.1 b hb.1 (by lia)
      · exact c.hx a ha.1 b hb.1 (by lia)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by lia))
  -- Count the black squares of each kind.
  have h2 : 2025 + c.u.card + c.v.card + (c.u ∩ c.v).card ≤ ∑ d : Dir, #{p ∈ B | reg c d p} := by
    have key : ∑ p ∈ B, (1 + (if p ∈ c.u then 1 else 0) + (if p ∈ c.v then 1 else 0) +
        (if p ∈ c.u ∩ c.v then 1 else 0)) ≤
        ∑ p ∈ B, ((if reg c .D p then 1 else 0) + (if reg c .L p then 1 else 0) +
          (if reg c .U p then 1 else 0) + (if reg c .R p then 1 else 0)) := by
      refine sum_le_sum fun p hp ↦ ?_
      have a1 := c.u_cover p hp
      have a2 := c.v_cover p hp
      have a3 : p ∈ c.u → SE c.u p ∧ NW c.u p :=
        fun h ↦ ⟨⟨p, h, le_rfl, le_rfl⟩, ⟨p, h, le_rfl, le_rfl⟩⟩
      have a4 : p ∈ c.v → SW c.v p ∧ NE c.v p :=
        fun h ↦ ⟨⟨p, h, le_rfl, le_rfl⟩, ⟨p, h, le_rfl, le_rfl⟩⟩
      simp only [reg, mem_inter]
      by_cases b1 : SE c.u p <;> by_cases b2 : NW c.u p <;> by_cases b3 : SW c.v p <;>
        by_cases b4 : NE c.v p <;> by_cases b5 : p ∈ c.u <;> by_cases b6 : p ∈ c.v <;>
        simp_all
    simp only [sum_add_distrib, ← card_filter, ← card_eq_sum_ones, filter_mem_eq_inter,
      inter_eq_right.2 c.hu, inter_eq_right.2 c.hv,
      inter_eq_right.2 (inter_subset_left.trans c.hu)] at key
    have hd : (univ : Finset Dir) = {.D, .L, .U, .R} := by decide
    rw [hd, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    lia
  have h3 : ∑ d : Dir, #{p ∈ B | reg c d p} ≤ ∑ d : Dir, (#{p ∈ B | reg c d p ∧ ok d p} + 1) :=
    sum_le_sum fun d _ ↦ h1 d
  have h4 : ∑ d : Dir, (#{p ∈ B | reg c d p ∧ ok d p} + 1) = (labels c).card + 4 := by
    rw [sum_add_distrib, labels, card_sigma]
    rfl
  lia

variable {k : ℕ} {tiles : Fin k → Tile}

/-- Every labelled square lies in a tile. -/
lemma exists_tile (c : Chains B) (hw : ∀ p : Cell, p ∉ B → ∃ i, (tiles i).has (px p) (py p))
    {d : Dir} {p : Cell} (hp : p ∈ B) (hok : ok d p) :
    ∃ i, (tiles i).has (cell d p).1 (cell d p).2 := by
  have key (x y : ℕ) (hx : x < 2025) (hy : y < 2025) (h : ((⟨x, hx⟩, ⟨y, hy⟩) : Cell) ∉ B) :
      ∃ i, (tiles i).has x y := hw _ h
  have hpx := px_lt p
  have hpy := py_lt p
  cases d <;> simp only [ok] at hok <;> simp only [cell]
  · refine key _ _ hpx (by lia) fun h ↦ ?_
    have h2 : py p - 1 = py p := congrArg py (c.hx _ h _ hp rfl)
    lia
  · refine key _ _ (by lia) hpy fun h ↦ ?_
    have h2 : px p - 1 = px p := congrArg px (c.hy _ h _ hp rfl)
    lia
  · refine key _ _ hpx hok fun h ↦ ?_
    have h2 : py p + 1 = py p := congrArg py (c.hx _ h _ hp rfl)
    lia
  · refine key _ _ hok hpy fun h ↦ ?_
    have h2 : px p + 1 = px p := congrArg px (c.hy _ h _ hp rfl)
    lia

/-- The number of labels is at most the number of tiles in `s`, if every labelled square
lies in a tile of `s`. -/
lemma card_labels_le (c : Chains B) (hb : ∀ i, ∀ p ∈ B, ¬ (tiles i).has (px p) (py p))
    (s : Finset (Fin k))
    (hs : ∀ l ∈ labels c, ∃ i ∈ s, (tiles i).has (cell l.1 l.2).1 (cell l.1 l.2).2) :
    (labels c).card ≤ s.card := by
  refine card_le_card_of_forall_subsingleton
    (fun l i ↦ (tiles i).has (cell l.1 l.2).1 (cell l.1 l.2).2) hs ?_
  rintro i - ⟨d₁, p₁⟩ ⟨h1, hc1⟩ ⟨d₂, p₂⟩ ⟨h2, hc2⟩
  rw [mem_labels] at h1 h2
  obtain ⟨rfl, rfl⟩ := label_unique c (tiles i) (hb i) h1.1 h2.1 h1.2.1 h2.2.1 hc1 hc2
  rfl

/-- Consecutive points `q₁, q₂` of `u` and `r₁, r₂` of `v` whose bounding boxes meet. -/
structure Crossing (c : Chains B) where
  (q₁ q₂ r₁ r₂ : Cell)
  hq₁ : q₁ ∈ c.u
  hq₂ : q₂ ∈ c.u
  hr₁ : r₁ ∈ c.v
  hr₂ : r₂ ∈ c.v
  hu : ∀ q ∈ c.u, (px q ≤ px q₁ ∧ py q ≤ py q₁) ∨ (px q₂ ≤ px q ∧ py q₂ ≤ py q)
  hv : ∀ r ∈ c.v, (px r ≤ px r₁ ∧ py r₁ ≤ py r) ∨ (px r₂ ≤ px r ∧ py r ≤ py r₂)
  hne : ∀ q ∈ c.u, ∀ r ∈ c.v, px q ≠ px r ∧ py q ≠ py r
  hbox : px q₁ < px r₂ ∧ px r₁ < px q₂ ∧ px q₁ ≤ px q₂ ∧ px r₁ ≤ px r₂ ∧
    py q₁ < py r₁ ∧ py r₂ < py q₂ ∧ py q₁ ≤ py q₂ ∧ py r₂ ≤ py r₁

/-- The intersection of the two bounding boxes. -/
def Crossing.box {c : Chains B} (K : Crossing c) (x y : ℕ) : Prop :=
  px K.q₁ ≤ x ∧ x ≤ px K.q₂ ∧ px K.r₁ ≤ x ∧ x ≤ px K.r₂ ∧
    py K.q₁ ≤ y ∧ y ≤ py K.q₂ ∧ py K.r₂ ≤ y ∧ y ≤ py K.r₁

lemma exists_crossing (c : Chains B) (hdisj : Disjoint c.u c.v) (hu : c.u.Nonempty)
    (hv : c.v.Nonempty) : Nonempty (Crossing c) := by
  classical
  have hne : ∀ q ∈ c.u, ∀ r ∈ c.v, px q ≠ px r ∧ py q ≠ py r := by
    intro q hq r hr
    have : q ≠ r := fun h ↦ disjoint_left.1 hdisj hq (h ▸ hr)
    exact ⟨fun h ↦ this (c.hx _ (c.hu hq) _ (c.hv hr) h),
      fun h ↦ this (c.hy _ (c.hu hq) _ (c.hv hr) h)⟩
  -- The first point of `u` is south-west of `v`, and the last one is north-east of `v`.
  have e1 : ∃ q ∈ c.u, SW c.v q := by
    obtain ⟨q₀, hq₀, hmin⟩ := exists_min_image c.u px hu
    refine ⟨q₀, hq₀, (c.v_cover q₀ (c.hu hq₀)).resolve_right ?_⟩
    rintro ⟨r, hr, _, _⟩
    rcases c.u_cover r (c.hv hr) with ⟨q, hq, _, _⟩ | ⟨q, hq, _, _⟩ <;>
      have := hmin q hq <;> have := c.ucmp hq₀ hq <;> have := hne q hq r hr <;>
      have := hne q₀ hq₀ r hr <;> lia
  have e2 : ∃ q ∈ c.u, NE c.v q := by
    obtain ⟨q₀, hq₀, hmax⟩ := exists_max_image c.u px hu
    refine ⟨q₀, hq₀, (c.v_cover q₀ (c.hu hq₀)).resolve_left ?_⟩
    rintro ⟨r, hr, _, _⟩
    rcases c.u_cover r (c.hv hr) with ⟨q, hq, _, _⟩ | ⟨q, hq, _, _⟩ <;>
      have := hmax q hq <;> have := c.ucmp hq₀ hq <;> have := hne q hq r hr <;>
      have := hne q₀ hq₀ r hr <;> lia
  -- The first point of `v` is north-west of `u`, and the last one is south-east of `u`.
  have e3 : ∃ r ∈ c.v, NW c.u r := by
    obtain ⟨r₀, hr₀, hmin⟩ := exists_min_image c.v px hv
    refine ⟨r₀, hr₀, (c.u_cover r₀ (c.hv hr₀)).resolve_left ?_⟩
    rintro ⟨q, hq, _, _⟩
    rcases c.v_cover q (c.hu hq) with ⟨r, hr, _, _⟩ | ⟨r, hr, _, _⟩ <;>
      have := hmin r hr <;> have := c.vcmp hr₀ hr <;> have := hne q hq r hr <;>
      have := hne q hq r₀ hr₀ <;> lia
  have e4 : ∃ r ∈ c.v, SE c.u r := by
    obtain ⟨r₀, hr₀, hmax⟩ := exists_max_image c.v px hv
    refine ⟨r₀, hr₀, (c.u_cover r₀ (c.hv hr₀)).resolve_right ?_⟩
    rintro ⟨q, hq, _, _⟩
    rcases c.v_cover q (c.hu hq) with ⟨r, hr, _, _⟩ | ⟨r, hr, _, _⟩ <;>
      have := hmax r hr <;> have := c.vcmp hr₀ hr <;> have := hne q hq r hr <;>
      have := hne q hq r₀ hr₀ <;> lia
  -- Take the last point of `u` south-west of `v` and the first one north-east of `v`,
  -- and similarly for `v`.
  obtain ⟨q₁, hq₁, hq₁max⟩ := exists_max_image {q ∈ c.u | SW c.v q} px
    (by obtain ⟨q, hq, h⟩ := e1; exact ⟨q, mem_filter.2 ⟨hq, h⟩⟩)
  obtain ⟨q₂, hq₂, hq₂min⟩ := exists_min_image {q ∈ c.u | NE c.v q} px
    (by obtain ⟨q, hq, h⟩ := e2; exact ⟨q, mem_filter.2 ⟨hq, h⟩⟩)
  obtain ⟨r₁, hr₁, hr₁max⟩ := exists_max_image {r ∈ c.v | NW c.u r} px
    (by obtain ⟨r, hr, h⟩ := e3; exact ⟨r, mem_filter.2 ⟨hr, h⟩⟩)
  obtain ⟨r₂, hr₂, hr₂min⟩ := exists_min_image {r ∈ c.v | SE c.u r} px
    (by obtain ⟨r, hr, h⟩ := e4; exact ⟨r, mem_filter.2 ⟨hr, h⟩⟩)
  rw [mem_filter] at hq₁ hq₂ hr₁ hr₂
  obtain ⟨hq₁, ra, hra, _, _⟩ := hq₁
  obtain ⟨hq₂, rb, hrb, _, _⟩ := hq₂
  obtain ⟨hr₁, qa, hqa, _, _⟩ := hr₁
  obtain ⟨hr₂, qb, hqb, _, _⟩ := hr₂
  refine ⟨⟨q₁, q₂, r₁, r₂, hq₁, hq₂, hr₁, hr₂, fun q hq ↦ ?_, fun r hr ↦ ?_, hne, ?_⟩⟩
  · have := c.ucmp hq hq₁
    have := c.ucmp hq hq₂
    rcases c.v_cover q (c.hu hq) with h | h
    · have := hq₁max q (mem_filter.2 ⟨hq, h⟩)
      exact .inl (by lia)
    · have := hq₂min q (mem_filter.2 ⟨hq, h⟩)
      exact .inr (by lia)
  · have := c.vcmp hr hr₁
    have := c.vcmp hr hr₂
    rcases c.u_cover r (c.hv hr) with h | h
    · have := hr₂min r (mem_filter.2 ⟨hr, h⟩)
      exact .inr (by lia)
    · have := hr₁max r (mem_filter.2 ⟨hr, h⟩)
      exact .inl (by lia)
  · have hweak : px q₁ ≤ px r₂ ∧ px r₁ ≤ px q₂ ∧ px q₁ ≤ px q₂ ∧ px r₁ ≤ px r₂ ∧
        py q₁ ≤ py r₁ ∧ py r₂ ≤ py q₂ ∧ py q₁ ≤ py q₂ ∧ py r₂ ≤ py r₁ := by
      have := c.ucmp hq₁ hq₂
      have := c.ucmp hq₁ hqa
      have := c.ucmp hq₁ hqb
      have := c.ucmp hq₂ hqa
      have := c.ucmp hq₂ hqb
      have := c.ucmp hqa hqb
      have := c.vcmp hr₁ hr₂
      have := c.vcmp hr₁ hra
      have := c.vcmp hr₁ hrb
      have := c.vcmp hr₂ hra
      have := c.vcmp hr₂ hrb
      have := c.vcmp hra hrb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    have := hne _ hq₁ _ hr₁
    have := hne _ hq₁ _ hr₂
    have := hne _ hq₂ _ hr₁
    have := hne _ hq₂ _ hr₂
    omega

/-- The intersection of the bounding boxes contains no black square. -/
lemma Crossing.no_black {c : Chains B} (K : Crossing c) {p : Cell} (hp : p ∈ B)
    (h : K.box (px p) (py p)) : False := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := h
  have hpu : p ∈ c.u := by
    have := c.bcmp hp (c.hu K.hq₁)
    have := c.bcmp hp (c.hu K.hq₂)
    rcases c.u_cover p hp with ⟨q, hq, _, _⟩ | ⟨q, hq, _, _⟩ <;>
      have := K.hu q hq <;> have := c.ucmp hq K.hq₁ <;> have := c.ucmp hq K.hq₂ <;>
      have h3 : px p = px q ∨ px p = px K.q₁ ∨ px p = px K.q₂ := by lia
    all_goals
      rcases h3 with h3 | h3 | h3
      · exact c.hx _ hp _ (c.hu hq) h3 ▸ hq
      · exact c.hx _ hp _ (c.hu K.hq₁) h3 ▸ K.hq₁
      · exact c.hx _ hp _ (c.hu K.hq₂) h3 ▸ K.hq₂
  have hpv : p ∈ c.v := by
    have := c.bcmp hp (c.hv K.hr₁)
    have := c.bcmp hp (c.hv K.hr₂)
    rcases c.v_cover p hp with ⟨r, hr, _, _⟩ | ⟨r, hr, _, _⟩ <;>
      have := K.hv r hr <;> have := c.vcmp hr K.hr₁ <;> have := c.vcmp hr K.hr₂ <;>
      have h3 : px p = px r ∨ px p = px K.r₁ ∨ px p = px K.r₂ := by lia
    all_goals
      rcases h3 with h3 | h3 | h3
      · exact c.hx _ hp _ (c.hv hr) h3 ▸ hr
      · exact c.hx _ hp _ (c.hv K.hr₁) h3 ▸ K.hr₁
      · exact c.hx _ hp _ (c.hv K.hr₂) h3 ▸ K.hr₂
  exact (K.hne p hpu p hpv).1 rfl

/-- A tile that meets the intersection of the bounding boxes contains no labelled square. -/
lemma Crossing.no_label {c : Chains B} (K : Crossing c) (m : Tile)
    (hB : ∀ p ∈ B, ¬ m.has (px p) (py p)) {x y : ℕ} (hm : m.has x y) (hxy : K.box x y)
    {d : Dir} {p : Cell} (hp : p ∈ B)
    (hr : reg c d p) (hc : m.has (cell d p).1 (cell d p).2) : False := by
  have h1 := hB p hp
  have := K.hbox
  cases d <;>
    obtain ⟨⟨q, hq, _, _⟩, r, hr, _, _⟩ := hr <;>
    have := K.hu q hq <;> have := K.hv r hr <;>
    simp only [Tile.has, cell, Crossing.box] at h1 hm hxy hc <;>
    lia

/-- If the chains are disjoint, some tile contains no labelled square. -/
lemma exists_unlabelled (c : Chains B) (hb : ∀ i, ∀ p ∈ B, ¬ (tiles i).has (px p) (py p))
    (hw : ∀ p : Cell, p ∉ B → ∃ i, (tiles i).has (px p) (py p))
    (hdisj : Disjoint c.u c.v) (hu : c.u.Nonempty) (hv : c.v.Nonempty) :
    ∃ i₀, ∀ l ∈ labels c, ¬ (tiles i₀).has (cell l.1 l.2).1 (cell l.1 l.2).2 := by
  obtain ⟨K⟩ := exists_crossing c hdisj hu hv
  -- A square in the intersection of the bounding boxes, and its tile.
  have hbox : K.box (max (px K.q₁) (px K.r₁)) (max (py K.q₁) (py K.r₂)) := by
    have := K.hbox
    simp only [Crossing.box]
    lia
  have h1 := px_lt K.q₁
  have h2 := py_lt K.q₁
  have h3 := px_lt K.r₁
  have h4 := py_lt K.r₂
  obtain ⟨i₀, hi₀⟩ := hw (⟨max (px K.q₁) (px K.r₁), by lia⟩,
    ⟨max (py K.q₁) (py K.r₂), by lia⟩) fun h ↦ K.no_black h hbox
  refine ⟨i₀, fun l hl hc ↦ ?_⟩
  rw [mem_labels] at hl
  exact K.no_label (tiles i₀) (hb i₀) hi₀ hbox hl.1 hl.2.1 hc

/-- Longest chains, from the Erdős–Szekeres theorem. -/
lemma exists_chains (hB : B.card = 2025) (hx : ∀ p ∈ B, ∀ q ∈ B, px p = px q → p = q)
    (hy : ∀ p ∈ B, ∀ q ∈ B, py p = py q → p = q) :
    ∃ c : Chains B, 2025 ≤ c.u.card * c.v.card := by
  classical
  have key (r : Cell → Cell → Prop) : ∃ s ⊆ B, (∀ p ∈ s, ∀ q ∈ s, r p q) ∧
      ∀ t ⊆ B, (∀ p ∈ t, ∀ q ∈ t, r p q) → t.card ≤ s.card := by
    obtain ⟨s, hs, hmax⟩ := exists_max_image {s ∈ B.powerset | ∀ p ∈ s, ∀ q ∈ s, r p q} card
      ⟨∅, by simp⟩
    rw [mem_filter, mem_powerset] at hs
    exact ⟨s, hs.1, hs.2, fun t ht h ↦ hmax t (mem_filter.2 ⟨mem_powerset.2 ht, h⟩)⟩
  obtain ⟨u, hu, u_inc, u_max⟩ := key fun p q ↦ px p < px q → py p < py q
  obtain ⟨v, hv, v_dec, v_max⟩ := key fun p q ↦ px p < px q → py q < py p
  refine ⟨⟨u, v, hx, hy, hu, hv, u_inc, v_dec, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, ?_⟩
  · by_contra h
    simp only [SE, NW, not_or, not_exists, not_and] at h
    have hpu : p ∉ u := fun hpu ↦ h.1 p hpu le_rfl le_rfl
    have := u_max (insert p u) (insert_subset hp hu) fun a ha b hb hab ↦ by
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · lia
      · have := h.2 b hb; lia
      · have := h.1 a ha; lia
      · exact u_inc a ha b hb hab
    rw [card_insert_of_notMem hpu] at this
    lia
  · by_contra h
    simp only [SW, NE, not_or, not_exists, not_and] at h
    have hpv : p ∉ v := fun hpv ↦ h.1 p hpv le_rfl le_rfl
    have := v_max (insert p v) (insert_subset hp hv) fun a ha b hb hab ↦ by
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · lia
      · have := h.1 b hb; lia
      · have := h.2 a ha; lia
      · exact v_dec a ha b hb hab
    rw [card_insert_of_notMem hpv] at this
    lia
  · by_contra hlt
    rw [not_le] at hlt
    let _ : LinearOrder B := LinearOrder.lift' (fun p : B ↦ p.1.1)
      fun a b h ↦ Subtype.ext (hx _ a.2 _ b.2 (congrArg Fin.val h))
    have hf : Injective (fun p : B ↦ p.1.2) :=
      fun a b h ↦ Subtype.ext (hy _ a.2 _ b.2 (congrArg Fin.val h))
    have hcard : u.card * v.card < Fintype.card B := by rwa [Fintype.card_coe, hB]
    rcases erdos_szekeres hcard hf with ⟨t, ht, hmono⟩ | ⟨t, ht, hanti⟩
    · have := u_max (t.map (Embedding.subtype _)) (fun p hp ↦ by
        obtain ⟨a, -, rfl⟩ := mem_map.1 hp; exact a.2) fun p hp q hq hpq ↦ by
          obtain ⟨a, ha, rfl⟩ := mem_map.1 hp
          obtain ⟨b, hb, rfl⟩ := mem_map.1 hq
          exact hmono ha hb hpq
      rw [card_map] at this
      lia
    · have := v_max (t.map (Embedding.subtype _)) (fun p hp ↦ by
        obtain ⟨a, -, rfl⟩ := mem_map.1 hp; exact a.2) fun p hp q hq hpq ↦ by
          obtain ⟨a, ha, rfl⟩ := mem_map.1 hp
          obtain ⟨b, hb, rfl⟩ := mem_map.1 hq
          exact hanti ha hb hpq
      rw [card_map] at this
      lia

theorem lower_bound (hB : B.card = 2025) (hx : ∀ p ∈ B, ∀ q ∈ B, px p = px q → p = q)
    (hy : ∀ p ∈ B, ∀ q ∈ B, py p = py q → p = q)
    (hb : ∀ i, ∀ p ∈ B, ¬ (tiles i).has (px p) (py p))
    (hw : ∀ p : Cell, p ∉ B → ∃ i, (tiles i).has (px p) (py p)) : 2112 ≤ k := by
  obtain ⟨c, hc⟩ := exists_chains hB hx hy
  have h1 := card_labels c hB
  have hpos : 0 < c.u.card * c.v.card := by lia
  have h2 : 90 ≤ c.u.card + c.v.card := by
    by_contra h
    nlinarith [sq_nonneg ((c.u.card : ℤ) - c.v.card)]
  have h3 (l) (hl : l ∈ labels c) :=
    exists_tile c hw ((mem_labels c).1 hl).1 ((mem_labels c).1 hl).2.2
  rcases (c.u ∩ c.v).eq_empty_or_nonempty with h | h
  · obtain ⟨i₀, hi₀⟩ := exists_unlabelled c hb hw (disjoint_iff_inter_eq_empty.2 h)
      (card_pos.1 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos))
      (card_pos.1 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos))
    have := card_labels_le c hb (univ.erase i₀) fun l hl ↦ by
      obtain ⟨i, hi⟩ := h3 l hl
      exact ⟨i, mem_erase.2 ⟨fun e ↦ hi₀ l hl (e ▸ hi), mem_univ _⟩, hi⟩
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have : 0 < k := Fin.pos i₀
    simp only [h, card_empty] at h1
    lia
  · have := card_labels_le c hb univ fun l hl ↦ by
      obtain ⟨i, hi⟩ := h3 l hl
      exact ⟨i, mem_univ _, hi⟩
    rw [card_univ, Fintype.card_fin] at this
    have := h.card_pos
    lia

end LowerBound

/-!
## Construction

The black square of column `45 j + i` is in row `45 i + 44 - j`. For `0 ≤ s, t ≤ 45`,
other than the four corners, tile `(s, t)` is the part inside the grid of the
`45 × 45` square with lower left corner `(s + 45 t - 45, 45 s - t)`.
-/

section Construction

/-- The black square of column `x` is in row `σ x`. -/
def σ : Fin 2025 ≃ Fin 2025 where
  toFun x := ⟨45 * (x.val % 45) + 44 - x.val / 45, by lia⟩
  invFun y := ⟨45 * (44 - y.val % 45) + y.val / 45, by lia⟩
  left_inv x := Fin.ext (by simp only; lia)
  right_inv y := Fin.ext (by simp only; lia)

/-- The indices of the tiles. -/
def IsIndex (s t : ℕ) : Prop := s ≤ 45 ∧ t ≤ 45 ∧ ¬((s = 0 ∨ s = 45) ∧ (t = 0 ∨ t = 45))

/-- The square `(x, y)` is in tile `(s, t)`. -/
def InTile (s t x y : ℕ) : Prop :=
  s + 45 * t ≤ x + 45 ∧ x + 1 ≤ s + 45 * t ∧ 45 * s ≤ y + t ∧ y + t ≤ 45 * s + 44

def tile (s t : ℕ) (h : IsIndex s t) : Tile where
  lowerLeft := (⟨s + 45 * t - 45, by unfold IsIndex at h; lia⟩,
    ⟨45 * s - t, by unfold IsIndex at h; lia⟩)
  upperRight := (⟨min (s + 45 * t - 1) 2024, by lia⟩, ⟨min (45 * s + 44 - t) 2024, by lia⟩)
  below_left := by
    unfold IsIndex at h
    exact Prod.mk_le_mk.2 ⟨Fin.mk_le_mk.2 (by lia), Fin.mk_le_mk.2 (by lia)⟩

lemma mem_tile {s t : ℕ} (h : IsIndex s t) (p : Cell) :
    p ∈ (tile s t h).cells ↔ InTile s t p.1 p.2 := by
  have h1 := p.1.2
  have h2 := p.2.2
  unfold IsIndex at h
  simp only [Tile.cells, tile, Set.mem_Icc, Prod.le_def, Fin.le_def, InTile]
  lia

/-- Every white square is in a tile. -/
lemma exists_index {x y : ℕ} (hx : x < 2025) (hy : y < 2025)
    (hw : y ≠ 45 * (x % 45) + 44 - x / 45) : ∃ s t, IsIndex s t ∧ InTile s t x y := by
  unfold IsIndex InTile
  by_cases h1 : x % 45 < y / 45
  · by_cases h2 : y % 45 + x / 45 ≤ 44
    · exact ⟨y / 45, x / 45, by lia⟩
    · exact ⟨y / 45 + 1, x / 45, by lia⟩
  · by_cases h2 : y % 45 + x / 45 < 44
    · exact ⟨y / 45, x / 45 + 1, by lia⟩
    · by_cases h3 : x % 45 = y / 45
      · exact ⟨y / 45 + 1, x / 45, by lia⟩
      · exact ⟨y / 45 + 1, x / 45 + 1, by lia⟩

/-- No square is in two tiles. -/
lemma index_unique {s t s' t' x y : ℕ} (h : InTile s t x y) (h' : InTile s' t' x y) :
    s = s' ∧ t = t' := by
  unfold InTile at h h'
  lia

/-- No black square is in a tile. -/
lemma not_inTile_black {s t x : ℕ} (hx : x < 2025)
    (h : InTile s t x (45 * (x % 45) + 44 - x / 45)) : False := by
  unfold InTile at h
  lia

/-- The set of indices of the tiles. -/
def indices : Finset (ℕ × ℕ) := (range 46 ×ˢ range 46) \ {(0, 0), (0, 45), (45, 0), (45, 45)}

lemma mem_indices {s t : ℕ} : (s, t) ∈ indices ↔ IsIndex s t := by
  simp only [indices, mem_sdiff, mem_product, mem_range, mem_insert, mem_singleton,
    Prod.mk.injEq]
  unfold IsIndex
  lia

lemma card_indices : indices.card = 2112 := by
  rw [indices, card_sdiff_of_subset (by simp [insert_subset_iff])]
  simp

end Construction

snip end

/-- The answer to be determined. -/
determine answer : ℕ := 2112

problem imo2025_p6 :
    IsLeast {k : ℕ | ∃ tiles : Fin k → Tile,
      Pairwise (Disjoint on (fun i ↦ (tiles i).cells)) ∧
      ∃ e : Fin 2025 ≃ Fin 2025, (⋃ i, (tiles i).cells)ᶜ = Set.range fun i ↦ (i, e i)} answer := by
  constructor
  · let f := indices.equivFinOfCardEq card_indices
    refine ⟨fun i ↦ tile (f.symm i).1.1 (f.symm i).1.2 (mem_indices.1 (f.symm i).2),
      fun i j hij ↦ Set.disjoint_left.2 fun p hp hq ↦ hij ?_, σ, ?_⟩
    · rw [mem_tile] at hp hq
      have := index_unique hp hq
      exact f.symm.injective (Subtype.ext (Prod.ext this.1 this.2))
    · ext p
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_range, mem_tile]
      constructor
      · intro h
        by_contra hne
        obtain ⟨s, t, hst, hin⟩ := exists_index p.1.2 p.2.2
          fun hy ↦ hne ⟨p.1, Prod.ext rfl (Fin.ext hy.symm)⟩
        apply h (f ⟨(s, t), mem_indices.2 hst⟩)
        rwa [Equiv.symm_apply_apply]
      · rintro ⟨x, rfl⟩ i hi
        exact not_inTile_black x.2 hi
  · rintro k ⟨tiles, -, e, he⟩
    let B : Finset Cell := Finset.univ.map ⟨fun i ↦ (i, e i), fun a b h ↦ (Prod.ext_iff.1 h).1⟩
    have hmem (p : Cell) : p ∈ B ↔ p ∈ (⋃ i, (tiles i).cells)ᶜ := by
      rw [he]
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
      rfl
    refine lower_bound (B := B) (tiles := tiles) (by simp [B]) ?_ ?_ ?_ ?_
    · intro p hp q hq h
      obtain ⟨i, rfl⟩ := Finset.mem_map.1 hp |>.imp fun _ h ↦ h.2
      obtain ⟨j, rfl⟩ := Finset.mem_map.1 hq |>.imp fun _ h ↦ h.2
      rw [show i = j from Fin.ext h]
    · intro p hp q hq h
      obtain ⟨i, rfl⟩ := Finset.mem_map.1 hp |>.imp fun _ h ↦ h.2
      obtain ⟨j, rfl⟩ := Finset.mem_map.1 hq |>.imp fun _ h ↦ h.2
      rw [show i = j from e.injective (Fin.ext h)]
    · intro i p hp hin
      exact (hmem p).1 hp (Set.mem_iUnion.2 ⟨i, (Tile.mem_cells _ _).2 hin⟩)
    · intro p hp
      by_contra h
      refine hp ((hmem p).2 fun hmem' ↦ ?_)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem'
      exact h ⟨i, (Tile.mem_cells _ _).1 hi⟩

end Imo2025P6
