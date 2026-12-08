/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
  problemImportedFrom :=
    "https://github.com/humanfia/imo2026"
}

/-!
# International Mathematical Olympiad 2026, Problem 3

Let n be a positive integer. Liu Bang and Xiang Yu have a stick of length 1
and want to divide it between themselves. Liu marks at most n points on the
stick, and then Xiang marks at most n points on the stick. The marked points
are distinct. Then, the stick is cut at all marked points, creating a number
of pieces. Afterwards, they take turns claiming any unclaimed piece of the
stick, with Liu going first. Each player's goal is to maximise the total
length of their own pieces.

For each n, determine the largest value c such that Liu may guarantee a total
length of at least c, regardless of Xiang's play.
-/

namespace Imo2026P3

noncomputable section

open scoped BigOperators

/-- The multiset of piece lengths obtained by cutting `[0,1]` at the points of a
finite set `S ⊆ (0,1)`.  We sort `S` ascending, prepend `0` and append `1`, and
take consecutive differences.  The result is a list of `|S| + 1` positive reals
summing to `1` (when `S ⊆ (0,1)`). -/
def pieceLengths (S : Finset ℝ) : List ℝ :=
  let l : List ℝ := (0 : ℝ) :: (S.sort (· ≤ ·)) ++ [1]
  List.zipWith (fun a b => b - a) l l.tail

/-- The sum of the entries of a list `L` at the (0-indexed) even positions, after
sorting `L` in non-increasing order.  These are the entries in the `1`st, `3`rd,
`5`th, … positions of the sorted (decreasing) list, i.e. the pieces claimed by
the first mover under the greedy claiming rule. -/
def firstPlayerShare (L : List ℝ) : ℝ :=
  let sorted := L.mergeSort (· ≥ ·)
  ((sorted.zipIdx.filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)).sum

/-- `L(A,B)`: Liu Bang's total length, given Liu Bang's marks `A` and Xiang Yu's
marks `B`. -/
def L (A B : Finset ℝ) : ℝ :=
  firstPlayerShare (pieceLengths (A ∪ B))

/-- The set of admissible markings for a player: a finite subset of `(0,1)` of
size at most `n`.  We encode it as a `Finset ℝ` subject to the side conditions. -/
def AdmissibleMark (n : ℕ) (X : Finset ℝ) : Prop :=
  (↑X ⊆ Set.Ioo (0 : ℝ) 1) ∧ X.card ≤ n

/-- The value Liu Bang can guarantee.

`V n` is the supremum over Liu Bang's admissible markings `A` of the infimum,
over Xiang Yu's admissible markings `B` disjoint from `A`, of `L A B`. -/
def V (n : ℕ) : ℝ :=
  ⨆ A : {A : Finset ℝ // AdmissibleMark n A},
    ⨅ B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B}, L A.1 B.1

snip begin
/-! The claimed answer value `V(n) = 2^n / (2^(n+1) - 1)`. -/
snip end
determine answer (n : ℕ) : ℝ := (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1)

end

snip begin

/-! ## Pieces and cut points

`diffsFrom` and `sumsFrom` are mutually inverse: they translate between the
(sorted) list of cut points and the list of piece lengths. -/

/-- Consecutive differences of `a :: l`. -/
def diffsFrom (a : ℝ) : List ℝ → List ℝ
  | [] => []
  | y :: t => (y - a) :: diffsFrom y t

/-- Partial sums of `l` on top of `a` (not including `a` itself). -/
def sumsFrom (a : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: l => (a + x) :: sumsFrom (a + x) l

lemma pieceLengths_eq (S : Finset ℝ) :
    pieceLengths S = diffsFrom 0 (S.sort (· ≤ ·) ++ [1]) := by
  have key : ∀ (l : List ℝ) (a : ℝ),
      List.zipWith (fun a b => b - a) (a :: l) l = diffsFrom a l := by
    intro l
    induction l with
    | nil => simp [diffsFrom]
    | cons y t ih => simp [diffsFrom, ih]
  exact key _ 0

lemma diffsFrom_sumsFrom (a : ℝ) (l : List ℝ) : diffsFrom a (sumsFrom a l) = l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [sumsFrom, diffsFrom, ih]

lemma sumsFrom_diffsFrom (a : ℝ) (m : List ℝ) : sumsFrom a (diffsFrom a m) = m := by
  induction m generalizing a with
  | nil => rfl
  | cons y m ih => simp [sumsFrom, diffsFrom, ih]

lemma sum_diffsFrom (a e : ℝ) (t : List ℝ) : (diffsFrom a (t ++ [e])).sum = e - a := by
  induction t generalizing a with
  | nil => simp [diffsFrom]
  | cons y t ih => simp [diffsFrom, ih]

lemma diffsFrom_pos {a : ℝ} {m : List ℝ} (h : (a :: m).Pairwise (· < ·)) :
    ∀ x ∈ diffsFrom a m, 0 < x := by
  induction m generalizing a with
  | nil => simp [diffsFrom]
  | cons y m ih =>
    rw [List.pairwise_cons] at h
    simp only [diffsFrom, List.mem_cons, forall_eq_or_imp]
    exact ⟨sub_pos.2 (h.1 y (by simp)), ih h.2⟩

lemma sumsFrom_pairwise {l : List ℝ} (hpos : ∀ x ∈ l, 0 < x) (a : ℝ) :
    (a :: sumsFrom a l).Pairwise (· < ·) := by
  induction l generalizing a with
  | nil => simp [sumsFrom]
  | cons x l ih =>
    have hx := hpos x (by simp)
    have h := ih (fun y hy => hpos y (by simp [hy])) (a + x)
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · linarith
    · linarith [(List.pairwise_cons.1 h).1 y hy]

lemma sumsFrom_eq_concat {l : List ℝ} (hne : l ≠ []) (a : ℝ) :
    ∃ init, sumsFrom a l = init ++ [a + l.sum] := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    obtain rfl | hl := eq_or_ne l []
    · exact ⟨[], by simp [sumsFrom]⟩
    · obtain ⟨init, h⟩ := ih hl (a + x)
      exact ⟨(a + x) :: init, by simp [sumsFrom, h, add_assoc]⟩

theorem pieceLengths_sum (S : Finset ℝ) : (pieceLengths S).sum = 1 := by
  rw [pieceLengths_eq, sum_diffsFrom, sub_zero]

theorem pieceLengths_length (S : Finset ℝ) : (pieceLengths S).length = S.card + 1 := by
  simp [pieceLengths, Finset.length_sort]

lemma pieceLengths_pos (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ pieceLengths S, 0 < x := by
  rw [pieceLengths_eq]
  apply diffsFrom_pos
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨fun x hx => ?_, (Finset.sortedLT_sort S).pairwise, by simp, fun x hx y hy => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact (hS ((Finset.mem_sort _).1 hx)).1
    · simp_all
  · rw [List.mem_singleton.1 hy]
    exact (hS ((Finset.mem_sort _).1 hx)).2

/-- Any list of positive lengths summing to `1` is the list of pieces of some
set of cut points. -/
lemma exists_cuts {l : List ℝ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 1) :
    ∃ T : Finset ℝ, ↑T ⊆ Set.Ioo (0 : ℝ) 1 ∧ T.sort (· ≤ ·) ++ [1] = sumsFrom 0 l := by
  obtain ⟨init, h⟩ := sumsFrom_eq_concat hne 0
  rw [hsum, zero_add] at h
  have hp := sumsFrom_pairwise hpos 0
  rw [h, List.pairwise_cons, List.pairwise_append] at hp
  obtain ⟨h0, hinit, -, h1⟩ := hp
  refine ⟨init.toFinset, fun z hz => ?_, ?_⟩
  · have hz' : z ∈ init := by simpa using hz
    exact ⟨h0 z (by simp [hz']), h1 z hz' 1 (by simp)⟩
  · rw [h, (List.toFinset_sort (· ≤ ·) hinit.nodup).2 (hinit.imp le_of_lt)]

/-- If the cut points of `A` are among the cut points determined by the list of
lengths `l`, then Xiang Yu can add marks so that the pieces are exactly `l`. -/
lemma exists_reply (n : ℕ) (A : Finset ℝ) (hA : ↑A ⊆ Set.Ioo (0 : ℝ) 1) (l : List ℝ)
    (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 1)
    (hsub : sumsFrom 0 (pieceLengths A) ⊆ sumsFrom 0 l)
    (hlen : l.length ≤ A.card + n + 1) :
    ∃ B : Finset ℝ, AdmissibleMark n B ∧ Disjoint A B ∧ pieceLengths (A ∪ B) = l := by
  obtain ⟨T, hT, hTl⟩ := exists_cuts hne hpos hsum
  have hTp : pieceLengths T = l := by rw [pieceLengths_eq, hTl, diffsFrom_sumsFrom]
  have hAT : A ⊆ T := by
    intro z hz
    have h : z ∈ T.sort (· ≤ ·) ++ [1] := by
      rw [hTl]
      apply hsub
      rw [pieceLengths_eq, sumsFrom_diffsFrom]
      simp [hz]
    simpa [(hA hz).2.ne] using h
  refine ⟨T \ A, ⟨fun z hz => hT (Finset.sdiff_subset (Finset.mem_coe.1 hz)), ?_⟩,
    Finset.disjoint_sdiff, ?_⟩
  · have := pieceLengths_length T
    rw [hTp] at this
    rw [Finset.card_sdiff_of_subset hAT]
    lia
  · rw [Finset.union_sdiff_of_subset hAT, hTp]

/-! ## The first player's share

Liu Bang's share is determined by the *gap*: the alternating sum of the piece
lengths, sorted in decreasing order. -/

/-- The alternating sum `x₀ - x₁ + x₂ - ⋯`. -/
def altSum : List ℝ → ℝ
  | [] => 0
  | x :: l => x - altSum l

/-- The amount by which the first player's share exceeds the second player's. -/
noncomputable def gap (m : Multiset ℝ) : ℝ := altSum (m.sort (· ≥ ·))

lemma evenSum_aux (l : List ℝ) (k : ℕ) :
    2 * (((l.zipIdx k).filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)).sum - l.sum =
      (-1) ^ k * altSum l := by
  induction l generalizing k with
  | nil => simp [altSum]
  | cons x l ih =>
    have h := ih (k + 1)
    rcases Nat.even_or_odd k with hk | hk
    · have hk' : k % 2 = 0 := Nat.even_iff.1 hk
      simp only [pow_succ, hk.neg_one_pow] at h
      simp only [List.zipIdx_cons, List.filter_cons, hk', decide_true, ite_true, List.map_cons,
        List.sum_cons, altSum, hk.neg_one_pow]
      linarith
    · have hk' : k % 2 = 1 := Nat.odd_iff.1 hk
      simp only [pow_succ, hk.neg_one_pow] at h
      simp only [List.zipIdx_cons, List.filter_cons, hk', List.sum_cons, altSum, hk.neg_one_pow]
      simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ite_false]
      linarith

lemma two_mul_firstPlayerShare (l : List ℝ) :
    2 * firstPlayerShare l = l.sum + gap ↑l := by
  have h := evenSum_aux (l.mergeSort (· ≥ ·)) 0
  rw [(List.mergeSort_perm _ _).sum_eq, pow_zero, one_mul] at h
  rw [gap, Multiset.coe_sort]
  unfold firstPlayerShare
  linarith

lemma altSum_append_cons_cons (u v : List ℝ) (x : ℝ) :
    altSum (u ++ x :: x :: v) = altSum (u ++ v) := by
  induction u with
  | nil => simp [altSum]
  | cons a u ih => simp [altSum, ih]

/-- A decreasing list has room for two copies of `x`. -/
lemma sorted_split (x : ℝ) : ∀ s : List ℝ, s.Pairwise (· ≥ ·) →
    ∃ u v, s = u ++ v ∧ (u ++ x :: x :: v).Pairwise (· ≥ ·)
  | [], _ => ⟨[], [], rfl, by simp⟩
  | a :: s, h => by
    rw [List.pairwise_cons] at h
    by_cases hax : a ≤ x
    · refine ⟨[], a :: s, rfl, ?_⟩
      simp only [List.nil_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨le_rfl, hax, fun b hb => (h.1 b hb).trans hax⟩,
        ⟨hax, fun b hb => (h.1 b hb).trans hax⟩, h⟩
    · obtain ⟨u, v, rfl, huv⟩ := sorted_split x s h.2
      refine ⟨a :: u, v, rfl, ?_⟩
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨fun b hb => ?_, huv⟩
      simp only [List.mem_append, List.mem_cons] at hb h
      rcases hb with hb | rfl | rfl | hb
      · exact h.1 b (.inl hb)
      · exact (not_le.1 hax).le
      · exact (not_le.1 hax).le
      · exact h.1 b (.inr hb)

/-- A pair of equal pieces does not change the gap. -/
lemma gap_cons_cons (x : ℝ) (m : Multiset ℝ) : gap (x ::ₘ x ::ₘ m) = gap m := by
  obtain ⟨u, v, huv, hsorted⟩ := sorted_split x _ (Multiset.pairwise_sort m (· ≥ ·))
  have hm : m = ↑(u ++ v) := by rw [← huv, Multiset.sort_eq]
  have h1 : (x ::ₘ x ::ₘ m).sort (· ≥ ·) = u ++ x :: x :: v := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hsorted
      (Multiset.coe_eq_coe.1 ?_)
    rw [Multiset.sort_eq, hm]
    exact (Multiset.coe_eq_coe.2 (List.perm_middle.trans (List.perm_middle.cons x))).symm
  rw [gap, gap, h1, huv, altSum_append_cons_cons]

lemma gap_pairs (ys res : Multiset ℝ) : gap (ys + ys + res) = gap res := by
  induction ys using Multiset.induction with
  | empty => simp
  | cons y ys ih =>
    rw [show (y ::ₘ ys) + (y ::ₘ ys) + res = y ::ₘ y ::ₘ (ys + ys + res) by simp, gap_cons_cons,
      ih]

lemma gap_le_sum (res : Multiset ℝ) (h : res.card ≤ 1) : gap res ≤ res.sum := by
  induction res using Multiset.induction with
  | empty => simp [gap, altSum]
  | cons r res _ =>
    obtain rfl : res = 0 := Multiset.card_eq_zero.1 (by simpa using h)
    simp [gap, altSum]

/-- Basic sanity bound: Liu Bang's share lies in `[0, 1]`. -/
theorem L_mem_Icc (A B : Finset ℝ)
    (hA : ↑A ⊆ Set.Ioo (0 : ℝ) 1) (hB : ↑B ⊆ Set.Ioo (0 : ℝ) 1) :
    L A B ∈ Set.Icc (0 : ℝ) 1 := by
  have hS : ↑(A ∪ B) ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Finset.coe_union]; exact Set.union_subset hA hB
  set M := (pieceLengths (A ∪ B)).mergeSort (· ≥ ·) with hM
  have hperm : M.Perm (pieceLengths (A ∪ B)) := List.mergeSort_perm _ _
  have hnn : ∀ x ∈ M, 0 ≤ x := fun x hx => (pieceLengths_pos _ hS x (hperm.mem_iff.1 hx)).le
  have hsub : List.Sublist ((M.zipIdx.filter (fun p => p.2 % 2 = 0)).map (fun p => p.1)) M := by
    simpa using (List.filter_sublist (l := M.zipIdx) (p := fun p => p.2 % 2 = 0)).map Prod.fst
  have h1 : M.sum = 1 := by rw [hperm.sum_eq, pieceLengths_sum]
  exact ⟨List.sum_nonneg fun x hx => hnn x (hsub.mem hx), h1 ▸ hsub.sum_le_sum hnn⟩

/-! ## Lower bound

Liu Bang cuts the stick into pieces of lengths proportional to `1, 2, 4, …, 2ⁿ`.
After Xiang Yu's cuts there are at most `2n + 1` pieces.  Sort them in decreasing
order and pair them up as (1st, 2nd), (3rd, 4th), …: there are at most `n` pairs.
View each pair as an edge joining the two original pieces that its members come
from. Since there are fewer edges than original pieces, we can sign the original
pieces by `0, ±1`, not all zero, such that the two ends of every edge get
opposite signs.  The signed sum of the original pieces is then at most the gap in
absolute value, and it is a nonzero signed sum of distinct powers of two. -/

lemma denom_pos (n : ℕ) : (0 : ℝ) < 2 ^ (n + 1) - 1 :=
  sub_pos.2 (one_lt_pow₀ one_lt_two (by lia))

/-- The list `c, 2c, 4c, …` of length `m`. -/
def geom (c : ℝ) : ℕ → List ℝ
  | 0 => []
  | m + 1 => c :: geom (2 * c) m

/-- `s k * l₀ + s (k + 1) * l₁ + ⋯`. -/
def wsum (s : ℕ → ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | k, x :: l => s k * x + wsum s (k + 1) l

lemma geom_length (c : ℝ) (m : ℕ) : (geom c m).length = m := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => simp [geom, ih]

lemma geom_sum (c : ℝ) (m : ℕ) : (geom c m).sum = c * (2 ^ m - 1) := by
  induction m generalizing c with
  | zero => simp [geom]
  | succ m ih => rw [geom, List.sum_cons, ih]; ring

lemma geom_pos {c : ℝ} (hc : 0 < c) (m : ℕ) : ∀ x ∈ geom c m, 0 < x := by
  induction m generalizing c with
  | zero => simp [geom]
  | succ m ih =>
    simp only [geom, List.mem_cons, forall_eq_or_imp]
    exact ⟨hc, ih (by positivity)⟩

/-- A signed sum of `c, 2c, 4c, …` either has all signs zero, or has absolute
value at least `c`. -/
lemma punch (s : ℕ → ℝ) (hs : ∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1) (m : ℕ) :
    ∀ (c : ℝ) (k : ℕ), 0 < c →
      ((∀ j < m, s (k + j) = 0) ∧ wsum s k (geom c m) = 0) ∨ c ≤ |wsum s k (geom c m)| := by
  induction m with
  | zero => exact fun c k _ => .inl ⟨by simp, rfl⟩
  | succ m ih =>
    intro c k hc
    simp only [geom, wsum]
    rcases ih (2 * c) (k + 1) (by positivity) with ⟨h0, hw⟩ | h
    · rw [hw]
      rcases hs k with hk | hk | hk
      · refine .inl ⟨fun j hj => ?_, by simp [hk]⟩
        obtain _ | j := j
        · exact hk
        · rw [← h0 j (by lia)]; congr 1; lia
      · exact .inr (by simp [hk, abs_of_pos hc])
      · exact .inr (by simp [hk, abs_of_pos hc])
    · right
      rw [le_abs] at h ⊢
      rcases hs k with hk | hk | hk <;> rw [hk] <;> rcases h with h | h
      <;> first | (left; linarith) | (right; linarith)

/-- Group a list into consecutive pairs. -/
def pairUp {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pairUp t

lemma two_mul_length_pairUp {α : Type} : ∀ l : List α, 2 * (pairUp l).length ≤ l.length
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: t => by have := two_mul_length_pairUp t; simp [pairUp]; lia

/-- If the sub-pieces, each labelled by the original piece it comes from, are
listed in decreasing order, and paired sub-pieces have labels of opposite signs,
then the signed sum of all pieces is bounded by the gap. -/
lemma abs_signed_sum_le (s : ℕ → ℝ) (hs : ∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1) :
    ∀ l : List (ℝ × ℕ), l.Pairwise (fun a b => a.1 ≥ b.1) → (∀ z ∈ l, 0 ≤ z.1) →
      (∀ e ∈ pairUp (l.map Prod.snd), s e.1 + s e.2 = 0) →
      |(l.map fun z => s z.2 * z.1).sum| ≤ altSum (l.map Prod.fst)
  | [], _, _, _ => by simp [altSum]
  | [z], _, h0, _ => by
    have := h0 z (by simp)
    rcases hs z.2 with h | h | h <;> simp [altSum, h, abs_of_nonneg this, this]
  | z :: z' :: t, hsort, h0, he => by
    have ih := abs_signed_sum_le s hs t hsort.tail.tail (fun z hz => h0 z (by simp [hz]))
      (fun e h => he e (by simp [pairUp, h]))
    have hzz : z'.1 ≤ z.1 := (List.pairwise_cons.1 hsort).1 z' (by simp)
    have h2 : s z'.2 = -s z.2 := by linarith [he (z.2, z'.2) (by simp [pairUp])]
    simp only [List.map_cons, List.sum_cons, altSum]
    rw [h2, abs_le] at *
    rcases hs z.2 with h | h | h <;> rw [h] <;> constructor <;> linarith

/-- With fewer edges than vertices, the vertices can be signed by `0, ±1`, not all
zero, so that the ends of each edge get opposite signs.  (The map sending a
`ZMod 3`-valued vertex labelling to its sums along the edges has a kernel.) -/
lemma exists_signing (n : ℕ) (edges : List (ℕ × ℕ)) (h : edges.length ≤ n) :
    ∃ s : ℕ → ℝ, (∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1) ∧ (∃ j < n + 1, s j ≠ 0) ∧
      ∀ e ∈ edges, s e.1 + s e.2 = 0 := by
  let T : (Fin (n + 1) → ZMod 3) →ₗ[ZMod 3] (Fin edges.length → ZMod 3) :=
    LinearMap.pi fun e => LinearMap.proj (R := ZMod 3) (φ := fun _ => ZMod 3) (Fin.ofNat (n + 1) edges[e].1) +
      LinearMap.proj (R := ZMod 3) (φ := fun _ => ZMod 3) (Fin.ofNat (n + 1) edges[e].2)
  have hker : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; lia)
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨fun k => (ZMod.valMinAbs (t (Fin.ofNat (n + 1) k)) : ℝ), fun k => ?_, ?_, fun e he => ?_⟩
  · have key : ∀ z : ZMod 3, ZMod.valMinAbs z = 0 ∨ ZMod.valMinAbs z = 1 ∨ ZMod.valMinAbs z = -1 := by decide
    beta_reduce
    exact mod_cast key (t (Fin.ofNat (n + 1) k))
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 ht0
    exact ⟨v, v.isLt, by simpa using hv⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have key : ∀ x y : ZMod 3, x + y = 0 → ZMod.valMinAbs x + ZMod.valMinAbs y = 0 := by decide
    have h := key _ _ (congrFun (LinearMap.mem_ker.1 ht) ⟨i, hi⟩)
    beta_reduce
    exact mod_cast h

/-- The pieces of a stick with left end `a` and cut points `l`, each labelled by
`k` plus the number of points satisfying `P` to its left.  When `P` is membership
in Liu Bang's set of marks, the label says which of his pieces contains it. -/
def tagged (P : ℝ → Prop) [DecidablePred P] : ℕ → ℝ → List ℝ → List (ℝ × ℕ)
  | _, _, [] => []
  | k, a, y :: t => (y - a, k) :: tagged P (if P y then k + 1 else k) y t

lemma tagged_fst (P : ℝ → Prop) [DecidablePred P] (k : ℕ) (a : ℝ) (l : List ℝ) :
    (tagged P k a l).map Prod.fst = diffsFrom a l := by
  induction l generalizing k a with
  | nil => rfl
  | cons y t ih => simp [tagged, diffsFrom, ih]

/-- Summing the sub-pieces with a given label gives the corresponding original
piece. -/
lemma tagged_sum (P : ℝ → Prop) [DecidablePred P] (s : ℕ → ℝ) (e : ℝ) (t : List ℝ) (k : ℕ)
    (a : ℝ) :
    ((tagged P k a (t ++ [e])).map fun z => s z.2 * z.1).sum =
      wsum s k (diffsFrom a (t.filter (fun x => P x) ++ [e])) := by
  induction t generalizing k a with
  | nil => simp [tagged, diffsFrom, wsum]
  | cons y t ih =>
    by_cases hy : P y
    · simp [tagged, hy, ih, diffsFrom, wsum]
    · simp only [List.cons_append, tagged, hy, ite_false, List.map_cons, List.sum_cons, ih,
        decide_false, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg]
      rcases t.filter (fun x => P x) with _ | ⟨z, m⟩ <;> simp [diffsFrom, wsum] <;> ring

theorem lower_bound (n : ℕ) :
    ∃ A : Finset ℝ, AdmissibleMark n A ∧
      ∀ B : Finset ℝ, AdmissibleMark n B → Disjoint A B → answer n ≤ L A B := by
  have hD := denom_pos n
  set D : ℝ := 2 ^ (n + 1) - 1 with hDdef
  -- Liu Bang's pieces
  set w := geom (1 / D) (n + 1) with hw
  obtain ⟨A, hA, hAw⟩ := exists_cuts (l := w) (by simp [hw, geom])
    (geom_pos (by positivity) _) (by rw [geom_sum, one_div_mul_cancel hD.ne'])
  have hAp : pieceLengths A = w := by rw [pieceLengths_eq, hAw, diffsFrom_sumsFrom]
  have hAcard : A.card = n := by
    have := pieceLengths_length A
    rw [hAp, geom_length] at this
    lia
  refine ⟨A, ⟨hA, hAcard.le⟩, fun B hB hdisj => ?_⟩
  set T := A ∪ B with hT
  -- the pieces after Xiang Yu's cuts, labelled and sorted
  set l := tagged (· ∈ A) 0 0 (T.sort (· ≤ ·) ++ [1]) with hl
  have hlfst : l.map Prod.fst = pieceLengths T := by rw [tagged_fst, pieceLengths_eq]
  have hfilter : (T.sort (· ≤ ·)).filter (fun x => x ∈ A) = A.sort (· ≤ ·) := by
    have h1 : ((T.sort (· ≤ ·)).filter (fun x => x ∈ A)).toFinset = A := by
      ext z
      simp [hT]
    have h2 := (Finset.pairwise_sort T (· ≤ ·)).sublist
      (List.filter_sublist (p := fun x => decide (x ∈ A)))
    have h3 := (Finset.sort_nodup T (· ≤ ·)).sublist
      (List.filter_sublist (p := fun x => decide (x ∈ A)))
    rw [← (List.toFinset_sort (· ≤ ·) h3).2 h2, h1]
  have hsum : ∀ s : ℕ → ℝ, (l.map fun z => s z.2 * z.1).sum = wsum s 0 w := fun s => by
    rw [tagged_sum, hfilter, ← pieceLengths_eq, hAp]
  set ls := l.mergeSort (fun a b => a.1 ≥ b.1) with hls
  have hperm : ls.Perm l := List.mergeSort_perm _ _
  have hlsfst : ls.map Prod.fst = (pieceLengths T).mergeSort (· ≥ ·) := by
    rw [← hlfst]
    exact List.map_mergeSort fun _ _ _ _ => rfl
  have hTpos := pieceLengths_pos T (by
    rw [hT, Finset.coe_union]; exact Set.union_subset hA hB.1)
  have hnn : ∀ z ∈ ls, 0 ≤ z.1 := fun z hz =>
    (hTpos z.1 (hlfst ▸ List.mem_map_of_mem (hperm.mem_iff.1 hz))).le
  -- the signing
  have hlen : (pairUp (ls.map Prod.snd)).length ≤ n := by
    have h1 := two_mul_length_pairUp (ls.map Prod.snd)
    have h2 : l.length = T.card + 1 := by
      rw [← pieceLengths_length, ← hlfst, List.length_map]
    have h3 := Finset.card_union_of_disjoint hdisj
    have h4 := hB.2
    rw [List.length_map, hperm.length_eq] at h1
    lia
  obtain ⟨s, hs, ⟨j, hj, hsj⟩, hedge⟩ := exists_signing n _ hlen
  have h1 := abs_signed_sum_le s hs ls (List.pairwise_mergeSort' _ _) hnn hedge
  rw [(hperm.map _).sum_eq, hsum s, hlsfst] at h1
  have h2 : 1 / D ≤ |wsum s 0 w| :=
    (punch s hs (n + 1) (1 / D) 0 (by positivity)).resolve_left
      fun h => hsj (by simpa using h.1 j hj)
  -- conclusion
  have h3 : 2 * L A B = 1 + gap ↑(pieceLengths T) := by
    rw [L, two_mul_firstPlayerShare, pieceLengths_sum]
  have h4 : 1 ≤ gap ↑(pieceLengths T) * D := by
    rw [gap, Multiset.coe_sort, ← div_le_iff₀ hD]
    exact h2.trans h1
  rw [answer, ← hDdef, div_le_iff₀ hD]
  have h5 : D = 2 * 2 ^ n - 1 := by rw [hDdef]; ring
  have h6 : 2 * L A B * D = D + gap ↑(pieceLengths T) * D := by rw [h3]; ring
  linarith

/-! ## Upper bound: Xiang Yu's reply

We describe Xiang Yu's cuts on the level of multisets of piece lengths:
`Refines s t` says that the pieces `t` arise from the pieces `s` by repeatedly
cutting a piece in two. -/

/-- `Refines s t`: the multiset of pieces `t` is obtained from the multiset of
pieces `s` by repeatedly cutting one piece into two. -/
inductive Refines : Multiset ℝ → Multiset ℝ → Prop
  | refl (s : Multiset ℝ) : Refines s s
  | cut {s t : Multiset ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Refines (a ::ₘ b ::ₘ s) t → Refines ((a + b) ::ₘ s) t

lemma Refines.trans {s t u : Multiset ℝ} (h : Refines s t) (h' : Refines t u) :
    Refines s u := by
  induction h with
  | refl => exact h'
  | cut ha hb _ ih => exact .cut ha hb (ih h')

lemma Refines.add_right {s t : Multiset ℝ} (h : Refines s t) (u : Multiset ℝ) :
    Refines (s + u) (t + u) := by
  induction h with
  | refl s => exact .refl _
  | cut ha hb _ ih =>
    rw [Multiset.cons_add]
    exact .cut ha hb (by simpa only [Multiset.cons_add] using ih)

lemma Refines.add {s t s' t' : Multiset ℝ} (h : Refines s t) (h' : Refines s' t') :
    Refines (s + s') (t + t') :=
  (h.add_right s').trans (by simpa only [add_comm] using h'.add_right t)

lemma Refines.sum_eq {s t : Multiset ℝ} (h : Refines s t) : t.sum = s.sum := by
  induction h with
  | refl => rfl
  | cut _ _ _ ih => rw [ih]; simp [add_assoc]

lemma Refines.pos {s t : Multiset ℝ} (h : Refines s t) (hs : ∀ x ∈ s, 0 < x) :
    ∀ x ∈ t, 0 < x := by
  induction h with
  | refl => exact hs
  | cut ha hb _ ih =>
    refine ih fun x hx ↦ ?_
    simp only [Multiset.mem_cons] at hx hs
    rcases hx with rfl | rfl | hx
    · exact ha
    · exact hb
    · exact hs x (.inr hx)

/-- Cutting the piece `a` into `b` and `a - b`. -/
lemma Refines.cut_sub {a b : ℝ} (hb : 0 < b) (hab : b < a) (s : Multiset ℝ) :
    Refines (a ::ₘ s) (b ::ₘ (a - b) ::ₘ s) := by
  have := Refines.cut hb (sub_pos.mpr hab) (.refl (b ::ₘ (a - b) ::ₘ s))
  rwa [add_sub_cancel] at this

/-- Every piece can be cut in half. -/
lemma Refines.bisect (o : Multiset ℝ) (ho : ∀ x ∈ o, 0 < x) :
    Refines o (o.map (· / 2) + o.map (· / 2)) := by
  induction o using Multiset.induction with
  | empty => exact .refl _
  | cons a o ih =>
    have ha : 0 < a := ho a (Multiset.mem_cons_self a o)
    have h1 := (Refines.cut_sub (half_pos ha) (half_lt_self ha) 0).add
      (ih fun x hx ↦ ho x (Multiset.mem_cons_of_mem hx))
    rw [sub_half] at h1
    convert h1 using 1
    · simp
    · rw [Multiset.map_cons]; simp only [← Multiset.singleton_add, add_zero]; abel

/-- Cutting a piece of the stick in two only adds a cut point. -/
lemma sumsFrom_subset_cut (u v : List ℝ) (a b c : ℝ) :
    sumsFrom c (u ++ (a + b) :: v) ⊆ sumsFrom c (u ++ a :: b :: v) := by
  induction u generalizing c with
  | nil =>
    simp only [List.nil_append, sumsFrom, ← add_assoc]
    exact List.subset_cons_self _ _
  | cons x u ih =>
    simp only [List.cons_append, sumsFrom]
    exact List.cons_subset_cons _ (ih _)

/-- A refinement of multisets of pieces can be carried out on the stick. -/
lemma Refines.exists_list {s t : Multiset ℝ} (h : Refines s t) :
    ∀ p : List ℝ, (p : Multiset ℝ) = s →
      ∃ l : List ℝ, (l : Multiset ℝ) = t ∧ sumsFrom 0 p ⊆ sumsFrom 0 l := by
  induction h with
  | refl s => exact fun p hp ↦ ⟨p, hp, List.Subset.refl _⟩
  | @cut s t a b ha hb _ ih =>
    intro p hp
    have hmem : a + b ∈ p := by
      have : a + b ∈ (p : Multiset ℝ) := hp ▸ Multiset.mem_cons_self _ _
      simpa using this
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
    have hs : s = ↑(u ++ v) := by
      have h1 : (a + b) ::ₘ (↑(u ++ v) : Multiset ℝ) = (a + b) ::ₘ s := by
        rw [← hp]
        exact (Multiset.coe_eq_coe.mpr List.perm_middle).symm
      exact ((Multiset.cons_inj_right _).mp h1).symm
    obtain ⟨l, hl, hsub⟩ := ih (u ++ a :: b :: v) (by
      rw [hs]
      exact Multiset.coe_eq_coe.mpr (List.perm_middle.trans (List.perm_middle.cons a)))
    exact ⟨l, hl, (sumsFrom_subset_cut u v a b 0).trans hsub⟩

/-- **Matching.** Given two groups of pieces `s` and `t`, where `t` has total
length at most that of `s`, Xiang Yu can cut the pieces of `s + t` so that all
resulting pieces come in pairs of equal length, except for at most one piece, of
length at most the difference of the totals.  The number of cuts needed is less
than the number of pieces in `s + t`.

To do so, compare a piece `a` of `s` to a piece `b` of `t`, cut the longer of
the two so as to split off a copy of the shorter, and repeat.  Once `t` is used
up, halve all but one of the remaining pieces of `s`. -/
lemma exists_refines_pairs (s t : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x)
    (ht : ∀ x ∈ t, 0 < x) (hst : t.sum ≤ s.sum) :
    ∃ xs res : Multiset ℝ, Refines (s + t) (xs + xs + res) ∧ res.card ≤ 1 ∧
      res.sum ≤ s.sum - t.sum ∧
      2 * xs.card + res.card ≤ 2 * (s.card + t.card) - 1 := by
  induction hN : s.card + t.card using Nat.strong_induction_on generalizing s t with
  | _ N ih =>
  subst hN
  -- the pair `a, a` together with a solution of a smaller problem
  have step : ∀ (a : ℝ) (u s' t' : Multiset ℝ), Refines u (a ::ₘ a ::ₘ (s' + t')) →
      (∀ x ∈ s', 0 < x) → (∀ x ∈ t', 0 < x) → t'.sum ≤ s'.sum →
      s'.card + t'.card < s.card + t.card → s'.sum - t'.sum ≤ s.sum - t.sum →
      (2 * (s'.card + t'.card) - 1) + 2 ≤ 2 * (s.card + t.card) - 1 →
      ∃ xs res : Multiset ℝ, Refines u (xs + xs + res) ∧ res.card ≤ 1 ∧
        res.sum ≤ s.sum - t.sum ∧ 2 * xs.card + res.card ≤ 2 * (s.card + t.card) - 1 := by
    intro a u s' t' hu hs' ht' hst' hlt hsum hcard
    obtain ⟨xs, res, h1, h2, h3, h4⟩ := ih _ hlt s' t' hs' ht' hst' rfl
    refine ⟨a ::ₘ xs, res, hu.trans ?_, h2, h3.trans hsum, ?_⟩
    · convert (Refines.refl {a, a}).add h1 using 1
      · simp
      · simp only [← Multiset.singleton_add, Multiset.insert_eq_cons]; abel
    · rw [Multiset.card_cons]; lia
  obtain rfl | ⟨b, hb⟩ := t.empty_or_exists_mem
  · obtain rfl | ⟨a, ha⟩ := s.empty_or_exists_mem
    · exact ⟨0, 0, by simpa using Refines.refl 0, by simp, by simp, by simp⟩
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain rfl | hs0 := eq_or_ne s' 0
    · -- a single piece: leave it alone
      exact ⟨0, {a}, by simpa using Refines.refl {a}, by simp, by simp, by simp⟩
    · -- halve `a` and continue
      have ha0 := hs a ha
      have hs' : ∀ x ∈ s', 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      have hc : 0 < s'.card := Multiset.card_pos.mpr hs0
      refine step (a / 2) _ s' 0 ?_ hs' (by simp)
        (by simpa using Multiset.sum_nonneg fun x hx ↦ (hs' x hx).le)
        (by simp) (by simp; linarith) (by simp only [Multiset.card_cons]; lia)
      have := Refines.cut_sub (half_pos ha0) (half_lt_self ha0) s'
      rw [sub_half] at this
      simpa using this
  · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hb
    have hb0 := ht b hb
    have ht' : ∀ x ∈ t', 0 < x := fun x hx ↦ ht x (Multiset.mem_cons_of_mem hx)
    have ht0 : 0 ≤ t'.sum := Multiset.sum_nonneg fun x hx ↦ (ht' x hx).le
    obtain ⟨a, ha⟩ : ∃ a, a ∈ s := by
      obtain rfl | h := s.empty_or_exists_mem
      · simp at hst; linarith
      · exact h
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
    have ha0 := hs a ha
    have hs' : ∀ x ∈ s', 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.sum_cons, Multiset.card_cons] at hst step ⊢
    obtain hab | rfl | hab := lt_trichotomy a b
    · -- cut `b` into `a` and `b - a`
      refine step a _ s' ((b - a) ::ₘ t') ?_ hs'
        (by simpa using ⟨hab, ht'⟩) (by simp; linarith)
        (by simp only [Multiset.card_cons]; lia) (by simp; linarith)
        (by simp only [Multiset.card_cons]; lia)
      convert (Refines.cut_sub ha0 hab (a ::ₘ (s' + t'))) using 1
      · simp only [← Multiset.singleton_add]; abel
      · simp only [← Multiset.singleton_add]; abel
    · -- equal pieces: no cut needed
      refine step a _ s' t' ?_ hs' ht' (by linarith) (by lia) (by linarith) (by lia)
      convert Refines.refl (a ::ₘ a ::ₘ (s' + t')) using 1
      simp only [← Multiset.singleton_add]; abel
    · -- cut `a` into `b` and `a - b`
      refine step b _ ((a - b) ::ₘ s') t' ?_
        (by simpa using ⟨hab, hs'⟩) ht' (by simp; linarith)
        (by simp only [Multiset.card_cons]; lia) (by simp; linarith)
        (by simp only [Multiset.card_cons]; lia)
      convert (Refines.cut_sub hb0 hab (b ::ₘ (s' + t'))) using 1
      · simp only [← Multiset.singleton_add]; abel
      · simp only [← Multiset.singleton_add]; abel

/-- Pigeonhole: among `N ≥ 2` numbers in `[0, 1]`, two are within `1 / (N - 1)`
of each other. -/
theorem exists_close_pair {α : Type} [Fintype α] (f : α → ℝ) (hcard : 2 ≤ Fintype.card α)
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∃ a b, a ≠ b ∧ |f a - f b| ≤ 1 / ((Fintype.card α : ℝ) - 1) := by
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card α = K + 2 := ⟨_, (Nat.sub_add_cancel hcard).symm⟩
  -- sort the numbers into the `K + 1` boxes `[i / (K + 1), (i + 1) / (K + 1)]`
  let g : α → ℕ := fun a => min ⌊f a * (K + 1)⌋₊ K
  have key : ∀ a, (g a : ℝ) ≤ f a * (K + 1) ∧ f a * (K + 1) ≤ g a + 1 := by
    intro a
    have hu : 0 ≤ f a * (K + 1) := mul_nonneg (h0 a) (by positivity)
    refine ⟨(Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hu), ?_⟩
    rcases le_total ⌊f a * (K + 1)⌋₊ K with h | h
    · simp only [g, min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · simp only [g, min_eq_right h]
      nlinarith [h1 a, h0 a, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  obtain ⟨a, -, b, -, hab, hg⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := Finset.range (K + 1)) (f := g)
    (by simp [hK]) (fun a _ => by simp [g])
  have hg' : (g a : ℝ) = g b := mod_cast hg
  refine ⟨a, b, hab, ?_⟩
  rw [hK, le_div_iff₀ (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])]
  push_cast
  rw [show (K : ℝ) + 2 - 1 = K + 1 by ring, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ K + 1),
    ← abs_mul, abs_le]
  constructor <;> linarith [key a, key b]

/-- Among the subsets of `m` pieces of total length `1`, two have total lengths
differing by at most `1 / (2 ^ m - 1)`; they may be taken disjoint. -/
theorem exists_disjoint_subset_sums_close (m : ℕ) (hm : 0 < m)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hasum : ∑ i, a i = 1) :
    ∃ I J : Finset (Fin m), Disjoint I J ∧ (I ∪ J).Nonempty ∧
      0 ≤ (∑ i ∈ I, a i) - ∑ j ∈ J, a j ∧
      (∑ i ∈ I, a i) - ∑ j ∈ J, a j ≤ 1 / ((2 : ℝ) ^ m - 1) := by
  obtain ⟨A, B, hne, hclose⟩ :=
    exists_close_pair (fun I : Finset (Fin m) => ∑ i ∈ I, a i)
      (by simpa using Nat.le_pow hm) (fun I => Finset.sum_nonneg fun i _ => ha i)
      (fun I => hasum ▸ Finset.sum_le_univ_sum_of_nonneg ha)
  simp only [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hclose
  wlog horient : (∑ j ∈ B, a j) ≤ ∑ i ∈ A, a i generalizing A B
  · exact this B A hne.symm (by rwa [abs_sub_comm]) (le_of_not_ge horient)
  refine ⟨A \ B, B \ A, disjoint_sdiff_sdiff, ?_, ?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
      Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (h.1.antisymm h.2)
  · rw [Finset.sum_sdiff_sub_sum_sdiff]
    linarith
  · rw [Finset.sum_sdiff_sub_sum_sdiff]
    exact le_of_abs_le hclose

/-- Xiang Yu's reply to `m` pieces.  Among the subsets of Liu Bang's pieces, two
have total lengths differing by at most `1 / (2 ^ m - 1)`.  Xiang Yu matches the
pieces of the two (disjoint) subsets against each other and halves all other
pieces. -/
theorem exists_close_refinement (p : List ℝ)
    (hpne : p ≠ []) (hppos : ∀ x ∈ p, 0 < x) (hpsum : p.sum = 1) :
    ∃ ys res : Multiset ℝ, Refines ↑p (ys + ys + res) ∧ res.card ≤ 1 ∧
      res.sum ≤ 1 / ((2 : ℝ) ^ p.length - 1) ∧
      2 * ys.card + res.card ≤ 2 * p.length - 1 := by
  have hm : 0 < p.length := List.length_pos_iff.mpr hpne
  have hpos : ∀ i : Fin p.length, 0 < p.get i := fun i ↦ hppos _ (List.get_mem p i)
  have hunivval : (Finset.univ : Finset (Fin p.length)).val.map p.get = ↑p := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have hsumFin : ∑ i : Fin p.length, p.get i = 1 := by
    rw [Finset.sum_eq_multiset_sum, hunivval, Multiset.sum_coe, hpsum]
  obtain ⟨I, J, hIJ, hnonempty, hdiff0, hdiff⟩ :=
    exists_disjoint_subset_sums_close p.length hm p.get (fun i ↦ (hpos i).le) hsumFin
  -- the pieces in `I`, the pieces in `J`, and all other pieces
  set s := I.val.map p.get with hs_def
  set t := J.val.map p.get with ht_def
  set o := (I ∪ J)ᶜ.val.map p.get with ho_def
  have hmempos : ∀ K : Finset (Fin p.length), ∀ x ∈ K.val.map p.get, 0 < x := by
    intro K x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hpos i
  have hp : (p : Multiset ℝ) = s + t + o := by
    have e1 : (I ∪ J).val = I.val + J.val := by
      rw [← Finset.disjUnion_eq_union _ _ hIJ]; rfl
    have e2 : (Finset.univ : Finset (Fin p.length)).val = (I ∪ J).val + (I ∪ J)ᶜ.val := by
      rw [← Finset.union_compl (I ∪ J), ← Finset.disjUnion_eq_union _ _ disjoint_compl_right]
      rfl
    rw [← hunivval, e2, e1, Multiset.map_add, Multiset.map_add]
  have hcard : p.length = s.card + t.card + o.card := by
    simpa using congrArg Multiset.card hp
  have hcard1 : 0 < s.card + t.card := by
    simpa [hs_def, ht_def, ← Finset.card_union_of_disjoint hIJ] using hnonempty.card_pos
  obtain ⟨xs, res, href, hres1, hres, hlen⟩ :=
    exists_refines_pairs s t (hmempos I) (hmempos J) (sub_nonneg.mp hdiff0)
  refine ⟨xs + o.map (· / 2), res, ?_, hres1, hres.trans hdiff, ?_⟩
  · rw [hp]
    convert href.add (Refines.bisect o (hmempos _)) using 1
    abel
  · rw [Multiset.card_add, Multiset.card_map]
    lia

theorem upper_bound (n : ℕ) (A : Finset ℝ) (hA : AdmissibleMark n A) :
    ∃ B : Finset ℝ, AdmissibleMark n B ∧ Disjoint A B ∧ L A B ≤ answer n := by
  have hD := denom_pos n
  set D : ℝ := 2 ^ (n + 1) - 1 with hDdef
  set p := pieceLengths A with hp
  have hplen : p.length = A.card + 1 := pieceLengths_length A
  have hpne : p ≠ [] := List.ne_nil_of_length_pos (by lia)
  have hppos : ∀ x ∈ p, 0 < x := pieceLengths_pos A hA.1
  have hpsum : p.sum = 1 := pieceLengths_sum A
  -- Xiang Yu cuts the pieces into pairs of equal pieces, plus at most one small piece
  obtain ⟨ys, res, href, hres1, hres, hcard⟩ : ∃ ys res : Multiset ℝ,
      Refines ↑p (ys + ys + res) ∧ res.card ≤ 1 ∧ res.sum ≤ 1 / D ∧
      2 * ys.card + res.card ≤ A.card + n + 1 := by
    obtain hlt | heq := hA.2.lt_or_eq
    · -- he has enough marks to halve every piece
      exact ⟨Multiset.map (· / 2) ↑p, 0, by simpa using Refines.bisect ↑p (by simpa using hppos),
        by simp, by simpa using hD.le, by simp; lia⟩
    · obtain ⟨ys, res, h1, h2, h3, h4⟩ := exists_close_refinement p hpne hppos hpsum
      rw [hplen, heq] at h3 h4
      exact ⟨ys, res, h1, h2, h3, by lia⟩
  obtain ⟨l, hl, hcuts⟩ := href.exists_list p rfl
  have hlsum : l.sum = 1 := by
    rw [← Multiset.sum_coe, hl, href.sum_eq, Multiset.sum_coe, hpsum]
  have hlpos : ∀ z ∈ l, 0 < z := fun z hz =>
    href.pos (fun x hx ↦ hppos x (by simpa using hx)) z (hl ▸ (by simpa using hz))
  have hllen : l.length ≤ A.card + n + 1 := by
    have := congrArg Multiset.card hl
    simp only [Multiset.coe_card, Multiset.card_add] at this
    lia
  obtain ⟨B, hB, hdisj, hBl⟩ := exists_reply n A hA.1 l (by rintro rfl; simp at hlsum)
    hlpos hlsum hcuts hllen
  refine ⟨B, hB, hdisj, ?_⟩
  have h1 : 2 * L A B = 1 + gap res := by
    rw [L, hBl, two_mul_firstPlayerShare, hlsum, hl, gap_pairs]
  have h2 : gap res * D ≤ 1 := by
    rw [← le_div_iff₀ hD]
    exact (gap_le_sum res hres1).trans hres
  rw [answer, ← hDdef, le_div_iff₀ hD]
  have h5 : D = 2 * 2 ^ n - 1 := by rw [hDdef]; ring
  have h6 : 2 * L A B * D = D + gap res * D := by rw [h1]; ring
  linarith

snip end

problem imo2026_p3 (n : ℕ) (_hn : 0 < n) : V n = answer n := by
  obtain ⟨A₀, hA₀adm, hA₀⟩ := lower_bound n
  have hemptyA : AdmissibleMark n ∅ := by constructor <;> simp
  have : Nonempty {A : Finset ℝ // AdmissibleMark n A} := ⟨⟨∅, hemptyA⟩⟩
  have hbddBelow : ∀ A : {A : Finset ℝ // AdmissibleMark n A},
      BddBelow (Set.range fun B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B} =>
        L A.1 B.1) := by
    rintro A
    refine ⟨0, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact (L_mem_Icc A.1 B.1 A.2.1 B.2.1.1).1
  apply le_antisymm
  · -- For every admissible `A`, Xiang Yu's reply makes the infimum `≤ answer`.
    apply ciSup_le
    intro A
    obtain ⟨B, hBadm, hdisj, hB⟩ := upper_bound n A.1 A.2
    exact ciInf_le_of_le (hbddBelow A) ⟨B, hBadm, hdisj⟩ hB
  · -- For Liu Bang's special `A₀`, the infimum is `≥ answer`, hence so is the supremum.
    have hbddAbove : BddAbove (Set.range fun A : {A : Finset ℝ // AdmissibleMark n A} =>
        ⨅ B : {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A.1 B}, L A.1 B.1) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨A, rfl⟩
      exact (ciInf_le (hbddBelow A) ⟨∅, hemptyA, Finset.disjoint_empty_right _⟩).trans
        (L_mem_Icc A.1 ∅ A.2.1 (by simp)).2
    have : Nonempty {B : Finset ℝ // AdmissibleMark n B ∧ Disjoint A₀ B} :=
      ⟨⟨∅, hemptyA, Finset.disjoint_empty_right _⟩⟩
    exact le_ciSup_of_le hbddAbove ⟨A₀, hA₀adm⟩ (le_ciInf fun B => hA₀ B.1 B.2.1 B.2.2)

end Imo2026P3
