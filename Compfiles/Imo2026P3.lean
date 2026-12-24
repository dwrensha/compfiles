/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.WLOG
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

/-- Can Liu secure at least c more length in the remaining turns?
On his turn he chooses any piece. On Xiang's turn he must handle every
choice. Erasing one occurrence retains other pieces of the same length. -/
def CanClaim : ℕ → Bool → List ℝ → ℝ → Prop
  | 0, _, _, c => c ≤ 0
  | m+1, true, l, c => ∃ x ∈ l, CanClaim m false (l.erase x) (c - x)
  | m+1, false, l, c => ∀ x ∈ l, CanClaim m true (l.erase x) c

/-- The set of admissible markings for a player: a finite subset of `(0,1)` of
size at most `n`.  We encode it as a `Finset ℝ` subject to the side conditions. -/
def AdmissibleMark (n : ℕ) (X : Finset ℝ) : Prop :=
  (↑X ⊆ Set.Ioo (0 : ℝ) 1) ∧ X.card ≤ n

/-- Liu chooses his marks before Xiang. Sort only to list the pieces
canonically. Every remaining piece is available on each turn. -/
def Guarantees (n : ℕ) (c : ℝ) : Prop :=
  ∃ A, AdmissibleMark n A ∧ ∀ B, AdmissibleMark n B → Disjoint A B →
    let l := (pieceLengths (A ∪ B)).mergeSort (· ≥ ·)
    CanClaim l.length true l c

determine answer (n : ℕ) : ℝ := (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1)

end

snip begin

/-! ## Proof idea

Suppose Liu uses all `n` marks. The smallest gap he can be left with is the
minimum distance between the sums of two distinct subsets of his `n + 1` pieces.

* For any reply, pair the final pieces in decreasing order. A three-color
  pigeonhole argument gives a nonzero choice of signs in `{0, ±1}` on Liu's
  pieces, with opposite signs on each pair. The positive and negative signs
  specify two subsets whose sums differ by at most the gap.
* Conversely, Xiang can match pieces from any two such subsets after removing
  their intersection. Each matched pair cancels from the gap.

The `2^(n+1)` subset sums lie in `[0, 1]`. Liu spaces them evenly by choosing
piece lengths proportional to the powers of two. If Liu uses fewer marks,
Xiang can halve every piece.

## Pieces and cut points

`diffsFrom` and `sumsFrom` translate between sorted cut points and lengths. -/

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

lemma diffsFrom_pos_iff (a : ℝ) (m : List ℝ) :
    (∀ x ∈ diffsFrom a m, 0 < x) ↔ (a :: m).Pairwise (· < ·) := by
  induction m generalizing a with
  | nil => simp [diffsFrom]
  | cons y m ih =>
    simp only [diffsFrom, List.mem_cons, forall_eq_or_imp, sub_pos, ih,
      List.pairwise_cons_cons_iff_of_trans]

theorem pieceLengths_sum (S : Finset ℝ) : (pieceLengths S).sum = 1 := by
  rw [pieceLengths_eq, sum_diffsFrom, sub_zero]

theorem pieceLengths_length (S : Finset ℝ) : (pieceLengths S).length = S.card + 1 := by
  simp [pieceLengths, Finset.length_sort]

lemma pieceLengths_pos (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ pieceLengths S, 0 < x := by
  rw [pieceLengths_eq, diffsFrom_pos_iff, List.pairwise_cons, List.pairwise_append]
  refine ⟨fun x hx => ?_, (Finset.sortedLT_sort S).pairwise, by simp, fun x hx y hy => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact (hS ((Finset.mem_sort _).1 hx)).1
    · rw [List.mem_singleton.1 hx]; exact zero_lt_one
  · rw [List.mem_singleton.1 hy]
    exact (hS ((Finset.mem_sort _).1 hx)).2

/-- Any list of positive lengths summing to `1` is the list of pieces of some
set of cut points. -/
lemma exists_cuts {l : List ℝ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 1) :
    ∃ T : Finset ℝ, ↑T ⊆ Set.Ioo (0 : ℝ) 1 ∧ pieceLengths T = l := by
  have hd := diffsFrom_sumsFrom 0 l
  obtain h | ⟨init, e, h⟩ := (sumsFrom 0 l).eq_nil_or_concat'
  · rw [← hd, h] at hsum
    simp [diffsFrom] at hsum
  have he : e = 1 := by rw [← hsum, ← hd, h, sum_diffsFrom, sub_zero]
  subst e
  have hp := (diffsFrom_pos_iff 0 (sumsFrom 0 l)).mp (by rwa [hd])
  rw [h, List.pairwise_cons, List.pairwise_append] at hp
  obtain ⟨h0, hinit, -, h1⟩ := hp
  refine ⟨init.toFinset, fun z hz => ?_, ?_⟩
  · have hz' : z ∈ init := by simpa using hz
    exact ⟨h0 z (by simp [hz']), h1 z hz' 1 (by simp)⟩
  · rw [pieceLengths_eq, (List.toFinset_sort (· ≤ ·) hinit.nodup).2 (hinit.imp le_of_lt), ← h, hd]

/-! ## The first player's share

The *gap* is the alternating sum of the piece lengths in decreasing order.
Twice Liu's share equals the total length plus the gap. -/

/-- The alternating sum `x₀ - x₁ + x₂ - ⋯`. -/
def altSum : List ℝ → ℝ
  | [] => 0
  | x :: l => x - altSum l

/-- The amount by which the first player's share exceeds the second player's. -/
noncomputable def gap (m : Multiset ℝ) : ℝ := altSum (m.sort (· ≥ ·))

/-- Taking the largest piece realizes the alternating gap. Taking any
other piece gives no more, even accounting for the opponent's reply.
The upper estimate is needed when passing over the head in the induction. -/
lemma erase_bound {l : List ℝ} (hs : l.Pairwise (· ≥ ·)) {x : ℝ} (hx : x ∈ l)
    (M : ℝ) (hm : ∀ y ∈ l, y ≤ M) :
    x ≤ altSum l + altSum (l.erase x) ∧ altSum l + altSum (l.erase x) ≤ 2*M - x := by
  induction l generalizing M with
  | nil => simp at hx
  | cons y l ih =>
    have hy := hm y (by simp)
    by_cases h : y = x
    · subst y
      rw [List.erase_cons_head, altSum]
      constructor <;> linarith
    · rw [List.erase_cons_tail (by simpa using h), altSum, altSum]
      obtain ⟨hy', hs'⟩ := List.pairwise_cons.mp hs
      have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      obtain ⟨lo, hi⟩ := ih hs' hx' y hy'
      constructor <;> linarith

/-- Backward induction, including the case where Xiang moves next. -/
lemma claim_iff (m : ℕ) (l : List ℝ) (hl : l.length = m) (hs : l.Pairwise (· ≥ ·))
    (turn : Bool) (c : ℝ) :
    CanClaim m turn l c ↔ 2*c ≤ l.sum + (if turn then altSum l else -altSum l) := by
  induction m generalizing l turn c with
  | zero =>
    have := List.length_eq_zero_iff.mp hl
    subst l
    cases turn <;> simp [CanClaim, altSum] <;> constructor <;> intro h <;> linarith
  | succ m ih =>
    cases l with
    | nil => simp at hl
    | cons y t =>
      have ht := List.pairwise_cons.mp hs
      have hlen : t.length = m := by simpa using hl
      have bound (x : ℝ) (hx : x ∈ y :: t) :=
        (erase_bound hs hx y (by simpa using ht.1)).1
      have len (x : ℝ) (hx : x ∈ y :: t) : ((y :: t).erase x).length = m := by
        rw [List.length_erase_of_mem hx, hl, Nat.succ_sub_one]
      cases turn <;> simp only [CanClaim, Bool.false_eq_true, ↓reduceIte]
      · constructor
        · intro h
          have hh := h y (by simp)
          rw [List.erase_cons_head, ih t hlen ht.2] at hh
          simp only [List.sum_cons, altSum, ↓reduceIte] at *
          linarith
        · intro h x hx
          rw [ih _ (len x hx) (hs.erase x)]
          simp only [↓reduceIte]
          linarith only [h, bound x hx, List.sum_erase hx]
      · constructor
        · rintro ⟨x,hx,h⟩
          rw [ih _ (len x hx) (hs.erase x)] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          linarith only [h, bound x hx, List.sum_erase hx]
        · intro h
          refine ⟨y, by simp, ?_⟩
          rw [List.erase_cons_head, ih t hlen ht.2]
          simp only [List.sum_cons, altSum, Bool.false_eq_true, ↓reduceIte] at h ⊢
          linarith

noncomputable def L (A B : Finset ℝ) : ℝ := (1 + gap ↑(pieceLengths (A ∪ B))) / 2

lemma two_mul_L (A B : Finset ℝ) : 2 * L A B = 1 + gap ↑(pieceLengths (A ∪ B)) := by
  unfold L
  ring

lemma claim_value (A B : Finset ℝ) (c : ℝ) :
    let l := (pieceLengths (A ∪ B)).mergeSort (· ≥ ·)
    CanClaim l.length true l c ↔ c ≤ L A B := by
  dsimp only
  rw [claim_iff _ _ rfl (List.pairwise_mergeSort' _ _), (List.mergeSort_perm _ _).sum_eq,
    pieceLengths_sum]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (zero_lt_two : (0:ℝ) < 2), two_mul_L]
  rfl

/-- Insertion sort puts the two copies of `x` together, so they cancel. -/
lemma gap_cons_cons (x : ℝ) (m : Multiset ℝ) : gap (x ::ₘ x ::ₘ m) = gap m := by
  have cancel (l : List ℝ) :
      altSum ((l.orderedInsert (· ≥ ·) x).orderedInsert (· ≥ ·) x) = altSum l := by
    induction l with
    | nil => simp [altSum]
    | cons y l ih =>
      by_cases h : x ≥ y <;> simp [h, altSum, ih]
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  change gap ↑(x :: x :: l) = gap ↑l
  simp only [gap, Multiset.coe_sort, List.mergeSort_eq_insertionSort, List.insertionSort_cons]
  exact cancel _

lemma gap_zero : gap 0 = 0 := by simp [gap, altSum]

/-! ## Lower bound

The target gap is the common spacing of Liu's subset sums. -/

lemma denom_pos (n : ℕ) : (0 : ℝ) < 2 ^ (n + 1) - 1 :=
  sub_pos.2 (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _))

lemma two_mul_answer (n : ℕ) : 2 * answer n = 1 + 1 / (2 ^ (n + 1) - 1) := by
  rw [answer, ← mul_div_assoc, ← pow_succ', add_div_eq_mul_add_div 1 1 (denom_pos n).ne',
    one_mul, sub_add_cancel]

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

/-- Each nonzero sign contributes exactly the size of its piece. -/
lemma abs_signed_le {a x : ℝ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hx : 0 ≤ x) :
    |a * x| ≤ x := by
  rcases ha with rfl | rfl | rfl <;> simp [abs_of_nonneg hx, hx]

/-- A nontrivial signed sum of the geometric lengths has magnitude at least
`c`. If the tail already contributes at least `2c`, the first term can cancel
at most `c` of it. -/
lemma geom_separation (s : ℕ → ℝ) (hs : ∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1)
    (m : ℕ) (c : ℝ) (k : ℕ) (hc : 0 < c) :
    ((∀ j < m, s (k + j) = 0) ∧ wsum s k (geom c m) = 0) ∨ c ≤ |wsum s k (geom c m)| := by
  induction m generalizing c k with
  | zero => exact .inl ⟨by simp, rfl⟩
  | succ m ih =>
    rw [geom, wsum]
    rcases ih (2 * c) (k + 1) (by positivity) with ⟨h0, hw⟩ | h
    · rw [hw]
      rcases hs k with hk | hk | hk
      · refine .inl ⟨fun j hj => ?_, by simp [hk]⟩
        cases j with
        | zero => exact hk
        | succ j => simpa [add_assoc, add_comm 1] using h0 j (Nat.lt_of_succ_lt_succ hj)
      · exact .inr (by simp [hk, abs_of_pos hc])
      · exact .inr (by simp [hk, abs_of_pos hc])
    · right
      have htri := abs_add_le (-(s k * c)) (s k * c + wsum s (k + 1) (geom (2 * c) m))
      rw [neg_add_cancel_left, abs_neg] at htri
      apply le_of_add_le_add_left (a := c)
      rw [← two_mul]
      exact (h.trans htri).trans (add_le_add_left (abs_signed_le (hs k) hc.le) _)

/-- Group a list into consecutive pairs. -/
def pairUp {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pairUp t

lemma two_mul_length_pairUp {α : Type} : ∀ l : List α, 2 * (pairUp l).length ≤ l.length
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: t => by
    simp only [pairUp, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add_right (two_mul_length_pairUp t) 2

/-- If the sub-pieces, each labelled by the original piece it comes from, are
listed in decreasing order, and paired sub-pieces have labels of opposite signs,
then the signed sum of all pieces is bounded by the gap. -/
lemma abs_signed_sum_le (s : ℕ → ℝ) (hs : ∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1) :
    ∀ l : List (ℝ × ℕ), l.Pairwise (fun a b => a.1 ≥ b.1) → (∀ z ∈ l, 0 ≤ z.1) →
      (∀ e ∈ pairUp (l.map Prod.snd), s e.1 + s e.2 = 0) →
      |(l.map fun z => s z.2 * z.1).sum| ≤ altSum (l.map Prod.fst)
  | [], _, _, _ => by simp [altSum]
  | [z], _, h0, _ => by
    simpa [altSum] using abs_signed_le (hs z.2) (h0 z (by simp))
  | z :: z' :: t, hsort, h0, he => by
    have ih := abs_signed_sum_le s hs t hsort.tail.tail (fun z hz => h0 z (by simp [hz]))
      (fun e h => he e (by simp [pairUp, h]))
    have hzz : z'.1 ≤ z.1 := (List.pairwise_cons.1 hsort).1 z' (by simp)
    have h2 : s z'.2 = -s z.2 := eq_neg_of_add_eq_zero_right
      (he (z.2, z'.2) (by simp [pairUp]))
    simp only [List.map_cons, List.sum_cons, altSum]
    rw [h2, ← add_assoc, neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_eq_add_sub,
      add_sub_right_comm]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_signed_le (hs _) (sub_nonneg.mpr hzz)) ih)

/-- Color the vertices modulo three and record the sum of the colors on each
edge. There are more colorings than records, so two different colorings give
the same record. Their difference, read as `0, 1, -1`, gives opposite signs
at the ends of every edge. -/
lemma exists_signing (n : ℕ) (edges : List (ℕ × ℕ)) (h : edges.length ≤ n) :
    ∃ s : ℕ → ℝ, (∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1) ∧ (∃ j < n + 1, s j ≠ 0) ∧
      ∀ e ∈ edges, s e.1 + s e.2 = 0 := by
  let record (f : Fin (n + 1) → Fin 3) (i : Fin edges.length) :=
    f (Fin.ofNat (n + 1) edges[i].1) + f (Fin.ofNat (n + 1) edges[i].2)
  obtain ⟨f, g, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt record (by
    simp only [Fintype.card_pi_const, Fintype.card_fin]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le h))
  let d (k : ℕ) := f (Fin.ofNat (n + 1) k) - g (Fin.ofNat (n + 1) k)
  let sign (x : Fin 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1
  refine ⟨fun k => sign (d k), fun k => ?_, ?_, fun e he => ?_⟩
  · have key : ∀ x, sign x = 0 ∨ sign x = 1 ∨ sign x = -1 := by decide +revert
    beta_reduce
    exact mod_cast key (d k)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨i, i.isLt, ?_⟩
    have key : ∀ x y, x ≠ y → sign (x - y) ≠ 0 := by decide +revert
    simpa [d] using key _ _ hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have key : ∀ x y z w, x + y = z + w → sign (x - z) + sign (y - w) = 0 := by decide +revert
    beta_reduce
    exact mod_cast key _ _ _ _ (congrFun heq ⟨i, hi⟩)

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

/-- If Xiang adds at most as many marks as Liu made, some nontrivial signed
sum of Liu's original lengths has magnitude at most the final gap. -/
lemma exists_small_signed_sum (A T : Finset ℝ) (hAT : A ⊆ T)
    (hT : ↑T ⊆ Set.Ioo (0 : ℝ) 1) (hcard : T.card ≤ 2 * A.card) :
    ∃ s : ℕ → ℝ, (∀ k, s k = 0 ∨ s k = 1 ∨ s k = -1) ∧ (∃ j < A.card + 1, s j ≠ 0) ∧
      |wsum s 0 (pieceLengths A)| ≤ gap ↑(pieceLengths T) := by
  let l := tagged (· ∈ A) 0 0 (T.sort (· ≤ ·) ++ [1])
  have hlfst : l.map Prod.fst = pieceLengths T := by rw [tagged_fst, pieceLengths_eq]
  have hfilter : (T.sort (· ≤ ·)).filter (fun x => x ∈ A) = A.sort (· ≤ ·) := by
    apply List.Pairwise.eq_of_mem_iff _ (Finset.sortedLT_sort A).pairwise
    · simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
      exact fun x => and_iff_right_of_imp (fun hx => hAT hx)
    · exact (Finset.sortedLT_sort T).pairwise.filter _
  let ls := l.mergeSort (fun a b => a.1 ≥ b.1)
  have hperm : ls.Perm l := List.mergeSort_perm _ _
  have hlsfst : ls.map Prod.fst = (pieceLengths T).mergeSort (· ≥ ·) := by
    rw [← hlfst]
    exact List.map_mergeSort fun _ _ _ _ => rfl
  have hnn : ∀ z ∈ ls, 0 ≤ z.1 := fun z hz =>
    (pieceLengths_pos T hT z.1 (hlfst ▸ List.mem_map_of_mem (hperm.mem_iff.1 hz))).le
  have hlen : (pairUp (ls.map Prod.snd)).length ≤ A.card := by
    have hp := two_mul_length_pairUp (ls.map Prod.snd)
    have hl : ls.length = T.card + 1 := by
      rw [← pieceLengths_length, ← hlfst, List.length_map, hperm.length_eq]
    rw [List.length_map, hl] at hp
    omega
  obtain ⟨s, hs, hne, hedge⟩ := exists_signing A.card _ hlen
  refine ⟨s, hs, hne, ?_⟩
  have h := abs_signed_sum_le s hs ls (List.pairwise_mergeSort' _ _) hnn hedge
  rw [(hperm.map _).sum_eq, tagged_sum, hfilter, ← pieceLengths_eq, hlsfst] at h
  exact h

theorem lower_bound (n : ℕ) :
    ∃ A : Finset ℝ, AdmissibleMark n A ∧
      ∀ B : Finset ℝ, AdmissibleMark n B → Disjoint A B → answer n ≤ L A B := by
  have hD := denom_pos n
  let c : ℝ := 1 / (2 ^ (n + 1) - 1)
  have hc : 0 < c := one_div_pos.mpr hD
  obtain ⟨A, hA, hAp⟩ := exists_cuts (geom_pos hc (n + 1))
    (by rw [geom_sum, one_div_mul_cancel hD.ne'])
  have hAcard : A.card = n := by
    have h := pieceLengths_length A
    rw [hAp, geom_length] at h
    exact Nat.succ.inj h.symm
  refine ⟨A, ⟨hA, hAcard.le⟩, fun B hB hdisj => ?_⟩
  obtain ⟨s, hs, hne, hgap⟩ := exists_small_signed_sum A (A ∪ B) Finset.subset_union_left
    (by rw [Finset.coe_union]; exact Set.union_subset hA hB.1)
    (by rw [Finset.card_union_of_disjoint hdisj, hAcard, two_mul]; exact Nat.add_le_add_left hB.2 _)
  rw [hAp] at hgap
  rw [hAcard] at hne
  obtain ⟨j, hj, hsj⟩ := hne
  have hsep := (geom_separation s hs (n + 1) c 0 hc).resolve_left
    fun h => hsj (by simpa using h.1 j hj)
  apply le_of_mul_le_mul_left _ (zero_lt_two : (0 : ℝ) < 2)
  rw [two_mul_answer, two_mul_L]
  exact add_le_add le_rfl (hsep.trans hgap)

/-! ## Upper bound

Xiang can choose which piece to cut by length alone. We construct his reply on
multisets and use `Refines.exists_reply` to turn it into marks on the stick. -/

/-- `Refines s t`: the multiset of pieces `t` is obtained from the multiset of
pieces `s` by repeatedly cutting one piece into two. -/
inductive Refines : Multiset ℝ → Multiset ℝ → Prop
  | refl (s : Multiset ℝ) : Refines s s
  | cut {s t : Multiset ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Refines (a ::ₘ b ::ₘ s) t → Refines ((a + b) ::ₘ s) t

lemma Refines.cons {s t : Multiset ℝ} (h : Refines s t) (x : ℝ) :
    Refines (x ::ₘ s) (x ::ₘ t) := by
  induction h with
  | refl => exact .refl _
  | @cut s t a b ha hb _ ih =>
    rw [Multiset.cons_swap]
    apply Refines.cut ha hb
    rwa [Multiset.cons_swap b, Multiset.cons_swap a]

/-- Halving each extra piece uses one cut apiece and leaves the gap unchanged. -/
lemma Refines.bisect {s t : Multiset ℝ} (h : Refines s t) (o : Multiset ℝ)
    (ho : ∀ x ∈ o, 0 < x) :
    ∃ u, Refines (s + o) u ∧ u.card = t.card + 2 * o.card ∧ gap u = gap t := by
  induction o using Multiset.induction with
  | empty => exact ⟨t, by simpa, by simp, rfl⟩
  | cons a o ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ho
    obtain ⟨u, hu, hc, hg⟩ := ih ho.2
    have ha := half_pos ho.1
    refine ⟨a / 2 ::ₘ a / 2 ::ₘ u, ?_, ?_, by rwa [gap_cons_cons]⟩
    · have cut := Refines.cut ha ha ((hu.cons _).cons _)
      rwa [add_halves, ← Multiset.add_cons] at cut
    · simp only [Multiset.card_cons, hc]; omega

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

/-- Carry out the cuts in the original order of the pieces on the stick.
Splitting a piece preserves the total length and all previous cut points. -/
lemma Refines.exists_list {s t : Multiset ℝ} (h : Refines s t) :
    ∀ p : List ℝ, (p : Multiset ℝ) = s → (∀ x ∈ p, 0 < x) → p.sum = 1 →
      ∃ l : List ℝ, (l : Multiset ℝ) = t ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = 1 ∧
        sumsFrom 0 p ⊆ sumsFrom 0 l := by
  induction h with
  | refl s => exact fun p hp hpos hsum => ⟨p, hp, hpos, hsum, List.Subset.refl _⟩
  | @cut s t a b ha hb _ ih =>
    intro p hp hpos hsum
    have hmem : a + b ∈ p := by rw [← Multiset.mem_coe, hp]; simp
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
    rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_inj_right] at hp
    obtain ⟨l, hl, hlpos, hlsum, hsub⟩ := ih (u ++ a :: b :: v)
      (by rw [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.cons_coe,
        Multiset.add_cons, Multiset.add_cons, hp])
      (by
        simp only [List.forall_mem_append, List.mem_cons, forall_eq_or_imp] at hpos ⊢
        exact ⟨hpos.1, ha, hb, hpos.2.2⟩)
      (by simpa [add_assoc] using hsum)
    exact ⟨l, hl, hlpos, hlsum, (sumsFrom_subset_cut u v a b 0).trans hsub⟩

/-- A refinement with at most `n` extra pieces can be played with `n` marks. -/
lemma Refines.exists_reply {n : ℕ} {A : Finset ℝ} {u : Multiset ℝ}
    (h : Refines ↑(pieceLengths A) u) (hA : ↑A ⊆ Set.Ioo (0 : ℝ) 1)
    (hcard : u.card ≤ A.card + n + 1) :
    ∃ B : Finset ℝ, AdmissibleMark n B ∧ Disjoint A B ∧ ↑(pieceLengths (A ∪ B)) = u := by
  obtain ⟨l, hl, hpos, hsum, hsub⟩ :=
    h.exists_list _ rfl (pieceLengths_pos A hA) (pieceLengths_sum A)
  obtain ⟨T, hT, hTp⟩ := exists_cuts hpos hsum
  rw [← hTp, pieceLengths_eq, pieceLengths_eq, sumsFrom_diffsFrom, sumsFrom_diffsFrom] at hsub
  have hAT : A ⊆ T := by
    intro z hz
    have hz' := hsub (show z ∈ A.sort (· ≤ ·) ++ [1] by simp [hz])
    simpa [(hA hz).2.ne] using hz'
  refine ⟨T \ A, ⟨fun z hz => hT (Finset.sdiff_subset (Finset.mem_coe.1 hz)), ?_⟩,
    Finset.disjoint_sdiff, ?_⟩
  · rw [← hl, Multiset.coe_card, ← hTp, pieceLengths_length] at hcard
    rw [Finset.card_sdiff_of_subset hAT]
    omega
  · rw [Finset.union_sdiff_of_subset hAT, hTp, hl]

/-- Match two groups using fewer cuts than pieces. Split off a copy of the
shorter piece from the longer one. This preserves the difference of the totals
and removes one piece from consideration. An exact match saves a cut, so we
can halve everything else. If one group runs out, halve all but one piece. -/
lemma match_pieces (s t : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (hne : 0 < s.card + t.card) :
    ∃ u, Refines (s + t) u ∧ u.card < 2 * (s.card + t.card) ∧ gap u ≤ |s.sum - t.sum| := by
  induction hN : s.card + t.card using Nat.strong_induction_on generalizing s t with
  | _ N ih =>
  wlog h : s ≠ 0 generalizing s t
  · rw [add_comm s, abs_sub_comm]
    exact this t s ht hs (by omega) (by omega)
      (by intro ht0; simp [not_not.mp h, ht0] at hne)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  clear h ha
  simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
  obtain rfl | ht' := eq_or_ne t 0
  · obtain ⟨u, hu, hc, hg⟩ := (Refines.refl {a}).bisect s hs.2
    refine ⟨u, by simpa using hu, ?_, ?_⟩
    · simp only [Multiset.card_cons, Multiset.card_zero, Multiset.card_singleton] at hc hN
      omega
    · rw [hg, Multiset.sum_zero, sub_zero, Multiset.sum_cons]
      simpa [gap, altSum] using (le_add_of_nonneg_right
        (Multiset.sum_nonneg fun x hx => (hs.2 x hx).le) : a ≤ a + s.sum).trans (le_abs_self _)
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ht'
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
  clear ht' hb
  simp only [Multiset.mem_cons, forall_eq_or_imp] at ht
  wlog hab : b ≤ a generalizing a b s t
  · rw [add_comm (_ ::ₘ _), abs_sub_comm]
    exact this b t ht a s (by omega) (by omega) hs (le_of_not_ge hab)
  rw [Multiset.cons_add, Multiset.add_cons]
  simp only [Multiset.card_cons] at hN
  obtain hab | rfl := hab.lt_or_eq
  · obtain ⟨u, hu, hc, hg⟩ := ih _ (by rw [Multiset.card_cons]; omega) ((a - b) ::ₘ s) t
      (by simpa using ⟨hab, hs.2⟩) ht.2 (by simp) rfl
    refine ⟨b ::ₘ b ::ₘ u, ?_, ?_, ?_⟩
    · rw [Multiset.cons_add] at hu
      have hpair := hu.cons b
      rw [Multiset.cons_swap] at hpair
      have step := Refines.cut ht.1 (sub_pos.mpr hab) (hpair.cons b)
      rwa [add_sub_cancel] at step
    · simp only [Multiset.card_cons] at hc ⊢; omega
    · rw [gap_cons_cons]
      simp only [Multiset.sum_cons] at hg ⊢
      rwa [← sub_sub, ← sub_add_eq_add_sub]
  · obtain ⟨u, hu, hc, hg⟩ := (Refines.refl 0).bisect (s + t)
      (fun x hx => (Multiset.mem_add.mp hx).elim (hs.2 x) (ht.2 x))
    rw [zero_add] at hu
    refine ⟨b ::ₘ b ::ₘ u, (hu.cons _).cons _, ?_, ?_⟩
    · simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_zero] at hc ⊢; omega
    · rw [gap_cons_cons, hg, gap_zero]
      exact abs_nonneg _

/-- Pigeonhole: among `N ≥ 2` numbers in `[0, 1]`, two are within `1 / (N - 1)`
of each other. -/
theorem exists_close_pair {α : Type} [Fintype α] (f : α → ℝ) (hcard : 2 ≤ Fintype.card α)
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∃ a b, a ≠ b ∧ |f a - f b| ≤ 1 / ((Fintype.card α : ℝ) - 1) := by
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card α = K + 2 := ⟨_, (Nat.sub_add_cancel hcard).symm⟩
  -- Put the right endpoint in the last of the K + 1 intervals.
  let g (a : α) : Fin (K + 1) :=
    ⟨min ⌊f a * (K + 1)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have key (a : α) : ((g a).val : ℝ) ≤ f a * (K + 1) ∧ f a * (K + 1) ≤ (g a).val + 1 := by
    have hu : 0 ≤ f a * (K + 1) := mul_nonneg (h0 a) (by positivity)
    refine ⟨(Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hu), ?_⟩
    simp only [g, Nat.cast_min, ← min_add_add_right, le_min_iff]
    exact ⟨(Nat.lt_floor_add_one _).le, mul_le_of_le_one_left (by positivity) (h1 a)⟩
  obtain ⟨a, b, hab, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp [hK])
  have ha := key a
  rw [hg] at ha
  refine ⟨a, b, hab, ?_⟩
  rw [hK, Nat.cast_add, Nat.cast_ofNat, show (K : ℝ) + 2 - 1 = K + 1 by ring,
    le_div_iff₀ (by positivity), ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ K + 1),
    ← abs_mul, sub_mul]
  simpa using abs_sub_le_of_le_of_le ha.1 ha.2 (key b).1 (key b).2

/-- Among the subsets of `m` pieces of total length `1`, two have total lengths
differing by at most `1 / (2 ^ m - 1)`. Removing their intersection preserves
the difference. -/
theorem exists_disjoint_subset_sums_close (m : ℕ) (hm : 0 < m)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hasum : ∑ i, a i = 1) :
    ∃ I J : Finset (Fin m), Disjoint I J ∧ (I ∪ J).Nonempty ∧
      |(∑ i ∈ I, a i) - ∑ j ∈ J, a j| ≤ 1 / ((2 : ℝ) ^ m - 1) := by
  obtain ⟨A, B, hne, hclose⟩ :=
    exists_close_pair (fun I : Finset (Fin m) => ∑ i ∈ I, a i)
      (by simpa using Nat.le_pow hm) (fun I => Finset.sum_nonneg fun i _ => ha i)
      (fun I => hasum ▸ Finset.sum_le_univ_sum_of_nonneg ha)
  simp only [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hclose
  refine ⟨A \ B, B \ A, disjoint_sdiff_sdiff, ?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
      Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (h.1.antisymm h.2)
  · rwa [Finset.sum_sdiff_sub_sum_sdiff]

/-- Xiang Yu's reply to `m` pieces.  Among the subsets of Liu Bang's pieces, two
have total lengths differing by at most `1 / (2 ^ m - 1)`.  Xiang Yu matches the
pieces of the two (disjoint) subsets against each other and halves all other
pieces. -/
theorem exists_close_refinement (p : List ℝ)
    (hppos : ∀ x ∈ p, 0 < x) (hpsum : p.sum = 1) :
    ∃ u, Refines ↑p u ∧ u.card < 2 * p.length ∧ gap u ≤ 1 / ((2 : ℝ) ^ p.length - 1) := by
  have hm : 0 < p.length := List.length_pos_iff.mpr (by rintro rfl; simp at hpsum)
  have hpos : ∀ i : Fin p.length, 0 < p.get i := fun i ↦ hppos _ (List.get_mem p i)
  have hunivval : (Finset.univ : Finset (Fin p.length)).val.map p.get = ↑p := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have hsumFin : ∑ i : Fin p.length, p.get i = 1 := by
    rw [Finset.sum_eq_multiset_sum, hunivval, Multiset.sum_coe, hpsum]
  obtain ⟨I, J, hIJ, hnonempty, hdiff⟩ :=
    exists_disjoint_subset_sums_close p.length hm p.get (fun i ↦ (hpos i).le) hsumFin
  -- the pieces in `I`, the pieces in `J`, and all other pieces
  set s := I.val.map p.get with hs_def
  set t := J.val.map p.get with ht_def
  let o := (I ∪ J)ᶜ.val.map p.get
  have hmempos : ∀ K : Finset (Fin p.length), ∀ x ∈ K.val.map p.get, 0 < x := by
    intro K x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hpos i
  have hp : (p : Multiset ℝ) = s + t + o := by
    have part := Finset.sum_add_sum_compl (I ∪ J) (fun i => ({i} : Multiset (Fin p.length)))
    rw [Finset.sum_union hIJ] at part
    simp only [Finset.sum_multiset_singleton] at part
    rw [← hunivval, ← part, Multiset.map_add, Multiset.map_add]
  have hcard : p.length = s.card + t.card + o.card := by
    simpa using congrArg Multiset.card hp
  have hcard1 : 0 < s.card + t.card := by
    simpa [hs_def, ht_def, ← Finset.card_union_of_disjoint hIJ] using hnonempty.card_pos
  obtain ⟨u, hu, hc, hg⟩ := match_pieces s t (hmempos I) (hmempos J) hcard1
  obtain ⟨v, hv, hvcard, hvgap⟩ := hu.bisect o (hmempos _)
  refine ⟨v, hp.symm ▸ hv, by omega, ?_⟩
  rw [hvgap]
  exact hg.trans hdiff

theorem upper_bound (n : ℕ) (A : Finset ℝ) (hA : AdmissibleMark n A) :
    ∃ B : Finset ℝ, AdmissibleMark n B ∧ Disjoint A B ∧ L A B ≤ answer n := by
  have hD := denom_pos n
  let D : ℝ := 2 ^ (n + 1) - 1
  let p := pieceLengths A
  have hplen : p.length = A.card + 1 := pieceLengths_length A
  have hppos : ∀ x ∈ p, 0 < x := pieceLengths_pos A hA.1
  have hpsum : p.sum = 1 := pieceLengths_sum A
  obtain ⟨u, href, hcard, hgap⟩ : ∃ u, Refines ↑p u ∧ u.card ≤ A.card + n + 1 ∧ gap u ≤ 1 / D := by
    obtain hlt | heq := hA.2.lt_or_eq
    · -- With a spare mark, Xiang Yu can halve every piece.
      obtain ⟨u, hu, hc, hg⟩ := (Refines.refl 0).bisect ↑p (by simpa using hppos)
      simp only [zero_add, Multiset.card_zero, Multiset.coe_card] at hu hc
      exact ⟨u, hu, by omega, by rw [hg, gap_zero]; exact div_nonneg zero_le_one hD.le⟩
    · obtain ⟨u, hu, hc, hg⟩ := exists_close_refinement p hppos hpsum
      rw [hplen, heq] at hg
      exact ⟨u, hu, by omega, hg⟩
  obtain ⟨B, hB, hdisj, hBl⟩ := href.exists_reply hA.1 hcard
  refine ⟨B, hB, hdisj, ?_⟩
  apply le_of_mul_le_mul_left _ (zero_lt_two : (0 : ℝ) < 2)
  rw [two_mul_answer, two_mul_L, hBl]
  exact add_le_add le_rfl hgap

snip end

problem imo2026_p3 (n : ℕ) (_hn : 0 < n) :
    IsGreatest {c | Guarantees n c} (answer n) := by
  constructor
  · obtain ⟨A, hA, h⟩ := lower_bound n
    exact ⟨A, hA, fun B hB hd ↦ (claim_value A B _).mpr (h B hB hd)⟩
  · rintro c ⟨A, hA, h⟩
    obtain ⟨B, hB, hd, hu⟩ := upper_bound n A hA
    exact ((claim_value A B _).mp (h B hB hd)).trans hu

end Imo2026P3
