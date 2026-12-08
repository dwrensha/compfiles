/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers, Benpigchu
-/
module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Fintype.Fin
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2022, Problem 1

The bank of Oslo issues two types of coin: aluminum (denoted A)
and bronze (denoted B). Marianne has n aluminum coins and n bronze
coins arranged in a row in some arbitrary initial order. A chain
is any subsequence of consecutive coins of the same type. Given a
fixed positive integer k ≤ 2n, Gilberty repeatedly performs the
following operation: he identifies the longest chain containing
the kth coin from the left and moves all the coins in that chain
to the left end of the row. For example, if n = 4 and k = 4, the
process starting from the ordering AABBBABA would be

  AABBBABA → BBBAAABA → AAABBBBA → BBBBAAAA → ⋯.

Find all pairs (n,k) with 1 ≤ k ≤ 2n such that for every initial
ordering, at some moment in the process, the leftmost n coins
will all be of the same type.
-/

open scoped Finset

namespace Imo2022P1

/-- The two types of coins. -/
inductive Coin : Type where
  | A : Coin
  | B : Coin
deriving DecidableEq

/-- A row of coins. -/
abbrev Row (n : ℕ) : Type := Fin (2 * n) → Coin

/-- The property of a row having `n` of each kind of coin. -/
def Row.valid {n : ℕ} (c : Row n) : Prop := #{i | c i = Coin.A} = n

/-- The first coin in the chain containing coin `k` (zero-based). -/
def Row.chainLeft {n : ℕ} (c : Row n) (k : Fin (2 * n)) : Fin (2 * n) :=
  {j ∈ Finset.Iic k | ∀ i, j ≤ i → i ≤ k → c i = c k}.min' (show Finset.Nonempty _ from ⟨k, by
    simp only [Finset.mem_filter, Finset.mem_Iic, le_refl, true_and]
    rintro i hki hik
    rw [le_antisymm hki hik]⟩)

/-- The last coin in the chain containing coin `k` (zero-based). -/
def Row.chainRight {n : ℕ} (c : Row n) (k : Fin (2 * n)) : Fin (2 * n) :=
  {j ∈ Finset.Ici k | ∀ i, k ≤ i → i ≤ j → c i = c k}.max' (show Finset.Nonempty _ from ⟨k, by
    simp only [Finset.mem_filter, Finset.mem_Ici, le_refl, true_and]
    rintro i hki hik
    rw [le_antisymm hki hik]⟩)

/-- Move coins `a` through `b` to the left of the row. -/
def Row.move {n : ℕ} (c : Row n) (a b : Fin (2 * n)) : Row n :=
  fun i ↦ if b < i then c i else c ⟨(((i : ℕ) + (a : ℕ)) % ((b : ℕ) + 1)),
    (Nat.mod_lt _ (by lia)).trans_le (by lia)⟩

/-- The operation moving the chain containing coin `k` (zero-based). -/
def Row.operation {n : ℕ} (k : Fin (2 * n)) (c : Row n) : Row n :=
  c.move (c.chainLeft k) (c.chainRight k)

/-- The operation moving the chain containing coin `k` (one-based). -/
def Row.operationOneBased {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : Row n) :
    Row n :=
  c.operation ⟨k - 1, by lia⟩

/-- The property of a row having leftmost `n` coin with the same type. -/
def Row.leftmostNSame {n : ℕ} (c : Row n) := ∀ j₁ j₂ : Fin (2 * n),
  (j₁ : ℕ) < n → (j₂ : ℕ) < n → c j₁ = c j₂

snip begin

/-! ## Coins and block lists

We describe a row by its *blocks*: `expand x [b₀, b₁, …]` is the row consisting of
`b₀` coins of type `x`, then `b₁` coins of the other type, and so on. -/

def Coin.flip : Coin → Coin
  | A => B
  | B => A

@[simp] lemma Coin.flip_flip (x : Coin) : x.flip.flip = x := by cases x <;> rfl

@[simp] lemma Coin.flip_ne (x : Coin) : x.flip ≠ x := by cases x <;> decide

@[simp] lemma Coin.ne_flip (x : Coin) : x ≠ x.flip := by cases x <;> decide

lemma Coin.eq_flip_of_ne {x y : Coin} (h : x ≠ y) : y = x.flip := by
  cases x <;> cases y <;> simp_all [Coin.flip]

lemma Coin.flip_iterate (x : Coin) (m : ℕ) :
    Coin.flip^[m] x = if Even m then x else x.flip := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, Nat.even_add_one]
    split_ifs <;> simp

/-- The row with blocks of the given lengths, alternating in type, starting with `x`. -/
def expand : Coin → List ℕ → List Coin
  | _, [] => []
  | x, b :: B => List.replicate b x ++ expand x.flip B

lemma length_expand (x : Coin) (B : List ℕ) : (expand x B).length = B.sum := by
  induction B generalizing x with
  | nil => rfl
  | cons b B ih => simp [expand, ih]

lemma expand_append (x : Coin) (L R : List ℕ) :
    expand x (L ++ R) = expand x L ++ expand (Coin.flip^[L.length] x) R := by
  induction L generalizing x with
  | nil => rfl
  | cons b L ih => simp [expand, ih]

lemma head?_expand (x : Coin) {b : ℕ} (B : List ℕ) (hb : 0 < b) :
    (expand x (b :: B)).head? = some x := by
  simp [expand, List.head?_append, List.head?_replicate, hb.ne']

lemma getLast?_expand_concat (x : Coin) (L : List ℕ) {a : ℕ} (ha : 0 < a) :
    (expand x (L ++ [a])).getLast? = some (Coin.flip^[L.length] x) := by
  simp [expand_append, expand, List.getLast?_replicate, ha.ne']

/-- The number of places where two adjacent coins differ: one less than the
number of blocks. -/
def bd : List Coin → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + bd (b :: l)
  | _ => 0

lemma bd_append : ∀ u v : List Coin, bd (u ++ v) =
    bd u + bd v + if (∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a = b) then 0 else 1
  | [], v => by simp [bd]
  | [a], v => by cases v <;> simp [bd, Nat.add_comm]
  | a :: a' :: u, v => by
    have := bd_append (a' :: u) v
    simp only [List.cons_append, bd, List.getLast?_cons_cons] at this ⊢
    lia

lemma bd_replicate (m : ℕ) (y : Coin) : bd (List.replicate m y) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => cases m <;> simp_all [List.replicate_succ, bd]

lemma bd_expand (x : Coin) (B : List ℕ) (hpos : ∀ b ∈ B, 0 < b) (hB : B ≠ []) :
    bd (expand x B) + 1 = B.length := by
  induction B generalizing x with
  | nil => exact absurd rfl hB
  | cons b B ih =>
    cases B with
    | nil => simp [expand, bd_replicate]
    | cons b' B =>
      have h := ih x.flip (fun a ha => hpos a (by simp_all)) (by simp)
      rw [expand, bd_append, bd_replicate, head?_expand _ _ (hpos b' (by simp)),
        List.getLast?_replicate]
      simp [(hpos b (by simp)).ne'] at h ⊢
      lia

/-- Every row is made of blocks. -/
lemma exists_expand (l : List Coin) :
    ∃ x B, (∀ b ∈ B, 0 < b) ∧ l = expand x B := by
  induction l with
  | nil => exact ⟨.A, [], by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨x, B, hpos, rfl⟩ := ih
    cases B with
    | nil => exact ⟨a, [1], by simp, by simp [expand]⟩
    | cons b B =>
      by_cases hax : a = x
      · exact ⟨x, (b + 1) :: B, by simp_all, by simp [expand, List.replicate_succ, hax]⟩
      · obtain rfl := Coin.eq_flip_of_ne hax
        exact ⟨a, 1 :: b :: B, by simp_all, by simp [expand]⟩

/-- Every position lies in some block. -/
lemma exists_block (B : List ℕ) (p : ℕ) (hp : p < B.sum) :
    ∃ L b R, B = L ++ b :: R ∧ L.sum ≤ p ∧ p < L.sum + b := by
  induction B generalizing p with
  | nil => simp at hp
  | cons b B ih =>
    by_cases hpb : p < b
    · exact ⟨[], b, B, rfl, by simp, by simpa⟩
    · obtain ⟨L, b', R, rfl, h1, h2⟩ := ih (p - b) (by simp at hp; lia)
      exact ⟨b :: L, b', R, rfl, by simp; lia, by simp; lia⟩

/-! ## The operation in terms of lists -/

variable {n : ℕ}

lemma getElem?_of_ofFn_eq {c : Row n} {l : List Coin} (h : List.ofFn c = l) (i : Fin (2 * n)) :
    l[(i : ℕ)]? = some (c i) := by
  subst h; simp

/-- If coin `k` lies in a chain of `m` coins of type `y` that is preceded by the
coins `u` and followed by the coins `v`, then the operation produces the row
consisting of the chain, then `u`, then `v`. -/
theorem ofFn_operation (c : Row n) (k : Fin (2 * n)) (u v : List Coin) (m : ℕ) (y : Coin)
    (h : List.ofFn c = u ++ (List.replicate m y ++ v))
    (hk1 : u.length ≤ k) (hk2 : (k : ℕ) < u.length + m)
    (hu : ∀ z ∈ u.getLast?, z ≠ y) (hv : ∀ z ∈ v.head?, z ≠ y) :
    List.ofFn (c.operation k) = List.replicate m y ++ (u ++ v) := by
  have hlen : u.length + (m + v.length) = 2 * n := by simpa using (congrArg List.length h).symm
  have hget := getElem?_of_ofFn_eq h
  have F1 : ∀ i : Fin (2 * n), u.length ≤ i → (i : ℕ) < u.length + m → c i = y := by
    intro i h1 h2
    have := hget i
    rw [List.getElem?_append_right h1, List.getElem?_append_left (by simp; lia),
      List.getElem?_replicate_of_lt (by lia)] at this
    exact (Option.some.inj this).symm
  have F2 : ∀ i : Fin (2 * n), (i : ℕ) + 1 = u.length → c i ≠ y := by
    intro i hi
    have := hget i
    rw [List.getElem?_append_left (by lia)] at this
    exact hu _ (by rw [List.getLast?_eq_getElem?, ← hi]; simpa using this)
  have F3 : ∀ i : Fin (2 * n), (i : ℕ) = u.length + m → c i ≠ y := by
    intro i hi
    have := hget i
    rw [List.getElem?_append_right (by lia), List.getElem?_append_right (by simp; lia)] at this
    exact hv _ (by rw [List.head?_eq_getElem?]; simpa [hi] using this)
  have hL : c.chainLeft k = ⟨u.length, by lia⟩ := by
    rw [Row.chainLeft, Finset.min'_eq_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_def]
      exact ⟨hk1, fun i h1 h2 => (F1 i h1 (by lia)).trans (F1 k hk1 hk2).symm⟩
    · simp only [Finset.mem_filter, Finset.mem_Iic] at hj
      by_contra hlt
      rw [Fin.le_def, not_le] at hlt
      have hlt' : (j : ℕ) < u.length := hlt
      exact F2 ⟨u.length - 1, by lia⟩ (by simp only; lia)
        ((hj.2 ⟨u.length - 1, by lia⟩ (Fin.le_def.2 (by simp only; lia))
          (Fin.le_def.2 (by simp only; lia))).trans (F1 k hk1 hk2))
  have hR : c.chainRight k = ⟨u.length + m - 1, by lia⟩ := by
    rw [Row.chainRight, Finset.max'_eq_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ici, Fin.le_def]
      exact ⟨by lia, fun i h1 h2 => (F1 i (by lia) (by lia)).trans (F1 k hk1 hk2).symm⟩
    · simp only [Finset.mem_filter, Finset.mem_Ici] at hj
      by_contra hlt
      rw [Fin.le_def, not_le] at hlt
      have hlt' : u.length + m - 1 < j := hlt
      exact F3 ⟨u.length + m, by lia⟩ rfl
        ((hj.2 ⟨u.length + m, by lia⟩ (Fin.le_def.2 (by simp only; lia))
          (Fin.le_def.2 (by simp only; lia))).trans (F1 k hk1 hk2))
  -- the new row, coin by coin
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * n
  swap
  · rw [List.getElem?_eq_none (by simp; lia), List.getElem?_eq_none (by simp; lia)]
  rw [List.getElem?_ofFn, dite_eq_left hi, Row.operation, hL, hR, Row.move]
  by_cases h1 : u.length + m ≤ i
  · rw [ite_eq_left (by simp [Fin.lt_def]; lia), ← hget ⟨i, hi⟩,
      List.getElem?_append_right (by lia), List.getElem?_append_right (by simp; lia),
      List.getElem?_append_right (by simp; lia), List.getElem?_append_right (by simp; lia)]
    congr 1
    simp
    lia
  rw [ite_eq_right (by simp [Fin.lt_def]; lia)]
  simp only
  by_cases h2 : i < m
  · have e : (i + u.length) % (u.length + m - 1 + 1) = i + u.length :=
      Nat.mod_eq_of_lt (by lia)
    rw [F1 ⟨_, _⟩ (by simp [e]) (by simp [e]; lia),
      List.getElem?_append_left (by simpa using h2), List.getElem?_replicate_of_lt h2]
  · have e : (i + u.length) % (u.length + m - 1 + 1) = i - m := by
      rw [Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]
      lia
    have := hget ⟨(i + u.length) % (u.length + m - 1 + 1), by lia⟩
    rw [← this, List.getElem?_append_left (by simp [e]; lia),
      List.getElem?_append_right (by simp; lia), List.getElem?_append_left (by simp; lia)]
    simp [e]

/-- The operation on a row made of blocks: the block containing coin `κ` moves
to the front. -/
lemma ofFn_operation_expand (c : Row n) (κ : Fin (2 * n)) (x : Coin) (L R : List ℕ) (b : ℕ)
    (hpos : ∀ a ∈ L ++ b :: R, 0 < a) (hrep : List.ofFn c = expand x (L ++ b :: R))
    (h1 : L.sum ≤ κ) (h2 : (κ : ℕ) < L.sum + b) :
    List.ofFn (c.operation κ) = List.replicate b (Coin.flip^[L.length] x) ++
      (expand x L ++ expand (Coin.flip^[L.length + 1] x) R) := by
  refine ofFn_operation c κ _ _ b _
    (by rw [hrep, expand_append]; simp [expand, Function.iterate_succ_apply'])
    (by simpa [length_expand]) (by simpa [length_expand]) ?_ ?_
  · rcases List.eq_nil_or_concat' L with rfl | ⟨L', a, rfl⟩
    · simp [expand]
    · rw [getLast?_expand_concat _ _ (hpos a (by simp))]
      simp [Function.iterate_succ_apply']
  · cases R with
    | nil => simp [expand]
    | cons r R =>
      rw [head?_expand _ _ (hpos r (by simp))]
      simp [Function.iterate_succ_apply']

lemma valid_iff (c : Row n) : c.valid ↔ (List.ofFn c).count Coin.A = n := by
  rw [Row.valid, List.count_ofFn]

lemma valid_operation (κ : Fin (2 * n)) {c : Row n} (hc : c.valid) : (c.operation κ).valid := by
  obtain ⟨x, B, hpos, hrep⟩ := exists_expand (List.ofFn c)
  obtain ⟨L, b, R, rfl, h1, h2⟩ := exists_block B κ (by
    rw [← length_expand x, ← hrep, List.length_ofFn]; exact κ.isLt)
  rw [valid_iff] at hc ⊢
  rw [ofFn_operation_expand c κ x L R b hpos hrep h1 h2]
  rw [hrep, expand_append] at hc
  simp only [expand, List.count_append, Function.iterate_succ_apply'] at hc ⊢
  lia

lemma valid_iterate (κ : Fin (2 * n)) {c : Row n} (hc : c.valid) (i : ℕ) :
    ((Row.operation κ)^[i] c).valid := by
  induction i with
  | zero => exact hc
  | succ i ih => rw [Function.iterate_succ_apply']; exact valid_operation κ ih

lemma leftmostNSame_of_replicate {c : Row n} {m : ℕ} {y : Coin} {v : List Coin}
    (h : List.ofFn c = List.replicate m y ++ v) (hm : n ≤ m) : c.leftmostNSame := by
  have key : ∀ j : Fin (2 * n), (j : ℕ) < n → c j = y := fun j hj => by
    have := getElem?_of_ofFn_eq h j
    rw [List.getElem?_append_left (by simp; lia), List.getElem?_replicate_of_lt (by lia)] at this
    exact (Option.some.inj this).symm
  intro j₁ j₂ h₁ h₂
  rw [key j₁ h₁, key j₂ h₂]

lemma not_leftmostNSame {c : Row n} {a b : ℕ} {x : Coin} {w : List Coin}
    (h : List.ofFn c = List.replicate a x ++ (List.replicate b x.flip ++ w))
    (ha : 0 < a) (han : a < n) (hb : 0 < b) : ¬ c.leftmostNSame := by
  intro hc
  have h0 := getElem?_of_ofFn_eq h ⟨0, by lia⟩
  have h1 := getElem?_of_ofFn_eq h ⟨a, by lia⟩
  rw [List.getElem?_append_left (by simpa using ha), List.getElem?_replicate_of_lt ha] at h0
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hb),
    List.getElem?_replicate_of_lt (by simpa using hb)] at h1
  have := hc ⟨0, by lia⟩ ⟨a, by lia⟩ (by simp; lia) han
  rw [← Option.some.inj h0, ← Option.some.inj h1] at this
  exact x.ne_flip this

/-! ## Rows for which the process fails -/

/-- If `k < n`, the row `Aᵏ Bⁿ Aⁿ⁻ᵏ` never changes. -/
lemma counterexample_small (κ : Fin (2 * n)) (hκ : (κ : ℕ) + 1 < n) :
    ∃ c : Row n, c.valid ∧ ∀ i, ¬ ((Row.operation κ)^[i] c).leftmostNSame := by
  have hlen : (expand .A [κ + 1, n, n - (κ + 1)]).length = 2 * n := by
    simp [length_expand]; lia
  let c : Row n := fun i => (expand .A [κ + 1, n, n - (κ + 1)])[i]
  have hc : List.ofFn c = expand .A [κ + 1, n, n - (κ + 1)] :=
    List.ext_getElem (by simp [hlen]) (by simp [c])
  have hfix : c.operation κ = c := by
    apply List.ofFn_injective
    rw [ofFn_operation_expand c κ .A [] [n, n - (κ + 1)] (κ + 1) (by simp; lia) hc (by simp)
      (by simp), hc]
    simp [expand]
  refine ⟨c, ?_, fun i => ?_⟩
  · rw [valid_iff, hc]
    simp [expand, Coin.flip, List.count_replicate]
    lia
  · rw [Function.iterate_fixed hfix]
    exact not_leftmostNSame (by rw [hc]; simp [expand]; rfl) (Nat.succ_pos _) hκ (by lia)

/-- If `k > ⌈3n/2⌉`, the four blocks of `A⌈ⁿᐟ²⌉ B⌈ⁿᐟ²⌉ A⌊ⁿᐟ²⌋ B⌊ⁿᐟ²⌋` rotate forever. -/
lemma counterexample_large (κ : Fin (2 * n)) (hκ : 3 * n ≤ 2 * κ) :
    ∃ c : Row n, c.valid ∧ ∀ i, ¬ ((Row.operation κ)^[i] c).leftmostNSame := by
  have hlen : (expand .A [(n + 1) / 2, (n + 1) / 2, n / 2, n / 2]).length = 2 * n := by
    simp [length_expand]; lia
  let c : Row n := fun i => (expand .A [(n + 1) / 2, (n + 1) / 2, n / 2, n / 2])[i]
  have hc : List.ofFn c = expand .A [(n + 1) / 2, (n + 1) / 2, n / 2, n / 2] :=
    List.ext_getElem (by simp [hlen]) (by simp [c])
  -- four blocks, each containing the last `2n - κ` coins when placed at the end
  let Inv : Row n → Prop := fun c => ∃ x a b d e, List.ofFn c = expand x [a, b, d, e] ∧
    2 * n ≤ a + κ ∧ 2 * n ≤ b + κ ∧ 2 * n ≤ d + κ ∧ 2 * n ≤ e + κ ∧
    a < n ∧ b < n ∧ d < n ∧ e < n
  have hstep : ∀ c, Inv c → Inv (c.operation κ) := by
    rintro c ⟨x, a, b, d, e, hrep, ha, hb, hd, he, ha', hb', hd', he'⟩
    have hsum : a + (b + (d + e)) = 2 * n := by
      simpa [length_expand] using congrArg List.length hrep.symm
    refine ⟨x.flip, e, a, b, d, ?_, he, ha, hb, hd, he', ha', hb', hd'⟩
    rw [ofFn_operation_expand c κ x [a, b, d] [] e (by simp; lia) hrep (by simp; lia)
      (by simp; lia)]
    simp [expand]
  have hinv : ∀ i, Inv ((Row.operation κ)^[i] c) := fun i => by
    induction i with
    | zero => exact ⟨.A, _, _, _, _, hc, by lia, by lia, by lia, by lia, by lia, by lia, by lia,
        by lia⟩
    | succ i ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  refine ⟨c, ?_, fun i => ?_⟩
  · rw [valid_iff, hc]
    simp [expand, Coin.flip, List.count_replicate]
    lia
  · obtain ⟨x, a, b, d, e, hrep, ha, hb, hd, he, ha', hb', hd', he'⟩ := hinv i
    exact not_leftmostNSame (by rw [hrep]; simp [expand]; rfl) (by lia) ha' (by lia)

/-! ## The process succeeds for `n ≤ k ≤ ⌈3n/2⌉` -/

/-- One step of the process: either we are done, or the number of blocks
decreases, or there is an even number of blocks and the last block moves to the
front. -/
lemma step_cases (κ : Fin (2 * n)) (hκ : n ≤ κ + 1) (c : Row n) (x : Coin) (B : List ℕ)
    (hpos : ∀ b ∈ B, 0 < b) (hrep : List.ofFn c = expand x B) :
    c.leftmostNSame ∨ bd (List.ofFn (c.operation κ)) < bd (List.ofFn c) ∨
      ∃ L b, B = L ++ [b] ∧ Odd L.length ∧ 2 * n ≤ b + κ ∧
        List.ofFn (c.operation κ) = expand x.flip (b :: L) := by
  have hsum : B.sum = 2 * n := by rw [← length_expand x, ← hrep, List.length_ofFn]
  obtain ⟨L, b, R, rfl, h1, h2⟩ := exists_block B κ (by rw [hsum]; exact κ.isLt)
  have hop := ofFn_operation_expand c κ x L R b hpos hrep h1 h2
  have hbd := bd_expand x _ hpos (by simp)
  rw [← hrep] at hbd
  rcases List.eq_nil_or_concat' L with rfl | ⟨L', a, rfl⟩
  · -- the first block: it contains the leftmost `n` coins
    exact .inl (leftmostNSame_of_replicate (by rw [hrep]; rfl) (by simp at h2; lia))
  have hposL : ∀ a' ∈ L' ++ [a], 0 < a' := fun a' ha' => hpos a' (List.mem_append_left _ ha')
  have hbdL := bd_expand x _ hposL (by simp)
  cases R with
  | cons r R =>
    -- a block in the middle: its two neighbours merge
    right; left
    have hbdR := bd_expand (Coin.flip^[L'.length] x) (r :: R)
      (fun a' ha' => hpos a' (List.mem_append_right _ (List.mem_cons_of_mem _ ha'))) (by simp)
    rw [hop, bd_append, bd_replicate, bd_append, getLast?_expand_concat _ _ (hpos a (by simp)),
      head?_expand _ _ (hpos r (by simp))]
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at hbd hbdL hbdR ⊢
    simp only [Function.iterate_succ_apply', Coin.flip_flip, Option.mem_def, Option.some.injEq,
      forall_eq', ite_true]
    split_ifs <;> lia
  | nil =>
    have hb : 2 * n ≤ b + κ := by simp at hsum h1; lia
    rw [Coin.flip_iterate] at hop
    simp only [expand, List.append_nil] at hop
    by_cases hL : Even (L' ++ [a]).length
    · -- the last block, of the same type as the first: they merge
      right; left
      obtain ⟨l₀, L'', hL''⟩ : ∃ l₀ L'', L' ++ [a] = l₀ :: L'' := by
        cases L' <;> simp
      have hcond : ∀ z ∈ (List.replicate b x).getLast?, ∀ w ∈ some x, z = w := by
        intro z hz w hw
        rw [List.getLast?_replicate] at hz
        split_ifs at hz <;> simp_all
      rw [hop, ite_eq_left hL, bd_append, bd_replicate, hL'',
        head?_expand _ _ (hposL l₀ (by simp [hL''])), ← hL'', ite_eq_left hcond]
      simp only [List.length_append, List.length_cons, List.length_nil] at hbd hbdL
      lia
    · exact .inr (.inr ⟨_, b, rfl, Nat.not_even_iff_odd.1 hL, hb, by rw [hop, ite_eq_right hL]; simp [expand]⟩)

/-- If some block is too short to contain coin `κ` when it is the last block, then
the blocks to its right can only move to the front one after another, so
eventually something else happens. -/
lemma exists_progress (κ : Fin (2 * n)) (hκ : n ≤ κ + 1) (s : ℕ) (hs : s + κ < 2 * n)
    (cs : List ℕ) : ∀ (c : Row n) (x : Coin) (bs : List ℕ), (∀ b ∈ bs ++ s :: cs, 0 < b) →
      List.ofFn c = expand x (bs ++ s :: cs) →
      ∃ i, ((Row.operation κ)^[i] c).leftmostNSame ∨
        bd (List.ofFn ((Row.operation κ)^[i] c)) < bd (List.ofFn c) := by
  induction cs using List.reverseRecOn with
  | nil =>
    intro c x bs hpos hrep
    rcases step_cases κ hκ c x _ hpos hrep with h | h | ⟨L, b, hB, -, hb, -⟩
    · exact ⟨0, .inl h⟩
    · exact ⟨1, .inr h⟩
    · obtain rfl : s = b := by simpa using (List.append_inj' hB rfl).2
      lia
  | append_singleton cs b' ih =>
    intro c x bs hpos hrep
    rcases step_cases κ hκ c x _ hpos hrep with h | h | ⟨L, b, hB, -, hb, hop⟩
    · exact ⟨0, .inl h⟩
    · exact ⟨1, .inr h⟩
    · rw [← List.cons_append, ← List.append_assoc] at hB
      obtain ⟨rfl, hb'⟩ := List.append_inj' hB rfl
      obtain rfl : b' = b := by simpa using hb'
      have hpos' : ∀ a ∈ (b' :: bs) ++ s :: cs, 0 < a := fun a ha => hpos a (by
        simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto)
      obtain ⟨i, hi⟩ := ih (c.operation κ) x.flip (b' :: bs) hpos' (by rw [hop]; simp)
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have e1 := bd_expand x _ hpos (by simp)
      have e2 := bd_expand x.flip _ hpos' (by simp)
      rw [← hrep] at e1
      rw [List.cons_append, ← hop] at e2
      simp only [List.length_append, List.length_cons, List.length_nil] at e1 e2
      rcases hi with hi | hi
      · exact .inl hi
      · exact .inr (by lia)

theorem exists_leftmostNSame (hn : 0 < n) (κ : Fin (2 * n)) (h1 : n ≤ κ + 1)
    (h2 : 2 * κ + 1 ≤ 3 * n) (N : ℕ) : ∀ c : Row n, c.valid → bd (List.ofFn c) = N →
      ∃ i, ((Row.operation κ)^[i] c).leftmostNSame := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c hc hN
  -- it suffices to decrease the number of blocks
  have hdec : (∃ i, ((Row.operation κ)^[i] c).leftmostNSame ∨
      bd (List.ofFn ((Row.operation κ)^[i] c)) < bd (List.ofFn c)) →
      ∃ i, ((Row.operation κ)^[i] c).leftmostNSame := by
    rintro ⟨i, hi | hi⟩
    · exact ⟨i, hi⟩
    · obtain ⟨j, hj⟩ := ih _ (hN ▸ hi) _ (valid_iterate κ hc i) rfl
      exact ⟨j + i, by rwa [Function.iterate_add_apply]⟩
  obtain ⟨x, B, hpos, hrep⟩ := exists_expand (List.ofFn c)
  have hsum : B.sum = 2 * n := by rw [← length_expand x, ← hrep, List.length_ofFn]
  match B, hpos, hrep, hsum with
  | [], _, _, hsum => simp at hsum; lia
  | [a], _, hrep, hsum =>
    exact ⟨0, leftmostNSame_of_replicate (c := c) (by rw [hrep]; rfl) (by simp at hsum; lia)⟩
  | [a, b], _, hrep, hsum =>
    -- two blocks: each consists of all the coins of one type
    refine ⟨0, leftmostNSame_of_replicate (c := c) (by rw [hrep]; rfl) (le_of_eq ?_)⟩
    rw [valid_iff, hrep] at hc
    cases x <;> simp [expand, Coin.flip, List.count_replicate] at hc hsum <;> lia
  | b₁ :: b₂ :: b₃ :: B, hpos, hrep, hsum =>
    apply hdec
    rcases step_cases κ h1 c x _ hpos hrep with h | h | ⟨L, b, hB, hL, -, -⟩
    · exact ⟨0, .inl h⟩
    · exact ⟨1, .inr h⟩
    · -- an even number of blocks, at least four: one of them is short
      obtain ⟨b₄, B, rfl⟩ : ∃ b₄ B', B = b₄ :: B' := by
        cases B with
        | nil =>
          have : L.length = 2 := by simpa using (congrArg List.length hB).symm
          rw [this] at hL
          exact absurd hL (by decide)
        | cons b₄ B => exact ⟨_, _, rfl⟩
      obtain ⟨s, hs, hsκ⟩ : ∃ s ∈ b₁ :: b₂ :: b₃ :: b₄ :: B, s + κ < 2 * n := by
        simp only [List.sum_cons] at hsum
        simp only [List.mem_cons, exists_eq_or_imp]
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        lia
      obtain ⟨bs, cs, hbs⟩ := List.append_of_mem hs
      rw [hbs] at hpos hrep
      exact exists_progress κ h1 s hsκ cs c x bs hpos hrep

snip end

/-- The answer to be determined. -/
determine answer : Set (ℕ × ℕ) := {(n, k) : ℕ × ℕ | 0 < n ∧ n ≤ k ∧ k ≤ 3 * n ⌈/⌉ 2}

problem imo2022_p1 : {(n, k) | ∃ hk1 : 1 ≤ k, ∃ hkn : k ≤ 2 * n, ∀ c : Row n, c.valid →
    ∃ i, ((Row.operationOneBased hk1 hkn)^[i] c).leftmostNSame} =
    answer := by
  ext ⟨n, k⟩
  simp only [answer, Set.mem_ofPred_eq, Nat.ceilDiv_eq_add_pred_div]
  constructor
  · rintro ⟨hk1, hkn, h⟩
    by_contra hcon
    obtain ⟨c, hc, hc'⟩ : ∃ c : Row n, c.valid ∧
        ∀ i, ¬ ((Row.operation ⟨k - 1, by lia⟩)^[i] c).leftmostNSame := by
      by_cases hkn' : k < n
      · exact counterexample_small _ (by simp; lia)
      · exact counterexample_large _ (by simp; lia)
    obtain ⟨i, hi⟩ := h c hc
    exact hc' i hi
  · rintro ⟨hn, hk₁, hk₂⟩
    refine ⟨by lia, by lia, fun c hc => ?_⟩
    exact exists_leftmostNSame hn ⟨k - 1, by lia⟩ (by simp; lia) (by simp; lia) _ c hc rfl

end Imo2022P1
