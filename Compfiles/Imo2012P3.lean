/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
}

/-!
# International Mathematical Olympiad 2012, Problem 3

The liar's guessing game is a game played between two players A and B. The rules
of the game depend on two fixed positive integers k and n which are known to both
players.

At the start of the game A chooses integers x and N with 1 ≤ x ≤ N. Player A
keeps x secret, and truthfully tells N to player B. Player B now tries to obtain
information about x by asking player A questions as follows: each question consists
of B specifying an arbitrary set S of positive integers (possibly one specified in
some previous question), and asking A whether x belongs to S. Player B may ask as
many questions as he wishes. After each question, player A must immediately answer
it with yes or no, but is allowed to lie as many times as she wants; the only
restriction is that, among any k + 1 consecutive answers, at least one answer must
be truthful.

After B has asked as many questions as he wants, he must specify a set X of at
most n positive integers. If x belongs to X, then B wins; otherwise, he loses.
Prove that:

(a) If n ≥ 2^k, then B can guarantee a win.

(b) For all sufficiently large k, there exists an integer n ≥ (1.99)^k such that
B cannot guarantee a win.
-/

namespace Imo2012P3

/-!
## Game infrastructure

Since `1 ≤ x ≤ N` throughout the game, only the intersection of each question
(and of the final set `X`) with `{1, ..., N}` matters, so we model the candidates
as `Fin N`, questions as `Finset (Fin N)`, and answers as `Bool`
(`true` = "yes", `false` = "no"). Answers are indexed by `ℕ`: the `i`-th answer
is given after player B chooses his `i`-th move based on the previous answers.
-/

/-- A move of player B: either stop and guess a set `X`, or ask whether `x ∈ S`. -/
inductive Move (N : ℕ) where
  | guess : Finset (Fin N) → Move N
  | ask : Finset (Fin N) → Move N

/-- A strategy for player B: from the list of answers so far (in chronological
order), decide the next move. -/
structure Strategy (N : ℕ) where
  move : List Bool → Move N

/-- The answer history after `t` questions, when player A answers according
to `ans`. -/
def hist (ans : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | t + 1 => hist ans t ++ [ans t]

/-- The `i`-th answer is truthful for the secret `x`: it matches the truth value
of `x ∈ S`, where `S` is the question B asked at that point. (If B guessed instead
of asking, the answer is vacuously truthful.) -/
def TruthfulAt {N : ℕ} (σ : Strategy N) (x : Fin N) (ans : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ S : Finset (Fin N), σ.move (hist ans i) = Move.ask S → (x ∈ S ↔ ans i = true)

/-- The play is consistent with the secret `x` up to time `T`: among any `k + 1`
consecutive answers within the first `T`, at least one is truthful. -/
def ConsistentUpTo (k : ℕ) {N : ℕ} (σ : Strategy N) (x : Fin N) (ans : ℕ → Bool)
    (T : ℕ) : Prop :=
  ∀ t : ℕ, t + k + 1 ≤ T → ∃ i : ℕ, t ≤ i ∧ i ≤ t + k ∧ TruthfulAt σ x ans i

/-- Player B's strategy `σ` guarantees a win if
1. against any answer sequence that stays consistent with `x` forever, B eventually
   stops and guesses, and
2. whenever B guesses `X` at time `T` and the answers given so far are consistent
   with `x`, then `x ∈ X` and `X` has at most `n` elements. -/
def GuaranteesWin (k n : ℕ) {N : ℕ} (σ : Strategy N) : Prop :=
  (∀ (x : Fin N) (ans : ℕ → Bool), (∀ T, ConsistentUpTo k σ x ans T) →
    ∃ T X, σ.move (hist ans T) = Move.guess X) ∧
  (∀ (x : Fin N) (ans : ℕ → Bool) (T : ℕ) (X : Finset (Fin N)),
    σ.move (hist ans T) = Move.guess X → ConsistentUpTo k σ x ans T →
    x ∈ X ∧ X.card ≤ n)

/-- Player B can guarantee a win with parameters `k, n` when player A's bound
is `N`. -/
def BobWins (k n N : ℕ) : Prop :=
  ∃ σ : Strategy N, GuaranteesWin k n σ

snip begin

open Finset

variable {k n N : ℕ}

/-!
## Part (a)

Bob repeatedly asks whether the secret is a particular candidate y. After
k + 1 negative answers he can discard y. A positive answer is a lie for
every other candidate, of which there are at least 2^k.

Now ask about half of those candidates and follow the half for which the
answer was a lie. After k such steps, at least one candidate has accumulated
k + 1 consecutive lies. Discard it and start again with a smaller pool.

We build the strategy from the end of the game backwards. The lemma `ask`
joins two winning strategies by putting a single question in front of them.
-/

-- A deadline only applies if Bob asks at least that many questions.
def ByTime (σ : Strategy N) (x : Fin N) (ans : ℕ → Bool) (T r : ℕ) : Prop :=
  r ≤ T → ∃ i < r, TruthfulAt σ x ans i

lemma first_window {σ : Strategy N} {x : Fin N} {ans : ℕ → Bool} {T : ℕ}
    (h : ConsistentUpTo k σ x ans T) : ByTime σ x ans T (k + 1) := by
  intro ht
  obtain ⟨i, _, hi, htruth⟩ := h 0 (by omega)
  exact ⟨i, by omega, htruth⟩

-- The secret is in P. If it is in Q, the first r answers must include a truth.
def CanWin (k n : ℕ) (P Q : Finset (Fin N)) (r : ℕ) : Prop :=
  ∃ σ : Strategy N,
    (∀ ans, ∃ T X, σ.move (hist ans T) = Move.guess X) ∧
    (∀ x ∈ P, ∀ ans T X, σ.move (hist ans T) = Move.guess X →
      ConsistentUpTo k σ x ans T → (x ∈ Q → ByTime σ x ans T r) →
      x ∈ X ∧ X.card ≤ n)

lemma hist_cons (ans : ℕ → Bool) (t : ℕ) :
    hist ans (t + 1) = ans 0 :: hist (fun i ↦ ans (i + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist, ih]; rfl

variable {P Q S B : Finset (Fin N)} {r t : ℕ}

/-- Ask about S. A no shortens the deadline for S by one. A yes is a lie
for every candidate in B, so B either inherits the shortened deadline or
gets a fresh deadline of k from the ordinary window condition. -/
lemma ask (hS : S ⊆ Q) (hd : Disjoint S B) (hB : (B ⊆ Q ∧ t = r) ∨ t = k)
    (hno : CanWin k n P S r) (hyes : CanWin k n P B t) :
    CanWin k n P Q (r + 1) := by
  obtain ⟨no, tn, wn⟩ := hno
  obtain ⟨yes, ty, wy⟩ := hyes
  let next (b : Bool) := if b then yes else no
  let σ : Strategy N := ⟨fun
    | [] => .ask S
    | b :: l => (next b).move l⟩
  refine ⟨σ, ?_, ?_⟩
  · intro ans
    have ht (b) : ∀ a, ∃ T X, (next b).move (hist a T) = Move.guess X := by
      cases b
      · exact tn
      · exact ty
    obtain ⟨T, X, h⟩ := ht (ans 0) (fun i ↦ ans (i + 1))
    exact ⟨T + 1, X, by rw [hist_cons]; exact h⟩
  · intro x hx ans T X hguess hcons hq
    cases T with
    | zero => cases hguess
    | succ T =>
      let a (i : ℕ) := ans (i + 1)
      rw [hist_cons] at hguess
      change (next (ans 0)).move (hist a T) = Move.guess X at hguess
      have shift (i) : TruthfulAt σ x ans (i + 1) → TruthfulAt (next (ans 0)) x a i := by
        unfold TruthfulAt
        rw [hist_cons]
        exact id
      have tail : ConsistentUpTo k (next (ans 0)) x a T := by
        intro j hj
        obtain ⟨i, hi, hi', ht⟩ := hcons (j + 1) (by omega)
        cases i with
        | zero => omega
        | succ i => exact ⟨i, by omega, by omega, shift i ht⟩
      have shorten {d} (h : ByTime σ x ans (T + 1) (d + 1)) (hlie : ¬ (x ∈ S ↔ ans 0 = true)) :
          ByTime (next (ans 0)) x a T d := by
        intro hd
        obtain ⟨i, hi, ht⟩ := h (by omega)
        cases i with
        | zero => exact (hlie (ht S rfl)).elim
        | succ i => exact ⟨i, by omega, shift i ht⟩
      cases hb : ans 0 <;> rw [hb] at hguess tail shorten
      · exact wn x hx a T X hguess tail fun h ↦ shorten (hq (hS h)) (by simp [h])
      · refine wy x hx a T X hguess tail fun h ↦ shorten ?_ (by simp [disjoint_right.mp hd h])
        rcases hB with ⟨hsub, rfl⟩ | rfl
        · exact hq (hsub h)
        · exact first_window hcons

-- A deadline of zero rules out the whole group.
lemma eliminate (h : Q.Nonempty) (hsub : Q ⊆ P)
    (ih : ∀ R ⊂ P, CanWin k n R ∅ 0) : CanWin k n P Q 0 := by
  obtain ⟨σ, ht, hw⟩ := ih _ (sdiff_ssubset hsub h)
  refine ⟨σ, ht, ?_⟩
  intro x hx ans T X hg hc hq
  refine hw x (mem_sdiff.mpr ⟨hx, ?_⟩) ans T X hg hc (by simp)
  intro hxQ
  obtain ⟨i, hi, _⟩ := hq hxQ (Nat.zero_le _)
  omega

lemma win_pool (hn : 2 ^ k ≤ n) (P : Finset (Fin N)) : CanWin k n P ∅ 0 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : P.card ≤ n
    · refine ⟨⟨fun _ ↦ .guess P⟩, fun _ ↦ ⟨0, P, rfl⟩, ?_⟩
      intro x hx ans T X hg _ _
      cases hg
      exact ⟨hx, h⟩
    -- With 2^r candidates on a deadline of r, either answer leaves enough
    -- candidates on a deadline of r-1.
    have halve (r : ℕ) (Q : Finset (Fin N)) (hQ : Q ⊆ P) (hsize : 2 ^ r ≤ Q.card) :
        CanWin k n P Q r := by
      induction r generalizing Q with
      | zero => exact eliminate (card_pos.mp hsize) hQ ih
      | succ r ihr =>
        rw [pow_succ] at hsize
        obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show 2 ^ r ≤ Q.card by omega)
        refine ask hS disjoint_sdiff (.inl ⟨sdiff_subset, rfl⟩)
          (ihr S (hS.trans hQ) hcard.ge) (ihr (Q \ S) (sdiff_subset.trans hQ) ?_)
        rw [card_sdiff_of_subset hS, hcard]
        omega
    -- Ask about a single candidate until a yes starts the halving strategy
    -- on the other candidates, or k+1 no answers rule out the singleton.
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < P.card by omega)
    have hyes := halve k (P \ {y}) sdiff_subset (by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hy), card_singleton]
      omega)
    have probe (r : ℕ) : CanWin k n P {y} r := by
      induction r with
      | zero => exact eliminate (singleton_nonempty _) (singleton_subset_iff.mpr hy) ih
      | succ r ihr => exact ask Subset.rfl disjoint_sdiff (.inr rfl) ihr hyes
    obtain ⟨σ, ht, hw⟩ := probe (k + 1)
    exact ⟨σ, ht, fun x hx ans T X hg hc _ ↦ hw x hx ans T X hg hc fun _ ↦ first_window hc⟩

/-!
## Part (b)

Alice keeps every secret possible. Each candidate starts with weight 1.
A truthful answer resets its weight to 1, and a lie multiplies it by 1.995.
If the current total is W ≤ 200N, the totals for the two possible answers
sum to N + 1.995W ≤ 400N. Alice can thus keep the total at most 200N.
For large k this is less than the weight of even one candidate after k + 1 lies.
-/

structure Weights (N : ℕ) where
  val : Fin N → ℝ
  one_le : ∀ x, 1 ≤ val x
  sum_le : ∑ x, val x ≤ 200 * N

lemma reply (m : Move N) (w : Weights N) :
    ∃ b : Bool, ∃ v : Weights N, ∀ S, m = Move.ask S → ∀ x,
      ¬ (x ∈ S ↔ b = true) → v.val x = 1.995 * w.val x := by
  cases m with
  | guess X => exact ⟨true, w, by simp⟩
  | ask S =>
    let update (b : Bool) (x : Fin N) := if x ∈ S ↔ b = true then (1 : ℝ) else 1.995 * w.val x
    have total : (∑ x, update true x) + (∑ x, update false x) =
        N + 1.995 * ∑ x, w.val x := by
      have pair (x) : update true x + update false x = 1 + 1.995 * w.val x := by
        by_cases hx : x ∈ S <;> simp [update, hx, add_comm]
      rw [← sum_add_distrib]
      simp_rw [pair, sum_add_distrib, ← mul_sum]
      simp
    obtain ⟨b, hb⟩ : ∃ b, ∑ x, update b x ≤ 200 * N := by
      by_contra! h
      linarith [h true, h false, w.sum_le]
    have hmin (x) : 1 ≤ update b x := by
      dsimp [update]
      split
      · exact le_rfl
      · linarith [w.one_le x]
    refine ⟨b, ⟨update b, hmin, hb⟩, ?_⟩
    rintro _ ⟨⟩ x hx
    exact ite_eq_right hx

-- Iterate the reply rule against an arbitrary adaptive strategy.
lemma counterplay (σ : Strategy N) :
    ∃ (ans : ℕ → Bool) (w : ℕ → Weights N), ∀ i x, ¬ TruthfulAt σ x ans i →
      (w (i + 1)).val x = 1.995 * (w i).val x := by
  choose answer next hnext using (reply (N := N))
  let init : Weights N := ⟨fun _ ↦ 1, fun _ ↦ le_rfl, by simp; linarith⟩
  let play : ℕ → List Bool × Weights N := Nat.rec ([], init) fun _ p ↦
    (p.1 ++ [answer (σ.move p.1) p.2], next (σ.move p.1) p.2)
  let ans (i) := answer (σ.move (play i).1) (play i).2
  have history (i) : hist ans i = (play i).1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [hist, ih]
  refine ⟨ans, fun i ↦ (play i).2, ?_⟩
  intro i x h
  unfold TruthfulAt at h
  rw [history] at h
  obtain ⟨S, h⟩ := not_forall.mp h
  obtain ⟨hS, hx⟩ := Classical.not_imp.mp h
  exact hnext _ _ S hS x hx

lemma all_consistent (σ : Strategy N) (hN : 200 * (N : ℝ) < 1.995 ^ (k + 1)) :
    ∃ ans, ∀ x T, ConsistentUpTo k σ x ans T := by
  obtain ⟨ans, w, hlie⟩ := counterplay σ
  refine ⟨ans, ?_⟩
  intro x T t _
  by_contra! h
  -- A run of k+1 lies would give one candidate more than the entire budget.
  have grow (j : ℕ) (hj : j ≤ k + 1) : (1.995 : ℝ) ^ j ≤ (w (t + j)).val x := by
    induction j with
    | zero => simpa using (w t).one_le x
    | succ j ih =>
      rw [pow_succ', ← Nat.add_assoc, hlie (t + j) x (h _ (by omega) (by omega))]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
  have single (i) : (w i).val x ≤ ∑ y, (w i).val y :=
    single_le_sum (f := (w i).val) (fun y _ ↦ zero_le_one.trans ((w i).one_le y)) (mem_univ x)
  exact hN.not_ge ((grow (k + 1) le_rfl).trans ((single _).trans (w _).sum_le))

lemma not_bobWins (hN : 200 * ((n + 1 : ℕ) : ℝ) < 1.995 ^ (k + 1)) :
    ¬ BobWins k n (n + 1) := by
  rintro ⟨σ, hterm, hwin⟩
  obtain ⟨ans, hcons⟩ := all_consistent σ hN
  obtain ⟨T, X, hg⟩ := hterm 0 ans (hcons 0)
  have h (x) := hwin x ans T X hg (hcons x T)
  have hsub : univ ⊆ X := fun x _ ↦ (h x).1
  have := (card_le_card hsub).trans (h 0).2
  simp at this

snip end

problem imo2012_p3_part_a {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) (N : ℕ) :
    BobWins k n N := by
  have _ := hk  -- The strategy also works for k = 0.
  obtain ⟨σ, ht, hw⟩ := win_pool hn (univ : Finset (Fin N))
  exact ⟨σ, fun _ ans _ ↦ ht ans,
    fun x ans T X hg hc ↦ hw x (mem_univ x) ans T X hg hc (by simp)⟩

problem imo2012_p3_part_b :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n : ℕ, (1.99 : ℝ) ^ k ≤ (n : ℝ) ∧
      ¬ BobWins k n (n + 1) := by
  -- For n = ⌈1.99^k⌉, we have n + 1 ≤ 3 · 1.99^k. A factor of 600 suffices.
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 1.995 / 1.99 by norm_num)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop 600)
  refine ⟨k₀, fun k hk ↦ ⟨⌈(1.99 : ℝ) ^ k⌉₊, Nat.le_ceil _, not_bobWins ?_⟩⟩
  have h := hk₀ k hk
  rw [div_pow, lt_div_iff₀ (by positivity)] at h
  have h1 : (1 : ℝ) ≤ 1.99 ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]

end Imo2012P3
