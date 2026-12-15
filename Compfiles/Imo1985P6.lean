/-
Copyright (c) 2025 Roozbeh Yousefzadeh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roozbeh Yousefzadeh
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra] }

/-!
# International Mathematical Olympiad 1985, Problem 6

For every real number x_1, construct the sequence {x_1,x_2, ...}
by setting x_{n+1} = x_n * (x_n + 1 / n) for each n >= 1.


Prove that there exists exactly one value of x_1 for which
0 < x_n , x_n < x_{n+1}, and x_{n+1} < 1 for every n.
-/

namespace Imo1985P6

snip begin

/-!
### Conceptual overview

For `x ≥ 0` and `n ≥ 1`, each `f n` is continuous and nonnegative, with `f n 0 = 0`,
and whenever `f n x > 0` we have `f n x < f (n + 1) x ↔ 1 - 1 / n < f n x`.

- **Existence**: Let `S = {x ≥ 0 | ∀ n ≥ 1, f n x < 1}` and `a = sSup S`.
  1. Continuity of each `f n` gives `f n a ≤ 1`, and `f n a = 1` is impossible since
     it would force `f (n + 1) a = 1 + 1 / n > 1`. Thus `f n a < 1` for all `n ≥ 1`.
  2. If `f N a ≤ 1 - 1 / N` for some `N ≥ 1`, then
     `f (N + 1) a ≤ f N a ≤ 1 - 1 / N < 1 - 1 / (N + 1)`.
     By continuity of `f 1, …, f (N + 1)`, some `b > a` still satisfies `f k b < 1`
     for `1 ≤ k ≤ N` and `f (N + 1) b < 1 - 1 / (N + 1)`. Once a term is `≤ 1 - 1 / M`,
     all subsequent terms stay `≤ 1 - 1 / M < 1`, so `b ∈ S`, contradicting `a = sSup S`.
  Hence `1 - 1 / n < f n a < 1` for all `n ≥ 1`, which gives `0 < f n a < f (n + 1) a < 1`.

- **Uniqueness**: If `a < b` both satisfy the condition, then `d n := f n b - f n a`
  is positive and satisfies
    `d (n + 1) = d n * (f n b + f n a + 1 / n) ≥ (3 / 2) * d n` for all `n ≥ 2`
  (since `f n a, f n b > 1 - 1 / n`). This gives linear growth
  `(1 + k / 2) * d 2 ≤ d (k + 2)`, contradicting `d (k + 2) < 1` for large `k`.
-/

section

variable {f : ℕ → ℝ → ℝ}
  (h₀ : ∀ x, f 1 x = x)
  (h₁ : ∀ n x, 0 < n → f (n + 1) x = f n x * (f n x + 1 / n))

include h₀ h₁

private lemma f_nonneg {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f n x := by
  induction n, hn using Nat.le_induction with
  | base => rwa [h₀]
  | succ m hm ih => rw [h₁ m x hm]; positivity

private lemma f_zero {n : ℕ} (hn : 0 < n) : f n 0 = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact h₀ 0
  | succ m hm ih => rw [h₁ m 0 hm, ih, zero_mul]

private lemma f_continuous {n : ℕ} (hn : 0 < n) : Continuous (f n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : f 1 = id := funext h₀
    rw [this]
    exact continuous_id
  | succ m hm ih =>
    have : f (m + 1) = fun x => f m x * (f m x + 1 / (m : ℝ)) := funext (h₁ m · hm)
    rw [this]
    fun_prop

/-- Once `f M x ≤ 1 - 1 / M` (with `x ≥ 0`), all subsequent terms stay `≤ 1 - 1 / M`. -/
private lemma f_le_one_sub_inv {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x)
    (hMx : f M x ≤ 1 - 1 / (M : ℝ)) :
    ∀ m, M ≤ m → f m x ≤ 1 - 1 / (M : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hMx
  | succ k hk ih =>
    have hk_pos : 0 < k := lt_of_lt_of_le hM hk
    have hfk : 0 ≤ f k x := f_nonneg h₀ h₁ hk_pos hx
    have hinv : (1 : ℝ) / k ≤ 1 / M :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hk)
    rw [h₁ k x hk_pos]
    nlinarith

private lemma exists_good :
    ∃ a, ∀ n, 0 < n → 0 < f n a ∧ f n a < f (n + 1) a ∧ f (n + 1) a < 1 := by
  let S : Set ℝ := {x | 0 ≤ x ∧ ∀ n, 0 < n → f n x < 1}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, fun n hn => by rw [f_zero h₀ h₁ hn]; norm_num⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => le_of_lt (by simpa [h₀] using hx.2 1 one_pos)⟩
  let a : ℝ := sSup S
  have ha_lub : IsLUB S a := isLUB_csSup ⟨0, h0S⟩ hbdd
  have ha0 : 0 ≤ a := ha_lub.1 h0S
  -- Step 1: `f n a ≤ 1` for all `n ≥ 1`, by continuity of `f n`.
  have ha_le : ∀ n, 0 < n → f n a ≤ 1 := by
    intro n hn
    by_contra! hgt
    have hev : ∀ᶠ x in nhds a, 1 < f n x :=
      (f_continuous h₀ h₁ hn).continuousAt.eventually (Ioi_mem_nhds hgt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨x, hxS, hxa, hxle⟩ := ha_lub.exists_between (sub_lt_self a hδ)
    have hdist : dist x a < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    linarith [hball hdist, hxS.2 n hn]
  -- Step 2: `f n a < 1` strictly, since `f n a = 1` implies `f (n + 1) a = 1 + 1 / n > 1`.
  have ha_lt : ∀ n, 0 < n → f n a < 1 := by
    intro n hn
    refine lt_of_le_of_ne (ha_le n hn) fun heq => ?_
    have hnext := ha_le (n + 1) (Nat.succ_pos n)
    rw [h₁ n a hn, heq] at hnext
    have hinv : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  -- Step 3: `1 - 1 / n < f n a` for all `n ≥ 1`; otherwise some `b > a` lies in `S`.
  have ha_gt : ∀ n : ℕ, 0 < n → 1 - 1 / (n : ℝ) < f n a := by
    intro N hN
    by_contra! hle
    have hfa0 : 0 ≤ f N a := f_nonneg h₀ h₁ hN ha0
    have hinv_lt : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < 1 / (N : ℝ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hN) (by exact_mod_cast Nat.lt_succ_self N)
    have hN1 : f (N + 1) a < 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [h₁ N a hN]
      nlinarith
    have hev1 : ∀ᶠ x in nhds a, ∀ k ∈ Finset.Ico 1 (N + 1), f k x < 1 :=
      (Finset.eventually_all (Finset.Ico 1 (N + 1))).mpr fun k hk =>
        (f_continuous h₀ h₁ (Finset.mem_Ico.mp hk).1).continuousAt.eventually
          (Iio_mem_nhds (ha_lt k (Finset.mem_Ico.mp hk).1))
    have hev2 : ∀ᶠ x in nhds a, f (N + 1) x < 1 - 1 / ((N + 1 : ℕ) : ℝ) :=
      (f_continuous h₀ h₁ (Nat.succ_pos N)).continuousAt.eventually (Iio_mem_nhds hN1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
    let b : ℝ := a + δ / 2
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hab : a < b := by dsimp [b]; linarith
    have hdist : dist b a < δ := by
      rw [Real.dist_eq, show b - a = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith
    obtain ⟨hb_init, hb_tail⟩ := hball hdist
    have hbS : b ∈ S := by
      refine ⟨hb0, fun k hk => ?_⟩
      by_cases hlt : k < N + 1
      · exact hb_init k (Finset.mem_Ico.mpr ⟨hk, hlt⟩)
      · have hstay := f_le_one_sub_inv h₀ h₁ (Nat.succ_pos N) hb0 (le_of_lt hb_tail)
          k (by omega)
        have hpos : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hba : b ≤ a := ha_lub.1 hbS
    linarith
  -- Conclude `0 < f n a < f (n + 1) a < 1` for all `n ≥ 1`.
  refine ⟨a, fun n hn => ?_⟩
  have hlow : 1 - 1 / (n : ℝ) < f n a := ha_gt n hn
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast hn
  have hpos : 0 < f n a := by linarith
  refine ⟨hpos, ?_, ha_lt (n + 1) (Nat.succ_pos n)⟩
  rw [h₁ n a hn]
  nlinarith

private lemma lt_not_both_good {a b : ℝ} (hab : a < b)
    (ha : ∀ n, 0 < n → 0 < f n a ∧ f n a < f (n + 1) a ∧ f (n + 1) a < 1)
    (hb : ∀ n, 0 < n → 0 < f n b ∧ f n b < f (n + 1) b ∧ f (n + 1) b < 1) :
    False := by
  let d : ℕ → ℝ := fun n => f n b - f n a
  have hd_step : ∀ n, 0 < n → d (n + 1) = d n * (f n b + f n a + 1 / (n : ℝ)) := by
    intro n hn
    simp only [d, h₁ n a hn, h₁ n b hn]
    ring
  have hd_pos : ∀ n, 0 < n → 0 < d n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp only [d, h₀]; linarith
    | succ m hm ih =>
      rw [hd_step m hm]
      have hma := (ha m hm).1
      have hmb := (hb m hm).1
      have hinv : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      nlinarith
  have hd_grow : ∀ n, 2 ≤ n → (3 / 2 : ℝ) * d n ≤ d (n + 1) := by
    intro n hn
    have hn_pos : 0 < n := by omega
    rw [hd_step n hn_pos]
    have hna : 1 - 1 / (n : ℝ) < f n a := by
      have h1 := (ha n hn_pos).2.1
      rw [h₁ n a hn_pos] at h1
      nlinarith [(ha n hn_pos).1]
    have hnb : 1 - 1 / (n : ℝ) < f n b := by
      have h1 := (hb n hn_pos).2.1
      rw [h₁ n b hn_pos] at h1
      nlinarith [(hb n hn_pos).1]
    have hinv : (1 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by exact_mod_cast hn)
    nlinarith [hd_pos n hn_pos]
  have hd_lin : ∀ k : ℕ, (1 + (k : ℝ) / 2) * d 2 ≤ d (k + 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h32 : (3 / 2 : ℝ) * d (k + 2) ≤ d (k + 1 + 2) := by
        simpa [add_assoc, add_comm 1 2] using hd_grow (k + 2) (by omega)
      have hd2 : 0 < d 2 := hd_pos 2 two_pos
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / d 2)
  have hd2 : 0 < d 2 := hd_pos 2 two_pos
  have hk_mul : 2 < (k : ℝ) * d 2 := (div_lt_iff₀ hd2).mp hk
  have hlow : 1 < d (k + 2) := by nlinarith [hd_lin k]
  have hup : d (k + 2) < 1 := by
    have h1 := (hb (k + 1) (Nat.succ_pos k)).2.2
    have h2 := (ha (k + 2) (Nat.succ_pos _)).1
    dsimp only [d]
    linarith
  linarith

end

snip end

problem imo1985_p6
  (f : ℕ → ℝ → ℝ)
  (h₀ : ∀ x, f 1 x = x)
  (h₁ : ∀ n x, 0 < n → f (n + 1) x = f n x * (f n x + 1 / n)) :
  ∃! a, ∀ n, 0 < n → 0 < f n a ∧ f n a < f (n + 1) a ∧ f (n + 1) a < 1 := by
  obtain ⟨a, ha⟩ := exists_good h₀ h₁
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_not_both_good h₀ h₁ h hb ha
  · exact lt_not_both_good h₀ h₁ h ha hb

end Imo1985P6
