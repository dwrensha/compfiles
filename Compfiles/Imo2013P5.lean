/-
Copyright (c) 2021 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra] }

/-!
# International Mathematical Olympiad 2013, Problem 5

Let ℚ>₀ be the set of positive rational numbers. Let f: ℚ>₀ → ℝ be a function satisfying
the conditions

  (1) f(x) * f(y) ≥ f(x * y)
  (2) f(x + y)    ≥ f(x) + f(y)

for all x,y ∈ ℚ>₀. Given that f(a) = a for some rational a > 1, prove that f(x) = x for
all x ∈ ℚ>₀.

-/

namespace Imo2013P5

snip begin

/-
# Solution

The official solution (https://www.imo-official.org/problems/IMO2013SL.pdf) first
shows `f(x) ≥ x` for `x > 1` by comparing `f(x)^n` with `x^n - 1` for all `n`,
then gets `f(x) = x` for `x > 1`, and finally scales to reach all `x > 0`.

We instead go through the upper bound. As in the official solution, `f(n) ≥ n` for
positive integers `n`, `f` is positive, and `f(y) > y - 1` for `y ≥ 1`. Then:

  * `f(a^N) ≤ a^N`, by (1) and `f(a) = a`.
  * `f(x) < x + 1` for all `x > 0`: choose `N` with `a^N > x + 1`; then
    `a^N ≥ f(a^N) ≥ f(x) + f(a^N - x) > f(x) + a^N - x - 1`.
  * `f(x) ≤ x` for all `x > 0`: for every positive integer `k` we have
    `k f(x) ≤ f(k x) < k x + 1`.
  * `f(x) ≥ x`: writing `x = p / q`, we have `p ≤ f(p) ≤ f(x) f(q) ≤ f(x) q`.
-/

lemma f_pos_of_pos {f : ℚ → ℝ} {q : ℚ} (hq : 0 < q)
    (H1 : ∀ x y, 0 < x → 0 < y → f (x * y) ≤ f x * f y)
    (H4 : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ f n) :
    0 < f q := by
  have hfqn := calc f q.num = f (q * q.den) := by rw [← Rat.mul_den_eq_num]
                    _ ≤ f q * f q.den := H1 q q.den hq (Nat.cast_pos.mpr q.pos)

  -- Now we just need to show that `f q.num` and `f q.denom` are positive.
  have num_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hqfn' : (q.num : ℝ) ≤ f q.num := by
    rw [← Int.natAbs_of_nonneg num_pos.le]
    exact H4 q.num.natAbs (Int.natAbs_pos.mpr (ne_of_gt num_pos))

  have f_num_pos : 0 < f q.num :=
    lt_of_lt_of_le (mod_cast num_pos) hqfn'
  have f_den_pos : 0 < f q.den :=
    lt_of_lt_of_le (mod_cast q.pos) (H4 q.den q.pos)
  exact pos_of_mul_pos_left (f_num_pos.trans_le hfqn) f_den_pos.le

lemma fx_gt_xm1 {f : ℚ → ℝ} {x : ℚ} (hx : 1 ≤ x)
    (H1 : ∀ x y, 0 < x → 0 < y → f (x * y) ≤ f x * f y)
    (H2 : ∀ x y, 0 < x → 0 < y → f x + f y ≤ f (x + y))
    (H4 : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ f n) :
    (x - 1 : ℝ) < f x := by
  have hx0 :=
    calc (x - 1 : ℝ)
          < ⌊x⌋₊   := mod_cast Nat.sub_one_lt_floor x
        _ ≤ f ⌊x⌋₊ := H4 _ (Nat.floor_pos.2 hx)

  obtain h_eq | h_lt := (Nat.floor_le <| zero_le_one.trans hx).eq_or_lt
  · rwa [h_eq] at hx0
  calc (x - 1 : ℝ) < f ⌊x⌋₊ := hx0
    _ < f (x - ⌊x⌋₊) + f ⌊x⌋₊ := lt_add_of_pos_left _ (f_pos_of_pos (sub_pos.mpr h_lt) H1 H4)
    _ ≤ f (x - ⌊x⌋₊ + ⌊x⌋₊)   := H2 _ _ (sub_pos.mpr h_lt) (Nat.cast_pos.2 (Nat.floor_pos.2 hx))
    _ = f x                   := by rw [sub_add_cancel]


snip end

problem imo2013_p5
    (f : ℚ → ℝ)
    (H1 : ∀ x y, 0 < x → 0 < y → f (x * y) ≤ f x * f y)
    (H2 : ∀ x y, 0 < x → 0 < y → f x + f y ≤ f (x + y))
    (H_fixed_point : ∃ a, 1 < a ∧ f a = a) :
    ∀ x, 0 < x → f x = x := by
  obtain ⟨a, ha1, hae⟩ := H_fixed_point
  have H3 : ∀ x : ℚ, 0 < x → ∀ n : ℕ, 0 < n → ↑n * f x ≤ f (n * x) := by
    intro x hx n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      push_cast
      calc ((n : ℝ) + 1) * f x
          = ↑n * f x + f x   := by ring
        _ ≤ f (↑n * x) + f x := add_le_add_left ih (f x)
        _ ≤ f (↑n * x + x)   := H2 _ _ (mul_pos (Nat.cast_pos.mpr hn) hx) hx
        _ = f ((↑n + 1) * x) := by ring_nf

  have H4 : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ f n := by
    intro n hn
    have hf1 : 1 ≤ f 1 := by
      have h := H1 a 1 (zero_lt_one.trans ha1) zero_lt_one
      rw [mul_one, hae] at h
      exact (le_mul_iff_one_le_right (by positivity)).mp h

    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
         _ ≤ (n : ℝ) * f 1     := by gcongr
         _ ≤ f (n * 1)         := H3 1 zero_lt_one n hn
         _ = f n               := by rw [mul_one]

  have ha0 : 0 < a := zero_lt_one.trans ha1

  have H5 : ∀ n : ℕ, 0 < n → f (a ^ n) ≤ (a : ℝ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hae]
    | succ n hn ih =>
      rw [pow_succ, pow_succ]
      calc f (a ^ n * a)
          ≤ f (a ^ n) * f a := H1 _ _ (pow_pos ha0 n) ha0
        _ = f (a ^ n) * a   := by rw [hae]
        _ ≤ (a : ℝ) ^ n * a := mul_le_mul_of_nonneg_right ih (mod_cast ha0.le)

  have H6 : ∀ x : ℚ, 0 < x → f x < x + 1 := by
    intro x hx
    -- Choose N such that x + 1 < a^N.
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (x + 1) ha1
    have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hN; linarith)
    have h1 : 1 ≤ a ^ N - x := by linarith
    have h2 : ((a ^ N - x : ℚ) : ℝ) - 1 < f (a ^ N - x) := fx_gt_xm1 h1 H1 H2 H4
    have h3 : f x + f (a ^ N - x) ≤ f (a ^ N) := by
      have h := H2 x (a ^ N - x) hx (by linarith)
      rwa [add_sub_cancel] at h
    have h4 := H5 N hN0
    push_cast at h2
    linarith

  have H7 : ∀ x : ℚ, 0 < x → f x ≤ x := by
    intro x hx
    by_contra! h
    have hd : 0 < f x - x := sub_pos.mpr h
    -- Choose k such that 1 < k * (f x - x).
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (f x - x))
    have hk0 : 0 < k := Nat.cast_pos.mp ((one_div_pos.mpr hd).trans hk)
    rw [div_lt_iff₀ hd] at hk
    have h2 := H3 x hx k hk0
    have h3 := H6 (k * x) (mul_pos (Nat.cast_pos.mpr hk0) hx)
    push_cast at h3
    linarith

  intro x hx
  refine le_antisymm (H7 x hx) ?_
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have h1 : (x.num : ℝ) ≤ f x.num := by
    rw [← Int.natAbs_of_nonneg hnum.le]
    exact H4 x.num.natAbs (Int.natAbs_pos.mpr hnum.ne')
  have h2 : f x.num ≤ f x * f x.den := by
    have h := H1 x x.den hx (Nat.cast_pos.mpr x.pos)
    rwa [Rat.mul_den_eq_num] at h
  have h3 : f x.den ≤ x.den := by simpa using H7 x.den (Nat.cast_pos.mpr x.pos)
  have h4 : f x * f x.den ≤ f x * x.den :=
    mul_le_mul_of_nonneg_left h3 (f_pos_of_pos hx H1 H4).le
  rw [Rat.cast_def x, div_le_iff₀ (mod_cast x.pos)]
  linarith

end Imo2013P5
