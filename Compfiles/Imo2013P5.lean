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

By (1), `a = f(a) ≤ a f(1)`, so `f(1) ≥ 1`. By (2), `k f(x) ≤ f(k x)` for every
positive integer `k`. In particular, `f` is positive on the positive integers.
For positive integers `p, q`, we have `0 < f(p) ≤ f(p/q) f(q)`, so `f` is positive
on all positive rationals. Thus (2) makes `f` strictly increasing.

Repeated use of (1) gives `f(a^n) ≤ a^n` for positive integers `n`.
If `x < f(x)`, the interval from `a^n / f(x)` to `a^n / x` eventually has length
greater than one since `a > 1`. An integer `k` inside it gives the contradiction

  `a^n < k f(x) ≤ f(k x) < f(a^n) ≤ a^n`.

Thus `f(x) ≤ x`. Applying this to `1/x` gives `1 ≤ f(1) ≤ f(x) f(1/x) ≤ f(x)/x`.
-/

private lemma exists_mul_lt_pow_lt_mul {a x y : ℝ} (ha : 1 < a) (hx : 0 < x) (hxy : x < y) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ k * x < a ^ n ∧ a ^ n < k * y := by
  have hy := hx.trans hxy
  have hgap : 0 < x⁻¹ - y⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hy hx).mpr hxy)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 (x⁻¹ - y⁻¹)⁻¹) ha
  obtain ⟨hn1, h⟩ := max_lt_iff.mp hn
  have hwidth : 1 < a ^ n / x - a ^ n / y := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
    exact (inv_lt_iff_one_lt_mul₀ hgap).mp h
  refine ⟨n, ⌊a ^ n / y⌋₊ + 1, ?_, Nat.succ_pos _, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun e ↦ by simp [e] at hn1
  · rw [← lt_div_iff₀ hx, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left (Nat.floor_le (by positivity)) 1).trans_lt
      (lt_sub_iff_add_lt'.mp hwidth)
  · rw [← div_lt_iff₀ hy, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _

snip end

problem imo2013_p5
    (f : ℚ → ℝ)
    (H1 : ∀ x y, 0 < x → 0 < y → f (x * y) ≤ f x * f y)
    (H2 : ∀ x y, 0 < x → 0 < y → f x + f y ≤ f (x + y))
    (H_fixed_point : ∃ a, 1 < a ∧ f a = a) :
    ∀ x, 0 < x → f x = x := by
  obtain ⟨a, ha1, hae⟩ := H_fixed_point
  have ha : 0 < a := zero_lt_one.trans ha1
  have hf1 : 1 ≤ f 1 := by
    have h := H1 a 1 ha zero_lt_one
    rw [mul_one, hae] at h
    exact (le_mul_iff_one_le_right (Rat.cast_pos.mpr ha)).mp h

  have multiples (x : ℚ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
      k * f x ≤ f (k * x) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      simp only [Nat.cast_add, Nat.cast_one, add_one_mul]
      exact (add_le_add_left ih _).trans (H2 _ _ (by positivity) hx)

  have nat_pos (k : ℕ) (hk : 0 < k) : 0 < f k := by
    have h := multiples 1 zero_lt_one k hk
    rw [mul_one] at h
    exact (mul_pos (Nat.cast_pos.mpr hk) (zero_lt_one.trans_le hf1)).trans_le h

  have pos (x : ℚ) (hx : 0 < x) : 0 < f x := by
    have h := H1 x x.den hx (Nat.cast_pos.mpr x.pos)
    have hn := Rat.num_pos.mpr hx
    rw [Rat.mul_den_eq_num, ← Int.natAbs_of_nonneg hn.le, Int.cast_natCast] at h
    exact pos_of_mul_pos_left ((nat_pos _ (Int.natAbs_pos.mpr hn.ne')).trans_le h)
      (nat_pos _ x.pos).le

  have mono (x y : ℚ) (hx : 0 < x) (hxy : x < y) : f x < f y := by
    have h := H2 x (y - x) hx (sub_pos.mpr hxy)
    rw [add_sub_cancel] at h
    exact (lt_add_of_pos_right _ (pos _ (sub_pos.mpr hxy))).trans_le h

  have powers (n : ℕ) (hn : 0 < n) : f (a ^ n) ≤ (a : ℝ) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => simp [hae]
    | succ n hn ih =>
      rw [pow_succ, pow_succ]
      exact (H1 _ _ (pow_pos ha n) ha).trans (by rw [hae]; gcongr)

  have upper (x : ℚ) (hx : 0 < x) : f x ≤ x := by
    by_contra! h
    obtain ⟨n, k, hn, hk, hlt, hgt⟩ :=
      exists_mul_lt_pow_lt_mul (a := a) (by exact_mod_cast ha1) (Rat.cast_pos.mpr hx) h
    exact lt_irrefl _ <| calc
      (a : ℝ) ^ n < k * f x := hgt
      _ ≤ f (k * x) := multiples x hx k hk
      _ < f (a ^ n) := mono _ _ (by positivity) (by exact_mod_cast hlt)
      _ ≤ (a : ℝ) ^ n := powers n hn

  intro x hx
  refine le_antisymm (upper x hx) ((one_le_div (Rat.cast_pos.mpr hx)).mp ?_)
  calc
    (1 : ℝ) ≤ f 1 := hf1
    _ = f (x * x⁻¹) := by rw [mul_inv_cancel₀ hx.ne']
    _ ≤ f x * f x⁻¹ := H1 _ _ hx (inv_pos.mpr hx)
    _ ≤ f x * ↑(x⁻¹) := mul_le_mul_of_nonneg_left (upper _ (inv_pos.mpr hx)) (pos x hx).le
    _ = f x / x := by rw [Rat.cast_inv, div_eq_mul_inv]

end Imo2013P5
