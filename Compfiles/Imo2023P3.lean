/-
Copyright (c) 2023 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 2023, Problem 3

For each integer k ≥ 2, determine all infinite sequences of positive
integers a₁, a₂, ... for which there exists a polynomial P of the form

  P(x) = xᵏ + cₖ₋₁xᵏ⁻¹ + ... + c₁x + c₀,

where c₀, c₁, ..., cₖ₋₁ are non-negative integers, such that

  P(aₙ) = aₙ₊₁aₙ₊₂⋯aₙ₊ₖ

for every integer n ≥ 1.
-/

namespace Imo2023P3

open Polynomial

determine SolutionSet {k : ℕ} (hk : 2 ≤ k) : Set (ℕ+ → ℕ+) :=
  {a | ∃ a₀ d : ℕ, ∀ m : ℕ, (a ⟨m + 1, Nat.succ_pos m⟩).val = a₀ + d * m}

snip begin

/-- The polynomial `P(x) = ∏_{i=1}^{k} (x + i·d)` attached to an arithmetic
progression with common difference `d`. -/
noncomputable def apPoly (k d : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (X + C ((i + 1) * d : ℤ))

lemma apPoly_monic (k d : ℕ) : (apPoly k d).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

lemma apPoly_degree (k d : ℕ) : (apPoly k d).degree = k := by
  rw [degree_eq_natDegree (apPoly_monic k d).ne_zero, apPoly,
    natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp_rw [natDegree_X_add_C]
  simp

lemma coeff_X_add_C_nonneg {c : ℤ} (hc : 0 ≤ c) (j : ℕ) :
    0 ≤ (X + C c : ℤ[X]).coeff j := by
  rw [coeff_add, coeff_X, coeff_C]
  positivity

lemma apPoly_coeff_nonneg_aux (d : ℕ) (s : Finset ℕ) (n : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C ((i + 1) * d : ℤ))).coeff n := by
  induction s using Finset.induction generalizing n with
  | empty => rw [Finset.prod_empty, coeff_one]; positivity
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, coeff_mul]
      exact Finset.sum_nonneg fun ⟨j, l⟩ _ =>
        mul_nonneg (coeff_X_add_C_nonneg (Int.natCast_nonneg _) j) (ih l)

lemma apPoly_coeff_nonneg (k d : ℕ) (n : ℕ) : 0 ≤ (apPoly k d).coeff n :=
  apPoly_coeff_nonneg_aux d _ n

lemma apPoly_eval (k d : ℕ) (x : ℤ) :
    (apPoly k d).eval x = ∏ i ∈ Finset.range k, (x + ((i + 1) * d : ℤ)) := by
  rw [apPoly, eval_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_add, eval_X, eval_C]

/-- Expansion of `P.eval` for a monic `P` of degree `k`. -/
lemma eval_eq {k : ℕ} {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (x : ℤ) :
    P.eval x = x ^ k + ∑ j ∈ Finset.range k, P.coeff j * x ^ j := by
  have hnd : P.natDegree = k := natDegree_eq_of_degree_eq_some hdeg
  conv_lhs => rw [eval_eq_sum_range, hnd]
  rw [Finset.sum_range_succ, ← hnd, ← leadingCoeff, hmon.leadingCoeff, one_mul, add_comm]

/-- `P.eval` is positive at positive integers. -/
lemma eval_pos {k : ℕ} {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {x : ℤ} (hx : 0 < x) :
    0 < P.eval x := by
  rw [eval_eq hmon hdeg x]
  refine add_pos_of_pos_of_nonneg (pow_pos hx k) (Finset.sum_nonneg fun j hj => ?_)
  exact mul_nonneg (hcoef j (Nat.le_of_lt (Finset.mem_range.1 hj))) (pow_nonneg hx.le j)

/-- `P.eval` is strictly increasing on positive integers. -/
lemma eval_strictMono {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {x y : ℤ} (hx : 0 < x) (hxy : x < y) :
    P.eval x < P.eval y := by
  rw [eval_eq hmon hdeg x, eval_eq hmon hdeg y]
  refine add_lt_add_of_lt_of_le (pow_lt_pow_left₀ hxy hx.le (by lia))
    (Finset.sum_le_sum fun j hj => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le j)
    (hcoef j (Nat.le_of_lt (Finset.mem_range.1 hj)))

/-- The key recurrence obtained by dividing two consecutive instances of the
functional equation: `a_{n+k+1}·P(a_n) = a_{n+1}·P(a_{n+1})`. -/
lemma key_recurrence {k : ℕ} {P : Polynomial ℤ} {A : ℕ → ℕ}
    (hA : ∀ m : ℕ, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (m : ℕ) :
    (A (m + 1 + k) : ℤ) * P.eval (A m : ℤ) = (A (m + 1) : ℤ) * P.eval (A (m + 1) : ℤ) := by
  rw [hA m, hA (m + 1)]
  let f : ℕ → ℤ := fun i => (A (m + 1 + i) : ℤ)
  have h1 : (∏ i ∈ Finset.range k, (A (m + 1 + 1 + i) : ℤ)) =
      ∏ i ∈ Finset.range k, f (i + 1) :=
    Finset.prod_congr rfl fun i _ => by simp only [f]; ring_nf
  rw [h1]
  change f k * ∏ i ∈ Finset.range k, f i = f 0 * ∏ i ∈ Finset.range k, f (i + 1)
  rw [mul_comm (f k), ← Finset.prod_range_succ, mul_comm (f 0), ← Finset.prod_range_succ']

/-- The sequence is non-decreasing. Proof: among all descent indices `n`
(with `A (n+1) < A n`), take one with `A (n+1)` minimal; the key recurrence
forces `A (n+1+k) < A (n+1)`, while minimality implies `A (n+1) ≤ A (n+1+d)`
for all `d` by induction. -/
lemma seq_monotone {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {A : ℕ → ℕ} (hA : ∀ m, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (hpos : ∀ m, 0 < A m) : Monotone A := by
  apply monotone_nat_of_le_succ
  by_contra hnot
  push Not at hnot
  let V : Set ℕ := {v | ∃ n, A (n + 1) < A n ∧ A (n + 1) = v}
  have hVne : V.Nonempty := by
    obtain ⟨n, hn⟩ := hnot
    exact ⟨A (n + 1), n, hn, rfl⟩
  obtain ⟨n₀, hn₀, hv₀⟩ := Nat.sInf_mem hVne
  have hmin : ∀ n, A (n + 1) < A n → A (n₀ + 1) ≤ A (n + 1) := fun n hn => by
    rw [hv₀]
    exact Nat.sInf_le ⟨n, hn, rfl⟩
  have hlt_k : A (n₀ + 1 + k) < A (n₀ + 1) := by
    have h1 : P.eval (A (n₀ + 1) : ℤ) < P.eval (A n₀ : ℤ) :=
      eval_strictMono hk hmon hdeg hcoef (by exact_mod_cast hpos (n₀ + 1))
        (by exact_mod_cast hn₀)
    have h2 : (A (n₀ + 1) : ℤ) * P.eval (A (n₀ + 1) : ℤ) <
        (A (n₀ + 1) : ℤ) * P.eval (A n₀ : ℤ) :=
      mul_lt_mul_of_pos_left h1 (by exact_mod_cast hpos (n₀ + 1))
    rw [← key_recurrence hA n₀] at h2
    exact_mod_cast lt_of_mul_lt_mul_right h2
      (eval_pos hmon hdeg hcoef (by exact_mod_cast hpos n₀)).le
  have hge : ∀ d, A (n₀ + 1) ≤ A (n₀ + 1 + d) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
        by_contra h
        push Not at h
        have hdesc : A (n₀ + 1 + d + 1) < A (n₀ + 1 + d) := h.trans_le ih
        exact absurd (hmin _ hdesc) (not_le_of_gt h)
  exact absurd (hge k) (not_le_of_gt hlt_k)

/-- Once `P = apPoly k d` and `A` is an arithmetic progression with common
difference `d` from some index `m₀` onwards, downward induction forces it to be
an arithmetic progression everywhere. -/
lemma ap_of_eventually_ap {k d : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ}
    {A : ℕ → ℕ} (hA : ∀ m, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (hpos : ∀ m, 0 < A m)
    (hP : P = apPoly k d) {m₀ : ℕ} (htail : ∀ n ≥ m₀, A (n + 1) = A n + d) :
    ∃ a₀ d' : ℕ, ∀ m, A m = a₀ + d' * m := by
  have hall : ∀ n, A (n + 1) = A n + d := by
    induction m₀ with
    | zero => exact fun n => htail n (Nat.zero_le n)
    | succ m₀ ih =>
        apply ih
        intro n hn
        rcases eq_or_lt_of_le hn with rfl | hn'
        · have hshift : ∀ i, A (m₀ + 1 + i) = A (m₀ + 1) + i * d := by
            intro i
            induction i with
            | zero => simp
            | succ i ihi =>
                have := htail (m₀ + 1 + i) (by lia)
                rw [← add_assoc, this, ihi]; ring
          have hprod : (∏ i ∈ Finset.range k, (A m₀ + d + i * d : ℕ) : ℤ) =
              ∏ i ∈ Finset.range k, (A (m₀ + 1) + i * d : ℕ) := by
            have h1 := hA m₀
            rw [hP, apPoly_eval] at h1
            push_cast
            calc ∏ i ∈ Finset.range k, ((A m₀ : ℤ) + (d : ℤ) + (i : ℤ) * (d : ℤ))
                = ∏ i ∈ Finset.range k, ((A m₀ : ℤ) + ((i + 1) * d : ℤ)) :=
                  Finset.prod_congr rfl fun i _ => by ring
              _ = ∏ i ∈ Finset.range k, (A (m₀ + 1 + i) : ℤ) := h1
              _ = ∏ i ∈ Finset.range k, ((A (m₀ + 1) : ℤ) + (i : ℤ) * (d : ℤ)) :=
                  Finset.prod_congr rfl fun i _ => by rw [hshift i]; push_cast; rfl
          have hprod_nat : ∏ i ∈ Finset.range k, (A m₀ + d + i * d) =
              ∏ i ∈ Finset.range k, (A (m₀ + 1) + i * d) := by exact_mod_cast hprod
          have hstrict : StrictMonoOn (fun x : ℕ => ∏ i ∈ Finset.range k, (x + i * d))
              (Set.Ioi 0) :=
            fun _ hx _ _ hxy => Finset.prod_lt_prod_of_nonempty₀
              (fun _ _ => Nat.add_pos_left hx _)
              (fun _ _ => Nat.add_lt_add_right hxy _)
              (Finset.nonempty_range_iff.2 (by lia))
          exact (hstrict.injOn (Nat.add_pos_left (hpos m₀) d) (hpos (m₀ + 1)) hprod_nat).symm
        · exact htail n hn'
  refine ⟨A 0, d, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih => rw [hall m, ih]; ring

/-- First two terms of the binomial expansion bound the power below. -/
lemma pow_ge_add_mul (x y n : ℕ) :
    x ^ (n + 1) + (n + 1) * x ^ n * y ≤ (x + y) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have e : (x + y) ^ (n + 2) = (x + y) ^ (n + 1) * (x + y) := by ring
      rw [e]
      calc x ^ (n + 2) + (n + 2) * x ^ (n + 1) * y
          ≤ (x ^ (n + 1) + (n + 1) * x ^ n * y) * (x + y) := by
            have : (x ^ (n + 1) + (n + 1) * x ^ n * y) * (x + y) =
                x ^ (n + 2) + (n + 2) * x ^ (n + 1) * y + (n + 1) * x ^ n * y ^ 2 := by ring
            rw [this]
            exact Nat.le_add_right _ _
        _ ≤ (x + y) ^ (n + 1) * (x + y) := Nat.mul_le_mul_right _ ih

/-- `Csum P k = Σ_{j<k} P.coeff j`, the total mass of the lower coefficients. -/
def Csum (P : Polynomial ℤ) (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, P.coeff j

lemma Csum_nonneg {k : ℕ} {P : Polynomial ℤ} (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n) :
    0 ≤ Csum P k :=
  Finset.sum_nonneg fun j hj => hcoef j (Nat.le_of_lt (Finset.mem_range.1 hj))

/-- Bounded consecutive differences: `A (m+1) ≤ A m + C` where `C = (Csum P k).toNat`. -/
lemma diff_le {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {A : ℕ → ℕ} (hA : ∀ m, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (hpos : ∀ m, 0 < A m) (hmono : Monotone A) (m : ℕ) :
    A (m + 1) ≤ A m + (Csum P k).toNat := by
  set CN := (Csum P k).toNat
  have hC : (CN : ℤ) = Csum P k := Int.toNat_of_nonneg (Csum_nonneg hcoef)
  have h1 : A (m + 1) ^ k ≤ ∏ i ∈ Finset.range k, A (m + 1 + i) := by
    have e : A (m + 1) ^ k = ∏ _i ∈ Finset.range k, A (m + 1) := by simp
    rw [e]
    exact Finset.prod_le_prod (fun i _ => hmono (by lia))
  have hupper : P.eval (A m : ℤ) ≤ (A m : ℤ) ^ k + Csum P k * (A m : ℤ) ^ (k - 1) := by
    rw [eval_eq hmon hdeg (A m : ℤ)]
    apply add_le_add_right
    rw [Csum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hpos m) (Nat.le_pred_of_lt (Finset.mem_range.1 hj)))
      (hcoef j (Nat.le_of_lt (Finset.mem_range.1 hj)))
  have h2 : (A m) ^ k + CN * (A m) ^ (k - 1) ≤ (A m + CN) ^ k := by
    have hpow := pow_ge_add_mul (A m) CN (k - 1)
    rw [Nat.sub_add_cancel (by lia)] at hpow
    calc (A m) ^ k + CN * (A m) ^ (k - 1)
        ≤ (A m) ^ k + k * (A m) ^ (k - 1) * CN := by
          apply Nat.add_le_add_left
          rw [mul_assoc, mul_comm CN]
          exact Nat.le_mul_of_pos_left _ (by lia)
      _ ≤ (A m + CN) ^ k := hpow
  have h3 : ∏ i ∈ Finset.range k, A (m + 1 + i) ≤ (A m + CN) ^ k := by
    have h3z : ((∏ i ∈ Finset.range k, A (m + 1 + i) : ℕ) : ℤ) ≤ (((A m + CN) ^ k : ℕ) : ℤ) := by
      calc ((∏ i ∈ Finset.range k, A (m + 1 + i) : ℕ) : ℤ)
          = P.eval (A m : ℤ) := by push_cast; exact (hA m).symm
        _ ≤ (A m : ℤ) ^ k + Csum P k * (A m : ℤ) ^ (k - 1) := hupper
        _ = (((A m) ^ k + CN * (A m) ^ (k - 1) : ℕ) : ℤ) := by rw [← hC]; push_cast; ring
        _ ≤ (((A m + CN) ^ k : ℕ) : ℤ) := by exact_mod_cast h2
    exact_mod_cast h3z
  exact (Nat.pow_le_pow_iff_left (by lia : k ≠ 0)).mp (h1.trans h3)

/-- The bounded case: a bounded monotone sequence of naturals stabilizes,
forcing `P = X ^ k = apPoly k 0`. -/
lemma backward_bounded {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {A : ℕ → ℕ} (hA : ∀ m, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (hpos : ∀ m, 0 < A m) (hmono : Monotone A)
    {B : ℕ} (hB : ∀ m, A m ≤ B) :
    ∃ a₀ d : ℕ, ∀ m, A m = a₀ + d * m := by
  have hbdd : BddAbove (Set.range A) := ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m⟩
  obtain ⟨N, hNV⟩ := Nat.sSup_mem (Set.range_nonempty A) hbdd
  set V := sSup (Set.range A)
  have hconst : ∀ n ≥ N, A n = V := fun n hn =>
    le_antisymm (le_csSup hbdd ⟨n, rfl⟩) (hNV ▸ hmono hn)
  have hPV : P.eval (V : ℤ) = (V : ℤ) ^ k := by
    have h1 := hA N
    rw [hNV] at h1
    rw [h1, Finset.prod_congr rfl fun i _ => by rw [hconst (N + 1 + i) (by lia)],
      Finset.prod_const, Finset.card_range]
  have hcoef0 : ∀ j < k, P.coeff j = 0 := by
    have hsum : ∑ j ∈ Finset.range k, P.coeff j * (V : ℤ) ^ j = 0 := by
      have := eval_eq hmon hdeg (V : ℤ); linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
      mul_nonneg (hcoef j (Nat.le_of_lt (Finset.mem_range.1 hj))) (pow_nonneg (by positivity) j)]
      at hsum
    intro j hj
    have hVpos : (0 : ℤ) < V := by exact_mod_cast hNV ▸ hpos N
    exact (mul_eq_zero.1 (hsum j (Finset.mem_range.2 hj))).resolve_right (pow_ne_zero j hVpos.ne')
  have hP : P = apPoly k 0 := by
    have hnd : P.natDegree = k := natDegree_eq_of_degree_eq_some hdeg
    have hap0 : apPoly k 0 = X ^ k := by
      simp [apPoly, Finset.prod_const, Finset.card_range]
    rw [hap0]
    ext n
    by_cases hn : n < k
    · rw [hcoef0 n hn, coeff_X_pow, ite_eq_right (by lia)]
    · by_cases hn' : k < n
      · rw [coeff_eq_zero_of_natDegree_lt (by lia), coeff_X_pow, ite_eq_right (by lia)]
      · have hnk : n = k := by lia
        rw [hnk, coeff_X_pow, ite_eq_left rfl, ← hnd]
        exact hmon.leadingCoeff
  exact ap_of_eventually_ap hk hA hpos hP fun n hn => by
    rw [hconst n hn, hconst (n + 1) (by lia), add_zero]

/-- The unbounded case: bounded shifts mean `∏ (X + (A(m+1+i) - A m)) - P`
comes from a finite family of polynomials, so it vanishes identically once
`A m` exceeds all roots of nonzero polynomials in the family. Comparing the
largest root of `P` then forces `A(m+1) - A m` to be constant for `m ≥ N₀`. -/
lemma backward_unbounded {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {A : ℕ → ℕ} (hA : ∀ m, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (hpos : ∀ m, 0 < A m) (hmono : Monotone A)
    (hunb : ∀ B : ℕ, ∃ m, B < A m) :
    ∃ a₀ d : ℕ, ∀ m, A m = a₀ + d * m := by
  set CN := (Csum P k).toNat
  have hshift_le : ∀ m i, A (m + i) ≤ A m + i * CN := by
    intro m i
    induction i with
    | zero => simp
    | succ i ih =>
        calc A (m + (i + 1)) = A ((m + i) + 1) := by ring_nf
          _ ≤ A (m + i) + CN := diff_le hk hmon hdeg hcoef hA hpos hmono (m + i)
          _ ≤ A m + i * CN + CN := Nat.add_le_add_right ih CN
          _ = A m + (i + 1) * CN := by ring
  let Q : (Fin k → Fin (k * CN + 1)) → Polynomial ℤ :=
    fun t => (∏ i : Fin k, (X + C ((t i : ℕ) : ℤ))) - P
  let S : Finset ℤ := Finset.univ.biUnion fun t => (Q t).roots.toFinset
  obtain ⟨N₀, hN₀⟩ := hunb (S.sup Int.toNat)
  have hP_fac : ∀ m ≥ N₀,
      P = ∏ i ∈ Finset.range k, (X + C ((A (m + 1 + i) - A m : ℕ) : ℤ)) := by
    intro m hm
    let t : Fin k → Fin (k * CN + 1) := fun i =>
      ⟨A (m + 1 + i.val) - A m, by
        have h1 := hshift_le m (1 + i.val)
        rw [← add_assoc] at h1
        have h2 : (1 + i.val) * CN ≤ k * CN := Nat.mul_le_mul_right CN (by lia)
        lia⟩
    have heval : (Q t).eval (A m : ℤ) = 0 := by
      rw [eval_sub, eval_prod, sub_eq_zero, hA m, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eval_add, eval_X, eval_C]
      have hle : A m ≤ A (m + 1 + i.val) := hmono (by lia)
      simp only [t]
      omega
    have hQt0 : Q t = 0 := by
      by_contra hne
      have hmem : (A m : ℤ) ∈ S := Finset.mem_biUnion.2
        ⟨t, Finset.mem_univ t, Multiset.mem_toFinset.2 ((mem_roots hne).2 heval)⟩
      have hle : (A m : ℤ) ≤ ((S.sup Int.toNat : ℕ) : ℤ) := by
        have : A m = (A m : ℤ).toNat := rfl
        exact_mod_cast (this ▸ Finset.le_sup (f := Int.toNat) hmem)
      have hlt : S.sup Int.toNat < A m := hN₀.trans_le (hmono hm)
      omega
    have hprod := (sub_eq_zero.1 hQt0).symm
    rw [Fin.prod_univ_eq_prod_range (fun i => X + C ((A (m + 1 + i) - A m : ℕ) : ℤ))] at hprod
    exact hprod
  -- The minimal shift `A(m+1) - A m` is constant for all `m ≥ N₀`, since its
  -- negation is the largest root of `P`.
  have hdiff_le : ∀ m₁ ≥ N₀, ∀ m₂ ≥ N₀, A (m₂ + 1) - A m₂ ≤ A (m₁ + 1) - A m₁ := by
    intro m₁ hm₁ m₂ hm₂
    by_contra hlt
    push Not at hlt
    have hzero : P.eval (-((A (m₁ + 1) - A m₁ : ℕ) : ℤ)) = 0 := by
      rw [hP_fac m₁ hm₁, eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.2 (by lia : 0 < k)) ?_
      simp [eval_add, eval_X]
    have hpos_eval : 0 < P.eval (-((A (m₁ + 1) - A m₁ : ℕ) : ℤ)) := by
      rw [hP_fac m₂ hm₂, eval_prod]
      refine Finset.prod_pos fun i _ => ?_
      rw [eval_add, eval_X, eval_C]
      have : A (m₂ + 1) - A m₂ ≤ A (m₂ + 1 + i) - A m₂ := Nat.sub_le_sub_right (hmono (by lia)) _
      omega
    omega
  set d := A (N₀ + 1) - A N₀
  have htail : ∀ m ≥ N₀, A (m + 1) = A m + d := by
    intro m hm
    have heq : A (m + 1) - A m = d :=
      le_antisymm (hdiff_le N₀ le_rfl m hm) (hdiff_le m hm N₀ le_rfl)
    have hle : A m ≤ A (m + 1) := hmono (by lia)
    omega
  have hP : P = apPoly k d := by
    rw [hP_fac N₀ le_rfl, apPoly]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hshift : ∀ j, A (N₀ + j) = A N₀ + j * d := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [← add_assoc, htail (N₀ + j) (by lia), ih]; ring
    have h1 := hshift (1 + i)
    rw [← add_assoc] at h1
    congr 2
    rw [h1, Nat.add_sub_cancel_left]
    push_cast
    ring
  exact ap_of_eventually_ap hk hA hpos hP htail

/-- The backward direction: any sequence satisfying the functional equation is
an arithmetic progression. -/
lemma backward_main {k : ℕ} (hk : 2 ≤ k) {P : Polynomial ℤ} (hmon : P.Monic)
    (hdeg : P.degree = k) (hcoef : ∀ n, n ≤ k → 0 ≤ P.coeff n)
    {A : ℕ → ℕ} (hA : ∀ m, P.eval (A m : ℤ) = ∏ i ∈ Finset.range k, (A (m + 1 + i) : ℤ))
    (hpos : ∀ m, 0 < A m) :
    ∃ a₀ d : ℕ, ∀ m, A m = a₀ + d * m := by
  have hmono := seq_monotone hk hmon hdeg hcoef hA hpos
  by_cases hbound : ∃ B, ∀ m, A m ≤ B
  · obtain ⟨B, hB⟩ := hbound
    exact backward_bounded hk hmon hdeg hcoef hA hpos hmono hB
  · push Not at hbound
    exact backward_unbounded hk hmon hdeg hcoef hA hpos hmono hbound

lemma pnat_prod_coe {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℤ) = ∏ i ∈ s, ((f i : ℕ+) : ℤ) := by
  norm_cast

snip end

problem imo2023_p3 {k : ℕ} (hk : 2 ≤ k) (a : ℕ+ → ℕ+) :
    a ∈ SolutionSet hk ↔
    (∃ P : Polynomial ℤ, P.Monic ∧ P.degree = k ∧
     (∀ n, n ≤ k → 0 ≤ P.coeff n) ∧
      ∀ n : ℕ+,
        P.eval ((a n) : ℤ) =
        ∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩) := by
  constructor
  · rintro ⟨a₀, d, hd⟩
    refine ⟨apPoly k d, apPoly_monic k d, apPoly_degree k d,
      fun n _ => apPoly_coeff_nonneg k d n, fun n => ?_⟩
    have h2 : ∀ m : ℕ, ((a ⟨m + 1, Nat.succ_pos m⟩ : ℕ+) : ℤ) = (a₀ + d * m : ℕ) :=
      fun m => by exact_mod_cast hd m
    have h3 : ((a n : ℕ+) : ℤ) = (a₀ + d * (n.val - 1) : ℕ) := by
      have h := h2 (n.val - 1)
      rwa [show (⟨n.val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n from
        Subtype.ext (Nat.sub_add_cancel n.pos)] at h
    rw [apPoly_eval, pnat_prod_coe]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h2 (n.val + i), h3]
    push_cast
    rw [Nat.cast_sub n.pos]
    push_cast
    ring
  · rintro ⟨P, hmon, hdeg, hcoef, hP⟩
    have hA : ∀ m : ℕ, P.eval ((a ⟨m + 1, Nat.succ_pos m⟩).val : ℤ) =
        ∏ i ∈ Finset.range k, ((a ⟨m + 1 + i + 1, Nat.succ_pos _⟩).val : ℤ) := fun m => by
      have h := hP ⟨m + 1, Nat.succ_pos m⟩
      rw [pnat_prod_coe] at h
      exact h
    exact backward_main hk hmon hdeg hcoef hA (fun m => (a _).pos)

end Imo2023P3
