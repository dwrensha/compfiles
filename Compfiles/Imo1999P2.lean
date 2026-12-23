/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude (Fable 5, via Claude Code)
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra, .Inequality] }

/-!
# International Mathematical Olympiad 1999, Problem 2

Let n ≥ 2 be a fixed integer.

(a) Find the least constant C such that

  ∑_{i < j} xᵢxⱼ(xᵢ² + xⱼ²) ≤ C (∑ i, xᵢ)⁴

for all non-negative real numbers x₁, ..., xₙ.

(b) For this constant C, determine when equality holds.
-/

namespace Imo1999P2

noncomputable determine C : ℝ := 1 / 8

determine equality_set (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0}

snip begin

/-- Expansion: (∑ x)² = ∑ x² + 2·∑_{i<j} xᵢxⱼ. -/
lemma sq_sum_eq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i) ^ 2 = (∑ i, (x i) ^ 2) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j := by
  -- The lower triangle sums to the same value as the upper triangle.
  have transpose :
      ∑ i, ∑ j ∈ Finset.Iio i, x i * x j = ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hp
      simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] using hp
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] using hp
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; exact mul_comm _ _
  have expand : (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
    rw [sq, Finset.sum_mul_sum]
  have split : ∀ i : Fin n, (∑ j, x i * x j)
      = x i * x i + ((∑ j ∈ Finset.Iio i, x i * x j)
        + ∑ j ∈ Finset.Ioi i, x i * x j) := by
    intro i
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun j hj hj' =>
        absurd ((Finset.mem_Iio.mp hj).trans (Finset.mem_Ioi.mp hj')) (lt_irrefl j)
    have hnm : i ∉ Finset.Iio i ∪ Finset.Ioi i := by
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, lt_self_iff_false,
        or_self, not_false_eq_true]
    have hu : (Finset.univ : Finset (Fin n)) = insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [hu, Finset.sum_insert hnm, Finset.sum_union hdisj]
  calc (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := expand
    _ = ∑ i, (x i * x i + ((∑ j ∈ Finset.Iio i, x i * x j)
          + ∑ j ∈ Finset.Ioi i, x i * x j)) :=
        Finset.sum_congr rfl fun i _ => split i
    _ = (∑ i, x i * x i) + ((∑ i, ∑ j ∈ Finset.Iio i, x i * x j)
          + ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i, (x i) ^ 2) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j := by
        rw [transpose]
        have hsq : ∑ i, x i * x i = ∑ i, (x i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => (pow_two (x i)).symm
        rw [hsq]; ring

/-- Pointwise bound: each term xᵢxⱼ(xᵢ²+xⱼ²) is at most xᵢxⱼ·(∑ x²). -/
lemma term_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {i j : Fin n} (hij : i ≠ j) :
    x i * x j * ((x i) ^ 2 + (x j) ^ 2) ≤ x i * x j * ∑ k, (x k) ^ 2 := by
  have hsub : (x i) ^ 2 + (x j) ^ 2 ≤ ∑ k, (x k) ^ 2 := by
    rw [← Finset.sum_pair (f := fun k => (x k) ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => sq_nonneg _
  exact mul_le_mul_of_nonneg_left hsub (mul_nonneg (hx i) (hx j))

lemma sum_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ∑ k, (x k) ^ 2 :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ hj =>
    term_le hx (Finset.mem_Ioi.mp hj).ne

lemma sum_mul_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ∑ k, (x k) ^ 2 =
      (∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) * ∑ k, (x k) ^ 2 := by
  simp_rw [Finset.sum_mul]

lemma sum_pow_four_eq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i) ^ 4 =
      ((∑ i, (x i) ^ 2) + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j) ^ 2 := by
  rw [← sq_sum_eq, ← pow_mul]

/-- A sum over a family supported on two indices. -/
lemma sum_eq_pair {n : ℕ} {g : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → g k = 0) : ∑ k, g k = g i + g j :=
  Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) hij
    fun k _ hk => h k hk.1 hk.2

lemma mem_equality_set_of_eq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) =
      1 / 8 * (∑ i, x i) ^ 4) :
    x ∈ equality_set n := by
  have hle := sum_le hx
  have hmul := sum_mul_eq x
  have hsq := sq_sum_eq x
  rw [sum_pow_four_eq] at h
  set A := ∑ k, (x k) ^ 2 with hA
  set P := ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j with hP
  -- Both inequalities used in the bound must be tight.
  have hAP : A = 2 * P := by
    have : (A - 2 * P) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff two_ne_zero |>.mp this]
  have htight : ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) =
      ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * A := by
    rw [h, hmul, hAP]; ring
  have hterm : ∀ i j, i < j → x i * x j * ((x i) ^ 2 + (x j) ^ 2) = x i * x j * A := by
    intro i j hij
    have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j hj =>
      term_le hx (Finset.mem_Ioi.mp hj).ne).mp htight i (Finset.mem_univ i)
    exact (Finset.sum_eq_sum_iff_of_le fun j hj =>
      term_le hx (Finset.mem_Ioi.mp hj).ne).mp h1 j (Finset.mem_Ioi.mpr hij)
  by_cases hpos : ∃ i j, i < j ∧ x i * x j ≠ 0
  · obtain ⟨i, j, hij, hne⟩ := hpos
    have hAij : (x i) ^ 2 + (x j) ^ 2 = A := mul_left_cancel₀ hne (hterm i j hij)
    have hzero : ∀ k, k ≠ i → k ≠ j → x k = 0 := by
      intro k hki hkj
      have h3 : ∑ l ∈ ({k, i, j} : Finset (Fin n)), (x l) ^ 2 ≤ A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => sq_nonneg _
      rw [Finset.sum_insert (by simp [hki, hkj]), Finset.sum_pair hij.ne] at h3
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _))
    refine ⟨i, j, hij.ne, ?_, hzero⟩
    rw [sum_eq_pair hij.ne hzero] at hsq
    have : (x i - x j) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.mp this]
  · push Not at hpos
    have hP0 : P = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      hpos i j (Finset.mem_Ioi.mp hj)
    have hA0 : ∑ k, (x k) ^ 2 = 0 := by rw [← hA, hAP, hP0, mul_zero]
    have hx0 : ∀ k, x k = 0 := fun k => pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (x k)).mp hA0 k (Finset.mem_univ k))
    refine ⟨⟨0, by lia⟩, ⟨1, by lia⟩, by simp, ?_, fun k _ _ => hx0 k⟩
    rw [hx0, hx0]

lemma eq_of_mem_equality_set {n : ℕ} {x : Fin n → ℝ} (h : x ∈ equality_set n) :
    ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) =
      1 / 8 * (∑ i, x i) ^ 4 := by
  obtain ⟨i, j, hij, heq, hzero⟩ := h
  have hA : ∑ k, (x k) ^ 2 = 2 * (x j) ^ 2 := by
    rw [sum_eq_pair hij fun k hi hj => by rw [hzero k hi hj]; norm_num, heq]
    ring
  have hterm : ∑ p, ∑ q ∈ Finset.Ioi p, x p * x q * ((x p) ^ 2 + (x q) ^ 2) =
      ∑ p, ∑ q ∈ Finset.Ioi p, x p * x q * ∑ k, (x k) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
    have hval : ∀ k, x k = 0 ∨ x k = x j := by
      intro k
      by_cases hi : k = i
      · exact Or.inr (hi ▸ heq)
      by_cases hj : k = j
      · exact Or.inr (hj ▸ rfl)
      exact Or.inl (hzero k hi hj)
    rcases hval p with hp | hp
    · rw [hp]; ring
    rcases hval q with hq | hq
    · rw [hq]; ring
    rw [hA, hp, hq]; ring
  have hsq := sq_sum_eq x
  rw [sum_eq_pair hij hzero, heq, hA] at hsq
  rw [hterm, sum_mul_eq, sum_eq_pair hij hzero, heq, hA]
  have hP : ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j = (x j) ^ 2 := by linarith
  rw [hP]; ring

snip end

problem imo1999_p2 (n : ℕ) (hn : 2 ≤ n) :
    IsLeast
      {c : ℝ | ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) ≤
          c * (∑ i, x i) ^ 4}
      C ∧
    ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i, ∑ j ∈ Finset.Ioi i, x i * x j * ((x i) ^ 2 + (x j) ^ 2) =
          C * (∑ i, x i) ^ 4 ↔
        x ∈ equality_set n) := by
  refine ⟨?_, fun x hx => ⟨mem_equality_set_of_eq hn hx, eq_of_mem_equality_set⟩⟩
  constructor
  · -- The inequality holds for C = 1/8.
    intro x hx
    have h := sum_le hx
    rw [sum_mul_eq] at h
    show _ ≤ 1 / 8 * (∑ i, x i) ^ 4
    rw [sum_pow_four_eq]
    nlinarith [sq_nonneg ((∑ i, (x i) ^ 2) - 2 * ∑ i, ∑ j ∈ Finset.Ioi i, x i * x j)]
  · -- Any constant in the set is at least 1/8: test x = (1,1,0,...,0).
    rintro c hc
    show (1:ℝ) / 8 ≤ c
    have h0n : 0 < n := lt_of_lt_of_le (by norm_num) hn
    have h1n : 1 < n := lt_of_lt_of_le (by norm_num) hn
    have hlt : (⟨0, h0n⟩ : Fin n) < ⟨1, h1n⟩ := by
      simp [Fin.lt_def]
    have hne : (⟨0, h0n⟩ : Fin n) ≠ ⟨1, h1n⟩ := ne_of_lt hlt
    set i0 : Fin n := ⟨0, h0n⟩
    set i1 : Fin n := ⟨1, h1n⟩
    let y : Fin n → ℝ := fun i => if i = i0 then 1 else if i = i1 then 1 else 0
    have hy0 : ∀ i, 0 ≤ y i := by
      intro i
      positivity
    have hyi0 : y i0 = 1 := by simp only [y, ite_eq_left rfl]
    have hyi1 : y i1 = 1 := by
      simp [y]
    have hyother : ∀ i, i ≠ i0 → i ≠ i1 → y i = 0 := by
      intro i h1 h2
      simp only [y]
      rw [ite_eq_right h1, ite_eq_right h2]
    have hsum : ∑ i, y i = 2 := by
      have h1 : ∑ i ∈ ({i0, i1} : Finset (Fin n)), y i = 2 := by
        rw [Finset.sum_pair hne, hyi0, hyi1]; norm_num
      rw [← h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      push Not at hi
      exact hyother i hi.1 hi.2
    have hlhs : ∑ i, ∑ j ∈ Finset.Ioi i, y i * y j * ((y i) ^ 2 + (y j) ^ 2) = 2 := by
      rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)]
      · have h1mem : i1 ∈ Finset.Ioi i0 := Finset.mem_Ioi.mpr hlt
        rw [Finset.sum_eq_single_of_mem i1 h1mem]
        · rw [hyi0, hyi1]; norm_num
        · intro j hj hji1
          have hji0 : j ≠ i0 := ne_of_gt (Finset.mem_Ioi.mp hj)
          rw [hyother j hji0 hji1]
          ring
      · intro i _ hii0
        refine Finset.sum_eq_zero fun j hj => ?_
        rcases eq_or_ne i i1 with rfl | hii1
        · have hj1 : i1 < j := Finset.mem_Ioi.mp hj
          have hji1 : j ≠ i1 := (ne_of_gt hj1)
          have hji0 : j ≠ i0 := by
            intro h
            rw [h] at hj1
            exact absurd (hlt.trans hj1) (lt_irrefl _)
          rw [hyother j hji0 hji1]
          ring
        · rw [hyother i hii0 hii1]
          ring
    have h2 := hc y hy0
    rw [hsum, hlhs] at h2
    norm_num at h2
    linarith

end Imo1999P2
