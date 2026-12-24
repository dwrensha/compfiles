/-
Copyright (c) 2026 Constantin Seebach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantin Seebach
-/

module

public import Mathlib.Tactic

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 1992, Problem 6

For each positive integer $n$, $S(n)$ is defined to be the greatest integer such that, for every positive integer $k \le S(n)$, $n^{2}$ can be written as the sum of $k$ positive squares.

(a) Prove that $S(n) \le n^{2}-14$ for each $n \ge 4$.

(b) Find an integer $n$ such that $S(n)=n^{2}-14$.

(c) Prove that there are infinitely many integers $n$ such that $S(n)=n^{2}-14$.
-/

namespace Imo1992P6

/--
$z$ can be written as the sum of $k$ positive squares.
-/
def is_sum_of_pos_squares (z k : ℕ) : Prop := ∃ s : (Fin k → ℕ), z = ∑ i, (s i)^2 ∧ ∀ i, 0 < s i


/--
Auxiliary definition: S(n) will be defined as the greatest integer of the set S_set(n).
-/
def S_set (n : ℕ+) := { z : ℕ+ | ∀ k, k ≤ z → is_sum_of_pos_squares (n^2) k }

/-!
The definition of $S(n)$ in the problem statement hides a lot of complexity. The following lemmas are needed to write down $S(n)$ in a well-defined way.
-/

lemma S_set_Nonempty (n : ℕ+) : Set.Nonempty (S_set n) := by
  apply Set.nonempty_of_mem (x:=1)
  simp_rw [S_set, is_sum_of_pos_squares]
  intro k kle1
  use λi => n
  simp_all

lemma S_set_bounded (n) : ∀ k ∈ S_set n, k ≤ n^2 := by
  simp_rw [S_set, is_sum_of_pos_squares, Set.mem_ofPred_eq]
  intro k kh
  let kh := kh k
  simp only [le_refl, forall_const] at kh
  let ⟨s,sh1, sh2⟩ := kh
  rw [← PNat.coe_le_coe]
  norm_cast at sh1
  rw [sh1]
  calc
    _ = ∑ i : Fin k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow 2 (s i) (sh2 i)

lemma S_set_Finite (n) : Set.Finite (S_set n) := by
  apply Set.Finite.of_finite_image (f:=Subtype.val)
  · refine Set.finite_iff_bddAbove.mpr ?_
    refine bddAbove_def.mpr ?_
    use n^2
    rintro y ⟨⟨y', ypos⟩, h, rfl⟩
    exact mod_cast S_set_bounded n ⟨y', ypos⟩ h
  · exact Subtype.val_injective.injOn

noncomputable def S (n : ℕ+) := (Set.Finite.exists_maximal (S_set_Finite n) (S_set_Nonempty n)).choose

snip begin

private lemma S_spec (n : ℕ+) :
    Maximal (fun z : ℕ+ => ∀ k, k ≤ z → is_sum_of_pos_squares (n ^ 2) k) (S n) :=
  Exists.choose_spec _

private lemma pnat_sub_val {a b : ℕ+} (h : (b : ℕ) < a) : ((a - b : ℕ+) : ℕ) = (a : ℕ) - b := by
  rw [PNat.sub_coe, ite_eq_left (show b < a from h)]

/-! ### Part (a): `S n ≤ n² - 14` for `n ≥ 4` -/

private theorem imo1992_p6_a : ∀ n ≥ 4, S n ≤ n ^ 2 - 14 := by
  intro n hn
  have hn4 : 4 ≤ (n : ℕ) := hn
  have h14 : 14 < (n : ℕ) ^ 2 := by nlinarith
  have hsub14 : ((n ^ 2 - 14 : ℕ+) : ℕ) = (n : ℕ) ^ 2 - 14 := pnat_sub_val (by simpa using h14)
  have hsub13 : ((n ^ 2 - 13 : ℕ+) : ℕ) = (n : ℕ) ^ 2 - 13 := pnat_sub_val (by simpa using (by omega : 13 < (n : ℕ) ^ 2))
  by_contra! hgt
  -- Since `S n > n² - 14`, `n²` is a sum of `n² - 13` positive squares.
  have h13 : (n ^ 2 - 13 : ℕ+) ≤ S n := by
    rw [← PNat.coe_lt_coe, hsub14] at hgt
    rw [← PNat.coe_le_coe, hsub13]
    omega
  have hsos : is_sum_of_pos_squares (n ^ 2) ((n : ℕ) ^ 2 - 13) := by
    simpa [hsub13] using (S_spec n).prop (n ^ 2 - 13) h13
  obtain ⟨s, hs, hpos⟩ := hsos
  -- Subtract `1` from each square: `∑ ((s i)² - 1) = 13`.
  have hsum13 : ∑ i : Fin ((n : ℕ) ^ 2 - 13), ((s i) ^ 2 - 1) = 13 := by
    have hadd : ∑ i : Fin ((n : ℕ) ^ 2 - 13), ((s i) ^ 2 - 1) + ((n : ℕ) ^ 2 - 13) =
        ∑ i : Fin ((n : ℕ) ^ 2 - 13), (s i) ^ 2 := by
      calc ∑ i, ((s i) ^ 2 - 1) + ((n : ℕ) ^ 2 - 13)
          = ∑ i, ((s i) ^ 2 - 1) + ∑ _i : Fin ((n : ℕ) ^ 2 - 13), 1 := by simp
        _ = ∑ i, (((s i) ^ 2 - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i, (s i) ^ 2 := Finset.sum_congr rfl fun i _ ↦
            Nat.sub_add_cancel (Nat.one_le_pow 2 (s i) (hpos i))
    omega
  -- Each term `(s i)² - 1` is at most `13`, so `s i ∈ {1, 2, 3}` and `(s i)² - 1 ∈ {0, 3, 8}`.
  have hterm (i : Fin ((n : ℕ) ^ 2 - 13)) :
      (s i) ^ 2 - 1 = (if s i = 2 then 3 else 0) + (if s i = 3 then 8 else 0) := by
    have hle : (s i) ^ 2 - 1 ≤ 13 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum13
    have hle' : (s i) ^ 2 ≤ 14 := by omega
    have hlt4 : s i < 4 := by nlinarith
    have hi : 1 ≤ s i := hpos i
    interval_cases s i <;> decide
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib] at hsum13
  simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero] at hsum13
  omega

/-! ### Sum-of-squares building blocks -/

private def complete (n : ℕ+) : Prop := S n = n ^ 2 - 14

private lemma complete_iff_sos (n : ℕ+) (hn : 4 ≤ n) :
    complete n ↔ ∀ k : ℕ+, k ≤ n ^ 2 - 14 → is_sum_of_pos_squares (n ^ 2) k := by
  constructor
  · intro h; rw [← h]; exact (S_spec n).prop
  · intro h
    refine le_antisymm (imo1992_p6_a n hn) ?_
    by_contra! hlt
    exact (S_spec n).not_prop_of_gt hlt h

private lemma sos_const (a c : ℕ) (hc : 0 < c) : is_sum_of_pos_squares (a * c ^ 2) a :=
  ⟨fun _ ↦ c, by simp, fun _ ↦ hc⟩

private lemma sos_mul_const {z k : ℕ} (m : ℕ) (hm : 0 < m)
    (h : is_sum_of_pos_squares z k) : is_sum_of_pos_squares (m ^ 2 * z) k := by
  obtain ⟨s, hs, hp⟩ := h
  refine ⟨fun i ↦ m * s i, ?_, fun i ↦ Nat.mul_pos hm (hp i)⟩
  simp_rw [mul_pow, ← Finset.mul_sum, ← hs]

private lemma sos_add {z₁ z₂ k₁ k₂ : ℕ}
    (h₁ : is_sum_of_pos_squares z₁ k₁) (h₂ : is_sum_of_pos_squares z₂ k₂) :
    is_sum_of_pos_squares (z₁ + z₂) (k₁ + k₂) := by
  obtain ⟨s₁, hs₁, hp₁⟩ := h₁
  obtain ⟨s₂, hs₂, hp₂⟩ := h₂
  refine ⟨Fin.append s₁ s₂, ?_, fun i ↦ ?_⟩
  · rw [hs₁, hs₂, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
      simp [Fin.append_left, Fin.append_right]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa [Fin.append_left] using hp₁ i
    · simpa [Fin.append_right] using hp₂ i

/-- If `z` is a sum of `k` positive squares and `m ≤ k`, then `4 * z` is a sum of `k + 3 * m`
positive squares (split `m` of the terms `(2 * s i)²` into four copies of `(s i)²`). -/
private lemma sos_double_add {z k m : ℕ} (h : is_sum_of_pos_squares z k) (hm : m ≤ k) :
    is_sum_of_pos_squares (4 * z) (k + 3 * m) := by
  induction m generalizing z k with
  | zero => simpa using sos_mul_const 2 (by omega) h
  | succ m ih =>
    obtain ⟨s, hs, hp⟩ := h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hrest : is_sum_of_pos_squares (∑ i : Fin k', (s i.castSucc) ^ 2) k' :=
      ⟨fun i ↦ s i.castSucc, rfl, fun i ↦ hp _⟩
    have hsum := sos_add (ih hrest (by omega)) (sos_const 4 (s (Fin.last k')) (hp _))
    have hz : 4 * z = 4 * (∑ i : Fin k', (s i.castSucc) ^ 2) + 4 * (s (Fin.last k')) ^ 2 := by
      rw [hs, Fin.sum_univ_castSucc, mul_add]
    have hk : k' + 3 * m + 4 = k' + 1 + 3 * (m + 1) := by omega
    rwa [← hz, hk] at hsum

/-- Using only squares of `1, 2, 3`, any `N` can be written as a sum of `k` positive squares
whenever `N ≤ 4 * k` and `k + 14 ≤ N` (since every `d = N - k ≥ 14` has the form `3a + 8b`). -/
private lemma sos_of_ge_quarter {N k : ℕ} (hlo : N ≤ 4 * k) (hhi : k + 14 ≤ N) :
    is_sum_of_pos_squares N k := by
  set d := N - k
  set b := (2 * d) % 3
  set a := (d - 8 * b) / 3
  have hab : 3 * a + 8 * b = d := by omega
  have hle : 4 * a + 9 * b ≤ N := by omega
  have h1 := sos_add (sos_add (sos_const (N - 4 * a - 9 * b) 1 (by omega))
    (sos_const a 2 (by omega))) (sos_const b 3 (by omega))
  have hz : (N - 4 * a - 9 * b) * 1 ^ 2 + a * 2 ^ 2 + b * 3 ^ 2 = N := by omega
  have hk : N - 4 * a - 9 * b + a + b = k := by omega
  rwa [hz, hk] at h1

/-- Repeatedly splitting `4^(m+1) = 4^m + 4^m + 4^m + 4^m` writes `4^m` as `1 + 3 * t`
positive squares for all `t ≤ (4^m - 1) / 3`. -/
private lemma sos_pow_four (m : ℕ) :
    ∀ t ≤ (4 ^ m - 1) / 3, is_sum_of_pos_squares (4 ^ m) (1 + 3 * t) := by
  induction m with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using sos_const 1 1 (by omega)
  | succ m ih =>
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hpow : 4 ^ (m + 1) = 1 * (2 ^ (m + 1)) ^ 2 := by
        rw [one_mul, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hpow]
      exact sos_const 1 (2 ^ (m + 1)) (by positivity)
    · set M := (4 ^ m - 1) / 3
      have hM : 4 * M = (4 ^ (m + 1) - 1) / 3 - 1 := by
        have h3 : 3 ∣ 4 ^ m - 1 := by
          clear ih ht ht0 M
          induction m with
          | zero => simp
          | succ m ihm =>
            obtain ⟨q, hq⟩ := ihm
            have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
            have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
            exact ⟨4 * q + 1, by omega⟩
        have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        obtain ⟨q, hq⟩ := h3
        omega
      set r := t - 1
      have hr : r ≤ 4 * M := by omega
      set t₁ := min r M
      set t₂ := min (r - t₁) M
      set t₃ := min (r - t₁ - t₂) M
      set t₄ := r - t₁ - t₂ - t₃
      have hsum := sos_add (sos_add (ih t₁ (min_le_right _ _)) (ih t₂ (min_le_right _ _)))
        (sos_add (ih t₃ (min_le_right _ _)) (ih t₄ (by omega)))
      have hz : 4 ^ m + 4 ^ m + (4 ^ m + 4 ^ m) = 4 ^ (m + 1) := by ring
      have hk : 1 + 3 * t₁ + (1 + 3 * t₂) + (1 + 3 * t₃ + (1 + 3 * t₄)) = 1 + 3 * t := by omega
      rwa [hz, hk] at hsum

/-! ### Part (b): `S 13 = 13² - 14` -/

private theorem complete_13 : complete 13 := by
  rw [complete_iff_sos 13 (by decide)]
  intro k hk
  have hk_le : (k : ℕ) ≤ 155 := by
    rw [← PNat.coe_le_coe, pnat_sub_val (by decide)] at hk
    simpa using hk
  change is_sum_of_pos_squares 169 (k : ℕ)
  by_cases h43 : 43 ≤ (k : ℕ)
  · exact sos_of_ge_quarter (by omega) (by omega)
  · have h64 (t : ℕ) (ht : t ≤ 21) : is_sum_of_pos_squares 64 (1 + 3 * t) :=
      sos_pow_four 3 t (by omega)
    have hsmall : ∀ c₁ c₂, 0 < c₁ → 0 < c₂ → is_sum_of_pos_squares (c₁ ^ 2 + c₂ ^ 2) 2 :=
      fun c₁ c₂ h₁ h₂ ↦ by simpa using sos_add (sos_const 1 c₁ h₁) (sos_const 1 c₂ h₂)
    by_cases h1 : (k : ℕ) = 1
    · rw [h1]; simpa using sos_const 1 13 (by omega)
    by_cases h2 : (k : ℕ) = 2
    · rw [h2]; simpa using hsmall 5 12 (by omega) (by omega)
    by_cases h3 : (k : ℕ) = 3
    · rw [h3]; simpa using sos_add (hsmall 3 4 (by omega) (by omega)) (sos_const 1 12 (by omega))
    -- For `4 ≤ k ≤ 42`, split by `k % 3` and expand a `64 = 8²` summand via `h64`.
    have h4 : 4 ≤ (k : ℕ) := by have := k.pos; omega
    have hmod : (k : ℕ) % 3 = 0 ∨ (k : ℕ) % 3 = 1 ∨ (k : ℕ) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · -- `169 = (1² + 4² + 4² + 6² + 6²) + 64`, `k = 6 + 3 * t`.
      have hbase : is_sum_of_pos_squares 105 5 := by
        simpa using sos_add (sos_add (sos_const 1 1 (by omega)) (sos_const 2 4 (by omega)))
          (sos_const 2 6 (by omega))
      have h := sos_add hbase (h64 (((k : ℕ) - 6) / 3) (by omega))
      rwa [show 105 + 64 = 169 by decide,
        show 5 + (1 + 3 * (((k : ℕ) - 6) / 3)) = (k : ℕ) by omega] at h
    · -- `169 = (1² + 2² + 10²) + 64`, `k = 4 + 3 * t`.
      have hbase : is_sum_of_pos_squares 105 3 := by
        simpa using sos_add (hsmall 1 2 (by omega) (by omega)) (sos_const 1 10 (by omega))
      have h := sos_add hbase (h64 (((k : ℕ) - 4) / 3) (by omega))
      rwa [show 105 + 64 = 169 by decide,
        show 3 + (1 + 3 * (((k : ℕ) - 4) / 3)) = (k : ℕ) by omega] at h
    · -- `169 = (1² + 2² + 6² + 8²) + 64`, `k = 5 + 3 * t`.
      have hbase : is_sum_of_pos_squares 105 4 := by
        simpa using sos_add (hsmall 1 2 (by omega) (by omega)) (hsmall 6 8 (by omega) (by omega))
      have h := sos_add hbase (h64 (((k : ℕ) - 5) / 3) (by omega))
      rwa [show 105 + 64 = 169 by decide,
        show 4 + (1 + 3 * (((k : ℕ) - 5) / 3)) = (k : ℕ) by omega] at h

/-! ### Part (c): `complete n → complete (2 * n)` for `n ≥ 13` -/

private theorem complete_double (n : ℕ+) (hn : 13 ≤ n) (hcomp : complete n) :
    complete (2 * n) := by
  have hn13 : 13 ≤ (n : ℕ) := hn
  have hn2 : 169 ≤ (n : ℕ) ^ 2 := by nlinarith
  have h4n : 4 ≤ 2 * n := by
    rw [← PNat.coe_le_coe]; simp only [PNat.mul_coe, PNat.val_ofNat]; omega
  rw [complete_iff_sos (2 * n) h4n]
  rw [complete_iff_sos n (by rw [← PNat.coe_le_coe]; exact le_trans (by decide) hn13)] at hcomp
  intro k hk
  have hpow : ((2 * n : ℕ+) : ℕ) ^ 2 = 4 * (n : ℕ) ^ 2 := by
    simp only [PNat.mul_coe, PNat.val_ofNat]; ring
  have hsub2 : (((2 * n) ^ 2 - 14 : ℕ+) : ℕ) = 4 * (n : ℕ) ^ 2 - 14 := by
    rw [pnat_sub_val (by simp only [PNat.pow_coe, hpow, PNat.val_ofNat]; omega)]
    simp only [PNat.pow_coe, hpow, PNat.val_ofNat]
  have hsub1 : ((n ^ 2 - 14 : ℕ+) : ℕ) = (n : ℕ) ^ 2 - 14 :=
    pnat_sub_val (by simp only [PNat.pow_coe, PNat.val_ofNat]; omega)
  have hk_le : (k : ℕ) ≤ 4 * (n : ℕ) ^ 2 - 14 := by
    rw [← PNat.coe_le_coe, hsub2] at hk; exact hk
  rw [hpow]
  by_cases h1 : (k : ℕ) ≤ (n : ℕ) ^ 2 - 14
  · -- Small `k ≤ n² - 14`: scale a `k`-square representation of `n²` by `2`.
    have hk' : k ≤ n ^ 2 - 14 := by rw [← PNat.coe_le_coe, hsub1]; exact h1
    simpa using sos_mul_const 2 (by omega) (hcomp k hk')
  · by_cases h2 : (n : ℕ) ^ 2 ≤ (k : ℕ)
    · -- Large `n² ≤ k ≤ 4n² - 14`: `4n² ≤ 4k`, so `1, 2, 3`-squares suffice.
      exact sos_of_ge_quarter (by omega) (by omega)
    · -- Middle gap `n² - 13 ≤ k < n²`: take `k - 15` squares for `n²` and split 5 of them.
      let b : ℕ+ := ⟨(k : ℕ) - 15, by omega⟩
      have hb_le : b ≤ n ^ 2 - 14 := by
        rw [← PNat.coe_le_coe, hsub1]; simp only [b, PNat.mk_coe]; omega
      have h := sos_double_add (hcomp b hb_le) (m := 5) (by simp only [b, PNat.mk_coe]; omega)
      rwa [show (b : ℕ) + 3 * 5 = (k : ℕ) by simp only [b, PNat.mk_coe]; omega] at h

private lemma complete_add {n : ℕ+} (hn : 13 ≤ n) (hc : complete n) :
    S n + 14 = n ^ 2 := by
  change S n = n ^ 2 - 14 at hc
  rw [hc]
  have h : (13 : ℕ+) ^ 2 ≤ n ^ 2 := by gcongr
  apply PNat.eq
  rw [PNat.add_coe, pnat_sub_val (by exact lt_of_lt_of_le (by decide) h)]
  rw [← PNat.coe_le_coe] at h
  exact Nat.sub_add_cancel (le_trans (by decide) h)

private theorem imo1992_p6_c : {n | S n + 14 = n ^ 2}.Infinite := by
  have hpow : ∀ e : ℕ, complete (2 ^ e * 13) := by
    intro e
    induction e with
    | zero => simpa using complete_13
    | succ e ih =>
      have hge : 13 ≤ (2 ^ e * 13 : ℕ+) := by
        rw [← PNat.coe_le_coe]; simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
        exact Nat.le_mul_of_pos_left 13 (by positivity)
      have heq : (2 ^ (e + 1) * 13 : ℕ+) = 2 * (2 ^ e * 13) := by
        apply PNat.eq; simp [pow_succ]; ring
      rw [heq]
      exact complete_double _ hge ih
  refine Set.infinite_of_forall_exists_gt fun a ↦ ⟨2 ^ (a : ℕ) * 13, complete_add ?_ (hpow a), ?_⟩
  · rw [← PNat.coe_le_coe]
    simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
    exact Nat.le_mul_of_pos_left 13 (by positivity)
  rw [← PNat.coe_lt_coe]
  simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
  have := Nat.lt_two_pow_self (n := (a : ℕ))
  omega

snip end


determine imo1992_p6_b : ℕ+ := 13

problem imo1992_p6 : (∀ n ≥ 4, S n ≤ n^2-14) ∧
    (S imo1992_p6_b + 14 = imo1992_p6_b^2) ∧ ({n | S n + 14 = n^2}.Infinite) := by
  and_intros
  · exact imo1992_p6_a
  · exact complete_add le_rfl complete_13
  · exact imo1992_p6_c


end Imo1992P6
