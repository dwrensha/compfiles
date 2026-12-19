/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
  solutionImportedFrom := "https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo2024Q3.lean"
}

/-!
# International Mathematical Olympiad 2024, Problem 3

Let a₁, a₂, a₃, ... be an infinite sequence of positive integers,
and let N be a positive integer. Suppose that, for each n > N,
aₙ is equal to the number of times aₙ₋₁ appears in the list
a₁, a₂, ..., aₙ₋₁.

Prove that at least one of the sequences a₁, a₃, a₅, ... and
a₂, a₄, a₆, ... is eventually periodic.
-/

namespace Imo2024P3

open scoped Finset

def Condition (a : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ n, N < n → a n = #{i ∈ Finset.range n | a i = a (n - 1)}

def EventuallyPeriodic (b : ℕ → ℕ) : Prop :=
  ∃ p M, 0 < p ∧ ∀ m, M ≤ m → b (m + p) = b m

snip begin

/-! ### Abstract rank-increment dynamical system -/

/-- Any sequence `s : ℕ → ℕ` in `{1, ..., k}` driven by counters `f : ℕ → ℕ → ℕ` via
`s (m + 1) = #{x ∈ [1, k] | f m (s m) ≤ f m x}` and `f (m + 1) = f m + 1_{s (m + 1)}`
is eventually periodic. -/
private lemma eventually_periodic_of_rank_step {k : ℕ}
    {s : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hs : ∀ m, s m ∈ Finset.Icc 1 k)
    (hstep : ∀ m, s (m + 1) = #{x ∈ Finset.Icc 1 k | f m (s m) ≤ f m x})
    (hf : ∀ m, ∀ x ∈ Finset.Icc 1 k, f (m + 1) x = f m x + if x = s (m + 1) then 1 else 0) :
    EventuallyPeriodic s := by
  have hf_add : ∀ i j, i ≤ j → ∀ x ∈ Finset.Icc 1 k,
      f j x = f i x + #{u ∈ Finset.Ico (i + 1) (j + 1) | s u = x} := by
    intro i j hij x hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
        rw [← add_assoc, hf (i + d) x hx, ih (Nat.le_add_right i d)]
        have hIco : Finset.Ico (i + 1) (i + d + 1 + 1) =
            insert (i + d + 1) (Finset.Ico (i + 1) (i + d + 1)) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.filter_insert]
        by_cases h : x = s (i + d + 1)
        · simp [h, Finset.card_insert_of_notMem, add_assoc]
        · simp [h, Ne.symm h]
  -- Key lemma: if `s i = s j` with `1 ≤ i < j` and `s` is injective on `[i, j)`,
  -- then `s (i - 1)` also appears in `[i, j)`.
  have hpred : ∀ i j, 1 ≤ i → i < j → s i = s j →
      (∀ u ∈ Finset.Ico i j, ∀ v ∈ Finset.Ico i j, s u = s v → u = v) →
      ∃ t ∈ Finset.Ico i j, s (i - 1) = s t := by
    intro i j hi hij hsij hinj
    set i' := i - 1
    set j' := j - 1
    have hi' : i' + 1 = i := by omega
    have hj' : j' + 1 = j := by omega
    have hcard_le_one : ∀ x, #{u ∈ Finset.Ico i j | s u = x} ≤ 1 := fun x =>
      Finset.card_le_one_iff.2 fun {u v} hu hv => by
        simp only [Finset.mem_filter] at hu hv
        exact hinj u hu.1 v hv.1 (hu.2.trans hv.2.symm)
    have hf_le : ∀ x ∈ Finset.Icc 1 k, f i' x ≤ f j' x ∧ f j' x ≤ f i' x + 1 := fun x hx => by
      have h := hf_add i' j' (by omega) x hx
      rw [hi', hj'] at h
      have h1 := hcard_le_one x
      omega
    have hfj' : f j' (s j') = f i' (s j') + 1 := by
      have h := hf_add i' j' (by omega) (s j') (hs j')
      rw [hi', hj'] at h
      have hge : 1 ≤ #{u ∈ Finset.Ico i j | s u = s j'} :=
        Finset.one_le_card.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩⟩
      have hle := hcard_le_one (s j')
      omega
    let I := {x ∈ Finset.Icc 1 k | f i' (s i') ≤ f i' x}
    let J := {x ∈ Finset.Icc 1 k | f j' (s j') ≤ f j' x}
    have hIJcard : #I = #J := by
      change #{x ∈ Finset.Icc 1 k | f i' (s i') ≤ f i' x} =
        #{x ∈ Finset.Icc 1 k | f j' (s j') ≤ f j' x}
      rw [← hstep i', ← hstep j', hi', hj', hsij]
    have hsj'J : s j' ∈ J := Finset.mem_filter.2 ⟨hs j', le_rfl⟩
    have hsi'I : s i' ∈ I := Finset.mem_filter.2 ⟨hs i', le_rfl⟩
    have hsj'I : s j' ∈ I := by
      by_contra hnot
      have hlt : f i' (s j') < f i' (s i') := by
        simp only [I, Finset.mem_filter, hs j', true_and, not_le] at hnot
        exact hnot
      have hsub : I ⊆ J := fun x hx => by
        simp only [I, J, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, by have := (hf_le x hx.1).1; omega⟩
      have hEq : I = J := Finset.eq_of_subset_of_card_le hsub hIJcard.symm.le
      exact hnot (hEq ▸ hsj'J)
    have hsub : J ⊆ I := fun x hx => by
      simp only [I, J, Finset.mem_filter] at hx hsj'I ⊢
      exact ⟨hx.1, by have := (hf_le x hx.1).2; omega⟩
    have hEq : J = I := Finset.eq_of_subset_of_card_le hsub hIJcard.le
    have hsi'J : s i' ∈ J := hEq ▸ hsi'I
    simp only [I, J, Finset.mem_filter] at hsj'I hsi'J
    have hcnt := hf_add i' j' (by omega) (s i') (hs i')
    rw [hi', hj'] at hcnt
    have hpos : 0 < #{u ∈ Finset.Ico i j | s u = s i'} := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
    simp only [Finset.mem_filter] at ht
    exact ⟨t, ht.1, ht.2.symm⟩
  -- For each `n`, let `p n` be the smallest positive `t` such that `s (n + t)` repeats
  -- a value in `[n, n + t)`.
  let pSet (n : ℕ) : Set ℕ := {t | 0 < t ∧ ∃ i ∈ Finset.Ico n (n + t), s (n + t) = s i}
  have hpSet_le : ∀ n, ∃ t ∈ pSet n, t ≤ k := by
    intro n
    have hlt : #(Finset.Icc 1 k) < #(Finset.range (k + 1)) := by simp
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun r => s (n + r)) (fun r _ => hs (n + r))
    simp only [Finset.mem_range] at hx hy
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact ⟨y, ⟨by omega, n + x, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hxy.symm⟩, by omega⟩
    · exact ⟨x, ⟨by omega, n + y, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hxy⟩, by omega⟩
  let p (n : ℕ) : ℕ := sInf (pSet n)
  have hp_mem : ∀ n, p n ∈ pSet n := fun n =>
    Nat.sInf_mem (let ⟨t, ht, _⟩ := hpSet_le n; ⟨t, ht⟩)
  have hp_le_k : ∀ n, p n ≤ k := fun n =>
    let ⟨t, ht, htk⟩ := hpSet_le n; (Nat.sInf_le ht).trans htk
  have hp_inj : ∀ n, ∀ u ∈ Finset.Ico n (n + p n), ∀ v ∈ Finset.Ico n (n + p n),
      s u = s v → u = v := by
    intro n u hu v hv huv
    simp only [Finset.mem_Ico] at hu hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : v - n ∈ pSet n :=
        ⟨by omega, u, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by rw [Nat.add_sub_of_le hv.1]; exact huv.symm⟩
      have : p n ≤ v - n := Nat.sInf_le hmem
      omega
    · have hmem : u - n ∈ pSet n :=
        ⟨by omega, v, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by rw [Nat.add_sub_of_le hu.1]; exact huv⟩
      have : p n ≤ u - n := Nat.sInf_le hmem
      omega
  have hs_add_p : ∀ n, 1 ≤ n → s (n + p n) = s n := by
    intro n hn
    obtain ⟨hp_pos, i, hi, his⟩ := hp_mem n
    simp only [Finset.mem_Ico] at hi
    suffices i = n by rwa [this] at his
    by_contra hne
    have hni : n < i := by omega
    obtain ⟨t, ht, hst⟩ := hpred i (n + p n) (by omega) hi.2 his.symm fun u hu v hv =>
      hp_inj n u (Finset.Ico_subset_Ico hi.1 le_rfl hu) v (Finset.Ico_subset_Ico hi.1 le_rfl hv)
    simp only [Finset.mem_Ico] at ht
    have heq := hp_inj n (i - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      t (Finset.mem_Ico.2 ⟨by omega, ht.2⟩) hst
    omega
  have hp_mono : ∀ n, 1 ≤ n → p n ≤ p (n + 1) := by
    intro n hn
    have hpos := (hp_mem (n + 1)).1
    obtain ⟨t, ht, hst⟩ := hpred (n + 1) (n + 1 + p (n + 1)) (by omega) (by omega)
      (hs_add_p (n + 1) (by omega)).symm (hp_inj (n + 1))
    simp only [Finset.mem_Ico] at ht
    have hmem : t - n ∈ pSet n :=
      ⟨by omega, n, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, by rw [Nat.add_sub_of_le (by omega)]; exact hst.symm⟩
    have : p n ≤ t - n := Nat.sInf_le hmem
    omega
  have hp_mono' : Monotone (fun m => p (m + 1)) :=
    monotone_nat_of_le_succ fun m => hp_mono (m + 1) (by omega)
  have hbdd : BddAbove (Set.range (fun m => p (m + 1))) :=
    ⟨k, by rintro _ ⟨m, rfl⟩; exact hp_le_k (m + 1)⟩
  obtain ⟨M₀, hM₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  set c := sSup (Set.range (fun m => p (m + 1)))
  refine ⟨c, M₀ + 1, hM₀ ▸ (hp_mem (M₀ + 1)).1, fun m hm => ?_⟩
  have hpm : p m = c := by
    have h1 : m - 1 + 1 = m := by omega
    have hge : c ≤ p m := hM₀ ▸ h1 ▸ hp_mono' (show M₀ ≤ m - 1 by omega)
    have hle : p m ≤ c := h1 ▸ le_csSup hbdd ⟨m - 1, rfl⟩
    omega
  rw [← hpm]
  exact hs_add_p m (by omega)

/-! ### Counting occurrences in `a` -/

/-- The number of times `x` appears in `a 0, ..., a (t - 1)`. -/
private def cnt (a : ℕ → ℕ) (t x : ℕ) : ℕ := #{i ∈ Finset.range t | a i = x}

private lemma cnt_succ (a : ℕ → ℕ) (t x : ℕ) :
    cnt a (t + 1) x = cnt a t x + if a t = x then 1 else 0 := by
  simp only [cnt, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma cnt_mono (a : ℕ → ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : ℕ) :
    cnt a t₁ x ≤ cnt a t₂ x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma cnt_le (a : ℕ → ℕ) (t x : ℕ) : cnt a t x ≤ t :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Discrete intermediate value theorem for `cnt`: if `1 ≤ r ≤ cnt a t x`,
then `x` achieves count `r` at some index `u < t`. -/
private lemma exists_cnt_eq (a : ℕ → ℕ) {t x r : ℕ} (hr : 1 ≤ r) (h : r ≤ cnt a t x) :
    ∃ u < t, a u = x ∧ cnt a (u + 1) x = r := by
  induction t with
  | zero => simp [cnt] at h; omega
  | succ t ih =>
      by_cases hle : r ≤ cnt a t x
      · obtain ⟨u, hu, hau, hcu⟩ := ih hle
        exact ⟨u, by omega, hau, hcu⟩
      · rw [cnt_succ] at h
        split_ifs at h with hat
        · exact ⟨t, Nat.lt_succ_self t, hat, by rw [cnt_succ, ite_eq_left hat]; omega⟩
        · omega

private lemma infinite_iff_unbounded_cnt (a : ℕ → ℕ) (x : ℕ) :
    {i | a i = x}.Infinite ↔ ∀ B, ∃ t, B ≤ cnt a t x := by
  constructor
  · intro hinf B
    induction B with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ B ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨u, hau, htu⟩ := hinf.exists_gt t
        refine ⟨u + 1, ?_⟩
        rw [cnt_succ, ite_eq_left (show a u = x from hau)]
        have := cnt_mono a (by omega : t ≤ u) x
        omega
  · intro hunb
    rw [Set.infinite_iff_exists_gt]
    intro B
    obtain ⟨t, ht⟩ := hunb (B + 2)
    have hlt : cnt a (B + 1) x < cnt a t x := (cnt_le a (B + 1) x).trans_lt (by omega)
    have htb : B + 1 < t := by
      by_contra hle
      exact absurd (cnt_mono a (by omega) x) (not_le_of_gt hlt)
    obtain ⟨u, _, hau, hcu⟩ :=
      exists_cnt_eq a (t := t) (x := x) (r := cnt a (B + 1) x + 1) (by omega) (by omega)
    refine ⟨u, hau, ?_⟩
    by_contra hle
    have := cnt_mono a (by omega : u + 1 ≤ B + 1) x
    omega

/-! ### Structure of `a` under `Condition a N` -/

namespace Condition

variable {a : ℕ → ℕ} {N : ℕ} (hc : Condition a N)
include hc

private lemma apply_succ_eq_cnt {n : ℕ} (hn : N ≤ n) :
    a (n + 1) = cnt a (n + 1) (a n) := by
  simpa [cnt] using hc.2 (n + 1) (by omega)

private lemma apply_succ_lt_of_eq {i j : ℕ} (hi : N ≤ i) (hij : i < j) (ha : a i = a j) :
    a (i + 1) < a (j + 1) := by
  rw [hc.apply_succ_eq_cnt hi, hc.apply_succ_eq_cnt (by omega), ← ha]
  have h1 := cnt_mono a (by omega : i + 1 ≤ j) (a i)
  have h2 : cnt a (j + 1) (a i) = cnt a j (a i) + 1 := by
    rw [cnt_succ, ite_eq_left ha.symm]
  omega

/-- A bound strictly above `a 0, ..., a N`. -/
private def M (a : ℕ → ℕ) (N : ℕ) : ℕ := (Finset.range (N + 1)).sup a + 1

omit hc in
private lemma N_lt_of_M_le {i : ℕ} (h : M a N ≤ a i) : N < i := by
  by_contra hi
  have hmem : i ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  have hle : a i ≤ (Finset.range (N + 1)).sup a := Finset.le_sup hmem
  unfold M at h
  omega

/-- No two consecutive terms are both `≥ M a N`. -/
private lemma no_consec_ge_M (i : ℕ) : ¬ (M a N ≤ a i ∧ M a N ≤ a (i + 1)) := by
  induction i using Nat.strong_induction_on with | ind i ih =>
  rintro ⟨hi1, hi2⟩
  have hNi : N < i := N_lt_of_M_le hi1
  let t : Finset ℕ := {u ∈ Finset.range i | a (u + 1) = a i}
  have ht_card : #t = a (i + 1) := by
    rw [hc.apply_succ_eq_cnt hNi.le, cnt]
    refine Finset.card_bij (fun u _ => u + 1) (fun u hu => ?_) (fun _ _ _ _ h => by omega)
      (fun j hj => ?_)
    · simp only [t, Finset.mem_filter, Finset.mem_range] at hu ⊢
      exact ⟨by omega, hu.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjN : N < j := N_lt_of_M_le (hj.2 ▸ hi1)
      refine ⟨j - 1, ?_, by omega⟩
      simp only [t, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hj.2⟩
  have htinj : Set.InjOn a t := fun u hu v hv huv => by
    simp only [Finset.mem_coe, t, Finset.mem_filter, Finset.mem_range] at hu hv
    have huN : N ≤ u := Nat.lt_add_one_iff.1 (N_lt_of_M_le (hu.2 ▸ hi1))
    have hvN : N ≤ v := Nat.lt_add_one_iff.1 (N_lt_of_M_le (hv.2 ▸ hi1))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd (hu.2.trans hv.2.symm) (hc.apply_succ_lt_of_eq huN hlt huv).ne
    · exact absurd (hv.2.trans hu.2.symm) (hc.apply_succ_lt_of_eq hvN hlt huv.symm).ne
  have himg : Finset.image a t ⊆ Finset.Ico 1 (M a N) := by
    intro x hx
    simp only [Finset.mem_image, t, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨u, ⟨hui, huai⟩, rfl⟩ := hx
    refine Finset.mem_Ico.2 ⟨hc.1 u, ?_⟩
    by_contra hge
    exact ih u hui ⟨by omega, huai ▸ hi1⟩
  have hle : #(Finset.image a t) ≤ M a N - 1 :=
    (Finset.card_le_card himg).trans (by simp)
  rw [Finset.card_image_of_injOn htinj, ht_card] at hle
  have : 0 < M a N := Nat.succ_pos _
  omega

/-- Every value `≥ M a N` appears strictly fewer than `M a N` times. -/
private lemma cnt_lt_M_of_ge_M {m : ℕ} (hm : M a N ≤ m) (t : ℕ) : cnt a t m < M a N := by
  by_contra hge
  obtain ⟨u, _, hau, hcu⟩ := exists_cnt_eq a (t := t) (x := m) (r := M a N) (Nat.succ_pos _) (by omega)
  have huN : N < u := N_lt_of_M_le (hau ▸ hm)
  have hu1 : a (u + 1) = M a N := by rw [hc.apply_succ_eq_cnt huN.le, hau, hcu]
  exact hc.no_consec_ge_M u ⟨hau ▸ hm, hu1.ge⟩

private lemma finite_of_ge_M {m : ℕ} (hm : M a N ≤ m) : {i | a i = m}.Finite := by
  by_contra hinf
  obtain ⟨t, ht⟩ := (infinite_iff_unbounded_cnt a m).1 hinf (M a N)
  exact absurd (hc.cnt_lt_M_of_ge_M hm t) (not_lt_of_ge ht)

/-- At least one value appears infinitely often. -/
private lemma exists_infinite : ∃ m, {i | a i = m}.Infinite := by
  by_contra hall
  push Not at hall
  have h1 : {i | a i = 1}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro B
    let avoided := Finset.Iio (M a N) ∪ Finset.image a (Finset.range (B + 1))
    let S := avoided.biUnion fun m => (hall m).toFinset
    let K := S.sup id + 1
    have haK_not : a K ∉ avoided := by
      intro hmem
      have hKS : K ∈ S := Finset.mem_biUnion.2 ⟨a K, hmem, (hall (a K)).mem_toFinset.2 rfl⟩
      have hle : K ≤ S.sup id := Finset.le_sup (f := id) hKS
      omega
    have hK : M a N ≤ a K := by
      by_contra hlt
      exact haK_not (Finset.mem_union_left _ (Finset.mem_Iio.2 (by omega)))
    obtain ⟨u, _, hau, hcu⟩ := exists_cnt_eq a (t := K + 1) (x := a K) (r := 1) le_rfl
      (by rw [cnt_succ, ite_eq_left rfl]; omega)
    have huN : N < u := N_lt_of_M_le (hau ▸ hK)
    have hu1 : a (u + 1) = 1 := by rw [hc.apply_succ_eq_cnt huN.le, hau, hcu]
    have huB : B < u + 1 := by
      by_contra hle
      exact haK_not (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_range.2 (by omega), hau⟩))
    exact ⟨u + 1, hu1, huB⟩
  exact h1 (hall 1)

/-- If `m` appears infinitely often and `1 ≤ j ≤ m`, then `j` appears infinitely often. -/
private lemma infinite_anti {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hm : {i | a i = m}.Infinite) : {i | a i = j}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro B
  let T := max B N
  let avoided := Finset.image a (Finset.range (T + 1))
  -- There are infinitely many `u ≥ N` with `a (u + 1) = m`, and they all have distinct `a u`.
  have hpred_inf : {u | N ≤ u ∧ a (u + 1) = m}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro C
    obtain ⟨v, hvm, hvC⟩ := hm.exists_gt (max C N + 1)
    exact ⟨v - 1, ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hvm⟩, by omega⟩
  have hnotin : ∃ u, N ≤ u ∧ a (u + 1) = m ∧ a u ∉ avoided := by
    by_contra hsub
    push Not at hsub
    have hfin : {u | N ≤ u ∧ a (u + 1) = m}.Finite := by
      refine Set.Finite.of_finite_image (f := a) (avoided.finite_toSet.subset ?_) ?_
      · rintro _ ⟨u, ⟨huN, hum⟩, rfl⟩
        exact hsub u huN hum
      · intro u ⟨huN, hum⟩ v ⟨hvN, hvm⟩ huv
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact absurd (hum.trans hvm.symm) (hc.apply_succ_lt_of_eq huN hlt huv).ne
        · exact absurd (hvm.trans hum.symm) (hc.apply_succ_lt_of_eq hvN hlt huv.symm).ne
    exact hpred_inf hfin
  obtain ⟨u, huN, hum, hu_avoid⟩ := hnotin
  have hcu : cnt a (u + 1) (a u) = m := by rw [← hc.apply_succ_eq_cnt huN, hum]
  obtain ⟨v, _, hav, hcv⟩ := exists_cnt_eq a (t := u + 1) (x := a u) (r := j) hj (hcu ▸ hjm)
  have hvT : T < v := by
    by_contra hle
    exact hu_avoid (Finset.mem_image.2 ⟨v, Finset.mem_range.2 (by omega), hav⟩)
  exact ⟨v + 1, show a (v + 1) = j by rw [hc.apply_succ_eq_cnt (by omega), hav, hcv], by omega⟩

end Condition

snip end

problem imo2024_p3 {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) :
    EventuallyPeriodic (fun i ↦ a (2 * i)) ∨ EventuallyPeriodic (fun i ↦ a (2 * i + 1)) := by
  -- 1. Largest value `k` appearing infinitely often.
  have hbdd_inf : BddAbove {m | {i | a i = m}.Infinite} :=
    ⟨Condition.M a N, fun m hm => by by_contra hgt; exact hm (h.finite_of_ge_M (by omega))⟩
  set k := sSup {m | {i | a i = m}.Infinite}
  have hk_inf : {i | a i = k}.Infinite :=
    Nat.sSup_mem (let ⟨m, hm⟩ := h.exists_infinite; ⟨m, hm⟩) hbdd_inf
  have hk_pos : 1 ≤ k := by
    obtain ⟨i, hi⟩ := hk_inf.nonempty
    exact hi ▸ h.1 i
  have hinf_iff : ∀ x, 1 ≤ x → ({i | a i = x}.Infinite ↔ x ≤ k) := fun x hx =>
    ⟨fun hinf => le_csSup hbdd_inf hinf, fun hxk => h.infinite_anti hx hxk hk_inf⟩
  have hk1_fin : {i | a i = k + 1}.Finite := by
    by_contra hinf
    exact absurd ((hinf_iff (k + 1) (by omega)).1 hinf) (by omega)
  -- 2. Finitely many values appear more than `k` times.
  let OverK := {m | ∃ t, k < cnt a t m}
  have hOverK_fin : OverK.Finite := by
    have hsub : OverK ⊆ (Finset.image a (Finset.range N) : Set ℕ) ∪
        a '' ((fun i => i - 1) '' {i | a i = k + 1}) := by
      intro m ⟨t, ht⟩
      obtain ⟨u, _, hau, hcu⟩ := exists_cnt_eq a (t := t) (x := m) (r := k + 1) (by omega) (by omega)
      by_cases huN : u < N
      · exact Or.inl (Finset.mem_image.2 ⟨u, Finset.mem_range.2 huN, hau⟩)
      · refine Or.inr ⟨u, ⟨u + 1, ?_, Nat.add_sub_cancel u 1⟩, hau⟩
        show a (u + 1) = k + 1
        rw [h.apply_succ_eq_cnt (by omega), hau, hcu]
    exact ((Finset.finite_toSet _).union ((hk1_fin.image _).image _)).subset hsub
  set l := sSup OverK
  have hk_le_l : k ≤ l :=
    le_csSup hOverK_fin.bddAbove ((infinite_iff_unbounded_cnt a k).1 hk_inf (k + 1))
  have hbig_cnt : ∀ m, l < m → ∀ t, cnt a t m ≤ k := by
    intro m hm t
    by_contra hgt
    have hle : m ≤ l := le_csSup hOverK_fin.bddAbove ⟨t, by omega⟩
    omega
  -- 3. Threshold `N'` after which no medium values (`k < x ≤ l`) appear, every small
  --    value (`1 ≤ x ≤ k`) has appeared `≥ K` times, and `a N' ≤ k`.
  have hmed_fin : ∀ m ∈ Finset.Ioc k l, {i | a i = m}.Finite := fun m hm => by
    simp only [Finset.mem_Ioc] at hm
    by_contra hinf
    exact absurd ((hinf_iff m (by omega)).1 hinf) (by omega)
  let medIdx : Finset ℕ := (Finset.Ioc k l).biUnion fun m =>
    if hm : m ∈ Finset.Ioc k l then (hmed_fin m hm).toFinset else ∅
  let N₁ := max N (medIdx.sup id + 1)
  have hno_med : ∀ i ≥ N₁, a i ≤ k ∨ l < a i := by
    intro i hi
    by_contra hmed
    have hmem : a i ∈ Finset.Ioc k l := Finset.mem_Ioc.2 (by omega)
    have himem : i ∈ medIdx := Finset.mem_biUnion.2 ⟨a i, hmem, by
      rw [dite_eq_left hmem]; exact (hmed_fin (a i) hmem).mem_toFinset.2 rfl⟩
    have hle : i ≤ medIdx.sup id := Finset.le_sup (f := id) himem
    omega
  let R := medIdx.card
  have hmed_cnt : ∀ m ∈ Finset.Ioc k l, ∀ t, cnt a t m ≤ R := fun m hm t => by
    have hsub : {i ∈ Finset.range t | a i = m} ⊆ medIdx := fun i hi => by
      simp only [Finset.mem_filter] at hi
      exact Finset.mem_biUnion.2 ⟨m, hm, by rw [dite_eq_left hm]; exact (hmed_fin m hm).mem_toFinset.2 hi.2⟩
    exact Finset.card_le_card hsub
  let K := max (max (Condition.M a N) (N + 2)) (max (R + 1) (k + 1))
  have hsmall_reach : ∀ x ∈ Finset.Icc 1 k, ∃ t, K ≤ cnt a t x := fun x hx => by
    simp only [Finset.mem_Icc] at hx
    exact (infinite_iff_unbounded_cnt a x).1 ((hinf_iff x hx.1).2 hx.2) K
  choose reach hreach using hsmall_reach
  let N₂ := max N₁ ((Finset.Icc 1 k).sup fun x => if hx : x ∈ Finset.Icc 1 k then reach x hx else 0)
  have hcnt_N₂ : ∀ x ∈ Finset.Icc 1 k, K ≤ cnt a N₂ x := fun x hx => by
    have hle : reach x hx ≤ N₂ := le_trans (by
      have := Finset.le_sup (f := fun x => if hx : x ∈ Finset.Icc 1 k then reach x hx else 0) hx
      rwa [dite_eq_left hx] at this) (le_max_right _ _)
    exact (hreach x hx).trans (cnt_mono a hle x)
  -- Ensure `a N' ≤ k` by taking `N' = N₂` or `N₂ + 1`.
  have hN'_ex : ∃ N', N₁ ≤ N' ∧ (∀ x ∈ Finset.Icc 1 k, K ≤ cnt a N' x) ∧ a N' ≤ k := by
    rcases hno_med N₂ (le_max_left _ _) with hsm | hbig
    · exact ⟨N₂, le_max_left _ _, hcnt_N₂, hsm⟩
    · refine ⟨N₂ + 1, by omega, fun x hx => (hcnt_N₂ x hx).trans (cnt_mono a (Nat.le_succ _) x), ?_⟩
      rw [h.apply_succ_eq_cnt (by omega)]
      exact hbig_cnt (a N₂) hbig (N₂ + 1)
  obtain ⟨N', hN'1, hcnt_N', haN'⟩ := hN'_ex
  -- 4. Alternation of small (`≤ k`) and big (`> l`, `≥ K`) terms from `N'` onwards.
  have hstep_sm_big : ∀ i ≥ N', a i ≤ k → l < a (i + 1) ∧ K ≤ a (i + 1) := by
    intro i hi hsm
    have hK : K ≤ a (i + 1) := by
      rw [h.apply_succ_eq_cnt (by omega)]
      exact (hcnt_N' (a i) (Finset.mem_Icc.2 ⟨h.1 i, hsm⟩)).trans (cnt_mono a (by omega) _)
    rcases hno_med (i + 1) (by omega) with hsm' | hbig'
    · omega
    · exact ⟨hbig', hK⟩
  have hstep_big_sm : ∀ i ≥ N', l < a i → a (i + 1) ≤ k := by
    intro i hi hbig
    rw [h.apply_succ_eq_cnt (by omega)]
    exact hbig_cnt (a i) hbig (i + 1)
  have halt : ∀ m, a (N' + 2 * m) ≤ k ∧ l < a (N' + 2 * m + 1) ∧ K ≤ a (N' + 2 * m + 1) := by
    intro m
    induction m with
    | zero =>
        simpa using And.intro haN' (hstep_sm_big N' le_rfl haN')
    | succ m ih =>
        have hsm : a (N' + 2 * (m + 1)) ≤ k := by
          have := hstep_big_sm (N' + 2 * m + 1) (by omega) ih.2.1
          simpa [Nat.mul_add, Nat.add_assoc] using this
        exact ⟨hsm, hstep_sm_big (N' + 2 * (m + 1)) (by omega) hsm⟩
  -- 5. Apply `eventually_periodic_of_rank_step` to `s m = a (N' + 2 * m)`.
  let s (m : ℕ) : ℕ := a (N' + 2 * m)
  let f (m x : ℕ) : ℕ := cnt a (N' + 2 * m + 1) x
  have hs_mem : ∀ m, s m ∈ Finset.Icc 1 k := fun m =>
    Finset.mem_Icc.2 ⟨h.1 _, (halt m).1⟩
  have hf_step : ∀ m, ∀ x ∈ Finset.Icc 1 k, f (m + 1) x = f m x + if x = s (m + 1) then 1 else 0 := by
    intro m x hx
    simp only [Finset.mem_Icc] at hx
    have hbig : l < a (N' + 2 * m + 1) := (halt m).2.1
    have hne : a (N' + 2 * m + 1) ≠ x := by omega
    show cnt a (N' + 2 * (m + 1) + 1) x = cnt a (N' + 2 * m + 1) x + if x = a (N' + 2 * (m + 1)) then 1 else 0
    have heq : N' + 2 * (m + 1) + 1 = (N' + 2 * m + 1 + 1) + 1 := by omega
    rw [heq, cnt_succ, cnt_succ, ite_eq_right hne, add_zero]
    have heq2 : N' + 2 * m + 1 + 1 = N' + 2 * (m + 1) := by omega
    rw [heq2]
    by_cases h1 : a (N' + 2 * (m + 1)) = x
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
  have hs_step : ∀ m, s (m + 1) = #{x ∈ Finset.Icc 1 k | f m (s m) ≤ f m x} := by
    intro m
    set i := N' + 2 * m + 1
    have hai_eq : a i = f m (s m) := h.apply_succ_eq_cnt (n := N' + 2 * m) (by omega)
    have hai_K : K ≤ a i := (halt m).2.2
    have hs_eq : s (m + 1) = #{j ∈ Finset.range (i + 1) | a j = a i} := by
      have h1 := h.apply_succ_eq_cnt (n := i) (by omega)
      have h2 : i + 1 = N' + 2 * (m + 1) := by omega
      change a (N' + 2 * (m + 1)) = _
      rw [← h2]; exact h1
    rw [hs_eq, ← hai_eq]
    refine Finset.card_bij (fun j _ => a (j - 1)) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ hEq => ?_)
      (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjN : N < j := Condition.N_lt_of_M_le (a := a) (by omega)
      have hcnt_j : a j = cnt a j (a (j - 1)) := by
        simpa [cnt] using h.2 j hjN
      have hsm_pred : a (j - 1) ≤ k := by
        by_contra hgt
        by_cases hle : a (j - 1) ≤ l
        · have := hmed_cnt (a (j - 1)) (Finset.mem_Ioc.2 ⟨by omega, hle⟩) j
          omega
        · have := hbig_cnt (a (j - 1)) (by omega) j
          omega
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h.1 _, hsm_pred⟩, ?_⟩
      exact (hj.2 ▸ hcnt_j).symm ▸ cnt_mono a (by omega : j ≤ i) (a (j - 1))
    · simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      have hj₁N : N < j₁ := Condition.N_lt_of_M_le (a := a) (by omega)
      have hj₂N : N < j₂ := Condition.N_lt_of_M_le (a := a) (by omega)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := h.apply_succ_lt_of_eq (i := j₁ - 1) (j := j₂ - 1) (by omega) (by omega) hEq
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
        omega
      · have := h.apply_succ_lt_of_eq (i := j₂ - 1) (j := j₁ - 1) (by omega) (by omega) hEq.symm
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
        omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨u, hui, hau, hcu⟩ := exists_cnt_eq a (t := i) (x := x) (r := a i) (h.1 i) hx.2
      have huN : N ≤ u := by
        have := cnt_le a (u + 1) x
        omega
      refine ⟨u + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by simpa using hau⟩
      rw [h.apply_succ_eq_cnt huN, hau, hcu]
  obtain ⟨c, M₀, hcpos, hper⟩ := eventually_periodic_of_rank_step hs_mem hs_step hf_step
  rcases Nat.mod_two_eq_zero_or_one N' with hmod | hmod
  · refine .inl ⟨c, N' / 2 + M₀, hcpos, fun m hm => ?_⟩
    have := hper (m - N' / 2) (by omega)
    dsimp only [s] at this
    convert this using 2 <;> omega
  · refine .inr ⟨c, N' / 2 + M₀, hcpos, fun m hm => ?_⟩
    have := hper (m - N' / 2) (by omega)
    dsimp only [s] at this
    convert this using 2 <;> omega

end Imo2024P3
