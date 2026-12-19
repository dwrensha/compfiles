/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Nodup
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2009, Problem 6

Let a₁, a₂, ..., aₙ be distinct positive integers and let M
be a set of n - 1 positive integers not containing
s = a₁ + a₂ + ... + aₙ. A grasshopper is to jump along the
real axis, starting at the point 0 and making n jumps to
the right with lengths a₁, a₂, ..., aₙ in some order. Prove
that the order can be chosen in such a way that the
grasshopper never lands on any point in M.
-/

namespace Imo2009P6

snip begin

/-- A list `L` of distinct positive integers is a valid jump ordering for `A` avoiding `M`. -/
private def GoodList (A M : Finset ℤ) (L : List ℤ) : Prop :=
  L.Nodup ∧ L.toFinset = A ∧ ∀ k, 1 ≤ k → k ≤ L.length → (L.take k).sum ∉ M

private lemma list_sum_eq_toFinset_sum {L : List ℤ} (hnd : L.Nodup) :
    L.sum = ∑ x ∈ L.toFinset, x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma list_sum_nonneg {L : List ℤ} (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private lemma list_take_sum_le {L : List ℤ} (hpos : ∀ x ∈ L, 0 < x) (k : ℕ) :
    (L.take k).sum ≤ L.sum := by
  conv_rhs => rw [← List.take_append_drop k L, List.sum_append]
  have hnn : 0 ≤ (L.drop k).sum :=
    list_sum_nonneg fun x hx => (hpos x (List.mem_of_mem_drop hx)).le
  omega

private lemma list_take_sum_lt {L : List ℤ} (hpos : ∀ x ∈ L, 0 < x) {j k : ℕ}
    (hjk : j < k) (hk : k ≤ L.length) :
    (L.take j).sum < (L.take k).sum := by
  have hsplit : L.take k = L.take j ++ (L.drop j).take (k - j) := by
    rw [← List.take_append_drop j (L.take k), List.take_take, Nat.min_eq_left hjk.le, List.drop_take]
  rw [hsplit, List.sum_append]
  have hne : ((L.drop j).take (k - j)) ≠ [] := by
    intro h
    have := congr_arg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
  rw [hat, List.sum_cons]
  have ha : 0 < a := hpos a (List.mem_of_mem_drop (List.mem_of_mem_take (hat ▸ List.mem_cons_self)))
  have ht : 0 ≤ t.sum := list_sum_nonneg fun x hx =>
    (hpos x (List.mem_of_mem_drop (List.mem_of_mem_take (hat ▸ List.mem_cons_of_mem _ hx)))).le
  omega

/-- Core induction on `A.card`: any set `A` of positive integers and set `M` of
`< A.card` mines not containing `∑ x ∈ A, x` admits a good jump ordering `L`. -/
private lemma exists_good_list : ∀ n : ℕ, ∀ A M : Finset ℤ,
    A.card = n → (∀ x ∈ A, 0 < x) → M.card < n → (∑ x ∈ A, x) ∉ M →
    ∃ L : List ℤ, GoodList A M L := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
  intro A M hAn hApos hMcard hsumM
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hMempty : M = ∅
  · refine ⟨A.toList, A.nodup_toList, by simp, fun _ _ _ => by simp [hMempty]⟩
  set d := A.max' hAne
  have hdA : d ∈ A := Finset.max'_mem A hAne
  have hd_max : ∀ a ∈ A, a ≤ d := Finset.le_max' A
  set B := A.erase d
  have hBn : B.card = n - 1 := by rw [Finset.card_erase_of_mem hdA, hAn]
  have hBpos : ∀ x ∈ B, 0 < x := fun x hx => hApos x (Finset.mem_of_mem_erase hx)
  have hB_lt_d : ∀ b ∈ B, b < d := fun b hb =>
    lt_of_le_of_ne (hd_max b (Finset.mem_of_mem_erase hb)) (Finset.mem_erase.1 hb).1
  set x := ∑ b ∈ B, b
  set s := ∑ a ∈ A, a
  have hs_eq : s = x + d := (Finset.sum_erase_add A (fun a => a) hdA).symm
  by_cases hgt : ∃ y ∈ M, x < y
  · obtain ⟨y, hyM, hxy⟩ := hgt
    by_cases hxM : x ∈ M
    · -- Case 1: `x ∈ M` and `∃ y ∈ M, x < y`. Find `r ∈ B` with `x - r ∉ M` and `s - r ∉ M`.
      have hM2 : 2 ≤ M.card := by
        have hsub : ({x, y} : Finset ℤ) ⊆ M := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair (by omega : x ≠ y)] at h2
        exact h2
      have hchoose : ∃ r ∈ B, x - r ∉ M ∧ s - r ∉ M := by
        let Bad := B.filter fun b => x - b ∈ M ∨ s - b ∈ M
        let f : ℤ → ℤ := fun b => if x - b ∈ M then x - b else s - b
        have hf_maps : ∀ b ∈ Bad, f b ∈ M.erase x := fun b hb => by
          simp only [Bad, Finset.mem_filter] at hb
          have hbpos := hBpos b hb.1
          have hblt := hB_lt_d b hb.1
          dsimp only [f]
          by_cases h1 : x - b ∈ M
          · rw [ite_eq_left h1]; exact Finset.mem_erase.2 ⟨by omega, h1⟩
          · rw [ite_eq_right h1]; exact Finset.mem_erase.2 ⟨by omega, hb.2.resolve_left h1⟩
        have hf_inj : Set.InjOn f (Bad : Set ℤ) := fun b₁ hb₁ b₂ hb₂ hEq => by
          simp only [Finset.mem_coe, Bad, Finset.mem_filter] at hb₁ hb₂
          have h1p := hBpos b₁ hb₁.1; have h2p := hBpos b₂ hb₂.1
          have h1l := hB_lt_d b₁ hb₁.1; have h2l := hB_lt_d b₂ hb₂.1
          dsimp only [f] at hEq
          by_cases h1 : x - b₁ ∈ M <;> by_cases h2 : x - b₂ ∈ M
          · rw [ite_eq_left h1, ite_eq_left h2] at hEq; omega
          · rw [ite_eq_left h1, ite_eq_right h2] at hEq; omega
          · rw [ite_eq_right h1, ite_eq_left h2] at hEq; omega
          · rw [ite_eq_right h1, ite_eq_right h2] at hEq; omega
        have hBad_le : Bad.card ≤ (M.erase x).card :=
          Finset.card_le_card_of_injOn f hf_maps hf_inj
        have hlt : Bad.card < B.card := by
          rw [Finset.card_erase_of_mem hxM] at hBad_le; omega
        obtain ⟨r, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Bad, Finset.mem_filter, not_and, not_or] at hr
        exact ⟨r, hr.1, hr.2 hr.1⟩
      obtain ⟨r, hrB, hrx, hrs⟩ := hchoose
      set B' := B.erase r
      set t := x - r
      have hB'n : B'.card = n - 2 := by rw [Finset.card_erase_of_mem hrB, hBn]; omega
      have hB'sum : ∑ b ∈ B', b = t := by
        have h1 : (∑ b ∈ B', b) + r = x := Finset.sum_erase_add B (fun b => b) hrB
        omega
      let M' := M.filter (· ≤ t)
      have hM'card : M'.card < n - 2 := by
        have hsub : insert y (insert x M') ⊆ M := by
          intro z hz; simp only [Finset.mem_insert, M', Finset.mem_filter] at hz
          rcases hz with rfl | rfl | hz <;> [exact hyM; exact hxM; exact hz.1]
        have hrpos := hBpos r hrB
        have hxnot : x ∉ M' := by simp [M', t]; omega
        have hynot : y ∉ insert x M' := by simp [M', t]; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hynot, Finset.card_insert_of_notMem hxnot] at hle
        omega
      obtain ⟨L', hnd', htoF', hgood'⟩ := ih (n - 2) (by omega) B' M' hB'n
        (fun b hb => hBpos b (Finset.mem_of_mem_erase hb)) hM'card
        (by rw [hB'sum]; intro hm; exact hrx (Finset.mem_filter.1 hm).1)
      have hL'len : L'.length = n - 2 := by rw [← List.toFinset_card_of_nodup hnd', htoF', hB'n]
      have hL'sum : L'.sum = t := by rw [list_sum_eq_toFinset_sum hnd', htoF', hB'sum]
      have hd_not : d ∉ L' := by
        rw [← List.mem_toFinset, htoF']; exact fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
      have hr_not : r ∉ L' := by
        rw [← List.mem_toFinset, htoF']; exact Finset.notMem_erase r B
      have hdr : d ≠ r := (hB_lt_d r hrB).ne'
      refine ⟨L' ++ [d, r], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd', by simp [hdr], fun a ha b hb hab => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> [exact hd_not (hab ▸ ha); exact hr_not (hab ▸ ha)]
      · rw [List.toFinset_append, htoF']
        ext z; simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
          Finset.mem_insert, Finset.notMem_empty, or_false, B', B, Finset.mem_erase]
        constructor
        · rintro (⟨-, -, h⟩ | rfl | rfl)
          · exact h
          · exact hdA
          · exact Finset.mem_of_mem_erase hrB
        · intro hz
          by_cases hzd : z = d
          · exact Or.inr (Or.inl hzd)
          · by_cases hzr : z = r
            · exact Or.inr (Or.inr hzr)
            · exact Or.inl ⟨hzr, hzd, hz⟩
      · intro k hk1 hk2
        simp only [List.length_append, List.length_cons, List.length_nil] at hk2
        by_cases hkl : k ≤ L'.length
        · rw [List.take_append_of_le_length hkl]
          have hnot := hgood' k hk1 hkl
          have hle : (L'.take k).sum ≤ t := hL'sum ▸ list_take_sum_le
            (fun z hz => hBpos z (Finset.mem_of_mem_erase (htoF' ▸ List.mem_toFinset.2 hz))) k
          exact fun hm => hnot (Finset.mem_filter.2 ⟨hm, hle⟩)
        · by_cases hk1' : k = L'.length + 1
          · rw [hk1', List.take_append]
            simp only [Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero, List.sum_append,
              List.sum_cons, List.sum_nil, add_zero, List.take_of_length_le (Nat.le_succ _), hL'sum]
            simpa [show t + d = s - r by omega] using hrs
          · have hk2' : k = L'.length + 2 := by omega
            rw [hk2', List.take_of_length_le (by simp)]
            simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, hL'sum]
            simpa [show t + (d + r) = s by omega] using hsumM
    · -- Case 2: `x ∉ M` and `∃ y ∈ M, x < y`. Recurse on `(B, M.filter (· ≤ x))`, append `d`.
      let M' := M.filter (· ≤ x)
      have hM'card : M'.card < n - 1 := by
        have hsub : insert y M' ⊆ M := by
          intro z hz; simp only [Finset.mem_insert, M', Finset.mem_filter] at hz
          rcases hz with rfl | hz <;> [exact hyM; exact hz.1]
        have hynot : y ∉ M' := by simp [M']; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hynot] at hle
        omega
      obtain ⟨L', hnd', htoF', hgood'⟩ := ih (n - 1) (by omega) B M' hBn hBpos hM'card
        (fun hm => hxM (Finset.mem_filter.1 hm).1)
      have hL'sum : L'.sum = x := by rw [list_sum_eq_toFinset_sum hnd', htoF']
      have hd_not : d ∉ L' := by rw [← List.mem_toFinset, htoF']; exact Finset.notMem_erase d A
      refine ⟨L' ++ [d], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd', List.nodup_singleton _, fun a ha b hb hab => hd_not (List.mem_singleton.1 hb ▸ hab ▸ ha)⟩
      · rw [List.toFinset_append, htoF']; simp [B, Finset.insert_erase hdA]
      · intro k hk1 hk2
        simp only [List.length_append, List.length_singleton] at hk2
        by_cases hkl : k ≤ L'.length
        · rw [List.take_append_of_le_length hkl]
          have hnot := hgood' k hk1 hkl
          have hle : (L'.take k).sum ≤ x := hL'sum ▸ list_take_sum_le
            (fun z hz => hBpos z (htoF' ▸ List.mem_toFinset.2 hz)) k
          exact fun hm => hnot (Finset.mem_filter.2 ⟨hm, hle⟩)
        · have hk_eq : k = L'.length + 1 := by omega
          rw [hk_eq, List.take_of_length_le (by simp)]
          simp only [List.sum_append, List.sum_singleton, hL'sum]
          exact hs_eq ▸ hsumM
  · -- Case 3: `∀ y ∈ M, y ≤ x`. Let `z = M.max'`, recurse on `(B, M.erase z)`.
    push Not at hgt
    have hMne : M.Nonempty := Finset.ne_empty_iff_nonempty.1 hMempty
    set z := M.max' hMne
    have hzM : z ∈ M := Finset.max'_mem M hMne
    have hz_max : ∀ w ∈ M, w ≤ z := Finset.le_max' M
    let M' := M.erase z
    have hM'card : M'.card < n - 1 := by
      have : 1 ≤ M.card := Finset.card_pos.2 hMne
      rw [Finset.card_erase_of_mem hzM]; omega
    have hxM' : x ∉ M' := by
      intro hm
      have ⟨hne, hxM⟩ := Finset.mem_erase.1 hm
      have hxz := hz_max x hxM
      have hzx := hgt z hzM
      omega
    obtain ⟨L', hnd', htoF', hgood'⟩ := ih (n - 1) (by omega) B M' hBn hBpos hM'card hxM'
    have hL'sum : L'.sum = x := by rw [list_sum_eq_toFinset_sum hnd', htoF']
    have hL'pos : ∀ a ∈ L', 0 < a := fun a ha => hBpos a (htoF' ▸ List.mem_toFinset.2 ha)
    have hd_not : d ∉ L' := by rw [← List.mem_toFinset, htoF']; exact Finset.notMem_erase d A
    by_cases hhit : ∃ k, 1 ≤ k ∧ k ≤ L'.length ∧ (L'.take k).sum = z
    · -- Subcase 3a: `L'` hits `z` at step `k`. Swap the `k`-th jump `b` with `d`.
      obtain ⟨k, hk1, hkl, hkz⟩ := hhit
      let L₁ := L'.take (k - 1)
      let b := L'[k - 1]'(by omega)
      let L₂ := L'.drop k
      have hL'_split : L' = L₁ ++ b :: L₂ := by
        have h1 : L'.take k = L₁ ++ [b] := by
          have := List.take_succ_eq_append_getElem (l := L') (i := k - 1) (by omega)
          rwa [Nat.sub_add_cancel hk1] at this
        rw [← List.take_append_drop k L', h1, List.append_assoc, List.singleton_append]
      have hL₁_len : L₁.length = k - 1 := by simp [L₁]; omega
      have hbB : b ∈ B := htoF' ▸ List.mem_toFinset.2 (List.getElem_mem _)
      have hbd : b < d := hB_lt_d b hbB
      have hL₁_sum : L₁.sum + b = z := by
        have h1 : L'.take k = L₁ ++ [b] := by
          have := List.take_succ_eq_append_getElem (l := L') (i := k - 1) (by omega)
          rwa [Nat.sub_add_cancel hk1] at this
        rw [h1, List.sum_append, List.sum_singleton] at hkz
        exact hkz
      refine ⟨L₁ ++ (d :: (L₂ ++ [b])), ?_, ?_, ?_⟩
      · have hnd_split : (L₁ ++ b :: L₂).Nodup := hL'_split ▸ hnd'
        rw [List.nodup_append, List.nodup_cons] at hnd_split
        obtain ⟨hnd1, ⟨hb2, hnd2⟩, hdisj⟩ := hnd_split
        have hd1 : d ∉ L₁ := fun h => hd_not (hL'_split ▸ List.mem_append_left _ h)
        have hd2 : d ∉ L₂ := fun h => hd_not (hL'_split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
        have hb1 : b ∉ L₁ := fun h => hdisj b h b List.mem_cons_self rfl
        rw [List.nodup_append, List.nodup_cons, List.nodup_append]
        refine ⟨hnd1, ⟨by simp [hd2, hbd.ne'], hnd2, List.nodup_singleton _,
            fun a ha c hc hac => hb2 (List.mem_singleton.1 hc ▸ hac ▸ ha)⟩, fun a ha c hc hac => ?_⟩
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | hc | rfl
        · exact hd1 (hac ▸ ha)
        · exact hdisj a ha c (List.mem_cons_of_mem _ hc) hac
        · exact hb1 (hac ▸ ha)
      · have hF' : (L₁ ++ b :: L₂).toFinset = B := hL'_split ▸ htoF'
        rw [List.toFinset_append, List.toFinset_cons, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil]
        rw [List.toFinset_append, List.toFinset_cons] at hF'
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
        have hFw : w ∈ B ↔ w ∈ L₁.toFinset ∨ w = b ∨ w ∈ L₂.toFinset := by
          rw [← hF']; simp only [Finset.mem_union, Finset.mem_insert]
        have hAw : w ∈ A ↔ w = d ∨ w ∈ B := by
          simp only [B, Finset.mem_erase]
          exact ⟨fun h => (em (w = d)).elim Or.inl fun hwd => Or.inr ⟨hwd, h⟩,
            fun h => by rcases h with rfl | ⟨_, h⟩ <;> assumption⟩
        rw [hAw, hFw]
        exact ⟨fun h => by rcases h with h | rfl | h | rfl <;> [exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl rfl))],
          fun h => by rcases h with rfl | h | rfl | h <;> [exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl h))]⟩
      · intro j hj1 hj2
        have hlen_eq : (L₁ ++ (d :: (L₂ ++ [b]))).length = L'.length + 1 := by
          have := congr_arg List.length hL'_split
          simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
          omega
        by_cases hj_pre : j ≤ L₁.length
        · have htake : (L₁ ++ (d :: (L₂ ++ [b]))).take j = L'.take j := by
            rw [List.take_append_of_le_length hj_pre, hL'_split, List.take_append_of_le_length hj_pre]
          rw [htake]
          have hnotM' := hgood' j hj1 (by omega)
          have hlt_z : (L'.take j).sum < z := hkz ▸ list_take_sum_lt hL'pos (by omega) hkl
          exact fun hm => hnotM' (Finset.mem_erase.2 ⟨by omega, hm⟩)
        · by_cases hj_last : j = L'.length + 1
          · rw [hj_last, ← hlen_eq, List.take_length]
            have hsum_eq : (L₁ ++ (d :: (L₂ ++ [b]))).sum = s := by
              have := congr_arg List.sum hL'_split
              simp only [List.sum_append, List.sum_cons, List.sum_nil] at this ⊢
              omega
            rw [hsum_eq]; exact hsumM
          · -- `L₁.length + 1 ≤ j ≤ L'.length`: prefix contains `L₁ ++ [d]`, so sum `> z`.
            have htake : (L₁ ++ (d :: (L₂ ++ [b]))).take j = L₁ ++ d :: L₂.take (j - L₁.length - 1) := by
              rw [List.take_append, List.take_of_length_le (by omega)]
              have hj' : j - L₁.length = (j - L₁.length - 1) + 1 := by omega
              rw [hj', List.take_succ_cons, List.take_append_of_le_length (by
                have := congr_arg List.length hL'_split
                simp only [List.length_append, List.length_cons] at this
                omega), Nat.add_sub_cancel]
            rw [htake, List.sum_append, List.sum_cons]
            have hnn : 0 ≤ (L₂.take (j - L₁.length - 1)).sum :=
              list_sum_nonneg fun w hw =>
                (hL'pos w (hL'_split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hw)))).le
            intro hm
            have hle := hz_max _ hm
            omega
    · -- Subcase 3b: `L'` never hits `z`. Simply append `d`.
      push Not at hhit
      refine ⟨L' ++ [d], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd', List.nodup_singleton _, fun a ha b hb hab => hd_not (List.mem_singleton.1 hb ▸ hab ▸ ha)⟩
      · rw [List.toFinset_append, htoF']; simp [B, Finset.insert_erase hdA]
      · intro k hk1 hk2
        simp only [List.length_append, List.length_singleton] at hk2
        by_cases hkl : k ≤ L'.length
        · rw [List.take_append_of_le_length hkl]
          exact fun hm => hgood' k hk1 hkl (Finset.mem_erase.2 ⟨hhit k hk1 hkl, hm⟩)
        · have hk_eq : k = L'.length + 1 := by omega
          rw [hk_eq, List.take_of_length_le (by simp)]
          simp only [List.sum_append, List.sum_singleton, hL'sum]
          exact hs_eq ▸ hsumM

/-- Prefix sum of a list indexed by `Fin n` equals `(L.take (i + 1)).sum`. -/
private lemma sum_filter_le_eq_take_sum {n : ℕ} (L : List ℤ) (hL : L.length = n) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), L[j.val]'(by omega)) = (L.take (i.val + 1)).sum := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have hf : Finset.univ.filter (· ≤ (⟨0, hk⟩ : Fin n)) = {⟨0, hk⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_iff_val_le_val]
    rw [hf, Finset.sum_singleton, List.take_one, List.head?_eq_getElem?]
    simp [show 0 < L.length by omega]
  | succ k ih =>
    have hsplit : Finset.univ.filter (· ≤ (⟨k + 1, hk⟩ : Fin n)) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (· ≤ (⟨k, by omega⟩ : Fin n))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), ih (by omega)]
    conv_rhs => rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
    dsimp only
    omega

snip end

problem imo2009_p6 (n : ℕ) (hn : 0 < n)
    (a : Fin n → ℤ)
    (ainj : a.Injective)
    (apos : ∀ i, 0 < a i)
    (M : Finset ℤ)
    (Mpos : ∀ m ∈ M, 0 < m)
    (Mcard : M.card = n - 1)
    (hM : ∑ i, a i ∉ M)
    : ∃ p : Equiv.Perm (Fin n),
        ∀ i : Fin n,
          ∑ j ∈ Finset.univ.filter (· ≤ i), a (p j) ∉ M := by
  have _ := Mpos
  let A : Finset ℤ := Finset.univ.image a
  have hAn : A.card = n := by
    rw [Finset.card_image_of_injective _ ainj, Finset.card_univ, Fintype.card_fin]
  have hApos : ∀ x ∈ A, 0 < x := by
    rintro _ hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx; exact apos i
  have hAsum : ∑ x ∈ A, x = ∑ i, a i := Finset.sum_image fun _ _ _ _ h => ainj h
  obtain ⟨L, hnd, htoF, hgood⟩ := exists_good_list n A M hAn hApos (by omega) (hAsum ▸ hM)
  have hLlen : L.length = n := by rw [← List.toFinset_card_of_nodup hnd, htoF, hAn]
  have hex : ∀ i : Fin n, ∃ j : Fin n, a j = L[i.val]'(by omega) := fun i => by
    have hmem : L[i.val]'(by omega) ∈ A := htoF ▸ List.mem_toFinset.2 (List.getElem_mem _)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hmem
    exact ⟨j, hj⟩
  choose f hf using hex
  have hfinj : f.Injective := fun i j hij => by
    have heq : L[i.val]'(by omega) = L[j.val]'(by omega) := by rw [← hf i, ← hf j, hij]
    exact Fin.ext (hnd.getElem_inj_iff.1 heq)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  refine ⟨p, fun i => ?_⟩
  have hsum : (∑ j ∈ Finset.univ.filter (· ≤ i), a (p j)) = (L.take (i.val + 1)).sum := by
    rw [← sum_filter_le_eq_take_sum L hLlen i]
    exact Finset.sum_congr rfl fun j _ => hf j
  rw [hsum]
  exact hgood (i.val + 1) (Nat.succ_pos _) (by omega)

end Imo2009P6
