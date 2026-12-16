/-
Copyright (c) 2025 the Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers, Kimi K3
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.NumberTheory]
}

/-!
# International Mathematical Olympiad 2022, Problem 3

Let k be a positive integer and let S be a finite set of odd prime
integers. Prove that there is at most one way (up to rotation and reflection)
to place the elements of S around a circle such that the product of any
two neighbors is of the form x² + x + k for some positive integer x.

(formalization note: `S` is assumed to be nonempty; the statement would be
false for `S = ∅` because the rotations are indexed by the empty type `Fin #S`.)

-/

namespace Imo2022P3


open scoped Finset

open Fin.NatCast

/-- The condition of the problem on a placement of numbers round a circle. -/
def Condition (k : ℕ) (S : Finset ℕ) (p : Fin #S ≃ S) : Prop :=
  ∀ i, have : NeZero #S := ⟨i.pos.ne'⟩
  ∃ x : ℕ, 0 < x ∧ ((p i : ℕ) * (p (i + 1) : ℕ)) = x ^ 2 + x + k

-- snip begin

/-- Auxiliary condition: `m * n = x ^ 2 + x + k` for some `x : ℕ`. -/
private def good (k m n : ℕ) : Prop := ∃ x : ℕ, m * n = x ^ 2 + x + k

private lemma good_comm {k m n : ℕ} (h : good k m n) : good k n m := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [mul_comm]; exact hx⟩

/-- A good product `M * q` with `q < M` forces its witness `x` to satisfy `x < M`. -/
private lemma lt_of_good_of_lt {k M q x : ℕ} (hM : Nat.Prime M) (hq : q < M)
    (hx : M * q = x ^ 2 + x + k) : x < M := by
  have : M * q < M * M := Nat.mul_lt_mul_of_pos_left hq hM.pos
  nlinarith

/-- Two distinct roots `x, y < M` of `T ^ 2 + T + k ≡ 0 (mod M)` satisfy `x + y + 1 = M`. -/
private lemma add_eq_of_dvd_of_dvd {k M x y : ℕ} (hM : Nat.Prime M) (hxM : x < M) (hyM : y < M)
    (hxy : x ≠ y) (hx : M ∣ x ^ 2 + x + k) (hy : M ∣ y ^ 2 + y + k) :
    x + y + 1 = M := by
  suffices h : ∀ a b : ℕ, a < M → b < M → b < a →
      M ∣ a ^ 2 + a + k → M ∣ b ^ 2 + b + k → a + b + 1 = M by
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · rw [add_comm x y]; exact h y x hyM hxM hlt hy hx
    · exact h x y hxM hyM hlt hx hy
  intro a b haM hbM hba ha hb
  have hdvd : M ∣ (a - b) * (a + b + 1) := by
    have heq : (a - b) * (a + b + 1) = (a ^ 2 + a + k) - (b ^ 2 + b + k) := by
      zify [hba.le, show b ^ 2 + b + k ≤ a ^ 2 + a + k by nlinarith]
      ring
    rw [heq]
    exact Nat.dvd_sub ha hb
  rcases hM.dvd_mul.mp hdvd with h1 | h2
  · exfalso
    have := Nat.le_of_dvd (by omega) h1
    omega
  · obtain ⟨t, ht⟩ := h2
    have ht1 : t = 1 := by nlinarith
    simpa [ht1] using ht

/-- A prime `M` has at most two good partners below it: any third good partner `c < M`
equals one of two distinct good partners `a, b < M`. -/
private lemma good_partner_eq_or_eq {k M a b c : ℕ} (hM : Nat.Prime M)
    (ha : a < M) (hb : b < M) (hc : c < M) (hab : a ≠ b)
    (hga : good k M a) (hgb : good k M b) (hgc : good k M c) :
    c = a ∨ c = b := by
  obtain ⟨x, hx⟩ := hga
  obtain ⟨y, hy⟩ := hgb
  obtain ⟨z, hz⟩ := hgc
  have hxy : x ≠ y := by
    rintro rfl
    exact hab (Nat.eq_of_mul_eq_mul_left hM.pos (hx.trans hy.symm))
  by_cases hzx : z = x
  · left
    exact Nat.eq_of_mul_eq_mul_left hM.pos (hz.trans (by rw [hzx, ← hx]))
  · right
    have h1 := add_eq_of_dvd_of_dvd hM (lt_of_good_of_lt hM ha hx) (lt_of_good_of_lt hM hb hy)
      hxy ⟨a, hx.symm⟩ ⟨b, hy.symm⟩
    have h2 := add_eq_of_dvd_of_dvd hM (lt_of_good_of_lt hM hc hz) (lt_of_good_of_lt hM ha hx)
      hzx ⟨c, hz.symm⟩ ⟨a, hx.symm⟩
    have hzy : z = y := by omega
    exact Nat.eq_of_mul_eq_mul_left hM.pos (hz.trans (by rw [hzy, ← hy]))

/-- If a prime `M` has two distinct smaller good partners `q` and `r`, then `q * r` is good. -/
private lemma good_of_good_of_good {k M q r : ℕ} (hM : Nat.Prime M) (hq : q < M) (hr : r < M)
    (hqr : q ≠ r) (h1 : good k M q) (h2 : good k M r) : good k q r := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  have hxy : x ≠ y := by
    rintro rfl
    exact hqr (Nat.eq_of_mul_eq_mul_left hM.pos (hx.trans hy.symm))
  have hsum : x + y + 1 = M :=
    add_eq_of_dvd_of_dvd hM (lt_of_good_of_lt hM hq hx) (lt_of_good_of_lt hM hr hy) hxy
      ⟨q, hx.symm⟩ ⟨r, hy.symm⟩
  have hx' : (M : ℤ) * q = (x : ℤ) ^ 2 + x + k := by exact_mod_cast hx
  have hy' : (M : ℤ) * r = (y : ℤ) ^ 2 + y + k := by exact_mod_cast hy
  have hs' : (x : ℤ) + y + 1 = M := by exact_mod_cast hsum
  set z : ℤ := (x : ℤ) - q
  have hMz : (M : ℤ) * z = (x : ℤ) * y - k := by
    linear_combination -(x : ℤ) * hs' - hx'
  have hqr_eq : (q : ℤ) * r = z ^ 2 + z + k := by
    have hid : ((x : ℤ) ^ 2 + x + k) * ((y : ℤ) ^ 2 + y + k) =
        ((x : ℤ) * y - k) ^ 2 + ((x : ℤ) * y - k) * (x + y + 1) + k * (x + y + 1) ^ 2 := by ring
    rw [← hx', ← hy', hs', ← hMz] at hid
    have hMpos : (0 : ℤ) < M := by exact_mod_cast hM.pos
    nlinarith
  set w : ℕ := (max z (-1 - z)).toNat
  have hw_nonneg : 0 ≤ max z (-1 - z) := by omega
  have hw_sq : (w : ℤ) ^ 2 + w = z ^ 2 + z := by
    rw [Int.toNat_of_nonneg hw_nonneg]
    rcases le_total z (-1 - z) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]
  refine ⟨w, ?_⟩
  have : (q : ℤ) * r = (w : ℤ) ^ 2 + w + k := by linarith
  exact_mod_cast this

/-- A circular placement of `S` where every pair of adjacent entries has a good product. -/
private def GoodCycle (k : ℕ) {n : ℕ} [NeZero n] {S : Finset ℕ} (p : Fin n ≃ S) : Prop :=
  ∀ i : Fin n, good k (p i : ℕ) (p (i + 1) : ℕ)

private lemma fin_val_one (n : ℕ) : (1 : Fin (n + 2)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_neg_one (n : ℕ) : (-1 : Fin (n + 2)).val = n + 1 := by
  rw [Fin.val_neg', fin_val_one]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_rev_add_add_one {n : ℕ} [NeZero n] (j : Fin n) :
    Fin.rev j + j + 1 = 0 := by
  ext
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases m with _ | m
  · fin_cases j; rfl
  · simp only [Fin.val_add, Fin.val_rev, fin_val_one, Fin.val_zero]
    have h1 : m + 1 + 1 - (j.val + 1) + j.val = m + 1 := by omega
    have h2 : (m + 1) % (m + 2) = m + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    exact Nat.mod_self (m + 2)

private lemma fin_rev_eq_neg_sub {n : ℕ} [NeZero n] (j : Fin n) :
    Fin.rev j = -1 - j := by
  have h := fin_rev_add_add_one j
  calc Fin.rev j = Fin.rev j + j + 1 - 1 - j := by abel
    _ = 0 - 1 - j := by rw [h]
    _ = -1 - j := by abel

private lemma goodCycle_rotate {k n : ℕ} [NeZero n] {S : Finset ℕ}
    {p : Fin n ≃ S} (hp : GoodCycle k p) (a : Fin n) :
    GoodCycle k ((Equiv.addRight a).trans p) := by
  intro i
  simpa [add_right_comm] using hp (i + a)

private lemma goodCycle_neg {k n : ℕ} [NeZero n] {S : Finset ℕ}
    {p : Fin n ≃ S} (hp : GoodCycle k p) :
    GoodCycle k ((Equiv.neg (Fin n)).trans p) := by
  intro i
  have h := good_comm (hp (-(i + 1)))
  simpa [neg_add, add_assoc] using h

/-- Removing the element `p 0 = M` from a cycle `Fin (n + 1) ≃ S` produces a cycle
`Fin n ≃ S.erase M`. -/
private def delZero {n : ℕ} {S : Finset ℕ} (p : Fin (n + 1) ≃ S) {M : ℕ}
    (hM : (p 0 : ℕ) = M) : Fin n ≃ S.erase M where
  toFun i := ⟨(p i.succ).1, Finset.mem_erase.mpr
    ⟨fun h ↦ Fin.succ_ne_zero i (p.injective (Subtype.ext (h.trans hM.symm))), (p i.succ).2⟩⟩
  invFun x :=
    let j := p.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hj : j ≠ 0 := by
      intro h0
      have : x.1 = M := by
        have := congrArg (fun t : S ↦ (t : ℕ)) (p.apply_symm_apply ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
        simpa [j, h0, hM] using this.symm
      exact (Finset.mem_erase.mp x.2).1 this
    j.pred hj
  left_inv i := by
    dsimp only []
    have h : p.symm ⟨(p i.succ).1, (p i.succ).2⟩ = i.succ := p.symm_apply_apply i.succ
    simp [h]
  right_inv x := by
    apply Subtype.ext
    dsimp only []
    rw [Fin.succ_pred]
    exact congrArg Subtype.val (p.apply_symm_apply ⟨x.1, Finset.mem_of_mem_erase x.2⟩)

/-- Deleting the maximum prime `M = p 0` from a good cycle of length `≥ 3` leaves a good cycle:
the single newly created adjacent pair `(p (-1), p 1)` is good by `good_of_good_of_good`. -/
private lemma goodCycle_delZero {k n : ℕ} {S : Finset ℕ} (p : Fin (n + 3) ≃ S)
    (hp : GoodCycle k p) {M : ℕ} (hM : (p 0 : ℕ) = M) (hMprime : Nat.Prime M)
    (hMmax : ∀ s ∈ S, s ≤ M) :
    GoodCycle k (delZero p hM) := by
  intro i
  change good k (p i.succ : ℕ) (p (i + 1).succ : ℕ)
  by_cases hi : i.val + 1 < n + 2
  · have hsucc : (i + 1).succ = i.succ + 1 := by
      ext
      simp only [Fin.val_succ, Fin.val_add, fin_val_one]
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
    rw [hsucc]
    exact hp i.succ
  · have hi_last : i.succ = -1 := by
      ext
      rw [Fin.val_succ, fin_val_neg_one]
      omega
    have hi1 : (i + 1).succ = 1 := by
      ext
      simp only [Fin.val_succ, Fin.val_add, fin_val_one]
      have : i.val + 1 = n + 2 := by omega
      rw [this, Nat.mod_self]
    rw [hi_last, hi1]
    have hq : (p (-1) : ℕ) < M := lt_of_le_of_ne (hMmax _ (p (-1)).2) fun h ↦ by
      have := congrArg Fin.val (p.injective (Subtype.ext (h.trans hM.symm)))
      rw [fin_val_neg_one, Fin.val_zero] at this
      omega
    have hr : (p 1 : ℕ) < M := lt_of_le_of_ne (hMmax _ (p 1).2) fun h ↦ by
      have := congrArg Fin.val (p.injective (Subtype.ext (h.trans hM.symm)))
      rw [fin_val_one, Fin.val_zero] at this
      omega
    have hqr : (p (-1) : ℕ) ≠ (p 1 : ℕ) := fun h ↦ by
      have := congrArg Fin.val (p.injective (Subtype.ext h))
      rw [fin_val_neg_one, fin_val_one] at this
      omega
    have hgq : good k M (p (-1) : ℕ) := by
      have := good_comm (hp (-1))
      simpa [hM] using this
    have hgr : good k M (p 1 : ℕ) := by
      have := hp 0
      simpa [hM] using this
    exact good_of_good_of_good hMprime hq hr hqr hgq hgr

/-- Uniqueness of good cycles up to rotation and reflection, by induction on `#S`. -/
private lemma cycle_unique {k : ℕ} :
    ∀ (n : ℕ) (S : Finset ℕ), #S = n + 1 → (∀ p ∈ S, Nat.Prime p) →
      ∀ (p₁ p₂ : Fin (n + 1) ≃ S), GoodCycle k p₁ → GoodCycle k p₂ →
        (∃ i, ∀ j, p₂ j = p₁ (j + i)) ∨ (∃ i, ∀ j, p₂ j = p₁ (Fin.rev j + i))
  | 0, S, hcard, _, p₁, p₂, _, _ => by
      left
      refine ⟨0, fun j ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      exact Subtype.ext ((Finset.mem_singleton.mp (p₂ j).2).trans
        (Finset.mem_singleton.mp (p₁ (j + 0)).2).symm)
  | 1, S, _, _, p₁, p₂, _, _ => by
      left
      refine ⟨p₁.symm (p₂ 0), fun j ↦ ?_⟩
      fin_cases j
      · simp
      · apply p₁.symm.injective
        have hne : p₁.symm (p₂ 1) ≠ p₁.symm (p₂ 0) :=
          fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (p₂.injective (p₁.symm.injective h))
        simp only [Equiv.symm_apply_apply]
        generalize ha : p₁.symm (p₂ 0) = a at hne ⊢
        generalize hb : p₁.symm (p₂ 1) = b at hne ⊢
        fin_cases a <;> fin_cases b <;> simp_all
  | n + 2, S, hcard, hS, p₁, p₂, hp₁, hp₂ => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set M := S.max' hne
      have hMmem : M ∈ S := S.max'_mem hne
      have hMprime : Nat.Prime M := hS M hMmem
      have hMmax : ∀ s ∈ S, s ≤ M := fun s hs ↦ S.le_max' s hs
      -- Rotate both placements so that `M` is at position `0`.
      let a := p₁.symm ⟨M, hMmem⟩
      let b := p₂.symm ⟨M, hMmem⟩
      let q₁ : Fin (n + 3) ≃ S := (Equiv.addRight a).trans p₁
      let q₂ : Fin (n + 3) ≃ S := (Equiv.addRight b).trans p₂
      have hq₁ : GoodCycle k q₁ := goodCycle_rotate hp₁ a
      have hq₂ : GoodCycle k q₂ := goodCycle_rotate hp₂ b
      have hq₁0 : (q₁ 0 : ℕ) = M := by simp [q₁, a]
      have hq₂0 : (q₂ 0 : ℕ) = M := by simp [q₂, b]
      -- The two neighbors of `M` in `q₁` are distinct good partners below `M`.
      have hlt_of_ne0 (q : Fin (n + 3) ≃ S) (hq0 : (q 0 : ℕ) = M) {j : Fin (n + 3)}
          (hj : j ≠ 0) : (q j : ℕ) < M :=
        lt_of_le_of_ne (hMmax _ (q j).2) fun h ↦ hj (q.injective (Subtype.ext (h.trans hq0.symm)))
      have h1_ne_0 : (1 : Fin (n + 3)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; rw [fin_val_one, Fin.val_zero] at this; omega
      have hneg1_ne_0 : (-1 : Fin (n + 3)) ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h; rw [fin_val_neg_one, Fin.val_zero] at this; omega
      have h1_ne_neg1 : (1 : Fin (n + 3)) ≠ -1 := fun h ↦ by
        have := congrArg Fin.val h; rw [fin_val_one, fin_val_neg_one] at this; omega
      have hq1_ne : (q₁ 1 : ℕ) ≠ (q₁ (-1) : ℕ) :=
        fun h ↦ h1_ne_neg1 (q₁.injective (Subtype.ext h))
      have hgood_q₁1 : good k M (q₁ 1 : ℕ) := by simpa [hq₁0] using hq₁ 0
      have hgood_q₁n : good k M (q₁ (-1) : ℕ) := by simpa [hq₁0] using good_comm (hq₁ (-1))
      have hgood_q₂1 : good k M (q₂ 1 : ℕ) := by simpa [hq₂0] using hq₂ 0
      have hgood_q₂n : good k M (q₂ (-1) : ℕ) := by simpa [hq₂0] using good_comm (hq₂ (-1))
      -- Helper: if two cycles agree at `0`, `1`, and `-1`, deleting `0` and applying IH forces them equal.
      have h_eq_of_aligned (r₁ r₂ : Fin (n + 3) ≃ S) (hr₁ : GoodCycle k r₁) (hr₂ : GoodCycle k r₂)
          (hr₁0 : (r₁ 0 : ℕ) = M) (hr₂0 : (r₂ 0 : ℕ) = M)
          (hr1 : r₂ 1 = r₁ 1) (hrn : r₂ (-1) = r₁ (-1)) : r₂ = r₁ := by
        let d₁ := delZero r₁ hr₁0
        let d₂ := delZero r₂ hr₂0
        have hd₁ : GoodCycle k d₁ := goodCycle_delZero r₁ hr₁ hr₁0 hMprime hMmax
        have hd₂ : GoodCycle k d₂ := goodCycle_delZero r₂ hr₂ hr₂0 hMprime hMmax
        have hcard' : #(S.erase M) = n + 2 := by rw [Finset.card_erase_of_mem hMmem, hcard]; omega
        have hS' : ∀ p ∈ S.erase M, Nat.Prime p := fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)
        have hd0 : d₂ 0 = d₁ 0 := by
          apply Subtype.ext
          have h0 : (0 : Fin (n + 2)).succ = (1 : Fin (n + 3)) := by ext; simp
          change (r₂ (0 : Fin (n + 2)).succ : ℕ) = (r₁ (0 : Fin (n + 2)).succ : ℕ)
          rw [h0, hr1]
        have hdn : d₂ (-1) = d₁ (-1) := by
          apply Subtype.ext
          have hsucc : ((-1 : Fin (n + 2))).succ = (-1 : Fin (n + 3)) := by
            ext; rw [Fin.val_succ, fin_val_neg_one, fin_val_neg_one]
          change (r₂ ((-1 : Fin (n + 2))).succ : ℕ) = (r₁ ((-1 : Fin (n + 2))).succ : ℕ)
          rw [hsucc, hrn]
        have hd_eq : d₂ = d₁ := by
          rcases cycle_unique (n + 1) (S.erase M) hcard' hS' d₁ d₂ hd₁ hd₂ with
            ⟨c, hc⟩ | ⟨c, hc⟩
          · have hc0 : c = 0 := by
              have := d₁.injective ((hc 0).symm.trans hd0)
              simpa using this
            ext i
            exact congrArg Subtype.val (by simpa [hc0] using hc i)
          · have hc1 : c = 1 := by
              have h0 := d₁.injective ((hc 0).symm.trans hd0)
              rw [fin_rev_eq_neg_sub] at h0
              have : -1 + c = 0 := by simpa using h0
              calc c = (-1 + c) + 1 := by abel
                _ = 1 := by rw [this, zero_add]
            have h1n : (1 : Fin (n + 2)) = -1 := by
              have hn := d₁.injective ((hc (-1)).symm.trans hdn)
              rw [hc1, fin_rev_eq_neg_sub] at hn
              simpa using hn
            have hn0 : n = 0 := by
              have := congrArg Fin.val h1n
              rw [fin_val_one, fin_val_neg_one] at this
              omega
            subst hn0
            ext i
            have hi : Fin.rev i + 1 = i := by fin_cases i <;> rfl
            exact congrArg Subtype.val (by simpa [hc1, hi] using hc i)
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · exact hr₂0.trans hr₁0.symm
        · exact congrArg (fun x : S.erase M ↦ (x : ℕ)) (congrFun (congrArg DFunLike.coe hd_eq) i)
      -- By `good_partner_eq_or_eq`, `q₂ 1` is either `q₁ 1` or `q₁ (-1)`.
      rcases good_partner_eq_or_eq hMprime
          (hlt_of_ne0 q₁ hq₁0 h1_ne_0) (hlt_of_ne0 q₁ hq₁0 hneg1_ne_0)
          (hlt_of_ne0 q₂ hq₂0 h1_ne_0) hq1_ne hgood_q₁1 hgood_q₁n hgood_q₂1 with h1 | h1
      · -- Same orientation: `q₂ 1 = q₁ 1`, hence `q₂ (-1) = q₁ (-1)`.
        have h1' : q₂ 1 = q₁ 1 := Subtype.ext h1
        have hn' : q₂ (-1) = q₁ (-1) := by
          rcases good_partner_eq_or_eq hMprime
              (hlt_of_ne0 q₁ hq₁0 h1_ne_0) (hlt_of_ne0 q₁ hq₁0 hneg1_ne_0)
              (hlt_of_ne0 q₂ hq₂0 hneg1_ne_0) hq1_ne hgood_q₁1 hgood_q₁n hgood_q₂n with h | h
          · exact absurd (q₂.injective (Subtype.ext (h.trans h1.symm))) h1_ne_neg1.symm
          · exact Subtype.ext h
        have hq_eq : q₂ = q₁ := h_eq_of_aligned q₁ q₂ hq₁ hq₂ hq₁0 hq₂0 h1' hn'
        left
        refine ⟨a - b, fun j ↦ ?_⟩
        have := congrFun (congrArg DFunLike.coe hq_eq) (j - b)
        have hidx : j - b + a = j + (a - b) := by abel
        simpa [q₁, q₂, sub_add_cancel, hidx] using this
      · -- Opposite orientation: reflect `q₂` around `0`.
        let q₂' : Fin (n + 3) ≃ S := (Equiv.neg (Fin (n + 3))).trans q₂
        have hq₂' : GoodCycle k q₂' := goodCycle_neg hq₂
        have hq₂'0 : (q₂' 0 : ℕ) = M := by simpa [q₂'] using hq₂0
        have hn' : q₂' (-1) = q₁ (-1) := by
          simpa [q₂'] using Subtype.ext h1
        have h1' : q₂' 1 = q₁ 1 := by
          rcases good_partner_eq_or_eq hMprime
              (hlt_of_ne0 q₁ hq₁0 h1_ne_0) (hlt_of_ne0 q₁ hq₁0 hneg1_ne_0)
              (hlt_of_ne0 q₂ hq₂0 hneg1_ne_0) hq1_ne hgood_q₁1 hgood_q₁n hgood_q₂n with h | h
          · simpa [q₂'] using Subtype.ext h
          · exact absurd (q₂.injective (Subtype.ext (h.trans h1.symm))) h1_ne_neg1.symm
        have hq_eq : q₂' = q₁ := h_eq_of_aligned q₁ q₂' hq₁ hq₂' hq₁0 hq₂'0 h1' hn'
        right
        refine ⟨1 + a + b, fun j ↦ ?_⟩
        have := congrFun (congrArg DFunLike.coe hq_eq) (b - j)
        have hidx : b - j + a = Fin.rev j + (1 + a + b) := by
          rw [fin_rev_eq_neg_sub]; abel
        have hidx2 : -(b - j) + b = j := by abel
        simpa [q₁, q₂', q₂, hidx, hidx2] using this

-- snip end

problem imo2023_p3
    {k : ℕ} (_hk : 0 < k) (S : Finset ℕ) (hne : S.Nonempty)
    (hS : ∀ p ∈ S, Odd p ∧ Nat.Prime p)
    {p₁ p₂ : Fin #S ≃ S} (hp₁ : Condition k S p₁) (hp₂ : Condition k S p₂) :
    (∃ i, ∀ j, p₂ j = p₁ (j + i)) ∨ ∃ i, ∀ j, p₂ j = p₁ (Fin.rev j + i) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
  have : NeZero #S := ⟨(Finset.card_pos.mpr hne).ne'⟩
  have hp₁' : GoodCycle k p₁ := fun j ↦ let ⟨_, _, h⟩ := hp₁ j; ⟨_, h⟩
  have hp₂' : GoodCycle k p₂ := fun j ↦ let ⟨_, _, h⟩ := hp₂ j; ⟨_, h⟩
  let e : Fin (n + 1) ≃ Fin #S := Fin.castOrderIso hn.symm |>.toEquiv
  have he_add : ∀ x y : Fin (n + 1), e (x + y) = e x + e y := fun x y ↦ by
    ext; simp [e, Fin.val_add, hn]
  have he_rev : ∀ x : Fin (n + 1), e (Fin.rev x) = Fin.rev (e x) := fun x ↦ by
    ext; simp [e, Fin.val_rev, hn]
  have he_one : e 1 = 1 := by ext; simp [e, hn]
  have h1 : GoodCycle k (e.trans p₁) := fun j ↦ by
    simpa [he_add, he_one] using hp₁' (e j)
  have h2 : GoodCycle k (e.trans p₂) := fun j ↦ by
    simpa [he_add, he_one] using hp₂' (e j)
  rcases cycle_unique n S hn (fun p hp ↦ (hS p hp).2) (e.trans p₁) (e.trans p₂) h1 h2 with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    refine ⟨e i, fun j ↦ ?_⟩
    simpa [he_add] using hi (e.symm j)
  · right
    refine ⟨e i, fun j ↦ ?_⟩
    simpa [he_add, he_rev] using hi (e.symm j)

end Imo2022P3
