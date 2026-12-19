/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2013, Problem 6

Let n ≥ 3 be an integer, and consider a circle with n + 1 equally spaced points marked
on it. Consider all labellings of these points with the numbers 0, 1, ..., n such that
each label is used exactly once; two such labellings are considered to be the same if
one can be obtained from the other by a rotation of the circle. A labelling is called
beautiful if, for any four labels a < b < c < d with a + d = b + c, the chord joining
the points labelled a and d does not intersect the chord joining the points labelled
b and c.

Let M be the number of beautiful labellings, and let N be the number of ordered pairs
(x, y) of positive integers such that x + y ≤ n and gcd(x, y) = 1. Prove that

  M = N + 1.
-/

open Finset

namespace Imo2013P6

/-- A labelling of the `n + 1` points: `σ k` is the position of the label `k`, where the
positions are numbered in order around the circle. -/
abbrev Labelling (n : ℕ) := Equiv.Perm (Fin (n + 1))

/-- No chord joining labels `a` and `d` intersects a chord joining labels `b` and `c`
whenever `a < b < c < d` and `a + d = b + c`. -/
def Beautiful {n : ℕ} (σ : Labelling n) : Prop :=
  ∀ a b c d : Fin (n + 1), a < b → b < c → c < d → a.val + d.val = b.val + c.val →
    ¬(sbtw (σ a) (σ b) (σ d) ∧ sbtw (σ d) (σ c) (σ a) ∨
      sbtw (σ a) (σ c) (σ d) ∧ sbtw (σ d) (σ b) (σ a))

/-- Two labellings are the same arrangement if one is a rotation of the other. -/
def rotation (n : ℕ) : Setoid (Labelling n) where
  r σ τ := ∃ k, ∀ a, τ a = σ a + k
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun _ ↦ (add_zero _).symm⟩
      symm := fun ⟨k, h⟩ ↦ ⟨-k, fun a ↦ by rw [h a, add_neg_cancel_right]⟩
      trans := fun ⟨k, h⟩ ⟨l, h'⟩ ↦ ⟨k + l, fun a ↦ by rw [h' a, h a, add_assoc]⟩ }

/-- The number of beautiful arrangements. -/
noncomputable def M (n : ℕ) : ℕ :=
  Nat.card {q : Quotient (rotation n) // ∃ σ, Quotient.mk (rotation n) σ = q ∧ Beautiful σ}

/-- The number of ordered pairs of positive integers `(x, y)` with `x + y ≤ n` and
`gcd(x, y) = 1`. -/
noncomputable def N (n : ℕ) : ℕ :=
  Nat.card {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ n ∧ Nat.Coprime p.1 p.2}

snip begin

/-
# Solution

Rotate each arrangement to put label `0` in position `0`. We can now work with the
linear order of the positive labels. The key observation is that when we insert
`n + 1`, just **one comparison** with any old positive label determines all the others.
Indeed, for every `0 < i < n` we have

    (i - 1) + (n + 1) = i + n.

Thus `n + 1` is between `i` and `n` exactly when `i - 1` is. The old order tells us
which labels are on the same side of `n + 1` as `n` (`OrdEq.extend`).

For coprime positive `a, b ≤ n` with `n < a + b`, put label `k` at position
`θ a b k = k * a⁻¹ mod (a + b)` in a regular polygon. Equal label sums give parallel
chords, so the arrangement is beautiful. The first and last positive labels are
`a` and `b`, at positions `1` and `a + b - 1`. This also gives uniqueness.

We prove by induction that these models give every beautiful order (`classify`).
Suppose the old order is given by `(a, b)`.

* If `n + 1 < a + b`, the model places the new label strictly between `a` and `b`.
  Every insertion must agree with it in at least one of these two comparisons,
  so the model is the only possible extension (`interior`).
* If `n + 1 = a + b`, consider the models `(n + 1, b)` and `(a, n + 1)`, which put
  the new label first and last respectively. Why do they both give the old order
  on restriction? By induction each restriction has parameters whose sum must be
  `n + 1`, since a larger sum would force an interior insertion by the first case.
  The unchanged end then determines the other parameter (`parent`). We can now
  choose the model that agrees on the comparison with `n`.

So the number of beautiful arrangements is the number of coprime pairs `(a, b)` with
`a, b ≤ n < a + b`. The coprime pairs with `a, b ≤ n` are `(1, 1)`, the pairs
`(a, a + c)` and the pairs `(c + b, b)`, where `(a, c)` and `(c, b)` are coprime with sum
at most `n`; there are `2N + 1` of them, of which `N` have `a + b ≤ n`.
-/

/-- After cutting the circle at zero, the chords do not cross precisely when
`a` and `d` are either both between `b` and `c` or both outside that interval. -/
def Beau (n : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d ≤ n → a + d = b + c →
    ((g b < g d ↔ g c < g d) ↔ (g a < g b ↔ g a < g c))

/-- Positions need not be consecutive, so we can simply forget the largest label. -/
structure Arrangement (n : ℕ) (g : ℕ → ℕ) : Prop where
  zero : g 0 = 0
  inj : ∀ {i j}, i ≤ n → j ≤ n → g i = g j → i = j
  beau : Beau n g

def OrdEq (n : ℕ) (g h : ℕ → ℕ) : Prop :=
  ∀ i j, i ≤ n → j ≤ n → (g i < g j ↔ h i < h j)

section order

variable {n : ℕ} {g h k : ℕ → ℕ}

lemma OrdEq.trans (gh : OrdEq n g h) (hk : OrdEq n h k) : OrdEq n g k :=
  fun i j hi hj ↦ (gh i j hi hj).trans (hk i j hi hj)

lemma OrdEq.symm (gh : OrdEq n g h) : OrdEq n h g :=
  fun i j hi hj ↦ (gh i j hi hj).symm

lemma Beau.of_ordEq (hg : Beau n g) (ho : OrdEq n g h) : Beau n h := by
  intro x y z w hxy hyz hzw hw hsum
  have hz := hzw.le.trans hw
  have hy := hyz.le.trans hz
  have hx := hxy.le.trans hy
  rw [← ho y w hy hw, ← ho z w hz hw, ← ho x y hx hy, ← ho x z hx hz]
  exact hg x y z w hxy hyz hzw hw hsum

lemma Arrangement.restrict (hg : Arrangement (n + 1) g) : Arrangement n g where
  zero := hg.zero
  inj hi hj := hg.inj (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj)
  beau x y z w hxy hyz hzw hw := hg.beau x y z w hxy hyz hzw (Nat.le_succ_of_le hw)

lemma Arrangement.pos (hg : Arrangement n g) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) : 0 < g i :=
  Nat.pos_of_ne_zero fun e ↦ hi.ne' (hg.inj hin (Nat.zero_le _) (e.trans hg.zero.symm))

lemma Arrangement.ne_new (hg : Arrangement (n + 1) g) {i : ℕ} (hi : i ≤ n) :
    g i ≠ g (n + 1) :=
  fun e ↦ (Nat.lt_succ_of_le hi).ne (hg.inj (Nat.le_succ_of_le hi) le_rfl e)

/-- The chord with endpoints `i - 1` and `n + 1` tells us whether `i` and `n`
are on the same side of the new label in the linear order. -/
lemma Beau.sameSide (hg : Beau (n + 1) g) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    (g i < g (n + 1) ↔ g n < g (n + 1)) ↔ (g (i - 1) < g i ↔ g (i - 1) < g n) := by
  rcases hin.eq_or_lt with rfl | h
  · simp
  exact hg _ _ _ _ (by omega) h (Nat.lt_succ_self _) le_rfl (by omega)

/-- Two extensions agree on all comparisons with positive labels or reverse all
of them. In particular, a single agreement determines the extension. -/
lemma OrdEq.extend (ho : OrdEq n g h) (hg : Arrangement (n + 1) g)
    (hh : Arrangement (n + 1) h) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (agree : g k < g (n + 1) ↔ h k < h (n + 1)) : OrdEq (n + 1) g h := by
  have side (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
      (g i < g (n + 1) ↔ g n < g (n + 1)) ↔ (h i < h (n + 1) ↔ h n < h (n + 1)) := by
    have hx := (Nat.sub_le i 1).trans hin
    rw [hg.beau.sameSide hi hin, hh.beau.sameSide hi hin, ho _ _ hx hin, ho _ _ hx le_rfl]
  have last (i : ℕ) (hin : i ≤ n) : g i < g (n + 1) ↔ h i < h (n + 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hg.zero, hh.zero]
      exact iff_of_true (hg.pos (Nat.succ_pos _) le_rfl) (hh.pos (Nat.succ_pos _) le_rfl)
    have hn := side k hk hkn
    have hi' := side i hi hin
    grind only
  intro i j hi hj
  rcases hi.eq_or_lt with rfl | hi <;> rcases hj.eq_or_lt with rfl | hj
  · simp
  · have hj' := Nat.le_of_lt_succ hj
    have hg' := hg.ne_new hj'
    have hh' := hh.ne_new hj'
    have := last j hj'
    omega
  · exact last i (Nat.le_of_lt_succ hi)
  · exact ho i j (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)

end order

/-- The position of the label `k` in the arrangement with parameters `a`, `b`. -/
def θ (a b k : ℕ) : ℕ := ((k : ZMod (a + b)) * (a : ZMod (a + b))⁻¹).val

section theta

variable {a b : ℕ}

lemma θ_lt (ha : 0 < a) (k : ℕ) : θ a b k < a + b := by
  have : NeZero (a + b) := ⟨(Nat.add_pos_left ha b).ne'⟩
  exact ZMod.val_lt _

lemma θ_spec (ha : 0 < a) (hab : Nat.Coprime a b) (k : ℕ) : θ a b k * a ≡ k [MOD a + b] := by
  have : NeZero (a + b) := ⟨(Nat.add_pos_left ha b).ne'⟩
  have hc : Nat.Coprime a (a + b) := by simpa using hab
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, θ, ZMod.natCast_zmod_val, mul_assoc,
    mul_comm _ (a : ZMod (a + b)), ZMod.coe_mul_inv_eq_one a hc, mul_one]

lemma θ_unique (ha : 0 < a) (hab : Nat.Coprime a b) {s k : ℕ} (hs : s < a + b)
    (h : s * a ≡ k [MOD a + b]) : θ a b k = s := by
  have hc : Nat.gcd (a + b) a = 1 := by rw [Nat.gcd_comm]; simpa using hab
  exact (Nat.ModEq.cancel_right_of_coprime hc ((θ_spec ha hab k).trans h.symm)).eq_of_lt_of_lt
    (θ_lt ha k) hs

lemma θ_zero (ha : 0 < a) (hab : Nat.Coprime a b) : θ a b 0 = 0 :=
  θ_unique ha hab (by omega) (by rw [zero_mul])

lemma θ_left (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) : θ a b a = 1 :=
  θ_unique ha hab (by omega) (by rw [one_mul])

lemma θ_inj (ha : 0 < a) (hab : Nat.Coprime a b) {j k : ℕ} (hj : j < a + b) (hk : k < a + b)
    (h : θ a b j = θ a b k) : j = k := by
  have h1 := θ_spec ha hab j
  rw [h] at h1
  exact (h1.symm.trans (θ_spec ha hab k)).eq_of_lt_of_lt hj hk

lemma θ_right (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) : θ a b b = a + b - 1 := by
  refine θ_unique ha hab (by omega) ?_
  apply Nat.ModEq.add_right_cancel' a
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), add_comm b]
  simp [Nat.ModEq]

/-- In a regular polygon equal sums modulo the number of vertices give parallel
chords. If the sums differ, they differ by at least one full turn. -/
lemma parallel {m x y z w : ℕ} (hx : x < m) (hy : y < m) (hz : z < m) (hw : w < m)
    (h : x + w ≡ y + z [MOD m]) : (y < w ↔ z < w) ↔ (x < y ↔ x < z) := by
  rcases lt_trichotomy (x + w) (y + z) with hlt | he | hgt
  · have := h.add_le_of_lt hlt
    omega
  · omega
  · have := h.symm.add_le_of_lt hgt
    omega

lemma arrangement_θ {n : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (hn : n < a + b) :
    Arrangement n (θ a b) where
  zero := θ_zero ha hab
  inj hi hj := θ_inj ha hab (hi.trans_lt hn) (hj.trans_lt hn)
  beau x y z w _ _ _ _ hsum := by
    refine parallel (θ_lt ha _) (θ_lt ha _) (θ_lt ha _) (θ_lt ha _) ?_
    have hc : Nat.gcd (a + b) a = 1 := by rw [Nat.gcd_comm]; simpa using hab
    apply Nat.ModEq.cancel_right_of_coprime hc
    rw [add_mul, add_mul]
    exact (((θ_spec ha hab x).add (θ_spec ha hab w)).trans (by rw [hsum])).trans
      ((θ_spec ha hab y).add (θ_spec ha hab z)).symm

end theta

/-- All coprime pairs in the square. -/
def square (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ Icc 1 n ×ˢ Icc 1 n | Nat.Coprime p.1 p.2}

/-- The pairs parametrising beautiful arrangements. -/
def U (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ square n | n < p.1 + p.2}

/-- The pairs counted by `N`. -/
def L (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ square n | p.1 + p.2 ≤ n}

lemma mem_U {n a b : ℕ} :
    (a, b) ∈ U n ↔ 0 < a ∧ a ≤ n ∧ 0 < b ∧ b ≤ n ∧ n < a + b ∧ Nat.Coprime a b := by
  simp only [U, square, mem_filter, mem_product, mem_Icc]
  omega

lemma mem_L {n a b : ℕ} :
    (a, b) ∈ L n ↔ 0 < a ∧ 0 < b ∧ a + b ≤ n ∧ Nat.Coprime a b := by
  simp only [L, square, mem_filter, mem_product, mem_Icc]
  omega

section classification

variable {n a b : ℕ} {g : ℕ → ℕ}

def Ends (n : ℕ) (g : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → g a ≤ g i ∧ g i ≤ g b

/-- The first and last positive labels of the model are `a` and `b`. -/
lemma OrdEq.bounds (ho : OrdEq n g (θ a b)) (hu : (a, b) ∈ U n) : Ends n g a b := by
  intro i hi hin
  obtain ⟨ha, han, hb, hbn, hlt, hc⟩ := mem_U.1 hu
  rw [← not_lt, ← not_lt, ho i a hin han, ho b i hbn hin,
    θ_left ha hb hc, θ_right ha hb hc]
  exact ⟨not_lt.mpr ((arrangement_θ ha hc hlt).pos hi hin),
    not_lt.mpr (Nat.le_pred_of_lt (θ_lt ha _))⟩

lemma ends_θ (hu : (a, b) ∈ U n) : Ends n (θ a b) a b :=
  OrdEq.bounds (fun _ _ _ _ ↦ Iff.rfl) hu

lemma mem_U_succ (hu : (a, b) ∈ U n) (hm : n + 1 < a + b) : (a, b) ∈ U (n + 1) := by
  obtain ⟨ha, han, hb, hbn, _, hc⟩ := mem_U.mp hu
  exact mem_U.mpr ⟨ha, Nat.le_succ_of_le han, hb, Nat.le_succ_of_le hbn, hm, hc⟩

/-- As long as there is room in the polygon, the model extends uniquely.
The new point lies between `a` and `b`, so at least one comparison must agree. -/
lemma interior (hg : Arrangement (n + 1) g) (hu : (a, b) ∈ U n)
    (ho : OrdEq n g (θ a b)) (hm : n + 1 < a + b) : OrdEq (n + 1) g (θ a b) := by
  obtain ⟨ha, han, hb, hbn, _, hc⟩ := mem_U.mp hu
  have ht := arrangement_θ ha hc hm
  obtain ⟨hl, hr⟩ := ends_θ (mem_U_succ hu hm) (n + 1) (Nat.succ_pos _) le_rfl
  rcases lt_or_ge (g a) (g (n + 1)) with h | h
  · exact ho.extend hg ht ha han (iff_of_true h (hl.lt_of_ne (ht.ne_new han)))
  · have h' := h.trans (ho.bounds hu b hb hbn).1
    exact ho.extend hg ht hb hbn (iff_of_false (not_lt.mpr h') (not_lt.mpr hr))

def Classified (n : ℕ) : Prop :=
  ∀ {g : ℕ → ℕ}, Arrangement n g → ∃ a b, (a, b) ∈ U n ∧ OrdEq n g (θ a b)

/-- If an extension puts the new label at an end, the old parameters must sum
to `n + 1`. The other end then determines both old parameters. -/
lemma parent (ih : Classified n) (hg : Arrangement (n + 1) g) (hu : (a, b) ∈ U n)
    (hs : a + b = n + 1)
    (ends : Ends (n + 1) g (n + 1) b ∨ Ends (n + 1) g a (n + 1)) :
    OrdEq n g (θ a b) := by
  obtain ⟨c, d, hv, ho⟩ := ih hg.restrict
  obtain ⟨ha, han, hb, hbn, _, _⟩ := mem_U.1 hu
  obtain ⟨hc, hcn, hd, hdn, hlt, _⟩ := mem_U.mp hv
  have he : c + d = n + 1 := by
    by_contra h
    have hm : n + 1 < c + d := by omega
    have hi := (interior hg hv ho hm).bounds (mem_U_succ hv hm)
    obtain ⟨hl, hr⟩ := hi (n + 1) (Nat.succ_pos _) le_rfl
    rcases ends with first | last
    · exact hg.ne_new hcn (le_antisymm hl (first c hc (Nat.le_succ_of_le hcn)).1)
    · exact hg.ne_new hdn (le_antisymm (last d hd (Nat.le_succ_of_le hdn)).2 hr)
  rcases ends with hl | hr
  · have h := hg.restrict.inj hbn hdn (le_antisymm (ho.bounds hv b hb hbn).2
      (hl d hd (Nat.le_succ_of_le hdn)).2)
    rwa [show a = c by omega, h]
  · have h := hg.restrict.inj hcn han (le_antisymm (ho.bounds hv a ha han).1
      (hr c hc (Nat.le_succ_of_le hcn)).1)
    rwa [← h, show b = d by omega]

theorem classify (hn : 1 ≤ n) : Classified n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro g hg
    have hc := Nat.coprime_one_left 1
    refine ⟨1, 1, mem_U.mpr ⟨one_pos, le_rfl, one_pos, le_rfl, by decide, hc⟩, ?_⟩
    have h := hg.pos one_pos le_rfl
    intro i j hi hj
    interval_cases i <;> interval_cases j <;>
      simp [hg.zero, θ_zero one_pos hc, θ_left one_pos one_pos hc, h]
  | succ n hn ih =>
    intro g hg
    obtain ⟨a, b, hu, ho⟩ := ih hg.restrict
    obtain ⟨ha, han, hb, hbn, hlt, hc⟩ := mem_U.1 hu
    rcases (show n + 1 ≤ a + b from hlt).lt_or_eq with hm | hs
    · exact ⟨a, b, mem_U_succ hu hm, interior hg hu ho hm⟩
    · -- Both choices of end are possible. Compare the new label with `n`.
      rcases lt_or_ge (g n) (g (n + 1)) with h | h
      · have hc' : Nat.Coprime a (n + 1) := by rw [hs]; simpa using hc
        have hm : n + 1 < a + (n + 1) := by omega
        have hv : (a, n + 1) ∈ U (n + 1) :=
          mem_U.mpr ⟨ha, Nat.le_succ_of_le han, Nat.succ_pos n, le_rfl, hm, hc'⟩
        have ht := arrangement_θ ha hc' hm
        have hp := parent ih ht hu hs.symm (.inr (ends_θ hv))
        have he := (ends_θ hv n hn (Nat.le_succ n)).2
        refine ⟨_, _, hv, (ho.trans hp.symm).extend hg ht hn le_rfl ?_⟩
        exact iff_of_true h (he.lt_of_ne (ht.ne_new le_rfl))
      · have hc' : Nat.Coprime (n + 1) b := by rw [hs]; simpa using hc
        have hm : n + 1 < n + 1 + b := by omega
        have hv : (n + 1, b) ∈ U (n + 1) :=
          mem_U.mpr ⟨Nat.succ_pos n, le_rfl, hb, Nat.le_succ_of_le hbn, hm, hc'⟩
        have ht := arrangement_θ (Nat.succ_pos n) hc' hm
        have hp := parent ih ht hu hs.symm (.inl (ends_θ hv))
        have he := (ends_θ hv n hn (Nat.le_succ n)).1
        refine ⟨_, _, hv, (ho.trans hp.symm).extend hg ht hn le_rfl ?_⟩
        exact iff_of_false (not_lt.mpr h) (not_lt.mpr he)

end classification

/-! ### From labellings to arrangements of `0, …, n` -/

section bridge

variable {n : ℕ}

/-- The position of the label `k`, as a natural number. -/
def pos (σ : Labelling n) (k : ℕ) : ℕ := if h : k < n + 1 then (σ ⟨k, h⟩).val else 0

lemma pos_mk (σ : Labelling n) {k : ℕ} (h : k < n + 1) : pos σ k = (σ ⟨k, h⟩).val := by
  simp only [pos, h, ↓reduceDIte]

lemma pos_val (σ : Labelling n) (a : Fin (n + 1)) : pos σ a.val = (σ a).val := pos_mk σ a.isLt

lemma pos_inj (σ : Labelling n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : pos σ i = pos σ j) :
    i = j := by
  rw [pos_mk σ (Nat.lt_succ_of_le hi), pos_mk σ (Nat.lt_succ_of_le hj)] at h
  simpa using σ.injective (Fin.val_injective h)

lemma cross_iff {p q r s : Fin (n + 1)} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hpq : p ≠ q) :
    ¬(sbtw p r q ∧ sbtw q s p ∨ sbtw p s q ∧ sbtw q r p) ↔
      ((r.val < q.val ↔ s.val < q.val) ↔ (p.val < r.val ↔ p.val < s.val)) := by
  have h1 := Fin.val_ne_of_ne hpr
  have h2 := Fin.val_ne_of_ne hps
  have h3 := Fin.val_ne_of_ne hqr
  have h4 := Fin.val_ne_of_ne hqs
  have h5 := Fin.val_ne_of_ne hpq
  simp only [Fin.sbtw_iff, Fin.lt_def]
  lia

lemma beautiful_iff (σ : Labelling n) : Beautiful σ ↔ Beau n (pos σ) := by
  have key : ∀ a b c d : Fin (n + 1), a < b → b < c → c < d →
      (¬(sbtw (σ a) (σ b) (σ d) ∧ sbtw (σ d) (σ c) (σ a) ∨
        sbtw (σ a) (σ c) (σ d) ∧ sbtw (σ d) (σ b) (σ a)) ↔
      ((pos σ b < pos σ d ↔ pos σ c < pos σ d) ↔
        (pos σ a < pos σ b ↔ pos σ a < pos σ c))) := by
    intro a b c d hab hbc hcd
    rw [pos_val, pos_val, pos_val, pos_val]
    exact cross_iff (σ.injective.ne hab.ne) (σ.injective.ne (hab.trans hbc).ne)
      (σ.injective.ne (hbc.trans hcd).ne') (σ.injective.ne hcd.ne')
      (σ.injective.ne (hab.trans (hbc.trans hcd)).ne)
  constructor
  · intro h x y z w hxy hyz hzw hw hsum
    exact (key ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ ⟨w, by omega⟩ hxy hyz hzw).1
      (h _ _ _ _ hxy hyz hzw hsum)
  · intro h a b c d hab hbc hcd hsum
    exact (key a b c d hab hbc hcd).2
      (h a b c d hab hbc hcd (Nat.lt_succ_iff.1 d.isLt) hsum)

lemma sbtw_add_right (p q r k : Fin (n + 1)) : sbtw (p + k) (q + k) (r + k) ↔ sbtw p q r := by
  have hp := p.isLt
  have hq := q.isLt
  have hr := r.isLt
  have hk := k.isLt
  simp only [Fin.sbtw_iff, Fin.lt_def, Fin.val_add_eq_ite]
  split_ifs <;> lia

lemma Beautiful.rotate {σ : Labelling n} (h : Beautiful σ) (k : Fin (n + 1)) :
    Beautiful (σ.trans (Equiv.addRight k)) := by
  intro a b c d hab hbc hcd hsum
  simpa only [Equiv.trans_apply, Equiv.coe_addRight, sbtw_add_right] using
    h a b c d hab hbc hcd hsum

/-- The order determines a permutation, since an increasing permutation is the identity. -/
lemma OrdEq.labelling {σ τ : Labelling n} (ho : OrdEq n (pos σ) (pos τ)) : σ = τ := by
  have hm : StrictMono (fun i ↦ τ (σ.symm i)) := by
    intro i j hij
    have h := ho (σ.symm i).val (σ.symm j).val (Nat.le_of_lt_succ (σ.symm i).isLt)
      (Nat.le_of_lt_succ (σ.symm j).isLt)
    simp only [pos_val, Equiv.apply_symm_apply] at h
    exact h.mp hij
  exact Equiv.ext fun i ↦ by simpa using (congrFun hm.eq_id (σ i)).symm

abbrev Normal (n : ℕ) := {σ : Labelling n // σ 0 = 0 ∧ Beautiful σ}

lemma normal_arrangement (σ : Normal n) : Arrangement n (pos σ.val) where
  zero := (pos_val σ.val 0).trans (congrArg Fin.val σ.property.1)
  inj := fun hi hj ↦ pos_inj σ.val hi hj
  beau := (beautiful_iff σ.val).mp σ.property.2

/-- Sorting the model positions removes gaps without changing their order. -/
lemma exists_labelling (p : U n) :
    ∃ σ : Normal n, OrdEq n (pos σ.val) (θ p.val.1 p.val.2) := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨ha, _, _, _, hlt, hc⟩ := mem_U.1 hab
  have ht := arrangement_θ ha hc hlt
  let f : Fin (n + 1) → ℕ := fun i ↦ θ a b i.val
  have hf : Function.Injective f := fun i j h ↦
    Fin.val_injective (ht.inj (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)
  have hm : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  let σ : Labelling n := (Tuple.sort f).symm
  have hσ : ∀ i j, σ i < σ j ↔ f i < f j := by
    intro i j
    have := hm.lt_iff_lt (a := σ i) (b := σ j)
    simpa [σ] using this.symm
  have hord : OrdEq n (pos σ) (θ a b) := by
    intro i j hi hj
    rw [pos_mk σ (Nat.lt_succ_of_le hi), pos_mk σ (Nat.lt_succ_of_le hj)]
    exact hσ ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨⟨σ, ?_, (beautiful_iff σ).2 (ht.beau.of_ordEq hord.symm)⟩, hord⟩
  by_contra h
  have h1 : σ (σ.symm 0) < σ 0 := by
    rw [Equiv.apply_symm_apply]
    exact Fin.pos_of_ne_zero h
  have h0 : f 0 = 0 := ht.zero
  exact (Nat.not_lt_zero _) (((hσ _ _).1 h1).trans_eq h0)

lemma card_normal (hn : 1 ≤ n) : Nat.card (Normal n) = #(U n) := by
  rw [← Nat.card_eq_finsetCard]
  symm
  choose f hf using (exists_labelling (n := n))
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, hu⟩ ⟨⟨c, d⟩, hv⟩ he
    have ho : OrdEq n (θ a b) (θ c d) := by
      have ha := hf ⟨(a, b), hu⟩
      rw [he] at ha
      exact ha.symm.trans (hf ⟨(c, d), hv⟩)
    obtain ⟨ha, han, hb, hbn, hlt, hc⟩ := mem_U.mp hu
    obtain ⟨hc', hcn, hd, hdn, _, _⟩ := mem_U.mp hv
    have ht := arrangement_θ ha hc hlt
    exact Subtype.ext (Prod.ext
      (ht.inj han hcn (le_antisymm (ends_θ hu c hc' hcn).1 (ho.bounds hv a ha han).1))
      (ht.inj hbn hdn (le_antisymm (ho.bounds hv b hb hbn).2 (ends_θ hu d hd hdn).2)))
  · intro σ
    obtain ⟨a, b, hu, ho⟩ := classify hn (normal_arrangement σ)
    exact ⟨⟨(a, b), hu⟩, Subtype.ext ((hf ⟨(a, b), hu⟩).trans ho.symm).labelling⟩

end bridge

/-! ### Counting -/

lemma card_U {n : ℕ} (hn : 1 ≤ n) : #(U n) = #(L n) + 1 := by
  have split : #(U n) + #(L n) = #(square n) := by
    simpa only [U, L, not_lt] using
      (square n).card_filter_add_card_filter_not (fun p ↦ n < p.1 + p.2)
  -- The map (a, b) ↦ (a, a + b) fills the part of the square above its diagonal.
  have upper : #(L n) = #{p ∈ square n | p.1 < p.2} := by
    refine card_nbij (fun p ↦ (p.1, p.1 + p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      obtain ⟨ha, hb, hab, hc⟩ := mem_L.mp h
      simp only [mem_coe, square, mem_filter, mem_product, mem_Icc, Nat.coprime_self_add_right]
      exact ⟨⟨⟨⟨ha, by omega⟩, by omega, hab⟩, hc⟩, by omega⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨a, b⟩ h
      simp only [mem_coe, square, mem_filter, mem_product, mem_Icc] at h
      obtain ⟨⟨⟨⟨ha, _⟩, _, hb⟩, hab⟩, hlt⟩ := h
      obtain ⟨c, hc, rfl⟩ := exists_pos_add_of_lt' hlt
      exact ⟨(a, c), mem_L.mpr ⟨ha, hc, hb, Nat.coprime_self_add_right.mp hab⟩, rfl⟩
  have lower : #{p ∈ square n | p.2 < p.1} = #{p ∈ square n | p.1 < p.2} := by
    refine card_equiv (Equiv.prodComm ℕ ℕ) fun ⟨a, b⟩ ↦ ?_
    simp only [square, mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [Nat.coprime_comm, and_comm (a := a ∈ Icc 1 n)]
  -- The diagonal contributes just (1, 1).
  have diag : {p ∈ square n | ¬ p.1 < p.2} = insert (1, 1) {p ∈ square n | p.2 < p.1} := by
    ext ⟨a, b⟩
    by_cases h : a = b
    · subst b
      simp [square, Nat.coprime_self]
      omega
    · simp only [mem_filter, mem_insert, Prod.mk.injEq]
      grind only
  have count := (square n).card_filter_add_card_filter_not (fun p ↦ p.1 < p.2)
  rw [diag, card_insert_of_notMem (by simp), lower, ← upper] at count
  omega

snip end

problem imo2013_p6 (n : ℕ) (hn : 3 ≤ n) : M n = N n + 1 := by
  have hn1 : 1 ≤ n := by omega
  -- Each beautiful arrangement has a unique labelling with `0` in position `0`.
  have hM : M n = Nat.card (Normal n) := by
    symm
    refine Nat.card_eq_of_bijective
      (fun σ ↦ ⟨Quotient.mk (rotation n) σ.1, σ.1, rfl, σ.2.2⟩) ⟨?_, ?_⟩
    · rintro ⟨σ, hσ0, _⟩ ⟨τ, hτ0, _⟩ h
      obtain ⟨k, hk⟩ := Quotient.exact (Subtype.ext_iff.1 h)
      have hk0 : k = 0 := by
        have := hk 0
        rw [hσ0, hτ0, zero_add] at this
        exact this.symm
      refine Subtype.ext (Equiv.ext fun a ↦ ?_)
      rw [hk a, hk0, add_zero]
    · rintro ⟨q, σ, rfl, hσ⟩
      refine ⟨⟨σ.trans (Equiv.addRight (-σ 0)), by simp, hσ.rotate _⟩, Subtype.ext ?_⟩
      exact Quotient.sound ⟨σ 0, fun a ↦ by simp⟩
  have hN : N n = #(L n) := by
    exact Nat.subtype_card _ fun ⟨_, _⟩ ↦ mem_L
  rw [hM, card_normal hn1, hN, card_U hn1]

end Imo2013P6
