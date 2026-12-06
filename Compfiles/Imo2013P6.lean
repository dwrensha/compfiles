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

Say that a labelling is *normalised* if the label `0` is in position `0`; every
arrangement has exactly one normalised labelling.

For coprime positive integers `a`, `b`, let `θ a b k` be the residue of `k * a⁻¹` modulo
`a + b`. Putting the label `k` at the point `θ a b k` of a regular `(a + b)`-gon gives a
beautiful arrangement, because chords `{x, w}` and `{y, z}` with `x + w = y + z` are
then parallel. In it, `0` is followed by `a` and preceded by `b`.

We show by induction on `n` that every beautiful arrangement of `0, …, n` is ordered like
`θ a b` for a unique pair `(a, b)` with `a, b ≤ n < a + b` and `gcd(a, b) = 1`
(`classify`). Removing the label `n + 1` from an arrangement of `0, …, n + 1` leaves one
ordered like some `θ a b`.
  * If `a + b > n + 1`, then for each `y` we can find `z` and `x = y + z - (n + 1)` such
    that the chord condition for `x, y, z, n + 1` determines on which side of `y` the label
    `n + 1` lies, so it must lie where `θ a b` puts it.
  * If `a + b = n + 1`, the same argument shows that `n + 1` is next to `0`, and the
    arrangement is ordered like `θ (a + b) b` or `θ a (a + b)`.

So the number of beautiful arrangements is the number of coprime pairs `(a, b)` with
`a, b ≤ n < a + b`. The coprime pairs with `a, b ≤ n` are `(1, 1)`, the pairs
`(a, a + c)` and the pairs `(c + b, b)`, where `(a, c)` and `(c, b)` are coprime with sum
at most `n`; there are `2N + 1` of them, of which `N` have `a + b ≤ n`.
-/

/-- `y` is strictly between `x` and `z`. -/
def Btw (x y z : ℕ) : Prop := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

lemma cross_symm {p q r s : ℕ} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    (Btw p r q ↔ Btw p s q) ↔ (Btw r p s ↔ Btw r q s) := by
  unfold Btw; lia

lemma key {gx gy gz gw hx hy hz hw : ℕ}
    (g1 : gx ≠ gy) (g2 : gx ≠ gz) (g3 : gy ≠ gz) (g5 : gw ≠ gy) (g6 : gw ≠ gz)
    (h1 : hx ≠ hy) (h2 : hx ≠ hz) (h3 : hy ≠ hz) (h5 : hw ≠ hy) (h6 : hw ≠ hz)
    (exy : gx < gy ↔ hx < hy) (exz : gx < gz ↔ hx < hz) (eyz : gy < gz ↔ hy < hz)
    (bg : Btw gx gy gw ↔ Btw gx gz gw) (bh : Btw hx hy hw ↔ Btw hx hz hw)
    (my : ¬(gy < gw ↔ hy < hw)) (mz : gz < gw ↔ hz < hw) : False := by
  unfold Btw at *; lia

/-- The position of the label `k` in the arrangement with parameters `a`, `b`. -/
def θ (a b k : ℕ) : ℕ := ((k : ZMod (a + b)) * (a : ZMod (a + b))⁻¹).val

section theta

variable {a b : ℕ}

lemma θ_lt (ha : 0 < a) (k : ℕ) : θ a b k < a + b := by
  have : NeZero (a + b) := ⟨by lia⟩
  exact ZMod.val_lt _

lemma θ_spec (ha : 0 < a) (hab : Nat.Coprime a b) (k : ℕ) : θ a b k * a ≡ k [MOD a + b] := by
  have : NeZero (a + b) := ⟨by lia⟩
  have hc : Nat.Coprime a (a + b) := by simpa using hab
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, θ, ZMod.natCast_zmod_val, mul_assoc,
    mul_comm _ (a : ZMod (a + b)), ZMod.coe_mul_inv_eq_one a hc, mul_one]

lemma θ_unique (ha : 0 < a) (hab : Nat.Coprime a b) {s k : ℕ} (hs : s < a + b)
    (h : s * a ≡ k [MOD a + b]) : θ a b k = s := by
  have hc : Nat.gcd (a + b) a = 1 := by rw [Nat.gcd_comm]; simpa using hab
  exact (Nat.ModEq.cancel_right_of_coprime hc ((θ_spec ha hab k).trans h.symm)).eq_of_lt_of_lt
    (θ_lt ha k) hs

lemma θ_zero (ha : 0 < a) (hab : Nat.Coprime a b) : θ a b 0 = 0 :=
  θ_unique ha hab (by lia) (by rw [zero_mul])

lemma θ_left (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) : θ a b a = 1 :=
  θ_unique ha hab (by lia) (by rw [one_mul])

lemma θ_right (ha : 0 < a) (hab : Nat.Coprime a b) : θ a b b = a + b - 1 := by
  refine θ_unique ha hab (by lia) (Nat.ModEq.add_right_cancel' a ?_)
  have e : (a + b - 1) * a + a = (a + b) * a := by
    obtain ⟨c, hc⟩ : ∃ c, a + b = c + 1 := ⟨a + b - 1, by lia⟩
    rw [hc]; simp; ring
  rw [e, add_comm b a]
  exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm

lemma θ_inj (ha : 0 < a) (hab : Nat.Coprime a b) {j k : ℕ} (hj : j < a + b) (hk : k < a + b)
    (h : θ a b j = θ a b k) : j = k := by
  have h1 := θ_spec ha hab j
  rw [h] at h1
  exact (h1.symm.trans (θ_spec ha hab k)).eq_of_lt_of_lt hj hk

lemma θ_add (ha : 0 < a) (hab : Nat.Coprime a b) {x w y z : ℕ}
    (h : x + w ≡ y + z [MOD a + b]) :
    θ a b x + θ a b w ≡ θ a b y + θ a b z [MOD a + b] := by
  have hc : Nat.gcd (a + b) a = 1 := by rw [Nat.gcd_comm]; simpa using hab
  refine Nat.ModEq.cancel_right_of_coprime hc ?_
  rw [add_mul, add_mul]
  exact (((θ_spec ha hab x).add (θ_spec ha hab w)).trans h).trans
    ((θ_spec ha hab y).add (θ_spec ha hab z)).symm

end theta

/-- Reflection in the perpendicular bisector of a chord of a regular polygon. -/
lemma btw_reflect {m t t' r₁ r₂ : ℕ} (ht' : t' < m) (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (h : t + t' ≡ r₁ + r₂ [MOD m]) (hb : Btw r₁ t r₂) : Btw r₁ t' r₂ := by
  have hle : t ≤ r₁ + r₂ := by unfold Btw at hb; lia
  have h2 : t' ≡ r₁ + r₂ - t [MOD m] := by
    refine Nat.ModEq.add_right_cancel' t ?_
    rw [Nat.sub_add_cancel hle, add_comm]
    exact h
  have h3 : t' = r₁ + r₂ - t := h2.eq_of_lt_of_lt ht' (by unfold Btw at hb; lia)
  unfold Btw at *
  lia

/-- The condition of the problem, for the arrangement in which the label `k` is at
position `g k`. -/
def Beau (n : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → d ≤ n → a + d = b + c →
    (Btw (g a) (g b) (g d) ↔ Btw (g a) (g c) (g d))

/-- Two arrangements of `0, …, n` are the same. -/
def OrdEq (n : ℕ) (g h : ℕ → ℕ) : Prop := ∀ i j, i ≤ n → j ≤ n → (g i < g j ↔ h i < h j)

lemma beau_θ {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (n : ℕ) : Beau n (θ a b) := by
  intro x y z w _ _ _ _ hsum
  have h : θ a b y + θ a b z ≡ θ a b x + θ a b w [MOD a + b] :=
    θ_add ha hab (by rw [hsum])
  exact ⟨btw_reflect (θ_lt ha _) (θ_lt ha _) (θ_lt ha _) h,
    btw_reflect (θ_lt ha _) (θ_lt ha _) (θ_lt ha _) (by rw [add_comm (θ a b z)]; exact h)⟩

/-- The change of position when passing from parameters `(a, b)` to `(a + b, b)`. -/
def fL (a b r : ℕ) : ℕ := 2 * r - r * a / (a + b)

/-- The change of position when passing from parameters `(a, b)` to `(a, a + b)`. -/
def fR (a b r : ℕ) : ℕ := r + r * a / (a + b)

lemma div_le_add {a b r r' : ℕ} (ha : 0 < a) (h : r < r') :
    r' * a / (a + b) ≤ r * a / (a + b) + (r' - r) := by
  obtain ⟨d, rfl⟩ : ∃ d, r' = r + d := ⟨r' - r, by lia⟩
  rw [Nat.add_sub_cancel_left, ← Nat.add_mul_div_right _ _ (by lia : 0 < a + b), add_mul]
  exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by lia)) _)

lemma fL_strictMono {a b : ℕ} (ha : 0 < a) : StrictMono (fL a b) := by
  intro r r' h
  have h1 := div_le_add (b := b) ha h
  have h2 : r * a / (a + b) ≤ r :=
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right r (Nat.le_add_right a b))
  unfold fL
  lia

lemma fR_strictMono {a b : ℕ} : StrictMono (fR a b) := by
  intro r r' h
  have h1 : r * a / (a + b) ≤ r' * a / (a + b) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ h.le)
  unfold fR
  lia

section step

variable {a b : ℕ}

lemma θ_div (ha : 0 < a) (hab : Nat.Coprime a b) {k : ℕ} (hk : k < a + b) :
    θ a b k * a = (a + b) * (θ a b k * a / (a + b)) + k := by
  have h := θ_spec ha hab k
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk] at h
  have h2 := Nat.div_add_mod (θ a b k * a) (a + b)
  rw [h] at h2
  exact h2.symm

lemma θ_step_left (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {k : ℕ} (hk : k < a + b) :
    θ (a + b) b k = fL a b (θ a b k) := by
  have hr := θ_lt (b := b) ha k
  have hd := θ_div ha hab hk
  set r := θ a b k
  set W := r * a / (a + b)
  have hW : W ≤ r :=
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right r (Nat.le_add_right a b))
  obtain ⟨d, hdr⟩ : ∃ d, r = W + d := ⟨r - W, by lia⟩
  have hs : fL a b r = r + d := by unfold fL; lia
  have hNd : (a + b) * d = k + r * b := by
    have : (a + b) * d + (a + b) * W = (k + r * b) + (a + b) * W := by
      rw [← mul_add, add_comm d W, ← hdr]; linear_combination hd
    exact Nat.add_right_cancel this
  have hdb : d < b + 1 := by
    have h1 : r * b < (a + b) * b := Nat.mul_lt_mul_of_pos_right hr hb
    exact Nat.lt_of_mul_lt_mul_left (a := a + b) (by lia)
  refine (θ_unique (by lia) (by simpa using hab) (s := r + d) (by lia) ?_).trans hs.symm
  have e : (r + d) * (a + b) = k + r * (a + b + b) := by
    linear_combination hNd
  rw [Nat.ModEq, e, Nat.add_mul_mod_self_right]

lemma θ_step_right (ha : 0 < a) (hab : Nat.Coprime a b) {k : ℕ} (hk : k < a + b) :
    θ a (a + b) k = fR a b (θ a b k) := by
  have hr := θ_lt (b := b) ha k
  have hd := θ_div ha hab hk
  set r := θ a b k
  set W := r * a / (a + b)
  have hW : W < a := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hr ha)
  refine θ_unique ha (by simpa using hab) (s := fR a b r)
    ((Nat.add_lt_add hr hW).trans_eq (by ring)) ?_
  have e : fR a b r * a = k + W * (a + (a + b)) := by
    unfold fR
    linear_combination hd
  rw [Nat.ModEq, e, Nat.add_mul_mod_self_right]

lemma ordEq_left (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {n : ℕ} (hn : n < a + b) :
    OrdEq n (θ a b) (θ (a + b) b) := by
  intro i j hi hj
  rw [θ_step_left ha hb hab (by lia), θ_step_left ha hb hab (by lia),
    (fL_strictMono ha).lt_iff_lt]

lemma ordEq_right (ha : 0 < a) (hab : Nat.Coprime a b) {n : ℕ} (hn : n < a + b) :
    OrdEq n (θ a b) (θ a (a + b)) := by
  intro i j hi hj
  rw [θ_step_right ha hab (by lia), θ_step_right ha hab (by lia), fR_strictMono.lt_iff_lt]

end step

lemma OrdEq.trans {n : ℕ} {g h k : ℕ → ℕ} (h1 : OrdEq n g h) (h2 : OrdEq n h k) : OrdEq n g k :=
  fun i j hi hj ↦ (h1 i j hi hj).trans (h2 i j hi hj)

/-- Choose `y` and `z` with a large sum, given one of each kind. -/
lemma exists_pair {n : ℕ} (hn : 1 ≤ n) (D : ℕ → Prop) {y₀ z₀ : ℕ} (hy₀ : 1 ≤ y₀) (hy₀' : y₀ ≤ n)
    (hz₀ : 1 ≤ z₀) (hz₀' : z₀ ≤ n) (hDy : D y₀) (hDz : ¬ D z₀) :
    ∃ y z, 1 ≤ y ∧ y ≤ n ∧ 1 ≤ z ∧ z ≤ n ∧ D y ∧ ¬ D z ∧ n + 1 ≤ y + z := by
  by_cases hD : D n
  · exact ⟨n, z₀, hn, le_rfl, hz₀, hz₀', hD, hDz, by lia⟩
  · exact ⟨y₀, n, hy₀, hy₀', hn, le_rfl, hDy, hD, by lia⟩

/-- Every beautiful arrangement of `0, …, n` in which `0` comes first is one of the
arrangements `θ a b`. -/
theorem classify (n : ℕ) (hn : 1 ≤ n) : ∀ g : ℕ → ℕ,
    (∀ i j, i ≤ n → j ≤ n → g i = g j → i = j) → (∀ k, 1 ≤ k → k ≤ n → g 0 < g k) → Beau n g →
    ∃ a b, 0 < a ∧ a ≤ n ∧ 0 < b ∧ b ≤ n ∧ n < a + b ∧ Nat.Coprime a b ∧ OrdEq n g (θ a b) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro g _ h0 _
    refine ⟨1, 1, by lia, by lia, by lia, by lia, by lia, Nat.coprime_one_left 1, ?_⟩
    have e0 : θ 1 1 0 = 0 := θ_zero one_pos (Nat.coprime_one_left 1)
    have e1 : θ 1 1 1 = 1 := θ_left one_pos one_pos (Nat.coprime_one_left 1)
    have h01 := h0 1 le_rfl le_rfl
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> simp only [e0, e1] <;> lia
  | succ n hn ih =>
    intro g hinj h0 hbeau
    obtain ⟨a, b, ha, han, hb, hbn, hlt, hab, hord⟩ := ih g
      (fun i j hi hj ↦ hinj i j (by lia) (by lia)) (fun k hk hk' ↦ h0 k hk (by lia))
      (fun x y z w h1 h2 h3 h4 ↦ hbeau x y z w h1 h2 h3 (by lia))
    have hne : ∀ i, i ≤ n → g (n + 1) ≠ g i := fun i hi h ↦ by
      have := hinj _ _ le_rfl (by lia) h
      lia
    have hg0 : g 0 < g (n + 1) := h0 _ (by lia) le_rfl
    -- The chord condition for `x < y, z < n + 1`.
    have hchord : ∀ (f : ℕ → ℕ), Beau (n + 1) f → ∀ x y z, y ≠ z → y ≤ n → z ≤ n →
        x + (n + 1) = y + z → (Btw (f x) (f y) (f (n + 1)) ↔ Btw (f x) (f z) (f (n + 1))) := by
      intro f hf x y z hyz hy hz hx
      rcases lt_or_gt_of_ne hyz with h | h
      · exact hf x y z (n + 1) (by lia) h (by lia) le_rfl hx
      · exact (hf x z y (n + 1) (by lia) h (by lia) le_rfl (by lia)).symm
    rcases Nat.lt_or_ge (n + 1) (a + b) with hm | hm
    · -- The label `n + 1` must be placed where `θ a b` places it.
      have hT := fun {j k : ℕ} (hj : j ≤ n + 1) (hk : k ≤ n + 1) ↦
        θ_inj (j := j) (k := k) ha hab (by lia) (by lia)
      have hTne : ∀ i, i ≤ n → θ a b (n + 1) ≠ θ a b i := fun i hi h ↦ by
        have := hT le_rfl (by lia) h
        lia
      have e0 := θ_zero (b := b) ha hab
      have ea := θ_left ha hb hab
      have eb := θ_right (b := b) ha hab
      have claim : ∀ k, k ≤ n → (g k < g (n + 1) ↔ θ a b k < θ a b (n + 1)) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨k₀, hk₀, hk₀'⟩ := hcon
        have hk₀1 : 1 ≤ k₀ := by
          rcases Nat.eq_zero_or_pos k₀ with rfl | h
          · exfalso
            have := hTne 0 (by lia)
            lia
          · exact h
        obtain ⟨z₀, hz₀, hz₀', hz₀''⟩ : ∃ z₀, 1 ≤ z₀ ∧ z₀ ≤ n ∧
            (g z₀ < g (n + 1) ↔ θ a b z₀ < θ a b (n + 1)) := by
          by_contra hall
          push Not at hall
          have h1 := hall a ha han
          have h2 := hall b hb hbn
          have h3 := hord b a hbn han
          have h4 := hTne a han
          have h5 := hTne b hbn
          have h6 := hTne 0 (by lia)
          have h7 := θ_lt (b := b) ha (n + 1)
          have h8 := hne a han
          have h9 := hne b hbn
          lia
        obtain ⟨y, z, hy1, hyn, hz1, hzn, hDy, hDz, hsum⟩ := exists_pair hn
          (fun k ↦ ¬(g k < g (n + 1) ↔ θ a b k < θ a b (n + 1))) hk₀1 hk₀ hz₀ hz₀' (by lia)
          (not_not.2 hz₀'')
        have hyz : y ≠ z := by rintro rfl; exact hDy (not_not.1 hDz)
        obtain ⟨x, hx⟩ : ∃ x, x + (n + 1) = y + z := ⟨y + z - (n + 1), by lia⟩
        have hxy : x ≠ y := by lia
        have hxz : x ≠ z := by lia
        exact key (fun h ↦ hxy (hinj _ _ (by lia) (by lia) h))
          (fun h ↦ hxz (hinj _ _ (by lia) (by lia) h))
          (fun h ↦ hyz (hinj _ _ (by lia) (by lia) h)) (hne y hyn) (hne z hzn)
          (fun h ↦ hxy (hT (by lia) (by lia) h)) (fun h ↦ hxz (hT (by lia) (by lia) h))
          (fun h ↦ hyz (hT (by lia) (by lia) h)) (hTne y hyn) (hTne z hzn)
          (hord x y (by lia) hyn) (hord x z (by lia) hzn) (hord y z hyn hzn)
          (hchord g hbeau x y z hyz hyn hzn hx)
          (hchord _ (beau_θ ha hab (n + 1)) x y z hyz hyn hzn hx) hDy (not_not.1 hDz)
      refine ⟨a, b, ha, by lia, hb, by lia, hm, hab, ?_⟩
      intro i j hi hj
      rcases Nat.lt_or_ge i (n + 1) with hi' | hi' <;> rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact hord i j (by lia) (by lia)
      · obtain rfl : j = n + 1 := by lia
        exact claim i (by lia)
      · obtain rfl : i = n + 1 := by lia
        have h1 := claim j (by lia)
        have h2 := hne j (by lia)
        have h3 := hTne j (by lia)
        lia
      · obtain rfl : i = n + 1 := by lia
        obtain rfl : j = n + 1 := by lia
        simp
    · -- Here `a + b = n + 1`, and `n + 1` must be next to `0`.
      have hm' : a + b = n + 1 := by lia
      have e0 := θ_zero (b := b) ha hab
      have hside : (∀ k, 1 ≤ k → k ≤ n → g (n + 1) < g k) ∨
          (∀ k, 1 ≤ k → k ≤ n → g k < g (n + 1)) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨k₁, hk₁, hk₁', hk₁''⟩, ⟨k₂, hk₂, hk₂', hk₂''⟩⟩ := hcon
        obtain ⟨y, z, hy1, hyn, hz1, hzn, hDy, hDz, hsum⟩ := exists_pair hn
          (fun k ↦ g k < g (n + 1)) hk₁ hk₁' hk₂ hk₂'
          (lt_of_le_of_ne hk₁'' (hne k₁ hk₁').symm) (not_lt.2 hk₂'')
        have hDz' : g (n + 1) < g z := lt_of_le_of_ne (not_lt.1 hDz) (hne z hzn)
        have hyz : y ≠ z := by rintro rfl; exact hDz hDy
        obtain ⟨x, hx⟩ : ∃ x, x + (n + 1) = y + z := ⟨y + z - (n + 1), by lia⟩
        have hxy : x ≠ y := by lia
        have hxz : x ≠ z := by lia
        have h1 : Btw (g y) (g x) (g z) :=
          ((cross_symm (fun h ↦ hxy (hinj _ _ (by lia) (by lia) h))
            (fun h ↦ hxz (hinj _ _ (by lia) (by lia) h)) (hne y hyn) (hne z hzn)).1
            (hchord g hbeau x y z hyz hyn hzn hx)).2 (Or.inl ⟨hDy, hDz'⟩)
        have h2 : Btw (θ a b y) (θ a b x) (θ a b z) := by
          have h3 := hord y x hyn (by lia)
          have h4 := hord x z (by lia) hzn
          have h5 := hord z x hzn (by lia)
          have h6 := hord x y (by lia) hyn
          unfold Btw at h1 ⊢
          lia
        have h3 : θ a b x + θ a b 0 ≡ θ a b y + θ a b z [MOD a + b] :=
          θ_add ha hab (by rw [← hx, hm', add_zero]; simp [Nat.ModEq])
        have h4 := btw_reflect (θ_lt ha 0) (θ_lt ha y) (θ_lt ha z) h3 h2
        rw [e0] at h4
        unfold Btw at h4
        lia
      rcases hside with hfirst | hlast
      · -- `n + 1` comes just after `0`.
        have hab' : Nat.Coprime (a + b) b := by simpa using hab
        have ha' : 0 < a + b := by lia
        refine ⟨a + b, b, ha', by lia, hb, by lia, by lia, hab', ?_⟩
        have hord' := hord.trans (ordEq_left ha hb hab hlt)
        have e0' := θ_zero (b := b) ha' hab'
        have ea' := θ_left ha' hb hab'
        rw [hm'] at hord' e0' ea' ⊢
        have hT' : ∀ i, 1 ≤ i → i ≤ n → 1 < θ (n + 1) b i := by
          intro i hi hi'
          have h1 : θ (n + 1) b i ≠ 0 := fun h ↦ by
            have := θ_inj (by lia) (hm' ▸ hab') (j := i) (k := 0) (by lia) (by lia)
              (h.trans e0'.symm)
            lia
          have h2 : θ (n + 1) b i ≠ 1 := fun h ↦ by
            have := θ_inj (by lia) (hm' ▸ hab') (j := i) (k := n + 1) (by lia) (by lia)
              (h.trans ea'.symm)
            lia
          lia
        intro i j hi hj
        rcases Nat.lt_or_ge i (n + 1) with hi' | hi' <;>
          rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
        · exact hord' i j (by lia) (by lia)
        · obtain rfl : j = n + 1 := by lia
          rw [ea']
          rcases Nat.eq_zero_or_pos i with rfl | h
          · rw [e0']; simpa using hg0
          · have h1 := hT' i h (by lia)
            have h2 := hfirst i h (by lia)
            lia
        · obtain rfl : i = n + 1 := by lia
          rw [ea']
          rcases Nat.eq_zero_or_pos j with rfl | h
          · rw [e0']; simpa using hg0.le
          · have h1 := hT' j h (by lia)
            have h2 := hfirst j h (by lia)
            lia
        · obtain rfl : i = n + 1 := by lia
          obtain rfl : j = n + 1 := by lia
          simp
      · -- `n + 1` comes last.
        have hab' : Nat.Coprime a (a + b) := by simpa using hab
        refine ⟨a, a + b, ha, by lia, by lia, by lia, by lia, hab', ?_⟩
        have hord' := hord.trans (ordEq_right ha hab hlt)
        have eb' := θ_right (b := a + b) ha hab'
        rw [hm'] at hord' eb' ⊢
        have hT' : ∀ i, i ≤ n → θ a (n + 1) i < θ a (n + 1) (n + 1) := by
          intro i hi
          have h1 := θ_lt (b := n + 1) ha i
          have h2 : θ a (n + 1) i ≠ θ a (n + 1) (n + 1) := fun h ↦ by
            have := θ_inj ha (hm' ▸ hab') (j := i) (k := n + 1) (by lia) (by lia) h
            lia
          lia
        have hG : ∀ i, i ≤ n → g i < g (n + 1) := by
          intro i hi
          rcases Nat.eq_zero_or_pos i with rfl | h
          · exact hg0
          · exact hlast i h hi
        intro i j hi hj
        rcases Nat.lt_or_ge i (n + 1) with hi' | hi' <;>
          rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
        · exact hord' i j (by lia) (by lia)
        · obtain rfl : j = n + 1 := by lia
          have h1 := hT' i (by lia)
          have h2 := hG i (by lia)
          lia
        · obtain rfl : i = n + 1 := by lia
          have h1 := hT' j (by lia)
          have h2 := hG j (by lia)
          lia
        · obtain rfl : i = n + 1 := by lia
          obtain rfl : j = n + 1 := by lia
          simp

lemma OrdEq.symm {n : ℕ} {g h : ℕ → ℕ} (h1 : OrdEq n g h) : OrdEq n h g :=
  fun i j hi hj ↦ (h1 i j hi hj).symm

lemma Beau.of_ordEq {n : ℕ} {g h : ℕ → ℕ} (hb : Beau n g) (ho : OrdEq n g h) : Beau n h := by
  intro x y z w hxy hyz hzw hw hsum
  have := hb x y z w hxy hyz hzw hw hsum
  have h1 := ho x y (by lia) (by lia)
  have h2 := ho y x (by lia) (by lia)
  have h3 := ho y w (by lia) (by lia)
  have h4 := ho w y (by lia) (by lia)
  have h5 := ho x z (by lia) (by lia)
  have h6 := ho z x (by lia) (by lia)
  have h7 := ho z w (by lia) (by lia)
  have h8 := ho w z (by lia) (by lia)
  unfold Btw at this ⊢
  rwa [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]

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
  rw [pos_mk σ (by lia : i < n + 1), pos_mk σ (by lia : j < n + 1)] at h
  simpa using σ.injective (Fin.val_injective h)

lemma pos_le (σ : Labelling n) (k : ℕ) : pos σ k ≤ n := by
  unfold pos
  split_ifs
  · exact Nat.lt_succ_iff.1 (σ _).isLt
  · exact Nat.zero_le _

lemma cross_iff {p q r s : Fin (n + 1)} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hpq : p ≠ q) :
    ¬(sbtw p r q ∧ sbtw q s p ∨ sbtw p s q ∧ sbtw q r p) ↔
      (Btw p.val r.val q.val ↔ Btw p.val s.val q.val) := by
  have h1 := Fin.val_ne_of_ne hpr
  have h2 := Fin.val_ne_of_ne hps
  have h3 := Fin.val_ne_of_ne hqr
  have h4 := Fin.val_ne_of_ne hqs
  have h5 := Fin.val_ne_of_ne hpq
  simp only [Fin.sbtw_iff, Fin.lt_def, Btw]
  lia

lemma beautiful_iff (σ : Labelling n) : Beautiful σ ↔ Beau n (pos σ) := by
  have key : ∀ a b c d : Fin (n + 1), a < b → b < c → c < d →
      (¬(sbtw (σ a) (σ b) (σ d) ∧ sbtw (σ d) (σ c) (σ a) ∨
        sbtw (σ a) (σ c) (σ d) ∧ sbtw (σ d) (σ b) (σ a)) ↔
      (Btw (pos σ a) (pos σ b) (pos σ d) ↔ Btw (pos σ a) (pos σ c) (pos σ d))) := by
    intro a b c d hab hbc hcd
    rw [pos_val, pos_val, pos_val, pos_val]
    exact cross_iff (σ.injective.ne hab.ne) (σ.injective.ne (hab.trans hbc).ne)
      (σ.injective.ne (hbc.trans hcd).ne') (σ.injective.ne hcd.ne')
      (σ.injective.ne (hab.trans (hbc.trans hcd)).ne)
  constructor
  · intro h x y z w hxy hyz hzw hw hsum
    exact (key ⟨x, by lia⟩ ⟨y, by lia⟩ ⟨z, by lia⟩ ⟨w, by lia⟩ hxy hyz hzw).1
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

/-- A labelling is determined by the relative order of the positions of the labels. -/
lemma eq_of_lt_iff {σ τ : Labelling n} (h : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  have h1 : StrictMono (fun i ↦ τ (σ.symm i)) := fun i j hij ↦ by
    have := (h (σ.symm i) (σ.symm j)).1 (by simpa using hij)
    exact this
  have h2 : StrictMono (fun i ↦ σ (τ.symm i)) := fun i j hij ↦ by
    have := (h (τ.symm i) (τ.symm j)).2 (by simpa using hij)
    exact this
  ext i
  congr 1
  apply le_antisymm
  · have := h1.id_le (σ i)
    simpa using this
  · have := h2.id_le (τ i)
    simpa using this

/-- The pairs `(a, b)` parametrising the beautiful arrangements. -/
def U (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ Icc 1 n ×ˢ Icc 1 n | n < p.1 + p.2 ∧ Nat.Coprime p.1 p.2}

/-- The pairs counted by `N`. -/
def L (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ Icc 1 n ×ˢ Icc 1 n | p.1 + p.2 ≤ n ∧ Nat.Coprime p.1 p.2}

lemma mem_U {a b : ℕ} :
    (a, b) ∈ U n ↔ 0 < a ∧ a ≤ n ∧ 0 < b ∧ b ≤ n ∧ n < a + b ∧ Nat.Coprime a b := by
  simp only [U, mem_filter, mem_product, mem_Icc]
  tauto

/-- If the labelling `σ` has `0` in position `0` and is ordered like `θ a b`, then the
labels next to `0` are `a` and `b`. -/
lemma neighbours {σ : Labelling n} (hn : 1 ≤ n) (h0 : σ 0 = 0) {a b : ℕ} (hab : (a, b) ∈ U n)
    (hord : OrdEq n (pos σ) (θ a b)) :
    (σ.symm ⟨1, by lia⟩).val = a ∧ (σ.symm (Fin.last n)).val = b := by
  obtain ⟨ha, han, hb, hbn, hlt, hc⟩ := mem_U.1 hab
  have hT := fun {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) ↦
    θ_inj (j := j) (k := k) ha hc (by lia) (by lia)
  have e0 := θ_zero (b := b) ha hc
  have ea := θ_left ha hb hc
  have eb := θ_right (b := b) ha hc
  have p0 : pos σ 0 = 0 := by
    have := pos_val σ 0
    rwa [h0] at this
  constructor
  · set k := σ.symm ⟨1, by lia⟩ with hk
    have hk1 : pos σ k.val = 1 := by rw [pos_val, hk, Equiv.apply_symm_apply]
    have hkn : k.val ≤ n := Nat.lt_succ_iff.1 k.isLt
    by_contra hne
    have h1 : k.val ≠ 0 := fun h ↦ by rw [h, p0] at hk1; lia
    have h2 : θ a b k.val ≠ 0 := fun h ↦ h1 (hT hkn (by lia) (h.trans e0.symm))
    have h3 : θ a b k.val ≠ 1 := fun h ↦ hne (hT hkn han (h.trans ea.symm))
    have h4 := (hord a k.val han hkn).2 (by lia)
    have h5 : a = 0 := pos_inj σ han (by lia) (by lia)
    lia
  · set k := σ.symm (Fin.last n) with hk
    have hk1 : pos σ k.val = n := by rw [pos_val, hk, Equiv.apply_symm_apply, Fin.val_last]
    have hkn : k.val ≤ n := Nat.lt_succ_iff.1 k.isLt
    by_contra hne
    have h2 := θ_lt (b := b) ha k.val
    have h3 : θ a b k.val ≠ θ a b b := fun h ↦ hne (hT hkn hbn h)
    have h4 := (hord k.val b hkn hbn).2 (by lia)
    have h5 := pos_le σ b
    lia

/-- The parameters of a beautiful labelling with `0` in position `0`. -/
lemma exists_params {σ : Labelling n} (hn : 1 ≤ n) (h0 : σ 0 = 0) (hσ : Beautiful σ) :
    ∃ a b, (a, b) ∈ U n ∧ OrdEq n (pos σ) (θ a b) := by
  have p0 : pos σ 0 = 0 := by
    have := pos_val σ 0
    rwa [h0] at this
  obtain ⟨a, b, ha, han, hb, hbn, hlt, hc, hord⟩ := classify n hn (pos σ)
    (fun i j hi hj ↦ pos_inj σ hi hj)
    (fun k hk hkn ↦ by
      have : pos σ k ≠ pos σ 0 := fun h ↦ by
        have := pos_inj σ hkn (by lia) h
        lia
      lia)
    ((beautiful_iff σ).1 hσ)
  exact ⟨a, b, mem_U.2 ⟨ha, han, hb, hbn, hlt, hc⟩, hord⟩

/-- Every pair in `U n` is the pair of parameters of a beautiful labelling. -/
lemma exists_labelling {a b : ℕ} (hab : (a, b) ∈ U n) :
    ∃ σ : Labelling n, σ 0 = 0 ∧ Beautiful σ ∧ OrdEq n (pos σ) (θ a b) := by
  obtain ⟨ha, han, hb, hbn, hlt, hc⟩ := mem_U.1 hab
  let f : Fin (n + 1) → ℕ := fun i ↦ θ a b i.val
  have hf : Function.Injective f := fun i j h ↦
    Fin.val_injective (θ_inj ha hc (by lia) (by lia) h)
  have hm : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  let σ : Labelling n := (Tuple.sort f).symm
  have hσ : ∀ i j, σ i < σ j ↔ f i < f j := by
    intro i j
    have := hm.lt_iff_lt (a := σ i) (b := σ j)
    simpa [σ] using this.symm
  have hord : OrdEq n (pos σ) (θ a b) := by
    intro i j hi hj
    rw [pos_mk σ (by lia : i < n + 1), pos_mk σ (by lia : j < n + 1)]
    exact hσ ⟨i, by lia⟩ ⟨j, by lia⟩
  refine ⟨σ, ?_, (beautiful_iff σ).2 ((beau_θ ha hc n).of_ordEq hord.symm), hord⟩
  by_contra h
  have h1 : σ (σ.symm 0) < σ 0 := by
    rw [Equiv.apply_symm_apply]
    exact Fin.pos_of_ne_zero h
  have h2 := (hσ _ _).1 h1
  have h3 : f 0 = 0 := θ_zero ha hc
  lia

end bridge

/-! ### Counting -/

lemma card_U {n : ℕ} (hn : 1 ≤ n) : #(U n) = #(L n) + 1 := by
  let C : Finset (ℕ × ℕ) := {p ∈ Icc 1 n ×ˢ Icc 1 n | Nat.Coprime p.1 p.2}
  have hU : U n = {p ∈ C | n < p.1 + p.2} := by
    ext p; simp only [U, C, mem_filter]; tauto
  have hL : L n = {p ∈ C | ¬ n < p.1 + p.2} := by
    ext p; simp only [L, C, mem_filter, not_lt]; tauto
  have h1 : #(U n) + #(L n) = #C := by
    rw [hU, hL]
    exact card_filter_add_card_filter_not _
  have h2 : #{p ∈ C | p.1 < p.2} + #{p ∈ C | ¬ p.1 < p.2} = #C :=
    card_filter_add_card_filter_not _
  have h3 : #{p ∈ {p ∈ C | ¬ p.1 < p.2} | p.2 < p.1} +
      #{p ∈ {p ∈ C | ¬ p.1 < p.2} | ¬ p.2 < p.1} = #{p ∈ C | ¬ p.1 < p.2} :=
    card_filter_add_card_filter_not _
  have h4 : #{p ∈ C | p.1 < p.2} = #(L n) := by
    refine card_nbij' (fun p ↦ (p.1, p.2 - p.1)) (fun p ↦ (p.1, p.1 + p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [C, L, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h ⊢
      obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by lia⟩
      simp only [Nat.coprime_self_add_right, Nat.add_sub_cancel_left] at h ⊢
      refine ⟨⟨⟨by lia, by lia⟩, by lia, by lia⟩, by lia, h.1.2⟩
    · rintro ⟨a, b⟩ h
      simp only [C, L, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq,
        Nat.coprime_self_add_right] at h ⊢
      refine ⟨⟨⟨⟨by lia, by lia⟩, by lia, by lia⟩, h.2.2⟩, by lia⟩
    · rintro ⟨a, b⟩ h
      simp only [C, coe_filter, mem_filter, Set.mem_ofPred_eq] at h
      simp only [Prod.mk.injEq, true_and]
      lia
    · rintro ⟨a, b⟩ _
      simp
  have h5 : #{p ∈ {p ∈ C | ¬ p.1 < p.2} | p.2 < p.1} = #(L n) := by
    refine card_nbij' (fun p ↦ (p.1 - p.2, p.2)) (fun p ↦ (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [C, L, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h ⊢
      obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by lia⟩
      simp only [Nat.coprime_add_self_left, Nat.add_sub_cancel] at h ⊢
      refine ⟨⟨⟨by lia, by lia⟩, by lia, by lia⟩, by lia, h.1.1.2⟩
    · rintro ⟨a, b⟩ h
      simp only [C, L, coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_ofPred_eq,
        Nat.coprime_add_self_left] at h ⊢
      refine ⟨⟨⟨⟨⟨by lia, by lia⟩, by lia, by lia⟩, h.2.2⟩, by lia⟩, by lia⟩
    · rintro ⟨a, b⟩ h
      simp only [C, coe_filter, mem_filter, Set.mem_ofPred_eq] at h
      simp only [Prod.mk.injEq, and_true]
      lia
    · rintro ⟨a, b⟩ _
      simp
  have h6 : {p ∈ {p ∈ C | ¬ p.1 < p.2} | ¬ p.2 < p.1} = {((1 : ℕ), (1 : ℕ))} := by
    ext ⟨a, b⟩
    simp only [C, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hc⟩, h1⟩, h2⟩
      obtain rfl : a = b := by lia
      rw [Nat.coprime_self] at hc
      exact ⟨hc, hc⟩
    · rintro ⟨rfl, rfl⟩
      simp [hn]
  rw [h6, card_singleton] at h3
  lia

snip end

problem imo2013_p6 (n : ℕ) (hn : 3 ≤ n) : M n = N n + 1 := by
  have hn1 : 1 ≤ n := by lia
  -- Each beautiful arrangement has a unique labelling with `0` in position `0`.
  have hM : M n = Nat.card {σ : Labelling n // σ 0 = 0 ∧ Beautiful σ} := by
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
  -- These labellings correspond to the pairs in `U n`.
  have hU : Nat.card {σ : Labelling n // σ 0 = 0 ∧ Beautiful σ} = #(U n) := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_eq_of_bijective (fun σ ↦
      ⟨((σ.1.symm ⟨1, by lia⟩).val, (σ.1.symm (Fin.last n)).val), ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨a, b, hab, hord⟩ := exists_params hn1 σ.2.1 σ.2.2
      obtain ⟨h1, h2⟩ := neighbours hn1 σ.2.1 hab hord
      rw [h1, h2]
      exact hab
    · rintro ⟨σ, hσ0, hσ⟩ ⟨τ, hτ0, hτ⟩ h
      obtain ⟨a, b, hab, hord⟩ := exists_params hn1 hσ0 hσ
      obtain ⟨a', b', hab', hord'⟩ := exists_params hn1 hτ0 hτ
      obtain ⟨h1, h2⟩ := neighbours hn1 hσ0 hab hord
      obtain ⟨h1', h2'⟩ := neighbours hn1 hτ0 hab' hord'
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain rfl : a = a' := by rw [← h1, ← h1', h.1]
      obtain rfl : b = b' := by rw [← h2, ← h2', h.2]
      refine Subtype.ext (eq_of_lt_iff fun i j ↦ ?_)
      have := (hord.trans hord'.symm) i.val j.val (Nat.lt_succ_iff.1 i.isLt)
        (Nat.lt_succ_iff.1 j.isLt)
      rwa [pos_val, pos_val, pos_val, pos_val] at this
    · rintro ⟨⟨a, b⟩, hab⟩
      obtain ⟨σ, hσ0, hσ, hord⟩ := exists_labelling hab
      obtain ⟨h1, h2⟩ := neighbours hn1 hσ0 hab hord
      exact ⟨⟨σ, hσ0, hσ⟩, Subtype.ext (Prod.ext h1 h2)⟩
  have hN : N n = #(L n) := by
    refine Nat.subtype_card _ fun p ↦ ?_
    simp only [L, mem_filter, mem_product, mem_Icc]
    lia
  rw [hM, hU, hN, card_U hn1]

end Imo2013P6
