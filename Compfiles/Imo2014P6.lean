/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2014, Problem 6

A set of lines in the plane is in general position if no two are
parallel and no three pass through the same point. A set of lines in
general position cuts the plane into regions, some of which have finite
area; we call these its finite regions. Prove that for all sufficiently
large n, in any set of n lines in general position it is possible to
colour at least √n lines blue in such a way that none of its finite
regions has a completely blue boundary.
-/

namespace Imo2014P6

/-- A line in the plane `ℝ × ℝ`, given by the equation `a * x + b * y + c = 0`
with `(a, b) ≠ (0, 0)`. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  hab : a ≠ 0 ∨ b ≠ 0

noncomputable instance : DecidableEq Line := Classical.decEq _

namespace Line

/-- The affine function whose zero set is the line. -/
def val (ℓ : Line) (p : ℝ × ℝ) : ℝ := ℓ.a * p.1 + ℓ.b * p.2 + ℓ.c

/-- The line as a set of points. -/
def set (ℓ : Line) : Set (ℝ × ℝ) := {p | ℓ.val p = 0}

/-- The determinant of the two normals; nonzero iff the lines are not parallel. -/
def det (ℓ m : Line) : ℝ := ℓ.a * m.b - m.a * ℓ.b

/-- The intersection point of two non-parallel lines. -/
noncomputable def interPt (ℓ m : Line) : ℝ × ℝ :=
  ((ℓ.b * m.c - m.b * ℓ.c) / ℓ.det m, (m.a * ℓ.c - ℓ.a * m.c) / ℓ.det m)

end Line

/-- A set of lines is in *general position* if no two are parallel and no three
pass through the same point. -/
def GeneralPosition (L : Finset Line) : Prop :=
  (∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m → ℓ.det m ≠ 0) ∧
  (∀ ℓ ∈ L, ∀ m ∈ L, ∀ n ∈ L, ℓ ≠ m → ℓ ≠ n → m ≠ n → n.val (ℓ.interPt m) ≠ 0)

/-- The sign `±1` attached to a side of a line. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The *cell* of a sign vector `σ`: the set of points lying on the prescribed
side of every line of `L`. The nonempty cells are exactly the regions into which
the lines of `L` cut the plane, and the bounded nonempty cells are its finite
regions. -/
def Cell (L : Finset Line) (σ : Line → Bool) : Set (ℝ × ℝ) :=
  {p | ∀ ℓ ∈ L, sgn (σ ℓ) * ℓ.val p > 0}

snip begin

/-
# Solution

We follow the official solution (IMO 2014 shortlist, problem C5), but count
without choosing an orientation.

Take a set `B` of blue lines of maximal size such that every finite region has a
non-blue (red) line on its boundary, and write `k = |B|`. By maximality, every
red line `ℓ` has a finite region `A` whose only red boundary line is `ℓ`.
A *corner* of `ℓ` is a pair `(g, h)` of lines such that `ℓ, g, h` are consecutive
boundary lines of `A`; then `g` and `h` are blue. Each red line has two corners,
one at each end of its side of `A`.

Conversely, fix blue lines `g ≠ h` meeting at `b` and one of the two sides of `h`.
Any region with the corner `(g, h)` lying on that side of `h` has as a side the
segment of `g` running from `b` on that side of `h` up to the next crossing, and
the red line is the one through that crossing. So `(g, h)` together with a side
of `h` determines the red line. Hence `2 (n - k) ≤ 2 k (k - 1)`, that is `n ≤ k²`.

A region is described by a sign vector `σ`; `Region L σ` is its closure, cut out
by weak inequalities. The only geometric input is `exists_neighbours`: a line
touching a bounded region meets it in a segment whose two ends lie on two other
lines, and no further line meets that segment.
-/

lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> norm_num [sgn]

lemma sign_eq {a b : Bool} {v : ℝ} (ha : 0 ≤ sgn a * v) (hb : 0 ≤ sgn b * v) (hv : v ≠ 0) :
    a = b := by
  cases a <;> cases b <;> simp [sgn] at ha hb <;>
    first | rfl | exact (hv (by linarith)).elim

namespace Line

lemma eq_interPt {ℓ m : Line} (h : ℓ.det m ≠ 0) {p : ℝ × ℝ}
    (h₁ : ℓ.val p = 0) (h₂ : m.val p = 0) : p = ℓ.interPt m := by
  simp only [val] at h₁ h₂
  refine Prod.ext (eq_div_of_mul_eq h ?_) (eq_div_of_mul_eq h ?_)
  · simp only [det]
    linear_combination m.b * h₁ - ℓ.b * h₂
  · simp only [det]
    linear_combination ℓ.a * h₂ - m.a * h₁

lemma det_self (ℓ : Line) : ℓ.det ℓ = 0 := by simp [det]

/-- The rate of change of `m.val` in the direction `d`. -/
def slope (m : Line) (d : ℝ × ℝ) : ℝ := m.a * d.1 + m.b * d.2

lemma val_add_smul (m : Line) (p d : ℝ × ℝ) (t : ℝ) :
    m.val (p + t • d) = m.val p + t * m.slope d := by
  simp only [val, slope, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A direction vector of the line. -/
def dir (ℓ : Line) : ℝ × ℝ := (-ℓ.b, ℓ.a)

lemma dir_ne_zero (ℓ : Line) : ℓ.dir ≠ 0 := by
  intro h
  have h1 : -ℓ.b = 0 := congrArg Prod.fst h
  have h2 : ℓ.a = 0 := congrArg Prod.snd h
  rcases ℓ.hab with h | h
  · exact h h2
  · exact h (neg_eq_zero.1 h1)

lemma slope_dir (ℓ m : Line) : m.slope ℓ.dir = ℓ.det m := by
  simp only [slope, dir, det]
  ring

lemma slope_neg (m : Line) (d : ℝ × ℝ) : m.slope (-d) = -m.slope d := by
  simp only [slope, Prod.fst_neg, Prod.snd_neg]
  ring

lemma val_add_smul_dir (ℓ m : Line) (p : ℝ × ℝ) (t : ℝ) :
    m.val (p + t • ℓ.dir) = m.val p + t * ℓ.det m := by
  rw [val_add_smul, slope_dir]

end Line

lemma not_concurrent {L : Finset Line} (hGP : GeneralPosition L) {ℓ m n : Line}
    (hℓ : ℓ ∈ L) (hm : m ∈ L) (hn : n ∈ L) (h₁ : ℓ ≠ m) (h₂ : ℓ ≠ n) (h₃ : m ≠ n)
    {p : ℝ × ℝ} (hp₁ : ℓ.val p = 0) (hp₂ : m.val p = 0) (hp₃ : n.val p = 0) : False := by
  rw [Line.eq_interPt (hGP.1 ℓ hℓ m hm h₁) hp₁ hp₂] at hp₃
  exact hGP.2 ℓ hℓ m hm n hn h₁ h₂ h₃ hp₃

/-- The closed region of a sign vector `σ`, cut out by weak inequalities. -/
def Region (L : Finset Line) (σ : Line → Bool) : Set (ℝ × ℝ) :=
  {p | ∀ ℓ ∈ L, 0 ≤ sgn (σ ℓ) * ℓ.val p}

/-- The line `ℓ` lies on the boundary of the region. -/
def Touches (L : Finset Line) (σ : Line → Bool) (ℓ : Line) : Prop :=
  ∃ p ∈ Region L σ, ℓ.val p = 0

/-- The lines `ℓ` and `m` cross at a point of the region. -/
def Meet (L : Finset Line) (σ : Line → Bool) (ℓ m : Line) : Prop :=
  ∃ p ∈ Region L σ, ℓ.val p = 0 ∧ m.val p = 0

variable {L : Finset Line} {σ : Line → Bool}

lemma Meet.symm {ℓ m : Line} : Meet L σ ℓ m → Meet L σ m ℓ :=
  fun ⟨p, hp, h₁, h₂⟩ => ⟨p, hp, h₂, h₁⟩

lemma Meet.left {ℓ m : Line} : Meet L σ ℓ m → Touches L σ ℓ :=
  fun ⟨p, hp, h₁, _⟩ => ⟨p, hp, h₁⟩

lemma Meet.right {ℓ m : Line} : Meet L σ ℓ m → Touches L σ m :=
  fun ⟨p, hp, _, h₂⟩ => ⟨p, hp, h₂⟩

/-- Every point of the closed region is a limit of points of the cell. -/
lemma region_subset_closure (hne : (Cell L σ).Nonempty) : Region L σ ⊆ closure (Cell L σ) := by
  obtain ⟨q, hq⟩ := hne
  intro p hp
  have hc : Continuous fun t : ℝ => p + t • (q - p) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => p + t • (q - p)) (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht ℓ hℓ
  have e : sgn (σ ℓ) * ℓ.val (p + t • (q - p)) =
      (1 - t) * (sgn (σ ℓ) * ℓ.val p) + t * (sgn (σ ℓ) * ℓ.val q) := by
    simp only [Line.val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have h₁ := mul_nonneg (sub_nonneg.2 ht.2.le) (hp ℓ hℓ)
  have h₂ := mul_pos ht.1 (hq ℓ hℓ)
  change 0 < _
  rw [e]
  linarith

lemma region_bounded (hne : (Cell L σ).Nonempty) (hbdd : Bornology.IsBounded (Cell L σ)) :
    Bornology.IsBounded (Region L σ) :=
  hbdd.closure.subset (region_subset_closure hne)

/-- Leaving a bounded region: moving from a point of the region in the direction `d`,
we reach a point of the region lying on a line whose constraint decreases along `d`. -/
lemma exists_exit (hb : Bornology.IsBounded (Region L σ)) {p : ℝ × ℝ} (hp : p ∈ Region L σ)
    {d : ℝ × ℝ} (hd : d ≠ 0) :
    ∃ t : ℝ, ∃ m ∈ L, p + t • d ∈ Region L σ ∧ m.val (p + t • d) = 0 ∧
      sgn (σ m) * m.slope d < 0 := by
  classical
  have key : ∀ (m : Line) (t : ℝ), sgn (σ m) * m.val (p + t • d) =
      sgn (σ m) * m.val p + t * (sgn (σ m) * m.slope d) := fun m t => by
    rw [Line.val_add_smul]
    ring
  by_cases hU : ∃ m ∈ L, sgn (σ m) * m.slope d < 0
  · obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image
      (L.filter fun m => sgn (σ m) * m.slope d < 0)
      (fun m => sgn (σ m) * m.val p / -(sgn (σ m) * m.slope d))
      (by obtain ⟨m, hm, h⟩ := hU; exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    rw [Finset.mem_filter] at hm₀
    obtain ⟨t, ht₀, htc, hmin⟩ : ∃ t, 0 ≤ t ∧
        t * -(sgn (σ m₀) * m₀.slope d) = sgn (σ m₀) * m₀.val p ∧
        ∀ m ∈ L, sgn (σ m) * m.slope d < 0 →
          t * -(sgn (σ m) * m.slope d) ≤ sgn (σ m) * m.val p :=
      ⟨_, div_nonneg (hp m₀ hm₀.1) (neg_pos.2 hm₀.2).le,
        div_mul_cancel₀ _ (neg_pos.2 hm₀.2).ne',
        fun m hm h => (le_div_iff₀ (neg_pos.2 h)).1 (hmin m (Finset.mem_filter.2 ⟨hm, h⟩))⟩
    refine ⟨t, m₀, hm₀.1, fun m hm => ?_, ?_, hm₀.2⟩
    · rw [key]
      by_cases h : sgn (σ m) * m.slope d < 0
      · linarith [hmin m hm h]
      · linarith [mul_nonneg ht₀ (not_lt.1 h), hp m hm]
    · have h := key m₀ t
      exact (mul_eq_zero.1 (h.trans (by linarith))).resolve_left (sgn_ne_zero _)
  · exfalso
    push Not at hU
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
    have h₀ := hR p hp
    obtain ⟨T, hT, hTd⟩ : ∃ T : ℝ, 0 ≤ T ∧ T * ‖d‖ = R + ‖p‖ + 1 :=
      ⟨_, div_nonneg (by linarith [norm_nonneg p]) hd'.le, div_mul_cancel₀ _ hd'.ne'⟩
    have h₁ := hR (p + T • d) fun m hm => by
      rw [key]
      linarith [mul_nonneg hT (hU m hm), hp m hm]
    have h₂ := norm_sub_le (p + T • d) p
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT, hTd] at h₂
    linarith

/-- The key geometric fact: a line `ℓ` touching a bounded region meets it in a segment.
The two ends of the segment lie on two further lines `m₁ ≠ m₂`, and these are the only
lines crossing `ℓ` at a point of the region. -/
theorem exists_neighbours (hGP : GeneralPosition L) (hb : Bornology.IsBounded (Region L σ))
    {ℓ : Line} (hℓ : ℓ ∈ L) {p : ℝ × ℝ} (hp : p ∈ Region L σ) (hpℓ : ℓ.val p = 0) :
    ∃ m₁ ∈ L, ∃ m₂ ∈ L, m₁ ≠ ℓ ∧ m₂ ≠ ℓ ∧ m₁ ≠ m₂ ∧ Meet L σ ℓ m₁ ∧ Meet L σ ℓ m₂ ∧
      ∀ m ∈ L, m ≠ ℓ → Meet L σ ℓ m → m = m₁ ∨ m = m₂ := by
  obtain ⟨t₁, m₁, hm₁, hu, hm₁u, hs₁⟩ := exists_exit hb hp (neg_ne_zero.2 ℓ.dir_ne_zero)
  obtain ⟨t₂, m₂, hm₂, hv, hm₂v, hs₂⟩ := exists_exit hb hp ℓ.dir_ne_zero
  rw [smul_neg, ← neg_smul] at hu hm₁u
  rw [Line.slope_neg, Line.slope_dir, mul_neg, neg_lt_zero] at hs₁
  rw [Line.slope_dir] at hs₂
  have hon : ∀ t : ℝ, ℓ.val (p + t • ℓ.dir) = 0 := fun t => by
    rw [Line.val_add_smul_dir, hpℓ, Line.det_self, mul_zero, add_zero]
  have h1ℓ : m₁ ≠ ℓ := by
    rintro rfl
    simp [Line.det_self] at hs₁
  have h2ℓ : m₂ ≠ ℓ := by
    rintro rfl
    simp [Line.det_self] at hs₂
  have h12 : m₁ ≠ m₂ := by
    rintro rfl
    linarith
  refine ⟨m₁, hm₁, m₂, hm₂, h1ℓ, h2ℓ, h12, ⟨_, hu, hon _, hm₁u⟩, ⟨_, hv, hon _, hm₂v⟩, ?_⟩
  rintro m hm hmℓ ⟨w, hw, hwℓ, hwm⟩
  have hdet : ℓ.det m ≠ 0 := hGP.1 ℓ hℓ m hm hmℓ.symm
  -- `m` crosses `ℓ` at the parameter `s`
  obtain ⟨s, hsd⟩ : ∃ s, s * ℓ.det m = -m.val p := ⟨_, div_mul_cancel₀ _ hdet⟩
  have hmv : ∀ t : ℝ, m.val (p + t • ℓ.dir) = (t - s) * ℓ.det m := fun t => by
    rw [Line.val_add_smul_dir]
    linarith
  obtain rfl : w = p + s • ℓ.dir :=
    (Line.eq_interPt hdet hwℓ hwm).trans
      (Line.eq_interPt hdet (hon s) (by rw [hmv, sub_self, zero_mul])).symm
  -- the constraints of `m₁` and `m₂` give `-t₁ ≤ s ≤ t₂`
  have b₁ := hw m₁ hm₁
  have b₂ := hw m₂ hm₂
  have e₁ := hm₁u
  have e₂ := hm₂v
  rw [Line.val_add_smul_dir] at b₁ b₂ e₁ e₂
  rw [show m₁.val p = t₁ * ℓ.det m₁ by linarith] at b₁
  rw [show m₂.val p = -(t₂ * ℓ.det m₂) by linarith] at b₂
  have s₁ : 0 ≤ s + t₁ :=
    nonneg_of_mul_nonneg_right (a := sgn (σ m₁) * ℓ.det m₁) (by linarith) hs₁
  have s₂ : s - t₂ ≤ 0 :=
    nonpos_of_mul_nonneg_right (a := sgn (σ m₂) * ℓ.det m₂) (by linarith) hs₂
  -- the constraint of `m` at the two ends forces `s` to be one of the ends
  have c₁ := hu m hm
  have c₂ := hv m hm
  rw [hmv] at c₁ c₂
  rcases lt_or_gt_of_ne (mul_ne_zero (sgn_ne_zero (σ m)) hdet) with hc | hc
  · right
    have h : t₂ - s ≤ 0 :=
      nonpos_of_mul_nonneg_right (a := sgn (σ m) * ℓ.det m) (by linarith) hc
    have hst : s = t₂ := by linarith
    by_contra hne
    exact not_concurrent hGP hℓ hm hm₂ hmℓ.symm h2ℓ.symm hne (hon _)
      (by rw [hmv, hst, sub_self, zero_mul]) hm₂v
  · left
    have h : 0 ≤ -t₁ - s :=
      nonneg_of_mul_nonneg_right (a := sgn (σ m) * ℓ.det m) (by linarith) hc
    have hst : s = -t₁ := by linarith
    by_contra hne
    exact not_concurrent hGP hℓ hm hm₁ hmℓ.symm h1ℓ.symm hne (hon _)
      (by rw [hmv, hst, sub_self, zero_mul]) hm₁u

/-- Going around the region: after `ℓ` and `g` comes a third boundary line `h`. -/
lemma exists_next (hGP : GeneralPosition L) (hb : Bornology.IsBounded (Region L σ))
    {ℓ g : Line} (hℓ : ℓ ∈ L) (hg : g ∈ L) (hgℓ : g ≠ ℓ) (hM : Meet L σ ℓ g) :
    ∃ h ∈ L, h ≠ g ∧ h ≠ ℓ ∧ Meet L σ g h := by
  obtain ⟨p, hp, hpℓ, hpg⟩ := hM
  obtain ⟨m₁, hm₁, m₂, hm₂, h1, h2, h12, M₁, M₂, huniq⟩ := exists_neighbours hGP hb hg hp hpg
  rcases huniq ℓ hℓ hgℓ.symm ⟨p, hp, hpg, hpℓ⟩ with rfl | rfl
  · exact ⟨m₂, hm₂, h2, h12.symm, M₂⟩
  · exact ⟨m₁, hm₁, h1, h12, M₁⟩

/-- A corner `(g, h)` and a side of `h` determine the line preceding `g`: two regions with
this corner on the same side of `h` share their whole side along `g`. -/
lemma corner_unique {σ' : Line → Bool} (hGP : GeneralPosition L)
    (hb : Bornology.IsBounded (Region L σ)) {ℓ ℓ' g h : Line}
    (hℓ : ℓ ∈ L) (hℓ' : ℓ' ∈ L) (hg : g ∈ L) (hh : h ∈ L) (hgh : g ≠ h)
    (hℓg : ℓ ≠ g) (hℓ'g : ℓ' ≠ g) (hℓh : ℓ ≠ h) (hℓ'h : ℓ' ≠ h)
    (h₁ : Meet L σ ℓ g) (h₂ : Meet L σ g h) (h₁' : Meet L σ' ℓ' g) (h₂' : Meet L σ' g h)
    (hσ : σ h = σ' h) : ℓ = ℓ' := by
  obtain ⟨b, hbR, hbg, hbh⟩ := h₂
  obtain ⟨b', hb'R, hb'g, hb'h⟩ := h₂'
  obtain rfl : b = b' :=
    (Line.eq_interPt (hGP.1 g hg h hh hgh) hbg hbh).trans
      (Line.eq_interPt (hGP.1 g hg h hh hgh) hb'g hb'h).symm
  -- the two sign vectors agree away from `g`
  have hagree : ∀ m ∈ L, m ≠ g → σ' m = σ m := by
    intro m hm hmg
    by_cases hmh : m = h
    · rw [hmh, hσ]
    · exact sign_eq (hb'R m hm) (hbR m hm) fun h0 =>
        not_concurrent hGP hg hh hm hgh (Ne.symm hmg) (Ne.symm hmh) hbg hbh h0
  have h₁'' : Meet L σ g ℓ' := by
    obtain ⟨r, hr, hrℓ', hrg⟩ := h₁'
    refine ⟨r, fun m hm => ?_, hrg, hrℓ'⟩
    by_cases hmg : m = g
    · rw [hmg, hrg, mul_zero]
    · rw [← hagree m hm hmg]
      exact hr m hm
  obtain ⟨m₁, -, m₂, -, -, -, -, -, -, huniq⟩ := exists_neighbours hGP hb hg hbR hbg
  have a := huniq ℓ hℓ hℓg h₁.symm
  have a' := huniq ℓ' hℓ' hℓ'g h₁''
  have c := huniq h hh hgh.symm ⟨b, hbR, hbg, hbh⟩
  rcases a with rfl | rfl <;> rcases a' with rfl | rfl <;> rcases c with rfl | rfl <;>
    first | rfl | exact absurd rfl hℓh | exact absurd rfl hℓ'h

/-- The working definition of "no finite region has a completely blue boundary":
every finite region has a boundary line that is not blue. -/
def ValidBlue (L B : Finset Line) : Prop :=
  ∀ σ : Line → Bool, (Cell L σ).Nonempty → Bornology.IsBounded (Cell L σ) →
    ∃ ℓ ∈ L, ℓ ∉ B ∧ Touches L σ ℓ

lemma validBlue_empty (L : Finset Line) : ValidBlue L ∅ := by
  intro σ hne hbdd
  have hb := region_bounded hne hbdd
  obtain ⟨q, hq⟩ := hne
  obtain ⟨t, m, hm, hK, hv, -⟩ :=
    exists_exit hb (fun ℓ hℓ => (hq ℓ hℓ).le) (d := ((1, 0) : ℝ × ℝ)) (by simp)
  exact ⟨m, hm, by simp, _, hK, hv⟩

/-- The count: if every red line `ℓ` has a finite region `W ℓ` whose only red boundary
line is `ℓ`, then `n ≤ k²`. -/
lemma card_le_sq {B : Finset Line} (hGP : GeneralPosition L) (hBL : B ⊆ L)
    (W : Line → Line → Bool)
    (hW : ∀ ℓ ∈ L \ B, Bornology.IsBounded (Region L (W ℓ)) ∧ Touches L (W ℓ) ℓ ∧
      ∀ m ∈ L, Touches L (W ℓ) m → m = ℓ ∨ m ∈ B) :
    L.card ≤ B.card ^ 2 := by
  classical
  have key := Finset.card_mul_le_card_mul (s := L \ B)
    (t := B.offDiag ×ˢ (Finset.univ : Finset Bool))
    (fun ℓ x => Meet L (W ℓ) ℓ x.1.1 ∧ Meet L (W ℓ) x.1.1 x.1.2 ∧ x.2 = W ℓ x.1.2)
    (m := 2) (n := 1) ?_ ?_
  · rw [Finset.card_product, Finset.offDiag_card, Finset.card_univ, Fintype.card_bool,
      Finset.card_sdiff_of_subset hBL] at key
    have h₁ := Nat.le_mul_self B.card
    rw [sq]
    lia
  · -- every red line has two corners
    intro ℓ hℓ
    obtain ⟨hb, ⟨p, hp, hpℓ⟩, hbd⟩ := hW ℓ hℓ
    rw [Finset.mem_sdiff] at hℓ
    obtain ⟨m₁, hm₁, m₂, hm₂, h1, h2, h12, M₁, M₂, -⟩ :=
      exists_neighbours hGP hb hℓ.1 hp hpℓ
    have corner : ∀ g ∈ L, g ≠ ℓ → Meet L (W ℓ) ℓ g →
        ∃ h, ((g, h), W ℓ h) ∈ (B.offDiag ×ˢ (Finset.univ : Finset Bool)).bipartiteAbove
          (fun ℓ x => Meet L (W ℓ) ℓ x.1.1 ∧ Meet L (W ℓ) x.1.1 x.1.2 ∧ x.2 = W ℓ x.1.2) ℓ := by
      intro g hg hgℓ M
      obtain ⟨h, hh, hhg, hhℓ, M'⟩ := exists_next hGP hb hℓ.1 hg hgℓ M
      have hgB : g ∈ B := (hbd g hg M.right).resolve_left hgℓ
      have hhB : h ∈ B := (hbd h hh M'.right).resolve_left hhℓ
      exact ⟨h, (Finset.mem_bipartiteAbove _).2 ⟨by simp [hgB, hhB, hhg.symm], M, M', rfl⟩⟩
    obtain ⟨_, F₁⟩ := corner m₁ hm₁ h1 M₁
    obtain ⟨_, F₂⟩ := corner m₂ hm₂ h2 M₂
    exact Finset.one_lt_card.2 ⟨_, F₁, _, F₂, fun e => h12 (congrArg (fun x => x.1.1) e)⟩
  · -- a corner and a side determine the red line
    rintro ⟨⟨g, h⟩, s⟩ hx
    simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, and_true] at hx
    obtain ⟨hg, hh, hgh⟩ := hx
    rw [Finset.card_le_one]
    intro ℓ hℓ ℓ' hℓ'
    rw [Finset.mem_bipartiteBelow, Finset.mem_sdiff] at hℓ hℓ'
    obtain ⟨hℓ, M₁, M₂, e⟩ := hℓ
    obtain ⟨hℓ', M₁', M₂', e'⟩ := hℓ'
    exact corner_unique hGP (hW ℓ (Finset.mem_sdiff.2 hℓ)).1 hℓ.1 hℓ'.1 (hBL hg) (hBL hh) hgh
      (fun e => hℓ.2 (e ▸ hg)) (fun e => hℓ'.2 (e ▸ hg)) (fun e => hℓ.2 (e ▸ hh))
      (fun e => hℓ'.2 (e ▸ hh)) M₁ M₂ M₁' M₂' (e.symm.trans e')

/-- A blue set of maximal size has at least `√n` lines. -/
lemma exists_coloring (L : Finset Line) (hGP : GeneralPosition L) :
    ∃ B ⊆ L, L.card ≤ B.card ^ 2 ∧ ValidBlue L B := by
  classical
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image (L.powerset.filter (ValidBlue L))
    Finset.card ⟨∅, by simp [validBlue_empty]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, hB.1, ?_, hB.2⟩
  have hred : ∀ ℓ ∈ L \ B, ∃ σ : Line → Bool, Bornology.IsBounded (Region L σ) ∧
      Touches L σ ℓ ∧ ∀ m ∈ L, Touches L σ m → m = ℓ ∨ m ∈ B := by
    intro ℓ hℓ
    rw [Finset.mem_sdiff] at hℓ
    have hnv : ¬ ValidBlue L (insert ℓ B) := fun hv => by
      have h := hmax _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset hℓ.1 hB.1), hv⟩)
      rw [Finset.card_insert_of_notMem hℓ.2] at h
      lia
    unfold ValidBlue at hnv
    push Not at hnv
    obtain ⟨σ, hne, hbdd, hall⟩ := hnv
    have hall' : ∀ m ∈ L, Touches L σ m → m = ℓ ∨ m ∈ B := fun m hm ht => by
      by_contra hc
      exact hall m hm (by simpa using hc) ht
    obtain ⟨m, hm, hmB, ht⟩ := hB.2 σ hne hbdd
    obtain rfl : m = ℓ := (hall' m hm ht).resolve_right hmB
    exact ⟨σ, region_bounded hne hbdd, ht, hall'⟩
  choose! W hW using hred
  exact card_le_sq hGP hB.1 W hW

/-- If every finite region has a red boundary line, then no finite region has a
completely blue boundary: the midpoint of the red side lies on no blue line. -/
lemma not_frontier_subset {B : Finset Line} (hGP : GeneralPosition L) (hBL : B ⊆ L)
    (hBV : ValidBlue L B) (hne : (Cell L σ).Nonempty)
    (hbdd : Bornology.IsBounded (Cell L σ)) :
    ¬ (frontier (Cell L σ) ⊆ ⋃ ℓ ∈ B, ℓ.set) := by
  intro hsub
  obtain ⟨ℓ, hℓ, hℓB, p, hp, hpℓ⟩ := hBV σ hne hbdd
  obtain ⟨m₁, hm₁, m₂, hm₂, h1, h2, h12, ⟨u, hu, huℓ, hum⟩, ⟨v, hv, hvℓ, hvm⟩, huniq⟩ :=
    exists_neighbours hGP (region_bounded hne hbdd) hℓ hp hpℓ
  obtain ⟨w, hmid⟩ : ∃ w : ℝ × ℝ, ∀ m : Line, m.val w = (m.val u + m.val v) / 2 :=
    ⟨((u.1 + v.1) / 2, (u.2 + v.2) / 2), fun m => by simp only [Line.val]; ring⟩
  have hwR : w ∈ Region L σ := fun m hm => by
    rw [hmid]
    linarith [hu m hm, hv m hm]
  have hwℓ : ℓ.val w = 0 := by rw [hmid, huℓ, hvℓ, add_zero, zero_div]
  have hwf : w ∈ frontier (Cell L σ) := ⟨region_subset_closure hne hwR, fun hi => by
    have h := interior_subset hi ℓ hℓ
    rw [hwℓ, mul_zero] at h
    exact lt_irrefl _ h⟩
  obtain ⟨g, hgB, hgw⟩ : ∃ g ∈ B, g.val w = 0 := by simpa [Line.set] using hsub hwf
  have hg0 := hgw
  rw [hmid] at hg0
  rcases huniq g (hBL hgB) (fun e => hℓB (e ▸ hgB)) ⟨w, hwR, hwℓ, hgw⟩ with rfl | rfl
  · exact not_concurrent hGP hℓ hm₁ hm₂ h1.symm h2.symm h12 hvℓ (by linarith) hvm
  · exact not_concurrent hGP hℓ hm₁ hm₂ h1.symm h2.symm h12 huℓ hum (by linarith)

snip end

problem imo2014_p6 :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : Finset Line, L.card = n → GeneralPosition L →
      ∃ B : Finset Line, B ⊆ L ∧ Real.sqrt n ≤ B.card ∧
        ∀ σ : Line → Bool, (Cell L σ).Nonempty → Bornology.IsBounded (Cell L σ) →
          ¬ (frontier (Cell L σ) ⊆ ⋃ ℓ ∈ B, ℓ.set) := by
  refine ⟨0, fun n _ L hn hGP => ?_⟩
  obtain ⟨B, hBL, hk, hBV⟩ := exists_coloring L hGP
  subst hn
  exact ⟨B, hBL, Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, mod_cast hk⟩,
    fun σ => not_frontier_subset hGP hBL hBV⟩

end Imo2014P6
