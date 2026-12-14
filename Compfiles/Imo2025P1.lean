/-
Copyright (c) 2025 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers (Problem statement), Yizheng Zhu (Solution)
-/
module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
  solutionImportedFrom := "https://github.com/leanprover-community/mathlib4/pull/27817"
}


/-!
# International Mathematical Olympiad 2025, Problem 1

A line in the plane is called sunny if it is not parallel to any of the x-axis, the y-axis,
and the line x + y = 0.

Let n ⩾ 3 be a given integer. Determine all nonnegative integers k such that there exist n distinct
lines in the plane satisfying both of the following:

• for all positive integers a and b with a + b ⩽ n + 1, the point (a, b) is on at least one of the
lines; and

• exactly k of the n lines are sunny.

-/

namespace Imo2025P1

open scoped Affine Finset
open Module

/-- The `x`-axis, as an affine subspace. -/
def xAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 1 = 0}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by simp_all

/-- The `y`-axis, as an affine subspace. -/
def yAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 = 0}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by simp_all

/- The line `x+y=0`, as an affine subspace. -/
def linexy0 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 + p 1 = 0}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Fin.isValue, vsub_eq_sub, vadd_eq_add, Set.mem_ofPred_eq, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    suffices c * (p₁ 0 + p₁ 1 - (p₂ 0 + p₂ 1)) + (p₃ 0 + p₃ 1) = 0 by
      rw [← this]
      ring
    simp_all

/-- The condition on lines in the problem. -/
def Sunny (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
   ¬ s ∥ xAxis ∧ ¬ s ∥ yAxis ∧ ¬ s ∥ linexy0

/-- The decidable predicate `Sunny`. -/
@[implicit_reducible]
noncomputable def sunnyPred : DecidablePred Sunny := Classical.decPred _

snip begin

/- We let the lower left corner vary, so deleting any side leaves a smaller
triangle in the same coordinates. If no side is present, every covering line
must meet all three sides. It must therefore pass through a vertex, and each
vertex is on just one covering line. These three lines are all sunny.

Conversely, cover a triangle of size 0, 1 or 3 by that many sunny lines,
then add all remaining diagonals at once. -/

noncomputable section
open Finset AffineSubspace
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
-- As in the problem statement, the rank hypothesis restricts these subspaces to lines.
abbrev Line := AffineSubspace ℝ Plane

local instance : DecidablePred Sunny := sunnyPred

def pt (a b : ℕ) : Plane := !₂[(a : ℝ), (b : ℝ)]

lemma pt_eq {a b c d : ℕ} : pt a b = pt c d ↔ a = c ∧ b = d := by simp [pt]

-- Use level sets of x, y and x+y for the three sides.
def X : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
def Y : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1

def level (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Line where
  carrier := {p | f p = c}
  smul_vsub_vadd_mem' r p q s hp hq hs := by
    simp_all [vsub_eq_sub, vadd_eq_add]

lemma mem_level {f : Plane →ₗ[ℝ] ℝ} {c : ℝ} {p : Plane} :
    p ∈ level f c ↔ f p = c := Iff.rfl

lemma level_dir {f : Plane →ₗ[ℝ] ℝ} (hf : Function.Surjective f) (c : ℝ) :
    (level f c).direction = f.ker := by
  obtain ⟨p, hp⟩ := hf c
  ext v
  rw [← vadd_mem_iff_mem_direction v (mem_level.mpr hp), mem_level, vadd_eq_add, map_add,
    hp, add_eq_right, LinearMap.mem_ker]

lemma level_rank {f : Plane →ₗ[ℝ] ℝ} (hf : Function.Surjective f) (c : ℝ) :
    finrank ℝ (level f c).direction = 1 := by
  rw [level_dir hf]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self,
    finrank_euclideanSpace, Fintype.card_fin] at h
  omega

lemma level_parallel {f : Plane →ₗ[ℝ] ℝ} (hf : Function.Surjective f) (c : ℝ) :
    level f c ∥ level f 0 := by
  have hne (r : ℝ) : level f r ≠ ⊥ := (nonempty_iff_ne_bot _).mp (hf r)
  rw [parallel_iff_direction_eq_and_eq_bot_iff_eq_bot, level_dir hf, level_dir hf]
  simp [hne]

lemma surjX : Function.Surjective X := fun x ↦ ⟨!₂[x, 0], rfl⟩
lemma surjY : Function.Surjective Y := fun y ↦ ⟨!₂[0, y], rfl⟩
lemma surjXY : Function.Surjective (X + Y) := fun x ↦ ⟨!₂[x, 0], add_zero x⟩

lemma mem_X {a b c : ℕ} : pt a b ∈ level X c ↔ a = c := Nat.cast_inj
lemma mem_Y {a b c : ℕ} : pt a b ∈ level Y c ↔ b = c := Nat.cast_inj
lemma mem_XY {a b c : ℕ} : pt a b ∈ level (X + Y) c ↔ a + b = c := by
  change (a : ℝ) + b = c ↔ _
  norm_cast

lemma rank_pair {p q : Plane} (hne : p ≠ q) :
    finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hne)]

lemma line_eq {l : Line} {p q : Plane} (hl : finrank ℝ l.direction = 1)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) : line[ℝ, p, q] = l := by
  have hle := affineSpan_pair_le_of_mem_of_mem hp hq
  exact eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (direction_le hle) ((rank_pair hne).trans hl.symm))
    ⟨p, left_mem_affineSpan_pair ..⟩ hle

lemma coord_eq {l : Line} {p q : Plane} {f : Plane →ₗ[ℝ] ℝ} (hf : Function.Surjective f)
    (hp : p ∈ l) (hq : q ∈ l) (h : l ∥ level f 0) : f p = f q := by
  have hv := vsub_mem_direction hp hq
  rwa [h.direction_eq, level_dir hf, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at hv

lemma sunny_through (a b c d : ℕ) (h : a ≠ c ∧ b ≠ d ∧ a + b ≠ c + d) :
    ∃ l : Line, pt a b ∈ l ∧ pt c d ∈ l ∧ finrank ℝ l.direction = 1 ∧ Sunny l := by
  obtain ⟨hx, hy, hs⟩ := h
  let l := line[ℝ, pt a b, pt c d]
  have hp : pt a b ∈ l := left_mem_affineSpan_pair ..
  have hq : pt c d ∈ l := right_mem_affineSpan_pair ..
  refine ⟨l, hp, hq, rank_pair (by simp [pt_eq, hx]), ?_⟩
  refine ⟨fun h ↦ hy (Nat.cast_injective (R := ℝ) (coord_eq surjY hp hq h)),
    fun h ↦ hx (Nat.cast_injective (R := ℝ) (coord_eq surjX hp hq h)), fun h ↦ hs ?_⟩
  have he : (a : ℝ) + b = c + (d : ℝ) := coord_eq surjXY hp hq h
  exact_mod_cast he

variable {s : Finset Line} {m x y : ℕ}

-- The n rows start at (x,y) and run along diagonals of constant coordinate sum.
def Covers (s : Finset Line) (n x y : ℕ) : Prop :=
  ∀ a b : ℕ, x ≤ a → y ≤ b → a + b < x + y + n → ∃ l ∈ s, pt a b ∈ l

-- Two distinct points common to two lines force the lines to coincide.
lemma eq_of_pair {l e : Line} {p q : Plane} (hl : finrank ℝ l.direction = 1)
    (he : finrank ℝ e.direction = 1) (hp : p ∈ l) (hq : q ∈ l)
    (hp' : p ∈ e) (hq' : q ∈ e) (hne : p ≠ q) : l = e :=
  (line_eq hl hp hq hne).symm.trans (line_eq he hp' hq' hne)

-- When the side itself is absent, its m+1 points use up all m+1 lines.
-- Each line meets the side and each point lies on a unique covering line.
lemma side (hc : s.card = m + 1) (hr : ∀ l ∈ s, finrank ℝ l.direction = 1)
    {e : Line} (he : finrank ℝ e.direction = 1) (hne : e ∉ s)
    (p : ℕ → Plane) (hi : Function.Injective p)
    (hp : ∀ i ≤ m, p i ∈ e) (hcov : ∀ i ≤ m, ∃ l ∈ s, p i ∈ l) :
    (∀ l ∈ s, (¬ l ∥ e) ∧ ∃ i ≤ m, p i ∈ l) ∧
    (∀ i ≤ m, ∀ l ∈ s, ∀ l' ∈ s, p i ∈ l → p i ∈ l' → l = l') := by
  choose! f hf hmem using hcov
  have uniq (l) (hl : l ∈ s) (i j : ℕ) (hi' : i ≤ m) (hj : j ≤ m)
      (h : p i ∈ l) (h' : p j ∈ l) : i = j := by
    by_contra hij
    exact hne (eq_of_pair (hr l hl) he h h' (hp i hi') (hp j hj) (hi.ne hij) ▸ hl)
  have onto : Set.SurjOn f (Iic m) s := by
    refine surjOn_of_injOn_of_card_le f (fun i h ↦ hf i (mem_Iic.mp h)) ?_ (by simp [hc])
    intro i hi j hj hij
    rw [mem_coe, mem_Iic] at hi hj
    exact uniq (f j) (hf j hj) i j hi hj (hij ▸ hmem i hi) (hmem j hj)
  constructor
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := onto hl
    have him := mem_Iic.mp hi
    refine ⟨fun heq ↦ hne ?_, i, him, hmem i him⟩
    exact (eq_iff_direction_eq_of_mem (hmem i him) (hp i him)).mpr heq.direction_eq ▸ hl
  · have forced (i) (hi : i ≤ m) (l) (hl : l ∈ s) (h : p i ∈ l) : f i = l := by
      obtain ⟨j, hj, rfl⟩ := onto hl
      have hjm := mem_Iic.mp hj
      exact congrArg f (uniq _ hl i j hi hjm h (hmem j hjm))
    exact fun i hi l hl l' hl' h h' ↦ (forced i hi l hl h).symm.trans (forced i hi l' hl' h')

-- A line meeting all three sides passes through a vertex. Otherwise its
-- intercepts on the two legs are both strictly inside, and their segment
-- cannot reach the hypotenuse.
lemma vertex {l : Line} (hl : finrank ℝ l.direction = 1)
    {i j a b : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hab : a + b = m)
    (hx : pt (x + i) y ∈ l) (hy : pt x (y + j) ∈ l) (hd : pt (x + a) (y + b) ∈ l) :
    pt x y ∈ l ∨ pt (x + m) y ∈ l ∨ pt x (y + m) ∈ l := by
  rcases eq_or_ne i 0 with rfl | hi0
  · exact Or.inl hx
  rcases eq_or_ne j 0 with rfl | hj0
  · exact Or.inl hy
  rcases hi.eq_or_lt with rfl | hi
  · exact Or.inr (Or.inl hx)
  rcases hj.eq_or_lt with rfl | hj
  · exact Or.inr (Or.inr hy)
  -- The diagonal point has nonnegative coordinates relative to (x,y).
  -- Thus it is a convex combination of the two intercepts.
  rw [← line_eq hl hx hy (by simp [pt_eq, hi0]), mem_affineSpan_pair_iff_exists_lineMap_eq] at hd
  obtain ⟨r, hr⟩ := hd
  rw [AffineMap.lineMap_apply_module] at hr
  have h₁ := congrArg (fun p : Plane ↦ p 0) hr
  have h₂ := congrArg (fun p : Plane ↦ p 1) hr
  simp [pt] at h₁ h₂
  have ha : (1 - r) * i = (a : ℝ) := by linarith
  have hb : r * j = (b : ℝ) := by linarith
  have hri : 0 ≤ 1 - r := nonneg_of_mul_nonneg_left (ha.ge.trans' (Nat.cast_nonneg _))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0))
  have hrj : 0 ≤ r := nonneg_of_mul_nonneg_left (hb.ge.trans' (Nat.cast_nonneg _))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0))
  have hlt : (a : ℝ) + b ≤ max (i : ℝ) j := calc
    _ = (1 - r) * i + r * j := by rw [ha, hb]
    _ ≤ (1 - r) * max (i : ℝ) j + r * max (i : ℝ) j := by
      gcongr <;> simp
    _ = _ := by ring
  have : a + b ≤ max i j := by exact_mod_cast hlt
  omega

-- Sunny lines through the three different vertices are necessarily distinct.
lemma corner_card {A B C : Line} (hm : 0 < m)
    (ha : pt x y ∈ A) (hb : pt (x + m) y ∈ B) (hc : pt x (y + m) ∈ C)
    (ra : finrank ℝ A.direction = 1) (rb : finrank ℝ B.direction = 1)
    (sa : Sunny A) (sb : Sunny B) :
    ({A, B, C} : Finset Line).card = 3 := by
  refine card_triple_eq_three_iff.mpr ⟨?_, ?_, ?_⟩
  · rintro rfl
    have he := eq_of_pair ra (level_rank surjY y) ha hb (mem_Y.mpr rfl) (mem_Y.mpr rfl)
      (by simp [pt_eq, hm.ne'])
    exact sa.1 (he.symm ▸ level_parallel surjY y)
  · rintro rfl
    have he := eq_of_pair ra (level_rank surjX x) ha hc (mem_X.mpr rfl) (mem_X.mpr rfl)
      (by simp [pt_eq, hm.ne'])
    exact sa.2.1 (he.symm ▸ level_parallel surjX x)
  · rintro rfl
    have he := eq_of_pair rb (level_rank surjXY ↑(x + y + m)) hb hc
      (mem_XY.mpr (by omega)) (mem_XY.mpr (by omega)) (by simp [pt_eq, hm.ne'])
    exact sb.2.2 (he.symm ▸ level_parallel surjXY _)

lemma no_edge (hm : 0 < m) (hc : s.card = m + 1)
    (hr : ∀ l ∈ s, finrank ℝ l.direction = 1) (hcov : Covers s (m + 1) x y)
    (hx : level X x ∉ s) (hy : level Y y ∉ s) (hd : level (X + Y) ↑(x + y + m) ∉ s) :
    #{l ∈ s | Sunny l} = 3 := by
  obtain ⟨hor, uh⟩ := side hc hr (level_rank surjY y) hy (fun i ↦ pt (x + i) y)
    (by intro i j; simp [pt_eq]) (fun _ _ ↦ mem_Y.mpr rfl)
    (fun i hi ↦ hcov _ _ (by omega) le_rfl (by omega))
  obtain ⟨ver, uv⟩ := side hc hr (level_rank surjX x) hx (fun j ↦ pt x (y + j))
    (by intro i j; simp [pt_eq]) (fun _ _ ↦ mem_X.mpr rfl)
    (fun j hj ↦ hcov _ _ le_rfl (by omega) (by omega))
  obtain ⟨diag, _⟩ := side hc hr (level_rank surjXY _) hd (fun i ↦ pt (x + i) (y + (m - i)))
    (by intro i j; simp [pt_eq]; tauto) (fun i hi ↦ mem_XY.mpr (by omega))
    (fun i hi ↦ hcov _ _ (by omega) (by omega) (by omega))
  -- Each line meets every side without coinciding with it.
  have sunny (l) (hl : l ∈ s) : Sunny l :=
    ⟨fun h ↦ (hor l hl).1 (h.trans (level_parallel surjY y).symm),
     fun h ↦ (ver l hl).1 (h.trans (level_parallel surjX x).symm),
     fun h ↦ (diag l hl).1 (h.trans (level_parallel surjXY _).symm)⟩
  obtain ⟨A, hA, ha⟩ := hcov x y le_rfl le_rfl (by omega)
  obtain ⟨B, hB, hb⟩ := hcov (x + m) y (by omega) le_rfl (by omega)
  obtain ⟨C, hC, hc'⟩ := hcov x (y + m) le_rfl (by omega) (by omega)
  -- The lines through the vertices exhaust the cover.
  have hs : s = {A, B, C} := by
    refine Subset.antisymm ?_ (insert_subset hA (insert_subset hB (singleton_subset_iff.mpr hC)))
    intro l hl
    obtain ⟨i, hi, h⟩ := (hor l hl).2
    obtain ⟨j, hj, h'⟩ := (ver l hl).2
    obtain ⟨k, hk, h''⟩ := (diag l hl).2
    simp only [mem_insert, Finset.mem_singleton]
    rcases vertex (hr l hl) hi hj (Nat.add_sub_of_le hk) h h' h'' with h₁ | h₂ | h₃
    · exact Or.inl (uh 0 (Nat.zero_le _) l hl A hA h₁ ha)
    · exact Or.inr (Or.inl (uh m le_rfl l hl B hB h₂ hb))
    · exact Or.inr (Or.inr (uv m le_rfl l hl C hC h₃ hc'))
  rw [filter_eq_self.mpr sunny, hs]
  exact corner_card hm ha hb hc' (hr A hA) (hr B hB) (sunny A hA) (sunny B hB)

lemma necessary {n : ℕ} (hc : s.card = n) (hr : ∀ l ∈ s, finrank ℝ l.direction = 1)
    (hcov : Covers s n x y) : #{l ∈ s | Sunny l} ∈ ({0, 1, 3} : Set ℕ) := by
  induction n generalizing s x y with
  | zero => simp [card_eq_zero.mp hc]
  | succ m ih =>
    by_cases hm : m = 0
    · have h := card_filter_le s Sunny
      rw [hc, hm] at h
      have hz : (s.filter Sunny).card = 0 ∨ (s.filter Sunny).card = 1 := by omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hz.imp_right Or.inl
    -- Delete a side. Only the origin and size of the remaining grid change.
    have peel (e : Line) (he : e ∈ s) (hn : ¬ Sunny e) (u v : ℕ)
        (hsub : ∀ a b : ℕ, u ≤ a → v ≤ b → a + b < u + v + m →
          x ≤ a ∧ y ≤ b ∧ a + b < x + y + (m + 1) ∧ pt a b ∉ e) :
        #{l ∈ s | Sunny l} ∈ ({0, 1, 3} : Set ℕ) := by
      have hfilter : (s.erase e).filter Sunny = s.filter Sunny := by
        rw [filter_erase, erase_eq_of_notMem (by simp [hn])]
      rw [← hfilter]
      refine ih (x := u) (y := v) (by rw [card_erase_of_mem he, hc, Nat.add_sub_cancel])
        (fun l hl ↦ hr l (mem_of_mem_erase hl)) ?_
      intro a b ha hb hab
      obtain ⟨ha', hb', hab', hne⟩ := hsub a b ha hb hab
      obtain ⟨l, hl, hp⟩ := hcov a b ha' hb' hab'
      exact ⟨l, mem_erase.mpr ⟨by rintro rfl; contradiction, hl⟩, hp⟩
    by_cases hx : level X x ∈ s
    · apply peel _ hx (fun h ↦ h.2.1 (level_parallel surjX _)) (x + 1) y
      simp only [mem_X]
      omega
    by_cases hy : level Y y ∈ s
    · apply peel _ hy (fun h ↦ h.1 (level_parallel surjY _)) x (y + 1)
      simp only [mem_Y]
      omega
    by_cases hd : level (X + Y) ↑(x + y + m) ∈ s
    · apply peel _ hd (fun h ↦ h.2.2 (level_parallel surjXY _)) x y
      simp only [mem_XY]
      omega
    rw [no_edge (Nat.pos_of_ne_zero hm) hc hr hcov hx hy hd]
    simp

-- For k = 0, 1, 3 we can cover the first k rows using only sunny lines.
lemma sunny_start {k : ℕ} (hk : k ∈ ({0, 1, 3} : Set ℕ)) :
    ∃ s : Finset Line, s.card = k ∧ (∀ l ∈ s, finrank ℝ l.direction = 1) ∧
      (∀ l ∈ s, Sunny l) ∧ Covers s k 1 1 := by
  obtain ⟨A, ha, ha', ra, sa⟩ := sunny_through 1 1 2 2 (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl
  · refine ⟨∅, rfl, by simp, by simp, ?_⟩
    intro a b h₁ h₂ h₃
    omega
  · refine ⟨{A}, rfl, by simp [ra], by simp [sa], ?_⟩
    intro a b h₁ h₂ h₃
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    exact ⟨A, mem_singleton_self _, ha⟩
  · -- Join each vertex to the midpoint of the opposite side.
    obtain ⟨B, hb, hb', rb, sb⟩ := sunny_through 3 1 1 2 (by decide)
    obtain ⟨C, hc, hc', rc, sc⟩ := sunny_through 1 3 2 1 (by decide)
    refine ⟨{A, B, C}, corner_card (m := 2) (by decide) ha hb hc ra rb sa sb,
      by simp [ra, rb, rc], by simp [sa, sb, sc], ?_⟩
    intro a b h₁ h₂ h₃
    have ha₃ : a ≤ 3 := by omega
    have hb₃ : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;>
      simp [ha, ha', hb, hb', hc, hc'] at h₃ ⊢

-- The remaining rows are covered by distinct non-sunny diagonals.
lemma sufficient {n k : ℕ} (hkn : k ≤ n) (hk : k ∈ ({0, 1, 3} : Set ℕ)) :
    ∃ s : Finset Line, s.card = n ∧ (∀ l ∈ s, finrank ℝ l.direction = 1) ∧
      Covers s n 1 1 ∧ #{l ∈ s | Sunny l} = k := by
  obtain ⟨s, hcard, hr, hs, hcov⟩ := sunny_start hk
  let D (i : ℕ) := level (X + Y) i
  let d := (Ico (k + 2) (n + 2)).image D
  have hd (l) (hl : l ∈ d) : finrank ℝ l.direction = 1 ∧ ¬ Sunny l := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    exact ⟨level_rank surjXY _, fun h ↦ h.2.2 (level_parallel surjXY _)⟩
  have hinj : Function.Injective D := by
    intro i j he
    have h : pt i 0 ∈ D i := mem_XY.mpr rfl
    rw [he] at h
    exact mem_XY.mp h
  have hdisj : Disjoint s d := disjoint_left.mpr fun l hl hl' ↦ (hd l hl').2 (hs l hl)
  refine ⟨s ∪ d, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, hcard, card_image_of_injective _ hinj, Nat.card_Ico]
    omega
  · intro l hl
    exact (mem_union.mp hl).elim (hr l) (fun h ↦ (hd l h).1)
  · intro a b ha hb hab
    by_cases h : a + b < 1 + 1 + k
    · obtain ⟨l, hl, hp⟩ := hcov a b ha hb h
      exact ⟨l, mem_union_left _ hl, hp⟩
    · exact ⟨D (a + b), mem_union_right _ (mem_image_of_mem _ (mem_Ico.mpr (by omega))),
        mem_XY.mpr rfl⟩
  · rw [filter_union, filter_eq_self.mpr hs, filter_eq_empty_iff.mpr
      (show ∀ ⦃l⦄, l ∈ d → ¬ Sunny l from fun l hl ↦ (hd l hl).2), union_empty, hcard]

end
snip end

determine answer : Set.Ici 3 → Set ℕ := fun _ => {0, 1, 3}

/-- The final theorem: answer is {0, 1, 3}. -/
problem imo2025_p1 (n : Set.Ici 3) :
    {k | ∃ lines : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      have := sunnyPred;
      #lines = n ∧ (∀ l ∈ lines, finrank ℝ l.direction = 1) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ (n : ℕ) + 1 → ∃ l ∈ lines, !₂[(a : ℝ), b] ∈ l) ∧
      #{l ∈ lines | Sunny l} = k} = answer n := by
  dsimp only [Lean.Elab.WF.paramLet, answer]
  ext k
  constructor
  · rintro ⟨s, hc, hr, hcov, rfl⟩
    exact necessary hc hr (x := 1) (y := 1) fun a b ha hb hab ↦ hcov a b ha hb (by omega)
  · intro hk
    have hkn : k ≤ n.val := by
      have hn : 3 ≤ n.val := n.property
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      omega
    obtain ⟨s, hc, hr, hcov, hs⟩ := sufficient hkn hk
    exact ⟨s, hc, hr, fun a b ha hb hab ↦ hcov a b ha hb (by omega), hs⟩

end Imo2025P1
