/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Algebra, .Inequality]
  problemImportedFrom :=
    "https://github.com/humanfia/imo2026"
}

/-!
# International Mathematical Olympiad 2026, Problem 5

Let ℝ_{>0} be the set of positive real numbers. Determine all functions
f : ℝ_{>0} → ℝ_{>0} such that

    √((x² + f(y)²)/2) ≥ (f(x) + y)/2 ≥ √(x·f(y))

for every x, y ∈ ℝ_{>0}.

Statement formalization adapted from AxiomMath/IMO2026. The original proof was
adapted from Humanfia's Kimi-K3 solutions (https://github.com/humanfia/imo2026).
-/

namespace Imo2026P5

/-- The subtype of positive real numbers, representing `\mathbb{R}_{>0}`. -/
abbrev PositiveReal : Type := {x : ℝ // 0 < x}

/-- The two-sided inequality defining admissible functions on positive real numbers. -/
def IsAdmissible (f : PositiveReal → PositiveReal) : Prop :=
  ∀ x y : PositiveReal,
    ((f x : ℝ) + (y : ℝ)) / 2 ≤ Real.sqrt (((x : ℝ) ^ 2 + (f y : ℝ) ^ 2) / 2) ∧
      Real.sqrt ((x : ℝ) * (f y : ℝ)) ≤ ((f x : ℝ) + (y : ℝ)) / 2

snip begin

/-- The defect `f x - x` of a function on the positive reals. -/
def fdef (f : PositiveReal → PositiveReal) (x : PositiveReal) : ℝ := (f x : ℝ) - (x : ℝ)

variable {f : PositiveReal → PositiveReal}

/-- At (f(x), x) the two bounding means coincide. -/
private lemma fcomp (h : IsAdmissible f) (x : PositiveReal) :
    (f (f x) : ℝ) = 2 * (f x : ℝ) - (x : ℝ) := by
  obtain ⟨hu, hl⟩ := h (f x) x
  rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_sq (f x).2.le] at hu
  rw [Real.sqrt_mul_self (f x).2.le] at hl
  linarith

/-- Apply the lower bound at (f(x), y) and complete the square.
The coefficient 4 f(x) is at least 2a whenever x ≥ a, since f(f(x)) > 0. -/
private lemma defect_bound (h : IsAdmissible f) (x y : PositiveReal)
    {a : ℝ} (ha : 0 < a) (hx : a ≤ (x : ℝ)) :
    2 * a * (fdef f y - fdef f x) ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have hcomp := fcomp h x
  have hsq := (Real.sqrt_le_iff.mp (h (f x) y).2).2
  rw [hcomp] at hsq
  rcases le_total (fdef f y) (fdef f x) with hd | hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hd)).trans
      (sq_nonneg _)
  calc
    _ ≤ 4 * (f x : ℝ) * (fdef f y - fdef f x) :=
      mul_le_mul_of_nonneg_right (by linarith [(f (f x)).2]) (sub_nonneg.mpr hd)
    _ ≤ _ := by unfold fdef; linarith only [hsq]

/-- Bisecting [x, y] halves the total bound on the change in the defect.
Repeating this forces the defect to be constant on the positive reals. -/
private lemma defect_le (h : IsAdmissible f) (x y : PositiveReal) :
    fdef f y ≤ fdef f x := by
  let a := min (x : ℝ) (y : ℝ)
  have ha : 0 < a := lt_min x.2 y.2
  have bound (n : ℕ) (u v : PositiveReal) (hu : a ≤ (u : ℝ)) (hv : a ≤ (v : ℝ)) :
      (2 : ℝ) ^ n * (2 * a * (fdef f v - fdef f u)) ≤ ((u : ℝ) - (v : ℝ)) ^ 2 := by
    induction n generalizing u v with
    | zero => simpa using defect_bound h u v ha hu
    | succ n ih =>
      let m : PositiveReal := ⟨((u : ℝ) + (v : ℝ)) / 2, by linarith⟩
      have hm : (m : ℝ) = ((u : ℝ) + (v : ℝ)) / 2 := rfl
      have ham : a ≤ (m : ℝ) := by rw [hm]; linarith
      have left := ih u m hu ham
      have right := ih m v ham hv
      rw [hm] at left right
      rw [pow_succ]
      linarith only [left, right]
  by_contra! hlt
  have hd := mul_pos (mul_pos two_pos ha) (sub_pos.mpr hlt)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (((x : ℝ) - (y : ℝ)) ^ 2 / (2 * a * (fdef f y - fdef f x))) (one_lt_two : (1 : ℝ) < 2)
  exact (bound n x y (min_le_left _ _) (min_le_right _ _)).not_gt ((div_lt_iff₀ hd).mp hn)

snip end

determine answer : Set (PositiveReal → PositiveReal) :=
  {f : PositiveReal → PositiveReal |
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : PositiveReal, (f x : ℝ) = (x : ℝ) + c}

/-- The admissible functions are exactly the translations `f(x) = x + c` with a
nonnegative constant `c`. -/
problem imo2026_p5 (f : PositiveReal → PositiveReal) :
    IsAdmissible f ↔ f ∈ answer := by
  constructor
  · intro h
    let b : PositiveReal := ⟨1, one_pos⟩
    have hc (x : PositiveReal) : (f x : ℝ) = (x : ℝ) + fdef f b := by
      have he := le_antisymm (defect_le h b x) (defect_le h x b)
      rw [← he, fdef, add_sub_cancel]
    refine ⟨fdef f b, ?_, hc⟩
    by_contra! hneg
    let x : PositiveReal := ⟨-fdef f b, neg_pos.mpr hneg⟩
    have hx := (f x).2
    rw [hc x] at hx
    simp [x] at hx
  · rintro ⟨c, hc, hfc⟩ x y
    rw [hfc x, hfc y]
    have hs := sq_nonneg ((x : ℝ) - ((y : ℝ) + c))
    constructor
    · apply Real.le_sqrt_of_sq_le
      linarith only [hs]
    · rw [Real.sqrt_le_iff]
      constructor
      · linarith [x.2, y.2]
      · linarith only [hs]

end Imo2026P5
