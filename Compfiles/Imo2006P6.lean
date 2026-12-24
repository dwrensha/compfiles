/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2006, Problem 6

Assign to each side of a convex polygon the largest area of a triangle in
the polygon based on that side. Prove that the sum of the assigned areas
is at least twice the area of the polygon.
-/

namespace Imo2006P6

open Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)] {n : ℕ} [NeZero n]
variable (o : Orientation ℝ V (Fin 2)) (P : Polygon Pt n)

/-- Side vectors in boundary order. -/
def edge (i : Fin n) : V := P (i+1) -ᵥ P i

/-- Convexity in counterclockwise order. Starting from each side and going
around the boundary, the signed height above that side first increases
and then decreases. The increments are proportional to the determinants
of the side vectors. -/
def IsConvexPolygon : Prop :=
  P.HasNondegenerateEdges ∧ ∀ i, ∃ m : Fin n, ∀ j : Fin n,
    if j < m then 0 ≤ o.areaForm (edge P i) (edge P (i+j))
    else o.areaForm (edge P i) (edge P (i+j)) ≤ 0

/-- Area by a fan from the first vertex. -/
noncomputable def area : ℝ :=
  (∑ i, o.areaForm (P i -ᵥ P 0) (edge P i)) / 2

/-- The filled polygon, using vertex 0 as affine origin. -/
def region : Set Pt := {Q | Q -ᵥ P 0 ∈ convexHull ℝ (Set.range fun j ↦ P j -ᵥ P 0)}

/-- Area of a triangle with side i as base and apex Q. -/
noncomputable def triangleArea (i : Fin n) (Q : Pt) : ℝ :=
  |o.areaForm (edge P i) (Q -ᵥ P i)| / 2

snip begin

open Finset

/- The key inequality is that the kernel |s-t| is conditionally negative
definite. We use it on the slopes of the sides, weighted by their signed
projections, whose sum vanishes. -/

lemma energy {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ)
    (hx : ∑ i, x i = 0) (t : Finset ℝ) (s : ι → ℝ) (hs : ∀ i, s i ∈ t) :
    ∑ i, ∑ j, x i * x j * |s i - s j| ≤ 0 := by
  induction t using strongInductionOn generalizing s with
  | _ t ih =>
    have ht : t.Nonempty := ⟨_, hs (Classical.arbitrary ι)⟩
    let a := t.min' ht
    have ha : a ∈ t := min'_mem _ _
    rcases (t.erase a).eq_empty_or_nonempty with hem | hne
    · have eq (i) : s i = a := by
        by_contra h
        have := mem_erase.mpr ⟨h, hs i⟩
        simp [hem] at this
      simp [eq]
    let b := (t.erase a).min' hne
    have hab : a ≤ b := min'_le _ _ (mem_of_mem_erase (min'_mem _ _))
    let f i := if s i = a then b else s i
    let y i := if s i = a then x i else 0
    have hf (i) : f i ∈ t.erase a := by
      unfold f
      split
      · exact min'_mem _ _
      · exact mem_erase.mpr ⟨by assumption, hs i⟩
    have hb (i) (hi : s i ≠ a) : b ≤ s i := min'_le _ _ (mem_erase.mpr ⟨hi, hs i⟩)
    have prev := ih _ (erase_ssubset ha) f hf
    have eq (i j) : x i * x j * |s i - s j| = x i * x j * |f i - f j| +
        (b-a) * (x i * y j + y i * x j - 2 * (y i * y j)) := by
      unfold f y
      by_cases hi : s i = a <;> by_cases hj : s j = a
      · simp only [hi,hj,ite_true,sub_self,abs_zero]; ring
      · simp only [hi, ite_true, ite_eq_right hj, abs_of_nonpos (sub_nonpos.mpr (hab.trans (hb j hj))),
          abs_of_nonpos (sub_nonpos.mpr (hb j hj))]; ring
      · simp only [hj, ite_true, ite_eq_right hi, abs_of_nonneg (sub_nonneg.mpr (hab.trans (hb i hi))),
          abs_of_nonneg (sub_nonneg.mpr (hb i hi))]; ring
      · simp [hi,hj]
    simp_rw [eq, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← sum_mul, hx, zero_mul, mul_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (∑ i, y i))]

/-- When a projection vanishes, the two extra terms take care of the
corresponding infinite slope. They cancel on summation. -/
lemma slope {x y a b ε δ : ℝ} (hx : ε * |x| = x) (hy : δ * |y| = y) :
    ε * δ * |a*y - x*b| =
      x*y * |a/x - b/y| + (if x = 0 then ε*|a| else 0)*y +
        x * (if y = 0 then δ*|b| else 0) := by
  by_cases h : x = 0
  · simp [h, abs_mul]; linear_combination ε * |a| * hy
  by_cases k : y = 0
  · simp [k, abs_mul]; linear_combination δ * |b| * hx
  rw [ite_eq_right h, ite_eq_right k, show a*y - x*b = x*y*(a/x-b/y) by field_simp,
    abs_mul, abs_mul]
  linear_combination δ * |y| * |a/x-b/y| * hx + x * |a/x-b/y| * hy

lemma signed_sum (u : V) (hu : u ≠ 0) (v : Fin n → V) (hv : ∑ i, v i = 0)
    (ε : Fin n → ℝ) (he : ∀ i, ε i * |o.areaForm u (v i)| = o.areaForm u (v i)) :
    ∑ i, ∑ j, ε i * ε j * |o.areaForm (v i) (v j)| ≤ 0 := by
  let x i := o.areaForm u (v i)
  let y i := ⟪u, v i⟫
  let s i := y i / x i
  let c i := if x i = 0 then ε i * |y i| else 0
  have hx : ∑ i, x i = 0 := by unfold x; rw [← map_sum, hv, map_zero]
  have h := energy x hx (univ.image s) s (fun i ↦ mem_image_of_mem _ (mem_univ i))
  have eq (i j) : ‖u‖^2 * (ε i * ε j * |o.areaForm (v i) (v j)|) =
      x i * x j * |s i - s j| + c i*x j + x i*c j := by
    rw [mul_left_comm, ← abs_of_nonneg (sq_nonneg ‖u‖), ← abs_mul,
      ← o.inner_mul_areaForm_sub]
    exact slope (he i) (he j)
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
  simp_rw [mul_sum, eq, sum_add_distrib, ← mul_sum, ← sum_mul, hx, mul_zero, zero_mul,
    add_zero]
  exact h

lemma telescoping {G : Type*} [AddCommGroup G] (F : Fin n → G) (m : Fin n) :
    ∑ i, (if i < m then F (i+1) - F i else 0) = F m - F 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction m using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [← sum_filter] at ih ⊢
    have eq : univ.filter (· < i.succ) = insert i.castSucc (univ.filter (· < i.castSucc)) := by
      ext j
      simp [Fin.lt_def, Fin.ext_iff]
      omega
    rw [eq, sum_insert (by simp), ih,
      show i.castSucc + 1 = i.succ by simp]
    abel

omit [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)] in
lemma edge_sum : ∑ i, edge P i = 0 := by
  have h (i) : edge P i = (P (i+1) -ᵥ P 0) - (P i -ᵥ P 0) := by
    rw [vsub_sub_vsub_cancel_right, edge]
  have eq : ∑ i, (P (i+1) -ᵥ P 0) = ∑ i, (P i -ᵥ P 0) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) (fun i ↦ P i -ᵥ P 0)
  simp only [h, sum_sub_distrib, eq, sub_self]

omit [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)] in
lemma arc (i m : Fin n) :
    ∑ j, (if j < m then edge P (i+j) else 0) = P (i+m) -ᵥ P i := by
  simpa [← add_assoc, edge] using telescoping (fun j ↦ P (i+j) -ᵥ P i) m

/-- For each side, the total absolute change in signed height is
twice the maximum height. -/
lemma variation (hc : IsConvexPolygon o P) (i : Fin n) :
    ∃ j, ∑ k, |o.areaForm (edge P i) (edge P k)| ≤ 4 * triangleArea o P i (P j) := by
  obtain ⟨m,hm⟩ := hc.2 i
  refine ⟨i+m, ?_⟩
  have eq (j) : |o.areaForm (edge P i) (edge P (i+j))| =
      2 * o.areaForm (edge P i) (if j < m then edge P (i+j) else 0) -
        o.areaForm (edge P i) (edge P (i+j)) := by
    specialize hm j
    split_ifs at hm ⊢
    · rw [abs_of_nonneg hm]; ring
    · rw [abs_of_nonpos hm, map_zero]; ring
  have h (f : Fin n → ℝ) : ∑ j, f (i+j) = ∑ j, f j := Equiv.sum_comp (Equiv.addLeft i) f
  rw [← h (fun j ↦ |o.areaForm (edge P i) (edge P j)|)]
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, ← map_sum, arc, h (fun j ↦ o.areaForm (edge P i) (edge P j)),
    ← map_sum, edge_sum, map_zero, triangleArea]
  linarith [le_abs_self (o.areaForm (edge P i) (P (i+m) -ᵥ P i))]

lemma area_as_sum :
    ∑ i, ∑ j, (if i < j then o.areaForm (edge P i) (edge P j) else 0) =
      2 * area o P := by
  rw [sum_comm, area, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sum_congr rfl
  intro j _
  have h : ∑ i, (if i < j then edge P i else 0) = P j -ᵥ P 0 := by
    simpa using arc P 0 j
  rw [← h, map_sum, LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  split <;> simp

omit [NeZero n] in
/-- Separate the boundary into two chains at the highest vertex. Within
each chain, bound signed determinants by absolute values. For pairs in
different chains, retain their signs so that their sum cancels. -/
lemma chains (m : Fin n) (ε : Fin n → ℝ) (he : ∀ i, ε i = if i < m then 1 else -1)
    (i j : Fin n) (d : ℝ) :
    2 * (if i < j then d else 0) + 2 * (if j < i then -d else 0) ≤
    |d| + ε i * ε j * |d| + (ε i * d - ε j * d) := by
  rw [he i, he j]
  split_ifs <;> first | omega | linarith [le_abs_self d, neg_le_abs d]

lemma estimate (hc : IsConvexPolygon o P) :
    8 * area o P ≤ ∑ i, ∑ j, |o.areaForm (edge P i) (edge P j)| := by
  obtain ⟨m,hm⟩ := hc.2 0
  let ε (i) : ℝ := if i < m then 1 else -1
  have hu : edge P 0 ≠ 0 := vsub_ne_zero.mpr (by simpa using (hc.1 0).symm)
  have he (i) : ε i * |o.areaForm (edge P 0) (edge P i)| =
      o.areaForm (edge P 0) (edge P i) := by
    specialize hm i
    rw [zero_add] at hm
    unfold ε
    split_ifs at hm ⊢
    · rw [abs_of_nonneg hm, one_mul]
    · rw [abs_of_nonpos hm, neg_one_mul, neg_neg]
  have h := signed_sum o _ hu _ (edge_sum P) ε he
  let d (i j) := o.areaForm (edge P i) (edge P j)
  have h₁ (i) : ∑ j, d i j = 0 := by unfold d; rw [← map_sum, edge_sum, map_zero]
  have h₂ (j) : ∑ i, d i j = 0 := by
    unfold d
    rw [← LinearMap.sum_apply, ← map_sum, edge_sum, map_zero, LinearMap.zero_apply]
  have hp (i j) :
      2 * (if i < j then d i j else 0) + 2 * (if j < i then d j i else 0) ≤
      |d i j| + ε i * ε j * |d i j| + (ε i * d i j - ε j * d i j) := by
    rw [show d j i = -d i j from o.areaForm_swap _ _]
    exact chains m ε (fun _ ↦ rfl) _ _ _
  have hs := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ hp i j))
  have hd : ∑ i, ∑ j, ε j * d i j = 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, h₂, mul_zero, sum_const_zero]
  have ht : ∑ i, ∑ j, (if j < i then d j i else 0) = 2 * area o P := by
    rw [sum_comm]; exact area_as_sum o P
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h₁, mul_zero, sum_const_zero, hd, ht] at hs
  unfold d at hs
  linarith [area_as_sum o P]

snip end

problem imo2006_p6 (hc : IsConvexPolygon o P) (S : Fin n → ℝ)
    (hS : ∀ i, IsGreatest (triangleArea o P i '' region P) (S i)) :
    2 * area o P ≤ ∑ i, S i := by
  have h : 8 * area o P ≤ ∑ i, 4 * S i := by
    apply (estimate o P hc).trans
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨j,hj⟩ := variation o P hc i
    exact hj.trans (mul_le_mul_of_nonneg_left
      ((hS i).2 ⟨P j, subset_convexHull ℝ (Set.range fun k : Fin n ↦ P k -ᵥ P 0) ⟨j,rfl⟩,rfl⟩) (by norm_num))
  rw [← Finset.mul_sum] at h
  linarith

end Imo2006P6
