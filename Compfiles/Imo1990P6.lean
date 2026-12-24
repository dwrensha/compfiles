/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1990, Problem 6

Prove the existence of a convex equiangular 1990-gon whose side lengths
are the squares of the integers from 1 to 1990, in some order.
-/

namespace Imo1990P6

open EuclideanGeometry Finset
open scoped ComplexConjugate Real RealInnerProductSpace

/-- Every vertex off an edge lies strictly on its left. -/
def IsConvexPolygon (P : Polygon ℂ 1990) : Prop :=
  ∀ i j : Fin 1990, j ≠ i → j ≠ i+1 → 0 < ((P j - P i) * conj (P (i+1) - P i)).im

snip begin

/- Following the roots of unity construction of https://eulersolve.org/imo/1990/6/.
We index by the direction from the start and cancel periodic terms by shifting. -/

abbrev Idx := Fin 1990

noncomputable def w (i : Idx) : ℂ := Complex.exp (↑((i.val : ℝ)*π/995) * Complex.I)

lemma w_norm (i : Idx) : ‖w i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma w_add (i j : Idx) : w (i+j) = w i * w j := by
  unfold w
  rw [Fin.val_add_eq_ite, ← Complex.exp_add]
  split
  · rename_i h
    rw [Nat.cast_sub h]
    push_cast
    apply (Complex.exp_periodic _).symm.trans
    congr 1
    ring
  · push_cast
    congr 1
    ring

lemma w_half : w 995 = -1 := by
  unfold w
  rw [show (995:Idx).val = 995 by rfl]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

lemma w_pos (i : Idx) (hi : 0 < i.val) (hi' : i.val < 995) : 0 < (w i).im := by
  rw [w, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  linarith [mul_lt_mul_of_pos_right (show (i.val : ℝ) < 995 by exact_mod_cast hi') Real.pi_pos]

lemma w_neg (i : Idx) (hi : 995 < i.val) : (w i).im < 0 := by
  rw [w, Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi]
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · linarith [mul_lt_mul_of_pos_right (show (i.val : ℝ) < 1990 by exact_mod_cast i.isLt) Real.pi_pos]
  · linarith [mul_lt_mul_of_pos_right (show (995:ℝ) < i.val by exact_mod_cast hi) Real.pi_pos]

/-- The residues modulo 5 and 199 label a pair of antipodal directions.
Choose complementary indices in the pair, according to parity. -/
def label (i : Idx) : Idx :=
  let r := 199*(i.val%5) + i.val%199
  ⟨if i.val%2 = 0 then r else 1989-r, by unfold r; split <;> omega⟩

lemma digits {x y z u v t : ℕ} (hx : x < 2) (hy : y < 5) (hz : z < 199)
    (hu : u < 2) (hv : v < 5) (ht : t < 199)
    (h : (if x = 0 then 199*y + z else 1989-(199*y + z)) =
      (if u = 0 then 199*v + t else 1989-(199*v + t))) : (x = u ∧ y = v) ∧ z = t := by
  split_ifs at h <;> omega

lemma label_inj : Function.Injective label := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [label] at e
  have hd : i.val ≡ j.val [MOD 2*5*199] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2*5) 199),
      ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5)]
    exact digits (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) e
  change i.val % 1990 = j.val % 1990 at hd
  rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hd
  exact Fin.ext hd

noncomputable def length (i : Idx) : ℝ := ((label i).val + 1 : ℝ)^2

lemma length_pos (i : Idx) : 0 < length i := by unfold length; positivity

noncomputable def step (i : Idx) : ℂ := length i * w i

lemma cancel (f : Idx → ℂ) (k : Idx) (hk : 0 < (w k).im) (hf : ∀ i, f (i+k) = f i) :
    ∑ i, f i * w i = 0 := by
  have h : ∑ i, f (i+k) * w (i+k) = ∑ i, f i * w i :=
    Equiv.sum_comp (Equiv.addRight k) (fun i ↦ f i * w i)
  simp_rw [hf, w_add, ← mul_assoc, ← sum_mul] at h
  apply (mul_eq_zero.mp (show (∑ i, f i * w i) * (w k - 1) = 0 by
    rw [mul_sub, h, mul_one, sub_self])).resolve_right
  exact sub_ne_zero.mpr fun e ↦ by simp [e] at hk

noncomputable def sign (i : Idx) : ℂ := if i.val%2 = 0 then 1991 else -1991

noncomputable def row (i : Idx) : ℂ := sign i * (398 * ↑(i.val%5) - 1989)
noncomputable def col (i : Idx) : ℂ := sign i * (2 * ↑(i.val%199))

lemma pair (i : Idx) : step i + step (i+995) = row i * w i + col i * w i := by
  have h : (i+995).val%2 = 1 - i.val%2 ∧ (i+995).val%5 = i.val%5 ∧
      (i+995).val%199 = i.val%199 := by
    rw [Fin.val_add, show (995:Idx).val = 995 by rfl]
    omega
  have hsub : 199*(i.val%5)+i.val%199 ≤ 1989 := by omega
  simp only [step, w_add, w_half, length, label, row, col, sign, h.1,h.2.1,h.2.2]
  split_ifs <;> first | omega | push_cast [Nat.cast_sub hsub]; ring

lemma closed : ∑ i, step i = 0 := by
  have hr : ∑ i, row i * w i = 0 := by
    apply cancel _ 10 (w_pos _ (by decide) (by decide))
    intro i
    have h : (i+10).val%2 = i.val%2 ∧ (i+10).val%5 = i.val%5 := by
      rw [Fin.val_add, show (10:Idx).val = 10 by rfl]; omega
    simp only [row, sign, h.1,h.2]
  have hc : ∑ i, col i * w i = 0 := by
    apply cancel _ 398 (w_pos _ (by decide) (by decide))
    intro i
    have h : (i+398).val%2 = i.val%2 ∧ (i+398).val%199 = i.val%199 := by
      rw [Fin.val_add, show (398:Idx).val = 398 by rfl]; omega
    simp only [col, sign, h.1,h.2]
  have h := sum_congr (s₁ := (univ : Finset Idx)) rfl (fun i _ ↦ pair i)
  have eq : ∑ i, step (i+995) = ∑ i, step i := Equiv.sum_comp (Equiv.addRight (995 : Idx)) step
  rw [sum_add_distrib, sum_add_distrib, hr, hc, eq, add_zero, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

noncomputable def P : Polygon ℂ 1990 :=
  ⟨fun i ↦ ∑ k : Idx with k < i, step k⟩

lemma edge (i : Idx) : P (i+1) - P i = step i := by
  have h : insert i (univ.filter (· < i)) = univ.filter (· ≤ i) := by
    ext j
    simp [le_iff_eq_or_lt]
  change (∑ k : Idx with k < i+1, step k) - (∑ k : Idx with k < i, step k) = step i
  rw [sub_eq_iff_eq_add, ← sum_insert (by simp), h]
  by_cases hi : i.val = 1989
  · have h₁ : i+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, hi]
      rfl
    have h₂ : univ.filter (· ≤ i) = univ := by
      ext j
      simp [Fin.le_def, hi]
      omega
    rw [h₁,h₂,closed]
    simp
  have h₁ : (i+1).val = i.val+1 := Fin.val_add_eq_of_add_lt (by
    rw [show (1:Idx).val = 1 by rfl]; omega)
  apply congrArg (fun s ↦ ∑ k ∈ s, step k)
  ext j
  simp only [mem_filter, Fin.le_def, Fin.lt_def, h₁, Nat.lt_succ_iff]

lemma arc (i r : Idx) : P (i+r) - P i = ∑ j : Idx with j < r, step (i+j) := by
  induction r using Fin.induction with
  | zero => simp
  | succ r ih =>
    have eq : univ.filter (· < r.succ) = insert r.castSucc (univ.filter (· < r.castSucc)) := by
      ext j
      simp [Fin.lt_def, Fin.ext_iff]
      omega
    rw [eq, sum_insert (by simp), ← ih, ← edge, add_assoc, show r.castSucc + 1 = r.succ by simp]
    abel

lemma turn (i j : Idx) :
    step (i+j) * conj (step i) = ↑(length (i+j) * length i) * w j := by
  rw [step, step, w_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  have h : w i * conj (w i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w_norm]
    norm_num
  linear_combination (length (i+j) : ℂ) * length i * w j * h

lemma convex : IsConvexPolygon P := by
  intro i k hk hk'
  obtain ⟨r,rfl⟩ := (Equiv.addLeft i).surjective k
  change i+r ≠ i at hk
  change i+r ≠ i+1 at hk'
  change 0 < ((P (i+r) - P i) * conj (P (i+1) - P i)).im
  have hr : 1 < r.val := by
    have h₀ : r ≠ 0 := by rintro rfl; simp at hk
    have h₁ : r ≠ 1 := by rintro rfl; exact hk' rfl
    change r ≠ (⟨1,by decide⟩ : Idx) at h₁
    simp only [Ne, Fin.ext_iff,Fin.val_zero] at h₀ h₁
    omega
  rw [edge, arc, sum_mul, Complex.im_sum]
  by_cases h : r.val ≤ 995
  · apply sum_pos'
    · intro j hj
      have hj' : j.val < 995 := lt_of_lt_of_le (mem_filter.mp hj).2 h
      rw [turn, Complex.im_ofReal_mul]
      apply mul_nonneg (mul_pos (length_pos _) (length_pos _)).le
      rcases Nat.eq_zero_or_pos j.val with h₀ | h₀
      · simp [w,h₀]
      exact (w_pos j h₀ hj').le
    · refine ⟨1, mem_filter.mpr ⟨mem_univ _,hr⟩, ?_⟩
      rw [turn, Complex.im_ofReal_mul]
      exact mul_pos (mul_pos (length_pos _) (length_pos _)) (w_pos _ (by decide) (by decide))
  · have hs : ∑ j : Idx, (step (i+j) * conj (step i)).im = 0 := by
      have he : ∑ j : Idx, step (i+j) = ∑ j, step j := Equiv.sum_comp (Equiv.addLeft i) step
      rw [← Complex.im_sum, ← sum_mul, he, closed, zero_mul, Complex.zero_im]
    rw [← sum_filter_add_sum_filter_not _ (· < r)] at hs
    rw [eq_neg_of_add_eq_zero_left hs, neg_pos]
    apply sum_neg _ ⟨r, by simp⟩
    intro j hj
    rw [turn, Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg (mul_pos (length_pos _) (length_pos _))
      (w_neg _ (lt_of_lt_of_le (lt_of_not_ge h) (le_of_not_gt (mem_filter.mp hj).2)))

lemma norm_step (i : Idx) : ‖step i‖ = length i := by
  rw [step, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (length_pos i), w_norm, mul_one]

lemma angle_cos (i : Idx) :
    Real.cos (∠ (P i) (P (i+1)) (P (i+1+1))) = -(w 1).re := by
  rw [angle, vsub_eq_sub, vsub_eq_sub, ← neg_sub (P (i+1)) (P i), edge, edge,
    InnerProductGeometry.cos_angle, norm_neg, norm_step, norm_step,
    inner_neg_left, Complex.inner, turn, Complex.re_ofReal_mul]
  have := length_pos i
  have := length_pos (i+1)
  field_simp

snip end

problem imo1990_p6 :
    ∃ (Q : Polygon ℂ 1990) (σ : Equiv.Perm (Fin 1990)),
      IsConvexPolygon Q ∧
      (∀ i j, ∠ (Q i) (Q (i+1)) (Q (i+1+1)) = ∠ (Q j) (Q (j+1)) (Q (j+1+1))) ∧
      ∀ i, dist (Q i) (Q (i+1)) = ((σ i).val + 1 : ℝ)^2 := by
  refine ⟨P, Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨label_inj, rfl⟩), convex, ?_, ?_⟩
  · intro i j
    exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ((angle_cos i).trans (angle_cos j).symm)
  · intro i
    rw [dist_comm, dist_eq_norm, edge, norm_step]
    rfl

end Imo1990P6
