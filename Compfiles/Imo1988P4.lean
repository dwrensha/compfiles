/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hillosanation
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Algebra] }

/-!
# International Mathematical Olympiad 1988, Problem 4

Show that the set of real numbers $x$ which satisfy the inequality
$$\sum_{k=1}^{70} \frac{k}{x - k} \ge \frac{5}{4}$$
is a union of disjoint intervals, the sum of whose lengths is $1988$.
-/

namespace Imo1988P4

open scoped BigOperators

snip begin
noncomputable section Solution

/- The original solution was adapted from Art of Problem Solving.

For any strictly increasing list of positive poles a and any positive threshold c,
the sum decreases through c at some r i in the gap after a i. This gives an interval
of length r i - a i. The r i are the eigenvalues of a matrix with diagonal entries
a i + a i / c, so taking its trace gives ∑ i, (r i - a i) = (∑ i, a i) / c. -/

open Finset Filter Topology

variable {ι : Type} [LinearOrder ι] {a : ι → ℝ} {c : ℝ}

-- The open interval after a i, with no upper bound if i is the last index.
def gap (a : ι → ℝ) (i : ι) := {x : ℝ | a i < x ∧ ∀ j > i, x < a j}

lemma gap_ne (ha : StrictMono a) {i : ι} {x : ℝ} (hx : x ∈ gap a i) (j : ι) :
    x ≠ a j := by
  rcases le_or_gt j i with h | h
  · exact ((ha.monotone h).trans_lt hx.1).ne'
  · exact (hx.2 j h).ne

variable [Fintype ι]

def f (a : ι → ℝ) (x : ℝ) := ∑ i, a i / (x - a i)

lemma decreasing (ha : StrictMono a) (hpos : ∀ i, 0 < a i) (i : ι) :
    StrictAntiOn (f a) (gap a i) := by
  intro x hx y hy hxy
  refine sum_lt_sum_of_nonempty ⟨i, mem_univ _⟩ fun j _ ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_lt_mul_of_pos_left _ (hpos j)
  rcases le_or_gt j i with h | h
  · exact (inv_lt_inv₀ (sub_pos.mpr ((ha.monotone h).trans_lt hy.1))
      (sub_pos.mpr ((ha.monotone h).trans_lt hx.1))).mpr (sub_lt_sub_right hxy _)
  · exact (inv_lt_inv_of_neg (sub_neg.mpr (hy.2 j h))
      (sub_neg.mpr (hx.2 j h))).mpr (sub_lt_sub_right hxy _)

-- At a pole only one summand diverges.
lemma pole_limits (ha : StrictMono a) (hpos : ∀ i, 0 < a i) (i : ι) :
    Tendsto (f a) (𝓝[>] (a i)) atTop ∧ Tendsto (f a) (𝓝[<] (a i)) atBot := by
  let g (x : ℝ) := ∑ j ∈ univ.erase i, a j / (x - a j)
  have hg : ContinuousAt g (a i) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (ha.injective.ne (mem_erase.mp hj).1.symm))
  have heq : f a = fun x ↦ a i * (x - a i)⁻¹ + g x := by
    funext x
    rw [← div_eq_mul_inv]
    exact (add_sum_erase _ (fun j ↦ a j / (x - a j)) (mem_univ i)).symm
  rw [heq]
  have hr : Tendsto (fun x ↦ x - a i) (𝓝[>] (a i)) (𝓝[>] 0) := by simp [Tendsto]
  have hl : Tendsto (fun x ↦ x - a i) (𝓝[<] (a i)) (𝓝[<] 0) := by simp [Tendsto]
  exact ⟨(hr.inv_tendsto_nhdsGT_zero.const_mul_atTop (hpos i)).atTop_add
      (hg.tendsto.mono_left nhdsWithin_le_nhds),
    (hl.inv_tendsto_nhdsLT_zero.const_mul_atBot (hpos i)).atBot_add
      (hg.tendsto.mono_left nhdsWithin_le_nhds)⟩

lemma exists_crossing (ha : StrictMono a) (hpos : ∀ i, 0 < a i) (hc : 0 < c) (i : ι) :
    ∃ x ∈ gap a i, f a x = c := by
  have hcont : ContinuousOn (f a) (gap a i) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    exact continuousOn_const.div₀ (continuousOn_id.sub continuousOn_const)
      fun _ hx ↦ sub_ne_zero.mpr (gap_ne ha hx j)
  have hleft := (pole_limits ha hpos i).1
  rw [← Set.mem_image]
  by_cases h : (Set.Ioi i).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ a (Set.toFinite _) h
    have hij := ha hj
    have heq : gap a i = Set.Ioo (a i) (a j) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1, hx.2 j hj⟩,
        fun hx ↦ ⟨hx.1, fun k hk ↦ hx.2.trans_le (hmin k hk)⟩⟩
    rw [heq] at hcont ⊢
    exact isPreconnected_Ioo.intermediate_value_Iii
      (le_principal_iff.mpr (Ioo_mem_nhdsLT hij)) (le_principal_iff.mpr (Ioo_mem_nhdsGT hij))
      hcont (pole_limits ha hpos j).2 hleft (Set.mem_univ c)
  · have heq : gap a i = Set.Ioi (a i) := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun j hj ↦ (h ⟨j, hj⟩).elim⟩⟩
    have hzero : Tendsto (f a) atTop (𝓝 0) := by
      have ht (j : ι) : Tendsto (fun x ↦ x - a j) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      unfold f
      simpa only [sum_const_zero] using
        tendsto_finsetSum univ (fun j _ ↦ (ht j).const_div_atTop (a j))
    rw [heq] at hcont ⊢
    exact isPreconnected_Ioi.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioi_mem_atTop _)) (le_principal_iff.mpr self_mem_nhdsWithin)
      hcont hzero hleft hc

-- Each crossing r i gives an eigenvector whose coordinates are the summands of f (r i).
-- The trace in this eigenbasis and the standard basis gives the total length directly.
lemma sum_lengths [Nonempty ι] (ha : StrictMono a) (hc : 0 < c) (r : ι → ℝ)
    (hr : ∀ i, r i ∈ gap a i) (heq : ∀ i, f a (r i) = c) :
    ∑ i, (r i - a i) = (∑ i, a i) / c := by
  have hmono : StrictMono r := fun i j hij ↦ ((hr i).2 j hij).trans (hr j).1
  -- For v j = a j / (x - a j) we have x * v j = a j * v j + a j.
  -- At a crossing, the final a j equals (a j / c) * ∑ k, v k.
  let A := Matrix.diagonal a + Matrix.of (fun i (_ : ι) ↦ a i / c)
  let v (i j : ι) := a j / (r i - a j)
  have hv (i : ι) : ∑ j, v i j = c := heq i
  have eig (i : ι) : Module.End.HasEigenvector A.mulVecLin (r i) (v i) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hc.ne' ?_⟩
    · ext j
      rw [Matrix.mulVecLin_apply, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
        Pi.smul_apply, smul_eq_mul]
      change a j * v i j + (∑ k, a j / c * v i k) = _
      rw [← mul_sum, hv, div_mul_cancel₀ _ hc.ne', add_comm, ← eq_sub_iff_add_eq,
        ← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr (gap_ne ha (hr i) j))]
    · rw [← hv i, h]
      simp
  let b := basisOfLinearIndependentOfCardEqFinrank
    (Module.End.eigenvectors_linearIndependent' A.mulVecLin r hmono.injective v eig)
    (Module.finrank_pi ℝ).symm
  have hb (i : ι) : A.mulVecLin (b i) = r i • b i := by
    rw [show ⇑b = v from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
    exact (eig i).apply_eq_smul
  have htrace : A.trace = ∑ i, r i := by
    rw [← Matrix.trace_mulVecLin_eq, LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
    simp
  rw [sum_sub_distrib, ← htrace]
  simp [A, Matrix.trace, sum_add_distrib, sum_div]

open MeasureTheory

-- Assign each solution to the last pole at or below it.
def interval (a : ι → ℝ) (c : ℝ) (i : ι) :=
  {x : ℝ | a i ≤ x ∧ (∀ j > i, x < a j) ∧ c ≤ f a x}

lemma cover (ha : StrictMono a) (hpos : ∀ i, 0 < a i) (hc : 0 < c) :
    ⋃ i, interval a c i = {x | c ≤ f a x} := by
  ext x
  rw [Set.mem_iUnion]
  refine ⟨fun ⟨_, hx⟩ ↦ hx.2.2, fun hx ↦ ?_⟩
  -- A positive summand places some pole strictly to the left of x.
  have hfx : 0 < f a x := hc.trans_le hx
  obtain ⟨k, _, hk⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt hfx)
  have hkx := sub_pos.mp ((div_pos_iff_of_pos_left (hpos k)).mp hk)
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image {i | a i ≤ x} a (Set.toFinite _) ⟨k, hkx.le⟩
  exact ⟨i, hi, fun j hj ↦ lt_of_not_ge fun hj' ↦ (ha hj).not_ge (hmax j hj'), hx⟩

-- Lean assigns a value to f even at a pole. Only the left endpoint is in doubt.
lemma interval_bounds (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    {i : ι} {r : ℝ} (hr : r ∈ gap a i) (heq : f a r = c) :
    Set.Ioc (a i) r ⊆ interval a c i ∧ interval a c i ⊆ Set.Icc (a i) r := by
  have threshold (x) (hx : x ∈ gap a i) : c ≤ f a x ↔ x ≤ r :=
    heq ▸ (decreasing ha hpos i).le_iff_ge hr hx
  constructor
  · intro x hx
    have hg : x ∈ gap a i := ⟨hx.1, fun j hj ↦ hx.2.trans_lt (hr.2 j hj)⟩
    exact ⟨hx.1.le, hg.2, (threshold x hg).mpr hx.2⟩
  · rintro x ⟨hix, hgap, hx⟩
    refine ⟨hix, ?_⟩
    rcases hix.eq_or_lt with rfl | h
    · exact hr.1.le
    · exact (threshold x ⟨h, hgap⟩).mp hx

lemma intervals [Nonempty ι] (ha : StrictMono a) (hpos : ∀ i, 0 < a i) (hc : 0 < c) :
    (∀ i, (interval a c i).OrdConnected) ∧
    (Pairwise fun i j ↦ Disjoint (interval a c i) (interval a c j)) ∧
    (⋃ i, interval a c i) = {x | c ≤ f a x} ∧
    ∑ i, volume (interval a c i) = ENNReal.ofReal ((∑ i, a i) / c) := by
  choose r hr heq using exists_crossing ha hpos hc
  have bounds (i) := interval_bounds ha hpos (hr i) (heq i)
  refine ⟨fun i ↦ ?_, Pairwise.of_lt ?_, cover ha hpos hc, ?_⟩
  · constructor
    intro x hx y hy z hz
    rcases hz.1.eq_or_lt with rfl | h
    · exact hx
    · exact (bounds i).1 ⟨hx.1.trans_lt h, hz.2.trans ((bounds i).2 hy).2⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy ↦ (hx.2.1 j hij).not_ge hy.1
  · rw [← sum_lengths ha hc r hr heq,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hr i).1.le]
    refine sum_congr rfl fun i _ ↦ ?_
    exact le_antisymm ((measure_mono (bounds i).2).trans_eq Real.volume_Icc)
      (Real.volume_Ioc.symm.trans_le (measure_mono (bounds i).1))

end Solution
snip end

problem imo1988_p4 :
    ∃ (n : ℕ) (I : Fin n → Set ℝ),
      (∀ i, (I i).OrdConnected) ∧
      (Pairwise fun i j ↦ Disjoint (I i) (I j)) ∧
      (⋃ i, I i) =
        {x : ℝ | (5 : ℝ) / 4 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 70, (k : ℝ) / (x - k)} ∧
      ∑ i, MeasureTheory.volume (I i) = 1988 := by
  let a (i : Fin 70) := ((1 + i.val : ℕ) : ℝ)
  have ha : StrictMono a := fun i j hij ↦ Nat.cast_lt.mpr (Nat.add_lt_add_left hij 1)
  have hpos (i) : 0 < a i := Nat.cast_pos.mpr (Nat.add_pos_left Nat.one_pos _)
  have reindex (g : ℝ → ℝ) : ∑ k ∈ Finset.Icc (1 : ℕ) 70, g k = ∑ i, g (a i) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ g ↑(1 + k)) 70).symm
  have hsum : ∑ i, a i = 2485 := by
    unfold a
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((1 + k : ℕ) : ℝ)), ← Nat.cast_sum]
    norm_num [Finset.sum_add_distrib, Finset.sum_range_id]
  obtain ⟨hconn, hdisj, hcover, hvol⟩ := intervals ha hpos (show (0 : ℝ) < 5 / 4 by norm_num)
  refine ⟨70, interval a (5 / 4), hconn, hdisj, ?_, ?_⟩
  · rw [hcover]
    ext x
    rw [Set.mem_ofPred, Set.mem_ofPred, reindex (fun k ↦ k / (x - k))]
    rfl
  · rw [hvol, hsum]
    norm_num

end Imo1988P4
