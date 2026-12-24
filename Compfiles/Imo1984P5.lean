/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1984, Problem 5

Let d be the sum of the lengths of all diagonals of a convex n-gon in
the plane, where n > 3, and let p be its perimeter. Prove
n − 3 < 2d/p < ⌊n/2⌋ ⌊(n+1)/2⌋ − 2.
-/

namespace Imo1984P5

open Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open Finset
open scoped Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- Every four vertices in cyclic order form a strictly convex quadrilateral,
so their diagonals cross at an interior point off the first side. -/
def IsConvexPolygon (P : Polygon Pt n) : Prop :=
  Function.Injective P.vertices ∧ P.HasNondegenerateVertices ℝ ∧
  ∀ (i : Fin n) (a b c : ℕ), 0 < a → a < b → b < c → c < n →
    ∃ X, Sbtw ℝ (P i) X (P (i + (b : Fin n))) ∧ Sbtw ℝ (P (i + (a : Fin n))) X (P (i + (c : Fin n))) ∧
      X ∉ line[ℝ, P i, P (i + (a : Fin n))]

/-- Sum of chord lengths for a fixed number of steps around the polygon. -/
noncomputable def chords (P : Polygon Pt n) (k : ℕ) : ℝ :=
  ∑ i, dist (P i) (P (i + (k : Fin n)))

snip begin

/-- Count both directions, choosing the shorter boundary arc each time. -/
lemma count (m : ℕ) :
    ∑ i ∈ Ico 0 m, min i (m-i) = m/2 * ((m+1)/2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => decide
  | more m ih _ =>
    rw [sum_Ico_succ_top (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      ← sum_Ico_add' _ 0 m 1]
    have h : ∑ i ∈ Ico 0 m, min (i+1) (m+2-(i+1)) =
        ∑ i ∈ Ico 0 m, (min i (m-i) + 1) := by
      exact sum_congr rfl fun i hi ↦ by have := (mem_Ico.mp hi).2; omega
    rw [h, sum_add_distrib, ih, sum_const, Nat.card_Ico, smul_eq_mul,
      show (m+2)/2 = m/2+1 by omega, show (m+2+1)/2 = (m+1)/2+1 by omega]
    simp only [zero_add, min_eq_left (Nat.zero_le _), tsub_zero, mul_one,
      show min (m+1) (m+2-(m+1)) = 1 by omega]
    nlinarith [show m/2 + (m+1)/2 = m by omega]

lemma count_diagonals (m : ℕ) (hm : 3 < m) :
    ∑ i ∈ Ico 2 (m-1), (min i (m-i) : ℕ) = m/2 * ((m+1)/2) - 2 := by
  have h := count m
  rw [sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega),
    show m = (m-1)+1 by omega] at h
  rw [sum_Ico_succ_top (by omega), Nat.sub_add_cancel (show 1 ≤ m by omega)] at h
  change min 0 (m-0) + (min 1 (m-1) +
    ((∑ i ∈ Ico 2 (m-1), min i (m-i)) + min (m-1) (m-(m-1)))) = _ at h
  omega

lemma shift (P : Polygon Pt n) (k : ℕ) (b : Fin n) :
    ∑ i, dist (P (i+b)) (P (i+b+(k : Fin n))) = chords P k :=
  Equiv.sum_comp (Equiv.addRight b) (fun i ↦ dist (P i) (P (i + (k : Fin n))))

lemma reverse (P : Polygon Pt n) {k : ℕ} (hk : k ≤ n) :
    chords P (n-k) = chords P k := by
  rw [← shift P (n-k) (k : Fin n)]
  unfold chords
  simp_rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hk, Fin.natCast_self, add_zero]
  exact sum_congr rfl fun i _ ↦ dist_comm _ _

lemma upper (P : Polygon Pt n) (hc : IsConvexPolygon P) (k : ℕ) (hk : 2 ≤ k) :
    chords P k < k * chords P 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat, two_mul]
    nth_rw 2 [← shift P 1 1]
    unfold chords
    simp only [Nat.cast_one, Nat.cast_ofNat, ← sum_add_distrib]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    rw [add_assoc, one_add_one_eq_two, dist_lt_dist_add_dist_iff]
    intro h
    apply affineIndependent_iff_not_collinear_set.mp (hc.2.1 i)
    rw [Set.insert_comm]
    exact collinear_insert_of_mem_affineSpan_pair h.mem_affineSpan
  | succ k hk ih =>
    calc
      _ ≤ chords P k + chords P 1 := by
        rw [← shift P 1 (k : Fin n)]
        unfold chords
        simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, ← sum_add_distrib]
        exact sum_le_sum fun i _ ↦ dist_triangle _ _ _
      _ < _ := by push_cast; linarith

/-- Two successive chords of step k cross. Their total length exceeds
the sum of the two polygon sides joining their endpoints. -/
lemma lower (P : Polygon Pt n) (hc : IsConvexPolygon P)
    (k : ℕ) (h : k ∈ Ico 2 (n-1)) : chords P 1 < chords P k := by
  have h₀ := mem_Ico.mp h
  suffices chords P 1 + chords P 1 < chords P k + chords P k by linarith
  nth_rw 2 [← shift P 1 (k : Fin n)]
  nth_rw 2 [← shift P k 1]
  unfold chords
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro i _
  obtain ⟨X, hx, hy, hz⟩ := hc.2.2 i 1 k (k+1) (by omega) (by omega) (by omega) (by omega)
  have h₁ := dist_lt_dist_add_dist_iff.mpr (fun h ↦ hz h.mem_affineSpan)
  have h₂ := dist_triangle (P (i + (k : Fin n))) X (P (i+((k+1 : ℕ) : Fin n)))
  have h₃ := hx.wbtw.dist_add_dist
  have h₄ := hy.wbtw.dist_add_dist
  rw [Nat.cast_one, dist_comm X (P (i + (1 : Fin n)))] at h₁
  rw [dist_comm (P (i + (k : Fin n))) X] at h₂
  rw [add_right_comm i 1 (k : Fin n)]
  simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at *
  linarith

snip end

problem imo1984_p5 [Fact (finrank ℝ V = 2)] (hn : 3 < n) (P : Polygon Pt n)
    (hc : IsConvexPolygon P) (d p : ℝ)
    (hd : d = (∑ k ∈ Ico 2 (n-1), chords P k) / 2)
    (hp : p = ∑ i, dist (P i) (P (finRotate n i))) :
    n - 3 < 2*d/p ∧ 2*d/p < (↑(n / 2) : ℝ) * ↑((n+1) / 2) - 2 := by
  have he : chords P 1 = p := by simp [chords, hp, finRotate_apply]
  have hpos : 0 < p := by
    rw [hp]
    exact sum_pos (fun i _ ↦ dist_pos.mpr (hc.2.1.hasNondegenerateEdges i)) univ_nonempty
  have hne : (Ico 2 (n-1)).Nonempty := ⟨2, mem_Ico.mpr (by omega)⟩
  have hlow : (∑ _k ∈ Ico 2 (n-1), p) < ∑ k ∈ Ico 2 (n-1), chords P k :=
    sum_lt_sum_of_nonempty hne fun k hk ↦ he ▸ lower P hc k hk
  have hupp : (∑ k ∈ Ico 2 (n-1), chords P k) <
      ∑ k ∈ Ico 2 (n-1), (min k (n-k) : ℕ) * p := by
    apply sum_lt_sum_of_nonempty hne
    intro k hk
    have hk' := mem_Ico.mp hk
    rw [← he]
    rcases le_total k (n-k) with h | h
    · rw [min_eq_left h]
      exact upper P hc k hk'.1
    · rw [min_eq_right h, ← reverse P (show k ≤ n by omega)]
      exact upper P hc _ (by omega)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show n-1-2 = n-3 by omega,
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat] at hlow
  rw [← sum_mul, ← Nat.cast_sum, count_diagonals _ hn,
    Nat.cast_sub (show 2 ≤ n/2 * ((n+1)/2) from
      le_trans (by decide : 2 ≤ 2*2) (Nat.mul_le_mul (by omega) (by omega))),
    Nat.cast_mul, Nat.cast_ofNat] at hupp
  rw [lt_div_iff₀ hpos, div_lt_iff₀ hpos, hd]
  constructor <;> linarith

end Imo1984P5
