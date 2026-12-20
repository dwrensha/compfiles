/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic.Linarith
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1965, Problem 6

Join each pair of points in a set of n ≥ 3 points in the plane.
A segment of maximum length is called a diameter. Prove that there
are at most n diameters.
-/

namespace Imo1965P6

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open Finset

/-- Unordered pairs at distance d, counting each segment just once. -/
noncomputable def pairsAtDistance (S : Finset P) (d : ℝ) : Finset (Sym2 P) :=
  S.sym2.filter fun e => Sym2.lift ⟨dist, dist_comm⟩ e = d

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

open scoped RealInnerProductSpace

lemma mem_pairs {S : Finset P} {d : ℝ} {A B : P} :
    s(A, B) ∈ pairsAtDistance S d ↔ A ∈ S ∧ B ∈ S ∧ dist A B = d := by
  rw [pairsAtDistance, mem_filter, mk_mem_sym2_iff, and_assoc]
  rfl

section

variable [Fact (Module.finrank ℝ V = 2)]

/-- If AB, AC and BX are diameters with B ≠ C and A ≠ X, then C and X
lie strictly on the same side of AB. Use A as the origin. -/
lemma same_side (o : Orientation ℝ V (Fin 2)) {A B C X : P} {d : ℝ}
    (hab : dist A B = d) (hac : dist A C = d) (hbx : dist B X = d)
    (hcx : dist C X ≤ d) (hbc : B ≠ C) (hax : A ≠ X) :
    0 < o.areaForm (B -ᵥ A) (C -ᵥ A) * o.areaForm (B -ᵥ A) (X -ᵥ A) := by
  let b := B -ᵥ A
  let c := C -ᵥ A
  let x := X -ᵥ A
  have hb : ‖b‖ = d := by rw [← dist_eq_norm_vsub, dist_comm, hab]
  have hc : ‖c‖ = d := by rw [← dist_eq_norm_vsub, dist_comm, hac]
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hax.symm)
  have h₁ : 0 < ‖b - c‖ := by
    unfold b c
    rw [vsub_sub_vsub_cancel_right]
    exact norm_pos_iff.mpr (vsub_ne_zero.mpr hbc)
  have h₂ : ‖b - x‖ = d := by
    unfold b x
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, hbx]
  have h₃ : ‖c - x‖ ≤ d := by
    unfold c x
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub]
    exact hcx
  have hbc' : ⟪b, c⟫ < ‖b‖ ^ 2 := by
    have h := sq_pos_of_pos h₁
    rw [norm_sub_sq_real, hb, hc] at h
    rw [hb]
    linarith
  have hbx' : 0 < ⟪b, x⟫ := by
    have h := norm_sub_sq_real b x
    rw [hb, h₂] at h
    linarith [sq_pos_of_pos hx]
  have hcx' : ⟪b, x⟫ ≤ ⟪c, x⟫ := by
    have h := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (h₃.trans h₂.ge)
    rw [norm_sub_sq_real, norm_sub_sq_real, hb, hc] at h
    linarith
  change 0 < o.areaForm b c * o.areaForm b x
  linarith [o.inner_mul_inner_add_areaForm_mul_areaForm b c x,
    mul_lt_mul_of_pos_right hbc' hbx', mul_le_mul_of_nonneg_left hcx' (sq_nonneg ‖b‖)]

/-- If every point belongs to at least two diameters, at most two
diameters can start at A. Distinguish them by which side of the directed
line AB contains the other endpoints C. -/
lemma degree (o : Orientation ℝ V (Fin 2)) (S : Finset P) {d : ℝ}
    (hmax : ∀ A ∈ S, ∀ B ∈ S, dist A B ≤ d)
    (h : ∀ B ∈ S, ∀ A : P, ∃ X ∈ S, dist B X = d ∧ X ≠ A) (A : P) :
    (S.filter (fun B => dist A B = d)).card ≤ 2 := by
  classical
  choose! X hX hx hne using fun B hB => h B hB A
  let side (B : P) := o.areaForm (B -ᵥ A) (X B -ᵥ A)
  suffices (S.filter (fun B => dist A B = d)).card ≤ (univ : Finset Bool).card by simpa
  apply card_le_card_of_injOn (fun B => decide (0 < side B)) (fun _ _ => mem_univ _)
  intro B hB C hC he
  obtain ⟨hb, hab⟩ := mem_filter.mp hB
  obtain ⟨hc, hac⟩ := mem_filter.mp hC
  by_contra hbc
  have h₁ := same_side o hab hac (hx B hb) (hmax C hc _ (hX B hb)) hbc (hne B hb).symm
  have h₂ := same_side o hac hab (hx C hc) (hmax B hb _ (hX C hc)) (Ne.symm hbc) (hne C hc).symm
  rw [o.areaForm_swap (C -ᵥ A) (B -ᵥ A)] at h₂
  simp only [decide_eq_decide, side] at he
  rcases mul_pos_iff.mp h₁ with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    rcases mul_pos_iff.mp h₂ with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> grind

/-- Remove a point on at most one diameter whenever possible. The
distance bound is kept fixed, even if the smaller set has smaller diameter. -/
lemma count (o : Orientation ℝ V (Fin 2)) (S : Finset P) {d : ℝ} (hd : 0 < d)
    (hmax : ∀ A ∈ S, ∀ B ∈ S, dist A B ≤ d) :
    (pairsAtDistance S d).card ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ A ∈ S, ∀ B : P, ∃ C ∈ S, dist A C = d ∧ C ≠ B
    · -- Each diameter has two endpoints and each point is on at most two diameters.
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
      apply card_mul_le_card_mul (fun (e : Sym2 P) (A : P) => A ∈ e)
      · intro e he
        induction e using Sym2.ind with
        | _ A B =>
          obtain ⟨ha, hb, hab⟩ := mem_pairs.mp he
          apply one_lt_card.mpr
          exact ⟨A, (mem_bipartiteAbove _).mpr ⟨ha, Sym2.mem_mk_left _ _⟩,
            B, (mem_bipartiteAbove _).mpr ⟨hb, Sym2.mem_mk_right _ _⟩,
            dist_pos.mp (hd.trans_eq hab.symm)⟩
      · intro A _
        apply le_trans _ (degree o S hmax h A)
        apply le_trans _ (card_image_le (f := fun B => s(A, B)))
        apply card_le_card
        intro e he
        obtain ⟨he, ha⟩ := (mem_bipartiteBelow _).mp he
        obtain ⟨B, rfl⟩ := Sym2.mem_iff_exists.mp ha
        exact mem_image.mpr ⟨B, mem_filter.mpr (mem_pairs.mp he).2, rfl⟩
    · push Not at h
      obtain ⟨A, ha, B, hu⟩ := h
      have hsub : pairsAtDistance S d ⊆ insert s(A, B) (pairsAtDistance (S.erase A) d) := by
        intro e he
        induction e using Sym2.ind with
        | _ X Y =>
          obtain ⟨hx, hy, hxy⟩ := mem_pairs.mp he
          by_cases hxa : X = A
          · subst X
            rw [hu Y hy hxy]
            exact mem_insert_self _ _
          by_cases hya : Y = A
          · subst Y
            rw [hu X hx ((dist_comm A X).trans hxy), Sym2.eq_swap]
            exact mem_insert_self _ _
          exact mem_insert_of_mem (mem_pairs.mpr
            ⟨mem_erase.mpr ⟨hxa, hx⟩, mem_erase.mpr ⟨hya, hy⟩, hxy⟩)
      have hsmall := ih (S.erase A) (erase_ssubset ha) (fun X hx Y hy =>
        hmax X (mem_of_mem_erase hx) Y (mem_of_mem_erase hy))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        ((Nat.add_le_add_right hsmall 1).trans (card_erase_add_one ha).le))

end

snip end

problem imo1965_p6 [Fact (Module.finrank ℝ V = 2)] (S : Finset P) (hn : 3 ≤ S.card) :
    (pairsAtDistance S (Metric.diam (S : Set P))).card ≤ S.card := by
  have hd : Module.finrank ℝ V = 2 := Fact.out
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
  have hs := S.finite_toSet.isBounded
  exact count (Module.finBasisOfFinrankEq ℝ V hd).orientation S
    (Metric.diam_pos (one_lt_card_iff_nontrivial.mp (by omega)) hs)
    (fun _ ha _ hb => Metric.dist_le_diam_of_mem hs ha hb)

end Imo1965P6
