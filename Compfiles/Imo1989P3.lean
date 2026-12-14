/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Rify
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 1989, Problem 3

Let $n$ and $k$ be positive integers and let $S$ be a set of $n$ points in
the plane such that
  (i) no three points of $S$ are collinear, and
  (ii) for each point $P$ of $S$ there are at least $k$ points of $S$
       equidistant from $P$.
Prove that $k < \frac{1}{2} + \sqrt{2n}$.
-/

namespace Imo1989P3

abbrev Pt := EuclideanSpace ℝ (Fin 2)

open AffineSubspace Finset

snip begin

/-- The perpendicular bisector of two distinct points is a line in the plane. -/
lemma collinear_perpBisector {A B : Pt} (h : A ≠ B) :
    Collinear ℝ (perpBisector A B : Set Pt) := by
  rw [collinear_iff_finrank_le_one, ← direction_eq_vectorSpan]
  have hproper : (perpBisector A B).direction ≠ ⊤ := by
    rw [ne_eq, direction_eq_top_iff_of_nonempty perpBisector_nonempty, perpBisector_eq_top]
    exact h
  simpa only [finrank_euclideanSpace_fin, Nat.lt_succ_iff] using Submodule.finrank_lt hproper

snip end

problem imo1989_p3 (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (S : Finset Pt)
    (hcard : S.card = n)
    (hcol : ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
              p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear ℝ {p₁, p₂, p₃})
    (hequi : ∀ P ∈ S, ∃ (r : ℝ) (T : Finset Pt),
               T ⊆ S ∧ k ≤ T.card ∧ ∀ Q ∈ T, dist P Q = r) :
    (k : ℝ) < 1 / 2 + Real.sqrt (2 * n) := by
  classical
  -- Count incidences between points P and ordered pairs (A, B) of distinct points
  -- for which P lies on the perpendicular bisector of A and B.
  have count : S.card * (k * (k - 1)) ≤ S.offDiag.card * 2 := by
    refine card_mul_le_card_mul (fun P (A, B) => P ∈ perpBisector A B) ?_ ?_
    · intro P hP
      obtain ⟨r, T, hTS, hkT, hT⟩ := hequi P hP
      -- Every ordered pair of distinct points in T contributes.
      calc
        k * (k - 1) ≤ T.card * (T.card - 1) := Nat.mul_le_mul hkT (Nat.sub_le_sub_right hkT 1)
        _ = T.offDiag.card := by rw [offDiag_card, Nat.mul_sub_one]
        _ ≤ _ := by
          apply card_le_card
          intro ab hab
          obtain ⟨ha, hb, -⟩ := mem_offDiag.mp hab
          exact (mem_bipartiteAbove _).mpr ⟨offDiag_mono hTS hab,
            mem_perpBisector_iff_dist_eq.mpr ((hT _ ha).trans (hT _ hb).symm)⟩
    · rintro ⟨A, B⟩ hAB
      obtain ⟨-, -, hne⟩ := mem_offDiag.mp hAB
      -- Each bisector contains at most two points of S.
      apply le_of_not_gt
      intro h
      obtain ⟨P, Q, R, hP, hQ, hR, hPQ, hPR, hQR⟩ := two_lt_card_iff.mp h
      simp only [mem_bipartiteBelow] at hP hQ hR
      apply hcol P hP.1 Q hQ.1 R hR.1 hPQ hPR hQR
      exact (collinear_perpBisector hne).subset (Set.insert_subset hP.2 (Set.pair_subset hQ.2 hR.2))
  rw [offDiag_card, hcard, ← Nat.mul_sub_one, Nat.mul_assoc] at count
  have bound := Nat.le_of_mul_le_mul_left count hn
  -- Complete the square in k(k - 1) ≤ 2(n - 1).
  rify [hk, hn] at bound
  rw [← sub_lt_iff_lt_add']
  apply Real.lt_sqrt_of_sq_lt
  linarith only [bound]

end Imo1989P3
