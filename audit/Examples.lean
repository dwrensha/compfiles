import Mathlib
import Compfiles.Imo1992P6
import Compfiles.Imo1974P4
import Compfiles.Usa1995P2
import Compfiles.Usa2004P4
import Compfiles.Imo1963P1
import Compfiles.Imo1959P3
import Compfiles.Imo1961P1

/- Witnesses for the statements at 142b8cfe. The examples reproduce the old
   goals, using the revised proofs where a stronger result is needed. -/
open Real

-- Positive natural subtraction allows the answer 1 in part (b).
namespace Imo1992P6
example : S 1 = (1 : ℕ+)^2 - 14 := by
  have hm : S 1 ∈ S_set 1 :=
    (Set.Finite.exists_maximal (S_set_Finite 1) (S_set_Nonempty 1)).choose_spec.prop
  have h := S_set_bounded 1 _ hm
  rw [show (1 : ℕ+)^2 - 14 = 1 by decide]
  exact le_antisymm (by simpa using h) (show 1 ≤ (S 1 : ℕ) from (S 1).pos)
end Imo1992P6

-- The real upper bound also proves the specification for 8 and no sequences.
namespace Imo1974P4
example :
    (∀ T : Finset Rect, ValidDecomp T → T.card ≤ 8 ∧
      (T.card = 8 → T.image Rect.whiteCount ∈ (∅ : Finset (Finset ℕ)))) ∧
    ∀ s ∈ (∅ : Finset (Finset ℕ)), ∃ T : Finset Rect, ValidDecomp T ∧ T.card = 8 ∧
      T.image Rect.whiteCount = s := by
  refine ⟨fun T ht => ?_, by simp⟩
  have hb : T.card ≤ 7 := (imo1974_p4.2.1 T ht).1
  exact ⟨by omega, fun h => by omega⟩
end Imo1974P4

-- The middle operation applies tangent at π/2.
namespace Usa1995P2
example : run [.arccos,.tan,.cos] 0 = 1 := by
  change Real.cos (Real.tan (Real.arccos 0)) = 1
  simp [Real.tan_eq_sin_div_cos]
end Usa1995P2

-- Adding 0 to every answer preserves the theorem.
namespace Imo1963P1
example : ∀ (p x : ℝ), (x ^ 2 - p) ≥ 0 → (x ^ 2 - 1) ≥ 0 →
  (Real.sqrt (x ^ 2 - p) + 2 * Real.sqrt (x ^ 2 - 1) = x ↔ (x ∈ insert 0 (f p))) := by
  intro p x h1 h2
  have hx : x ≠ 0 := by intro H; subst x; norm_num at h2
  simpa [hx, h1, h2] using (imo1963_p1 p x).symm
end Imo1963P1

-- Adding an impossible parameter pair preserves part (b).
namespace Imo1961P1
example (a b x y z : ℝ) (h : IsSolution a b x y z) :
    (a,b) ∈ insert (1,0) ab_that_make_xyz_positive_distinct ↔
       (0 < x ∧ 0 < y ∧ 0 < z ∧ [x,y,z].Nodup) := by
  have hh : (a,b) ≠ ((1,0) : ℝ × ℝ) := by
    rintro he
    simp at he
    rcases he with ⟨rfl,rfl⟩
    rcases h with ⟨h1,h2,_⟩
    nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  rw [Set.mem_insert_iff, or_iff_right hh]
  exact distinct_iff _ _ _ _ _ h
end Imo1961P1

-- Squaring introduces an extra root at π.
namespace Imo1959P3
example : formedQuadraticEval 1 (-1) 0 (cos (2 * π)) = 0 ∧
    1 * cos π ^ 2 + (-1) * cos π + 0 ≠ 0 := by
  norm_num [formedQuadraticEval, formedQuadratic, Real.cos_two_pi]
end Imo1959P3

-- Bob names the same cell twice, so no complete play follows his strategy.
namespace Usa2004P4
example :
    ∃ σ : (Cell → Option ℚ) → Cell × ℚ,
      ∀ p : Play, FollowsStrategy σ p → ¬ AliceWins (finalBoard p) := by
  refine ⟨fun _ => ((0,0),0), fun p h => ?_⟩
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have heq : (1 : Fin 36) = 3 := p.cell_inj (by simp [h1,h3])
  exact absurd heq (by decide)
end Usa2004P4

open Finset
open scoped Real

-- IMO 1972 P1 needs neither hypothesis.
example (S : Finset ℕ) :
    ∃ S1 S2 : Finset ℕ, S1 ⊆ S ∧ S2 ⊆ S ∧
       Disjoint S1 S2 ∧ ∑ n ∈ S1, n = ∑ n ∈ S2, n := by
  exact ⟨∅, ∅, by simp⟩

-- IMO 2000 P5 with the answer false.
example :
    ∃ n, 0 < n ∧ n.primeFactors.card = 2000 ∧ n ∣ 2 ^ n + 1
    ↔ (false : Bool) := by
  exact ⟨0, by simp⟩

-- IMO 1988 P4 includes a pole.
example : (5 : ℝ) / 4 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 70, (k : ℝ) / (70 - k) := by
  have h : 69 ∈ Finset.Icc (1 : ℕ) 70 := by simp
  calc
    (5 : ℝ) / 4 ≤ ((69 : ℕ) : ℝ) / (70 - (69 : ℕ)) := by norm_num
    _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) / (70 - k))
      (fun i hi => div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Icc.mp hi).2))) h

-- IMO 1969 P2 excludes a single cosine with roots 0 and π.
example : (∑ i ∈ Finset.range 1, Real.cos (π / 2) / (2 ^ i)) = 0 ∧
    Real.cos (π / 2 + 0) = 0 ∧ Real.cos (π / 2 + π) = 0 := by
  simp

/- Regression checks for the revised statements. -/

-- Alice can begin in the very cell a constant strategy would choose.
namespace Usa2004P4
example (c : Cell) (r : ℚ) : ¬ LegalStrategy (fun _ ↦ (c, r)) := by
  let e : Fin 36 ≃ Cell := (finProdFinEquiv : Cell ≃ Fin (6 * 6)).symm
  let cells := e.trans (Equiv.swap (e 0) c)
  let p : Play := {
    moves := fun i ↦ (cells i, (i.val : ℚ))
    cell_inj := cells.injective
    val_inj := by
      intro i j h
      exact Fin.ext (Nat.cast_injective (R := ℚ) h) }
  intro h
  have h₁ := h p 1 (by decide) (by
    intro j hj ho
    have : j = 0 := by omega
    subst j
    exact absurd ho (by decide))
  exact prefBoard_eq_none.mp h₁.1 0 (by decide) (by simp [p, cells])
end Usa2004P4

-- The totalized tangent still evaluates, but the sequence is invalid.
example : ¬ Usa1995P2.Valid [.arccos, .tan, .cos] 0 := by
  simp [Usa1995P2.Valid, Usa1995P2.TrigMap.inDomain, Usa1995P2.TrigMap.apply]

example : Imo1992P6.S 1 + 14 ≠ (1 : ℕ+) ^ 2 := by
  rw [one_pow]
  intro h
  have he := congrArg PNat.val h
  change (Imo1992P6.S 1 : ℕ) + 14 = 1 at he
  omega

example (p : ℝ) : 0 ∉ Imo1963P1.f p := by
  rw [Imo1963P1.imo1963_p1]
  norm_num

example : ((1, 0) : ℝ × ℝ) ∉ Imo1961P1.ab_that_make_xyz_positive_distinct := by
  rw [Imo1961P1.imo1961_p1b]
  rintro ⟨x, y, z, ⟨_, h, _⟩, hx, _, _, _⟩
  nlinarith [sq_nonneg y, sq_nonneg z]
