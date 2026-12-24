/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# USA Mathematical Olympiad 1983, Problem 1

If six points are chosen sequentially at random on the circumference of a
circle, what is the probability that the triangle formed by the first three
is disjoint from that formed by the second three?
-/

namespace Usa1983P1

/-- The cyclic order in which the six chosen points appear around the circle:
`σ i` is the position of the `i`-th chosen point among the six positions
`0, …, 5` listed in counterclockwise order. Only the cyclic order of the six points
matters for this problem, and all `6!` orders are equally likely, so we take
the uniform distribution on `Equiv.Perm (Fin 6)` as the sample space. -/
abbrev Ordering := Equiv.Perm (Fin 6)

/-- Every set of orderings is an event. -/
instance : MeasurableSpace Ordering := ⊤

/-- Twice the oriented area of a triangle. -/
def area (a b c : ℝ × ℝ) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

/-- Every cyclically ordered triple is counterclockwise. This describes
the order of distinct points on the circle and works for any strictly
convex hexagon. -/
def InOrder (p : Fin 6 → ℝ × ℝ) : Prop :=
  ∀ a b c, (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) →
    0 < area (p a) (p b) (p c)

/-- Positions occupied by the first three samples. The other three
occupy the complement because σ is a permutation. -/
def firstThree (σ : Ordering) : Finset (Fin 6) := {σ 0, σ 1, σ 2}

def triangle (p : Fin 6 → ℝ × ℝ) (S : Finset (Fin 6)) : Set (ℝ × ℝ) :=
  convexHull ℝ (p '' (S : Set (Fin 6)))

noncomputable determine solution : ENNReal := 3 / 10

snip begin

/-- The diagonals of a convex quadrilateral meet. The following area
weights express their intersection as a convex combination on each. -/
lemma crossing {s t : Set (ℝ × ℝ)} (hs : Convex ℝ s) (ht : Convex ℝ t)
    {a b c d : ℝ × ℝ} (ha : a ∈ s) (hb : b ∈ t) (hc : c ∈ s) (hd : d ∈ t)
    (h₁ : 0 < area b c d) (h₂ : 0 < area a c d)
    (h₃ : 0 < area a b d) (h₄ : 0 < area a b c) : ¬ Disjoint s t := by
  let r := area b c d + area a b d
  have hr : 0 < r := add_pos h₁ h₃
  have h : area a c d + area a b c = r := by unfold r area; ring
  have hs' := hs ha hc (div_pos h₁ hr).le (div_pos h₃ hr).le
    (by rw [← add_div, div_self hr.ne'])
  have ht' := ht hb hd (div_pos h₂ hr).le (div_pos h₄ hr).le
    (by rw [← add_div, h, div_self hr.ne'])
  have he : (area b c d / r) • a + (area a b d / r) • c =
      (area a c d / r) • b + (area a b c / r) • d := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, area] <;> ring
  rw [he] at hs'
  exact fun hdis ↦ Set.disjoint_left.mp hdis hs' ht'

/-- A chord through the outer two vertices separates a consecutive block
from all the remaining vertices. -/
lemma separated (p : Fin 6 → ℝ × ℝ) (hp : InOrder p) (k : Fin 6) :
    Disjoint (triangle p {k,k+1,k+2}) (triangle p {k,k+1,k+2}ᶜ) := by
  let a := p k
  let b := p (k+2)
  let f : (ℝ × ℝ) → ℝ := fun x ↦ (b.1-a.1)*x.2 - (b.2-a.2)*x.1
  have hf : IsLinearMap ℝ f := by
    constructor
    · intros; simp [f]; ring
    · intros; simp [f]; ring
  have h₁ : triangle p {k,k+1,k+2} ⊆ {x | f x ≤ f a} := by
    refine convexHull_min ?_ (convex_halfSpace_le hf _)
    rintro _ ⟨i, hi, rfl⟩
    change f (p i) ≤ f a
    have h := hp k (k+1) (k+2) ((show ∀ j : Fin 6,
      (j < j+1 ∧ j+1 < j+2) ∨ (j+1 < j+2 ∧ j+2 < j) ∨ (j+2 < j ∧ j < j+1)
      by decide) k)
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> unfold f b a <;> unfold area at h <;> linarith
  have h₂ : triangle p {k,k+1,k+2}ᶜ ⊆ {x | f a < f x} := by
    refine convexHull_min ?_ (convex_halfSpace_gt hf _)
    rintro _ ⟨i, hi, rfl⟩
    have ord : ∀ j i : Fin 6, i ∈ ({j,j+1,j+2} : Finset (Fin 6))ᶜ →
        (j < j+2 ∧ j+2 < i) ∨ (j+2 < i ∧ i < j) ∨ (i < j ∧ j < j+2) := by decide
    have h := hp k (k+2) i (ord k i hi)
    change f a < f (p i)
    unfold f b a
    unfold area at h
    linarith
  exact Set.disjoint_left.mpr fun x hx hy ↦ (not_lt_of_ge (show f x ≤ f a from h₁ hx)) (h₂ hy)

set_option maxHeartbeats 1000000 in
/-- A three-element subset either forms one block or alternates with
its complement at four positions. -/
lemma blocks : ∀ S : Finset (Fin 6), S.card = 3 →
    (∃ k : Fin 6, S = {k,k+1,k+2}) ∨
    ∃ a ∈ S, ∃ b ∈ Sᶜ, ∃ c ∈ S, ∃ d ∈ Sᶜ,
      (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by decide

def Favorable (σ : Ordering) : Prop :=
  ∃ k : Fin 6, ({σ 0, σ 1, σ 2} : Finset (Fin 6)) = {k, k + 1, k + 2}

instance : DecidablePred Favorable :=
  fun σ ↦ inferInstanceAs
    (Decidable (∃ k : Fin 6, ({σ 0, σ 1, σ 2} : Finset (Fin 6)) = {k, k + 1, k + 2}))

lemma disjoint_iff (p : Fin 6 → ℝ × ℝ) (hp : InOrder p) (σ : Ordering) :
    Disjoint (triangle p (firstThree σ)) (triangle p (firstThree σ)ᶜ) ↔ Favorable σ := by
  have hc : (firstThree σ).card = 3 := by
    unfold firstThree
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · simp
    · simp
  change _ ↔ ∃ k : Fin 6, firstThree σ = {k,k+1,k+2}
  constructor
  · intro h
    rcases blocks _ hc with he | ⟨a,ha,b,hb,c,hc,d,hd,ho⟩
    · exact he
    have mem {i : Fin 6} {S : Finset (Fin 6)} (hi : i ∈ S) : p i ∈ triangle p S :=
      subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    exfalso
    refine crossing (convex_convexHull ℝ _) (convex_convexHull ℝ _)
      (mem ha) (mem hb) (mem hc) (mem hd) ?_ ?_ ?_ ?_ h <;> apply hp <;> omega
  · rintro ⟨k,hk⟩
    rw [hk]
    exact separated p hp k

/-- The number of cyclic orders in which the first three points occupy three
consecutive positions: `6` choices for the starting position of the block,
times `3!` orders of the first three points within the block, times `3!`
orders of the remaining three points. Verified by exhaustive enumeration. -/
lemma card_favorable :
    (Finset.univ.filter Favorable).card = 216 := by
  set_option maxRecDepth 10000 in
  decide

/-- The total number of cyclic orders of the six points. -/
lemma card_orderings : Fintype.card Ordering = 720 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

snip end

problem usa1983_p1 (p : Fin 6 → ℝ × ℝ) (hp : InOrder p) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ordering)
      {σ | Disjoint (triangle p (firstThree σ)) (triangle p (firstThree σ)ᶜ)} = solution := by
  simp only [disjoint_iff p hp]
  rw [MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  rw [card_favorable, Finset.card_univ, card_orderings, solution]
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end Usa1983P1
