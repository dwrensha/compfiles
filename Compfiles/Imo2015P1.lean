/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 2015, Problem 1

A finite planar set is balanced if each pair of distinct points has a point
of the set equidistant from them. It is centre-free if no point of the set
is equidistant from three distinct points of the set.

(a) Prove that balanced sets of every size n ≥ 3 exist.
(b) Determine which such sizes admit a balanced centre-free set.
-/

namespace Imo2015P1

open Affine EuclideanGeometry Module

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

open Finset

def Balanced (S : Finset P) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∃ C ∈ S, dist A C = dist B C

def CentreFree (S : Finset P) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → B ≠ C → C ≠ A →
    ¬ ∃ X ∈ S, dist A X = dist B X ∧ dist B X = dist C X

determine solutionSet : Set ℕ := {n | 3 ≤ n ∧ Odd n}

snip begin

/-- At a given centre, a point has at most one other point at the same distance. -/
lemma unique_partner {S : Finset P} (hc : CentreFree S) {A B C X : P}
    (ha : A ∈ S) (hb : B ∈ S) (hc' : C ∈ S) (hx : X ∈ S) (hab : A ≠ B) (hac : A ≠ C)
    (hb' : dist A X = dist B X) (hc'' : dist A X = dist C X) : B = C := by
  by_contra h
  exact hc A ha B hb C hc' hab h hac.symm ⟨X, hx, hb', hb'.symm.trans hc''⟩

/-- Choose a centre X for each ordered pair (A,B). The map (A,B) ↦ (A,X)
is injective, hence surjective. Thus every point other than X has a partner. -/
lemma partner {S : Finset P} (hb : Balanced S) (hc : CentreFree S)
    {A X : P} (ha : A ∈ S) (hx : X ∈ S) (hne : A ≠ X) :
    ∃ B ∈ S, A ≠ B ∧ dist A X = dist B X := by
  classical
  have hex : ∀ p : P × P, ∃ Y : P,
      p ∈ S.offDiag → Y ∈ S ∧ dist p.1 Y = dist p.2 Y := by
    intro p
    by_cases hp : p ∈ S.offDiag
    · obtain ⟨h₁, h₂, h₃⟩ := mem_offDiag.mp hp
      obtain ⟨Y, hy⟩ := hb _ h₁ _ h₂ h₃
      exact ⟨Y, fun _ ↦ hy⟩
    · exact ⟨A, fun h ↦ (hp h).elim⟩
  choose g hg using hex
  let F := fun p : P × P ↦ (p.1, g p)
  have hm : Set.MapsTo F S.offDiag S.offDiag := by
    intro p hp
    obtain ⟨hp₁, _, hp₃⟩ := mem_offDiag.mp hp
    obtain ⟨hy, he⟩ := hg p hp
    refine mem_offDiag.mpr ⟨hp₁, hy, ?_⟩
    change p.1 ≠ g p
    intro h
    rw [← h, dist_self] at he
    exact hp₃ (dist_eq_zero.mp he.symm).symm
  have hi : Set.InjOn F S.offDiag := by
    rintro ⟨a, b⟩ hp ⟨a', c⟩ hq he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    obtain ⟨ha', hb', hab⟩ := mem_offDiag.mp hp
    obtain ⟨_, hc', hac⟩ := mem_offDiag.mp hq
    obtain ⟨hy, hd⟩ := hg _ hp
    rw [he'] at hy hd
    exact Prod.ext rfl (unique_partner hc ha' hb' hc' hy hab hac hd (hg _ hq).2)
  obtain ⟨⟨a, b⟩, hp, he⟩ := surjOn_of_injOn_of_card_le F hm hi le_rfl
    (show (A, X) ∈ S.offDiag from mem_offDiag.mpr ⟨ha, hx, hne⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨b, (mem_offDiag.mp hp).2.1, (mem_offDiag.mp hp).2.2, (hg _ hp).2⟩

/-- Group the other points by their distance to X. Each group has size two. -/
lemma odd_card {S : Finset P} (hs : S.Nonempty) (hb : Balanced S) (hc : CentreFree S) :
    Odd S.card := by
  classical
  obtain ⟨X, hx⟩ := hs
  suffices Even (S.erase X).card by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [← card_erase_add_one hx, hk, two_mul]⟩
  rw [card_eq_sum_card_image (fun A ↦ dist A X)]
  apply even_sum
  intro r hr
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hr
  obtain ⟨hne, ha'⟩ := mem_erase.mp ha
  obtain ⟨B, hb', hab, he⟩ := partner hb hc ha' hx hne
  have hbx : B ≠ X := by
    rintro rfl
    rw [dist_self] at he
    exact hne (dist_eq_zero.mp he)
  suffices {C ∈ S.erase X | dist C X = dist A X} = {A, B} by
    rw [this, card_pair hab]
    exact even_two
  ext C
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hc', hd⟩
    by_cases h : A = C
    · exact Or.inl h.symm
    exact Or.inr (unique_partner hc ha' (mem_of_mem_erase hc') hb' hx h hab hd.symm he)
  · rintro (rfl | rfl)
    · exact ⟨ha, rfl⟩
    · exact ⟨mem_erase.mpr ⟨hbx, hb'⟩, he.symm⟩

open Polynomial

/-- Three distinct points on the unit circle cannot also lie on a circle
whose centre belongs to the unit circle. -/
lemma centreFree_of_unit {S : Finset ℂ} (hs : ∀ z ∈ S, ‖z‖ = 1) : CentreFree S := by
  rintro A ha B hb C hc hab hbc hca ⟨X, hx, he, hf⟩
  have hX : X ≠ 0 := norm_ne_zero_iff.mp (by rw [hs X hx]; norm_num)
  have hu : ∀ z ∈ S, dist z 0 = 1 := by simpa using hs
  exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex hX hab
    he rfl hf.symm (hu _ ha) (hu _ hb) (hu _ hc)).elim hca hbc.symm

/-- In a regular odd polygon, a square root of AB is again a vertex.
Multiplication by unit complex numbers shows it is equidistant from A and B. -/
lemma odd_example {n : ℕ} (hn : Odd n) :
    ∃ S : Finset ℂ, S.card = n ∧ Balanced S ∧ CentreFree S := by
  have hp : 0 < n := hn.pos
  let S := nthRootsFinset n (1 : ℂ)
  have hS : ∀ z ∈ S, ‖z‖ = 1 := fun z hz ↦
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hp _).mp hz) hp.ne'
  refine ⟨S, (Complex.isPrimitiveRoot_exp n hp.ne').card_nthRootsFinset, ?_,
    centreFree_of_unit hS⟩
  intro A ha B hb _
  obtain ⟨k, hk⟩ := hn
  let C := (A * B) ^ (k + 1)
  have hprod : (A * B) ^ n = 1 := by
    rw [mul_pow, (mem_nthRootsFinset hp _).mp ha, (mem_nthRootsFinset hp _).mp hb, one_mul]
  have hc : C ∈ S := by
    rw [mem_nthRootsFinset hp]
    unfold C
    rw [← pow_mul, Nat.mul_comm (k + 1), pow_mul, hprod, one_pow]
  have hsq : C ^ 2 = A * B := by
    unfold C
    rw [← pow_mul, show (k + 1) * 2 = n + 1 by omega, pow_succ, hprod, one_mul]
  refine ⟨C, hc, ?_⟩
  rw [dist_eq_norm, dist_comm, dist_eq_norm]
  calc
    ‖A - C‖ = ‖(A - C) * C‖ := by rw [norm_mul, hS _ hc, mul_one]
    _ = ‖A * (C - B)‖ := by rw [sub_mul, ← sq, hsq, mul_sub]
    _ = ‖C - B‖ := by rw [norm_mul, hS _ ha, one_mul]

/-- A unit complex number at distance one from 1. -/
lemma sixth_root : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u - 1‖ = 1 := by
  refine ⟨Complex.exp (Complex.I * (↑(Real.pi / 3) : ℂ)), Complex.norm_exp_I_mul_ofReal _, ?_⟩
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, show Real.pi / 3 / 2 = Real.pi / 6 by ring,
    Real.sin_pi_div_six]
  norm_num

/-- Choose a fresh pair of unit points at distance one. A sufficiently large
regular polygon cannot be covered by S and its rotation. -/
lemma fresh_pair (S : Finset ℂ) : ∃ A B : ℂ, A ∉ S ∧ B ∉ S ∧
    ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ dist A B = 1 := by
  obtain ⟨u, hu, hd⟩ := sixth_root
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let T := S ∪ S.image (· / u)
  have h : ¬ nthRootsFinset (T.card + 1) (1 : ℂ) ⊆ T := by
    intro hs
    have hc := card_le_card hs
    rw [(Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)).card_nthRootsFinset] at hc
    omega
  obtain ⟨A, ha, ht⟩ := not_subset.mp h
  have hn := Complex.norm_eq_one_of_pow_eq_one
    ((mem_nthRootsFinset (Nat.succ_pos _) _).mp ha) (Nat.succ_ne_zero _)
  refine ⟨A, A * u, fun h ↦ ht (mem_union_left _ h), ?_, hn, by rw [norm_mul, hn, hu, one_mul], ?_⟩
  · intro h
    exact ht (mem_union_right _ (mem_image.mpr ⟨_, h, mul_div_cancel_right₀ A hu'⟩))
  · rw [dist_comm, dist_eq_norm, ← mul_sub_one, norm_mul, hn, hd, one_mul]

/-- Start with three consecutive vertices of a regular hexagon, then add
pairs. Every point on the circle has a neighbour a unit away. -/
lemma neighbours (k : ℕ) : ∃ S : Finset ℂ, S.card = 2 * k + 3 ∧
    ∀ A ∈ S, ‖A‖ = 1 ∧ ∃ B ∈ S, dist A B = 1 := by
  induction k with
  | zero =>
    obtain ⟨u, hu, hd⟩ := sixth_root
    have he : ‖1 - u‖ = 1 := by rw [norm_sub_rev, hd]
    have ha : (1 : ℂ) ≠ u := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [he]; norm_num))
    have hb : (1 : ℂ) ≠ 1 - u := by
      intro h
      have : u = 0 := by linear_combination h
      simp [this] at hu
    have hc : u ≠ 1 - u := by
      intro h
      have : u = 1 / 2 := by linear_combination h / 2
      norm_num [this] at hu
    refine ⟨{1, u, 1 - u}, by simp [ha, hb, hc], ?_⟩
    intro A hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨norm_one, u, by simp, by rw [dist_eq_norm, he]⟩
    · exact ⟨hu, 1, by simp, by rw [dist_eq_norm, hd]⟩
    · exact ⟨he, 1, by simp, by rw [dist_comm, dist_eq_norm, sub_sub_cancel, hu]⟩
  | succ k ih =>
    obtain ⟨S, hs, hn⟩ := ih
    obtain ⟨A, B, ha, hb, ha', hb', hd⟩ := fresh_pair S
    have hab : A ≠ B := dist_ne_zero.mp (by rw [hd]; norm_num)
    refine ⟨insert A (insert B S), by simp [ha, hb, hab, hs]; omega, ?_⟩
    intro X hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨ha', B, by simp, hd⟩
    · exact ⟨hb', A, by simp, (dist_comm _ _).trans hd⟩
    · obtain ⟨h, Y, hy, hxy⟩ := hn X hx
      exact ⟨h, Y, by simp [hy], hxy⟩

/-- Add the origin. It balances any pair on the circle, and the neighbour
of A balances the pair consisting of A and the origin. -/
lemma even_example (k : ℕ) :
    ∃ S : Finset ℂ, S.card = 2 * k + 4 ∧ Balanced S := by
  obtain ⟨S, hs, hn⟩ := neighbours k
  have h0 : (0 : ℂ) ∉ S := fun h ↦ by simpa using (hn 0 h).1
  refine ⟨insert 0 S, by rw [card_insert_of_notMem h0, hs], ?_⟩
  intro A ha B hb hab
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact (hab rfl).elim
  · obtain ⟨C, hc, hbc⟩ := (hn B hb).2
    exact ⟨C, mem_insert_of_mem hc, by rw [dist_zero_left, (hn _ hc).1, hbc]⟩
  · obtain ⟨C, hc, hac⟩ := (hn A ha).2
    exact ⟨C, mem_insert_of_mem hc, by rw [dist_zero_left, (hn _ hc).1, hac]⟩
  · exact ⟨0, mem_insert_self ..,
      by rw [dist_zero_right, dist_zero_right, (hn _ ha).1, (hn _ hb).1]⟩

/-- Transport both properties from the complex plane by an isometry. -/
lemma transport [Fact (finrank ℝ V = 2)] (S : Finset ℂ) (hb : Balanced S) :
    ∃ T : Finset P, T.card = S.card ∧ Balanced T ∧ (CentreFree S → CentreFree T) := by
  classical
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let e := Complex.isometryOfOrthonormal
    ((stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out : finrank ℝ V = 2)))
  obtain ⟨O⟩ := (inferInstance : Nonempty P)
  let f := fun z ↦ e z +ᵥ O
  have hf : Isometry f := Isometry.of_dist_eq fun x y ↦
    (dist_vadd_cancel_right _ _ _).trans (e.isometry.dist_eq x y)
  refine ⟨S.image f, card_image_of_injective _ hf.injective, ?_, ?_⟩
  · intro A ha B hb' hab
    obtain ⟨a, haS, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hbS, rfl⟩ := mem_image.mp hb'
    obtain ⟨c, hc, h⟩ := hb a haS b hbS (ne_of_apply_ne f hab)
    exact ⟨f c, mem_image_of_mem _ hc, by rw [hf.dist_eq, hf.dist_eq, h]⟩
  · rintro hs A ha B hb' C hc hab hbc hca ⟨X, hx, he, he'⟩
    obtain ⟨a, haS, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hbS, rfl⟩ := mem_image.mp hb'
    obtain ⟨c, hcS, rfl⟩ := mem_image.mp hc
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hx
    simp only [hf.dist_eq] at he he'
    exact hs a haS b hbS c hcS (ne_of_apply_ne f hab) (ne_of_apply_ne f hbc)
      (ne_of_apply_ne f hca) ⟨x, hxS, he, he'⟩

snip end

problem imo2015_p1 [Fact (finrank ℝ V = 2)] :
    (∀ n : ℕ, 3 ≤ n → ∃ S : Finset P, S.card = n ∧ Balanced S) ∧
    {n : ℕ | 3 ≤ n ∧ ∃ S : Finset P, S.card = n ∧ Balanced S ∧ CentreFree S} = solutionSet := by
  have odd_case {n : ℕ} (h : Odd n) :
      ∃ S : Finset P, S.card = n ∧ Balanced S ∧ CentreFree S := by
    obtain ⟨S, hs, hb, hc⟩ := odd_example h
    obtain ⟨T, ht, hb', hc'⟩ := transport (P := P) S hb
    exact ⟨T, ht.trans hs, hb', hc' hc⟩
  constructor
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | h
    · obtain ⟨S, hs, hb⟩ := even_example (k - 2)
      obtain ⟨T, ht, hb', _⟩ := transport (P := P) S hb
      exact ⟨T, by omega, hb'⟩
    · obtain ⟨S, hs, hb, _⟩ := odd_case h
      exact ⟨S, hs, hb⟩
  · ext n
    constructor
    · rintro ⟨hn, S, rfl, hb, hc⟩
      exact ⟨hn, odd_card (card_pos.mp (by omega)) hb hc⟩
    · rintro ⟨hn, h⟩
      exact ⟨hn, odd_case h⟩

end Imo2015P1
