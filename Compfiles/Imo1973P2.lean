/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1973, Problem 2

Determine whether or not there exists a finite set M of points in space
not lying in the same plane such that, for any two points A and B of M,
one can select two other points C and D of M so that lines AB and CD
are parallel and not coincident.
-/

namespace Imo1973P2

open scoped Affine

abbrev Pt := EuclideanSpace ℝ (Fin 3)

determine DoesExist : Bool := true

snip begin

/-
# Solution

Yes. Take `M` to be the twelve vertices of a cuboctahedron, that is, the points
whose coordinates are a permutation of `(±1, ±1, 0)`.

We check the required property by a finite computation over the integers:
for each pair `a ≠ b` we find `c, d` with `b - a = k (d - c)` for some `k ∈ {1, 2}`
and with `(c - a) × (b - a) ≠ 0`.
-/

def pts : Finset (ℤ × ℤ × ℤ) :=
  {(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
   (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)}

noncomputable def toPt (p : ℤ × ℤ × ℤ) : Pt := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

lemma pts_good : ∀ a ∈ pts, ∀ b ∈ pts, a ≠ b → ∃ c ∈ pts, ∃ d ∈ pts,
    ∃ k ∈ ({1, 2} : Finset ℤ),
      (b.1 - a.1 = k * (d.1 - c.1) ∧ b.2.1 - a.2.1 = k * (d.2.1 - c.2.1) ∧
        b.2.2 - a.2.2 = k * (d.2.2 - c.2.2)) ∧
      ¬ ((c.2.1 - a.2.1) * (b.2.2 - a.2.2) - (c.2.2 - a.2.2) * (b.2.1 - a.2.1) = 0 ∧
         (c.2.2 - a.2.2) * (b.1 - a.1) - (c.1 - a.1) * (b.2.2 - a.2.2) = 0 ∧
         (c.1 - a.1) * (b.2.1 - a.2.1) - (c.2.1 - a.2.1) * (b.1 - a.1) = 0) := by
  decide +kernel

lemma bridge (a b c d : ℤ × ℤ × ℤ) (k : ℤ) (hk : k ≠ 0)
    (h1 : b.1 - a.1 = k * (d.1 - c.1)) (h2 : b.2.1 - a.2.1 = k * (d.2.1 - c.2.1))
    (h3 : b.2.2 - a.2.2 = k * (d.2.2 - c.2.2))
    (hc : ¬ ((c.2.1 - a.2.1) * (b.2.2 - a.2.2) - (c.2.2 - a.2.2) * (b.2.1 - a.2.1) = 0 ∧
         (c.2.2 - a.2.2) * (b.1 - a.1) - (c.1 - a.1) * (b.2.2 - a.2.2) = 0 ∧
         (c.1 - a.1) * (b.2.1 - a.2.1) - (c.2.1 - a.2.1) * (b.1 - a.1) = 0)) :
    toPt c ≠ toPt d ∧ line[ℝ, toPt a, toPt b] ∥ line[ℝ, toPt c, toPt d] ∧
      line[ℝ, toPt a, toPt b] ≠ line[ℝ, toPt c, toPt d] := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have e0 := congrArg (fun p : Pt ↦ p 0) heq
    have e1 := congrArg (fun p : Pt ↦ p 1) heq
    have e2 := congrArg (fun p : Pt ↦ p 2) heq
    simp [toPt] at e0 e1 e2
    apply hc
    rw [e0, sub_self, mul_zero] at h1
    rw [e1, sub_self, mul_zero] at h2
    rw [e2, sub_self, mul_zero] at h3
    rw [h1, h2, h3]
    simp
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev,
      vectorSpan_pair_rev]
    have hsm : toPt b -ᵥ toPt a = (k : ℝ) • (toPt d -ᵥ toPt c) := by
      ext i
      fin_cases i
      · simpa [toPt] using mod_cast h1
      · simpa [toPt] using mod_cast h2
      · simpa [toPt] using mod_cast h3
    rw [hsm, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mod_cast hk))]
  · intro heq
    have hmem : toPt c ∈ line[ℝ, toPt a, toPt b] :=
      heq ▸ left_mem_affineSpan_pair ℝ _ _
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
    have e0 := congrArg (fun p : Pt ↦ p 0) ht
    have e1 := congrArg (fun p : Pt ↦ p 1) ht
    have e2 := congrArg (fun p : Pt ↦ p 2) ht
    simp [toPt, AffineMap.lineMap_apply] at e0 e1 e2
    apply hc
    refine ⟨?_, ?_, ?_⟩
    · have : ((c.2.1 : ℝ) - a.2.1) * (b.2.2 - a.2.2) - (c.2.2 - a.2.2) * (b.2.1 - a.2.1) = 0 := by
        rw [← e1, ← e2]; ring
      exact_mod_cast this
    · have : ((c.2.2 : ℝ) - a.2.2) * (b.1 - a.1) - (c.1 - a.1) * (b.2.2 - a.2.2) = 0 := by
        rw [← e0, ← e2]; ring
      exact_mod_cast this
    · have : ((c.1 : ℝ) - a.1) * (b.2.1 - a.2.1) - (c.2.1 - a.2.1) * (b.1 - a.1) = 0 := by
        rw [← e0, ← e1]; ring
      exact_mod_cast this

lemma not_coplanar : ¬ Coplanar ℝ (toPt '' (pts : Set (ℤ × ℤ × ℤ))) := by
  have hm : ∀ p ∈ pts, toPt p ∈ toPt '' (pts : Set (ℤ × ℤ × ℤ)) :=
    fun p hp ↦ Set.mem_image_of_mem _ (Finset.mem_coe.mpr hp)
  have h0 : toPt (1, 1, 0) -ᵥ toPt (-1, 1, 0) ∈ vectorSpan ℝ (toPt '' (pts : Set (ℤ × ℤ × ℤ))) :=
    vsub_mem_vectorSpan ℝ (hm _ (by decide)) (hm _ (by decide))
  have h1 : toPt (1, 1, 0) -ᵥ toPt (1, -1, 0) ∈ vectorSpan ℝ (toPt '' (pts : Set (ℤ × ℤ × ℤ))) :=
    vsub_mem_vectorSpan ℝ (hm _ (by decide)) (hm _ (by decide))
  have h2 : toPt (1, 0, 1) -ᵥ toPt (1, 0, -1) ∈ vectorSpan ℝ (toPt '' (pts : Set (ℤ × ℤ × ℤ))) :=
    vsub_mem_vectorSpan ℝ (hm _ (by decide)) (hm _ (by decide))
  have htop : vectorSpan ℝ (toPt '' (pts : Set (ℤ × ℤ × ℤ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x 0 / 2) • (toPt (1, 1, 0) -ᵥ toPt (-1, 1, 0)) +
        (x 1 / 2) • (toPt (1, 1, 0) -ᵥ toPt (1, -1, 0)) +
        (x 2 / 2) • (toPt (1, 0, 1) -ᵥ toPt (1, 0, -1)) := by
      ext i
      fin_cases i <;> simp [toPt] <;> ring
    rw [hx]
    exact add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h2)
  rw [coplanar_iff_finrank_le_two, htop, finrank_top, finrank_euclideanSpace_fin]
  norm_num

snip end

problem imo1973_p2 :
    DoesExist ↔
    ∃ M : Set Pt, M.Finite ∧ ¬ Coplanar ℝ M ∧
      ∀ A ∈ M, ∀ B ∈ M, A ≠ B →
        ∃ C ∈ M, ∃ D ∈ M, C ≠ D ∧
          line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, A, B] ≠ line[ℝ, C, D] := by
  simp only [DoesExist, true_iff]
  refine ⟨toPt '' (pts : Set (ℤ × ℤ × ℤ)), pts.finite_toSet.image _, not_coplanar, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hab' : a ≠ b := fun h ↦ hab (by rw [h])
  obtain ⟨c, hc, d, hd, k, hk, ⟨h1, h2, h3⟩, hcr⟩ :=
    pts_good a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab'
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  exact ⟨toPt c, Set.mem_image_of_mem _ (Finset.mem_coe.mpr hc),
    toPt d, Set.mem_image_of_mem _ (Finset.mem_coe.mpr hd),
    bridge a b c d k hk0 h1 h2 h3 hcr⟩

end Imo1973P2
