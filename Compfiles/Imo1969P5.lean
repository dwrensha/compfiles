/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 1969, Problem 5

Given n > 4 points in the plane with no three collinear, prove that at least
(n − 3)(n − 4)/2 distinct four-point subsets form convex quadrilaterals.
-/

namespace Imo1969P5

open Finset
open scoped Classical

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Each point is a vertex of the convex hull of the chosen points. -/
def InConvexPosition (T : Finset Pt) : Prop :=
  ∀ x ∈ T, x ∉ convexHull ℝ (↑(T.erase x) : Set Pt)

snip begin

/- Fix three vertices of the convex hull. For each pair of remaining points,
two of the fixed vertices lie on the same side of the line through the pair.
Together they form a convex quadrilateral, from which we can recover the pair
by removing the fixed vertices. -/

lemma small_collinear {P : Finset Pt} (hP : P.card ≤ 2) : Collinear ℝ (P : Set Pt) := by
  rcases hP.lt_or_eq with h | h
  · obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.mp (Nat.le_of_lt_succ h)
    exact (collinear_singleton ℝ x).subset (by simpa using coe_subset.mpr hx)
  · obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp h
    simpa using collinear_pair ℝ x y

variable {S : Finset Pt}

/-- The extreme points span the same plane as S, so at least three are available. -/
lemma three_vertices (hn : 4 < S.card)
    (hno : ∀ T ⊆ S, Collinear ℝ (T : Set Pt) → T.card ≤ 2) :
    ∃ V ⊆ S, V.card = 3 ∧ (V : Set Pt) ⊆ (convexHull ℝ (S : Set Pt)).extremePoints ℝ := by
  have hfin := S.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  let E := hfin.toFinset
  have hE : (E : Set Pt) = (convexHull ℝ (S : Set Pt)).extremePoints ℝ := hfin.coe_toFinset
  have hHull : convexHull ℝ (E : Set Pt) = convexHull ℝ (S : Set Pt) := by
    rw [hE, ← (hfin.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
      (convex_convexHull ℝ _)
  have hcard : 3 ≤ E.card := by
    by_contra! h
    have hc := small_collinear (P := E) (by omega)
    have hspan : vectorSpan ℝ (E : Set Pt) = vectorSpan ℝ (S : Set Pt) := by
      rw [← direction_affineSpan, ← direction_affineSpan, ← affineSpan_convexHull, hHull,
        affineSpan_convexHull]
    rw [collinear_iff_rank_le_one, hspan, ← collinear_iff_rank_le_one] at hc
    exact absurd (hno S Subset.rfl hc) (by omega)
  obtain ⟨V, hV, h3⟩ := exists_subset_card_eq hcard
  have hv : (V : Set Pt) ⊆ (convexHull ℝ (S : Set Pt)).extremePoints ℝ := hE ▸ coe_subset.mpr hV
  exact ⟨V, coe_subset.mp (hv.trans extremePoints_convexHull_subset), h3, hv⟩

/-- Realize the line through P as a level set of a linear functional.
The only points of S on the line are those of P. -/
lemma line_through_pair (hno : ∀ T ⊆ S, Collinear ℝ (T : Set Pt) → T.card ≤ 2)
    {P : Finset Pt} (hP : P ⊆ S) (h2 : P.card = 2) :
    ∃ (f : Pt →ₗ[ℝ] ℝ) (c : ℝ), ∀ x ∈ S, f x = c ↔ x ∈ P := by
  have hlt : vectorSpan ℝ (P : Set Pt) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have hdim := (small_collinear h2.le).finrank_le_one
    rw [h, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by omega)
  let L := S.filter fun x => f x = f p
  have hPL : P ⊆ L := by
    intro x hx
    refine mem_filter.mpr ⟨hP hx, ?_⟩
    have h : x - p ∈ LinearMap.ker f := hker (vsub_mem_vectorSpan ℝ
      (show x ∈ (P : Set Pt) from hx) hp)
    simpa [LinearMap.mem_ker, map_sub, sub_eq_zero] using h
  have hcol : Collinear ℝ (L : Set Pt) := by
    have hle : vectorSpan ℝ (L : Set Pt) ≤ LinearMap.ker f := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change f (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hdim := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hf)
    rw [finrank_euclideanSpace_fin] at hdim
    exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hle).trans (by omega))
  have heq := eq_of_subset_of_card_le hPL ((hno L (filter_subset _ _) hcol).trans_eq h2.symm)
  refine ⟨f, f p, fun x hx => ?_⟩
  rw [heq]
  simp [L, hx]

/-- Orient the line so that at least two of the three fixed vertices lie
strictly on its positive side. -/
lemma same_side {V P : Finset Pt} (hV : V ⊆ S) (h3 : V.card = 3)
    (hP : P ⊆ S \ V) (h2 : P.card = 2)
    (hno : ∀ T ⊆ S, Collinear ℝ (T : Set Pt) → T.card ≤ 2) :
    ∃ (U : Finset Pt) (f : Pt →ₗ[ℝ] ℝ) (c : ℝ), U ⊆ V ∧ U.card = 2 ∧
      (∀ x ∈ P, f x = c) ∧ ∀ x ∈ U, c < f x := by
  have hPS := hP.trans sdiff_subset
  obtain ⟨f, c, hf⟩ := line_through_pair hno hPS h2
  have hfc : ∀ x ∈ P, f x = c := fun x hx => (hf x (hPS hx)).mpr hx
  have hsum := card_filter_add_card_filter_not (s := V) (fun x => c < f x)
  by_cases h : 2 ≤ (V.filter fun x => c < f x).card
  · obtain ⟨U, hU, hu⟩ := exists_subset_card_eq h
    exact ⟨U, f, c, hU.trans (filter_subset _ _), hu, hfc, fun x hx => (mem_filter.mp (hU hx)).2⟩
  · have hneg : 2 ≤ (V.filter fun x => ¬c < f x).card := by omega
    obtain ⟨U, hU, hu⟩ := exists_subset_card_eq hneg
    refine ⟨U, -f, -c, hU.trans (filter_subset _ _), hu, fun x hx => ?_, fun x hx => ?_⟩
    · simp [hfc x hx]
    · obtain ⟨hxV, hle⟩ := mem_filter.mp (hU hx)
      have hne : f x ≠ c := fun he => (mem_sdiff.mp (hP ((hf x (hV hxV)).mp he))).2 hxV
      exact neg_lt_neg ((le_of_not_gt hle).lt_of_ne hne)

/-- Adjoining a single boundary point to an open half-plane preserves convexity. -/
lemma convex_side (f : Pt →ₗ[ℝ] ℝ) (p : Pt) :
    Convex ℝ {z | z = p ∨ f p < f z} := by
  rw [convex_iff_openSegment_subset]
  rintro x hx y hy _ ⟨a, b, ha, hb, hab, rfl⟩
  have he : a * f p + b * f p = f p := by rw [← add_mul, hab, one_mul]
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left
    rw [← add_smul, hab, one_smul]
  all_goals
    right
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith

/-- Each endpoint of the pair is outside the triangle formed by the other
endpoint and two points strictly on one side of the line. -/
lemma endpoint {P U : Finset Pt} (h2 : P.card = 2) {f : Pt →ₗ[ℝ] ℝ} {c : ℝ}
    (hP : ∀ x ∈ P, f x = c) (hU : ∀ x ∈ U, c < f x) {x : Pt} (hx : x ∈ P) :
    x ∉ convexHull ℝ (↑((P ∪ U).erase x) : Set Pt) := by
  have hcard : (P.erase x).card = 1 := by rw [card_erase_of_mem hx, h2]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have hy' : y ∈ P.erase x := by rw [hy]; exact mem_singleton_self y
  obtain ⟨hyx, hyP⟩ := mem_erase.mp hy'
  have hsub : (↑((P ∪ U).erase x) : Set Pt) ⊆ {z | z = y ∨ f y < f z} := by
    intro z hz
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    rcases mem_union.mp hz with hzP | hzU
    · left
      have hz' : z ∈ P.erase x := mem_erase.mpr ⟨hzx, hzP⟩
      simpa [hy] using hz'
    · exact Or.inr ((hP y hyP).trans_lt (hU z hzU))
  intro h
  rcases convexHull_min hsub (convex_side f y) h with he | hlt
  · exact hyx he.symm
  · exact (ne_of_lt hlt) ((hP y hyP).trans (hP x hx).symm)

snip end

problem imo1969_p5 (S : Finset Pt) (hn : 4 < S.card)
    (hno : ∀ T ⊆ S, Collinear ℝ (T : Set Pt) → T.card ≤ 2) :
    (S.card - 3).choose 2 ≤ ((S.powersetCard 4).filter InConvexPosition).card := by
  obtain ⟨V, hV, h3, hext⟩ := three_vertices hn hno
  rw [← h3, ← card_sdiff_of_subset hV, ← card_powersetCard]
  apply card_le_card_of_surjOn (fun Q => Q \ V)
  intro P hP
  obtain ⟨hPS, h2⟩ := mem_powersetCard.mp hP
  obtain ⟨U, f, c, hU, hu, hf, hpos⟩ := same_side hV h3 hPS h2 hno
  have hsub : P ∪ U ⊆ S := union_subset (hPS.trans sdiff_subset) (hU.trans hV)
  have hdis : Disjoint P V := disjoint_left.mpr fun _ hp => (mem_sdiff.mp (hPS hp)).2
  refine ⟨P ∪ U, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, ?_⟩, ?_⟩, ?_⟩
  · rw [card_union_of_disjoint (hdis.mono_right hU), h2, hu]
  · intro x hx
    rcases mem_union.mp hx with hp | hu
    · exact endpoint h2 hf hpos hp
    · have he := hext (hU hu)
      rw [(convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at he
      intro hx'
      refine he.2 (convexHull_mono ?_ hx')
      intro z hz
      obtain ⟨hzx, hz⟩ := mem_erase.mp hz
      exact ⟨subset_convexHull ℝ _ (hsub hz), hzx⟩
  · change (P ∪ U) \ V = P
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hdis,
      sdiff_eq_empty_iff_subset.mpr hU, union_empty]

end Imo1969P5
