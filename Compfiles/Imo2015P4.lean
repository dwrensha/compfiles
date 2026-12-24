/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Triangle
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2015, Problem 4

ABC has circumcircle Ω and circumcenter O. A circle Γ centered at A
meets BC at D, E in that order and Ω at F, G in the order A, F, B, C, G.
The circumcircles of BDF and CGE meet AB and AC again at K and L.
The distinct lines FK and GL meet at X. Show that X is on AO.

Only distinctness of the named points on Ω and the interiority of D, E
on BC are needed for the argument, so the order assumptions are relaxed.
-/

namespace Imo2015P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

section

variable [Fact (finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]
variable {A B C D E F G K L X : Pt}

local notation "d" => (2 : ℤ)

/-- If the base angles agree modulo π and the side lines are distinct,
their intersection is on the perpendicular bisector. -/
lemma isosceles (hfg : F ≠ G) (hfk : F ≠ K) (hgl : G ≠ L)
    (hne : line[ℝ, F, K] ≠ line[ℝ, G, L])
    (hx : X ∈ line[ℝ, F, K]) (hy : X ∈ line[ℝ, G, L])
    (he : d • ∡ K F G = d • ∡ F G L) : dist X F = dist X G := by
  have hiff := collinear_iff_of_two_zsmul_oangle_eq he
  have hn : ¬Collinear ℝ ({K, F, G} : Set Pt) := by
    intro h
    have hg := h.mem_affineSpan_of_mem_of_ne (p₁ := F) (p₂ := K) (p₃ := G)
      (by simp) (by simp) (by simp) hfk
    have hf := (hiff.mp h).mem_affineSpan_of_mem_of_ne (p₁ := G) (p₂ := L) (p₃ := F)
      (by simp) (by simp) (by simp) hgl
    apply hne
    rw [← affineSpan_pair_eq_of_right_mem_of_ne hg hfg.symm,
      ← affineSpan_pair_eq_of_right_mem_of_ne hf hfg, Set.pair_comm]
  have hn' : ¬Collinear ℝ ({G, X, F} : Set Pt) := by
    intro h
    by_cases e : X = F
    · subst X
      exact hn (hiff.mpr (collinear_triple_of_mem_affineSpan_pair hy
        (left_mem_affineSpan_pair ℝ G L) (right_mem_affineSpan_pair ℝ G L)))
    have hg := h.mem_affineSpan_of_mem_of_ne (p₁ := F) (p₂ := X) (p₃ := G)
      (by simp) (by simp) (by simp) (Ne.symm e)
    rw [affineSpan_pair_eq_of_right_mem_of_ne hx e] at hg
    exact hn (collinear_triple_of_mem_affineSpan_pair (right_mem_affineSpan_pair ℝ F K)
      (left_mem_affineSpan_pair ℝ F K) hg)
  have hf := collinear_triple_of_mem_affineSpan_pair hx (left_mem_affineSpan_pair ℝ F K)
    (right_mem_affineSpan_pair ℝ F K)
  have hg := collinear_triple_of_mem_affineSpan_pair hy (left_mem_affineSpan_pair ℝ G L)
    (right_mem_affineSpan_pair ℝ G L)
  have ha := mt oangle_eq_zero_or_eq_pi_iff_collinear.mp hn'
  apply dist_eq_of_two_zsmul_oangle_eq _ (not_or.mp ha).1 (not_or.mp ha).2
  rw [hf.two_zsmul_oangle_eq_left (ne₂₃_of_not_collinear hn') hfk.symm,
    hg.two_zsmul_oangle_eq_right (ne₁₂_of_not_collinear hn').symm hgl.symm, he]

lemma chase {Ω Γ s t : Sphere Pt} (ha : A ∈ Ω) (hb : B ∈ Ω) (hc : C ∈ Ω)
    (hf : F ∈ Ω) (hg : G ∈ Ω) (hd : D ∈ Γ) (he : E ∈ Γ) (hf' : F ∈ Γ) (hg' : G ∈ Γ)
    (hfg' : dist A F = dist A G)
    (hsb : B ∈ s) (hsd : D ∈ s) (hsf : F ∈ s) (hsk : K ∈ s)
    (htc : C ∈ t) (hte : E ∈ t) (htg : G ∈ t) (htl : L ∈ t)
    (hab : A ≠ B) (hac : A ≠ C) (haf : A ≠ F) (hag : A ≠ G)
    (hcf : C ≠ F) (hfg : F ≠ G)
    (hde : D ≠ E) (hdf : D ≠ F) (heg : E ≠ G)
    (hfk : F ≠ K) (hgl : G ≠ L) (hkb : K ≠ B) (hlc : L ≠ C)
    (hd' : Sbtw ℝ B D C) (he' : Sbtw ℝ B E C)
    (hk : Wbtw ℝ A K B) (hl : Wbtw ℝ A L C) :
    d • ∡ K F G = d • ∡ F G L := by
  have kb : Collinear ℝ ({K,B,A} : Set Pt) := by rw [Set.insert_comm]; exact hk.symm.collinear
  have lc : Collinear ℝ ({L,C,A} : Set Pt) := by rw [Set.insert_comm]; exact hl.symm.collinear
  have db : Collinear ℝ ({D,B,C} : Set Pt) := by rw [Set.insert_comm]; exact hd'.wbtw.collinear
  have ec : Collinear ℝ ({E,C,B} : Set Pt) := by rw [Set.insert_comm]; exact he'.symm.wbtw.collinear
  have h₁ : d • ∡ K F D = d • ∡ A F C := by
    rw [Sphere.two_zsmul_oangle_eq hsk hsf hsb hsd hfk hdf.symm hkb.symm hd'.ne_left.symm,
      kb.two_zsmul_oangle_eq_left hkb hab,
      db.two_zsmul_oangle_eq_right hd'.ne_left hd'.left_ne_right.symm]
    exact Sphere.two_zsmul_oangle_eq ha hb hf hc hab.symm hd'.left_ne_right haf.symm hcf.symm
  have h₂ : d • ∡ L G E = d • ∡ A C B := by
    rw [Sphere.two_zsmul_oangle_eq htl htg htc hte hgl heg.symm hlc.symm he'.ne_right.symm,
      lc.two_zsmul_oangle_eq_left hlc hac,
      ec.two_zsmul_oangle_eq_right he'.ne_right hd'.left_ne_right]
  have h₃ := Sphere.two_zsmul_oangle_eq he hg' hd hf' heg.symm hfg.symm hde hdf
  have h₄ : d • ∡ E D F + d • ∡ D F C = d • ∡ B C F := by
    have ec := collinear_triple_of_mem_affineSpan_pair he'.wbtw.mem_affineSpan
      hd'.wbtw.mem_affineSpan (right_mem_affineSpan_pair ℝ B C)
    have db := collinear_triple_of_mem_affineSpan_pair hd'.wbtw.mem_affineSpan
      (right_mem_affineSpan_pair ℝ B C) (left_mem_affineSpan_pair ℝ B C)
    rw [ec.two_zsmul_oangle_eq_left hde.symm hd'.ne_right.symm,
      ← db.two_zsmul_oangle_eq_left hd'.ne_right hd'.left_ne_right,
      ← smul_add, eq_sub_iff_add_eq.mpr
        (oangle_add_oangle_add_oangle_eq_pi hd'.ne_right hdf.symm hcf),
      smul_sub, Real.Angle.two_zsmul_coe_pi, zero_sub, ← smul_neg, ← oangle_rev]
  rw [← oangle_add hfk.symm hdf hfg.symm, smul_add, h₁, oangle_rev L G F,
    ← oangle_add hgl.symm heg hfg, smul_neg, smul_add, h₂, h₃, ← add_eq_zero_iff_eq_neg,
    ← oangle_add hdf hcf hfg.symm, smul_add]
  calc
    _ = (d • ∡ A F C + d • ∡ C F G) +
        (d • ∡ A C B + (d • ∡ E D F + d • ∡ D F C)) := by abel
    _ = 0 := by
      rw [h₄, ← smul_add, ← smul_add, oangle_add haf hcf hfg.symm,
        oangle_add hac hd'.left_ne_right hcf.symm,
        Sphere.two_zsmul_oangle_eq ha hc hg hf hac.symm hcf hag.symm hfg.symm,
        oangle_eq_oangle_of_dist_eq hfg', ← smul_add, oangle_add_oangle_rev, smul_zero]

end

lemma axis [Fact (finrank ℝ V = 2)] {A E F O X : Pt} (hef : E ≠ F)
    (h₁ : dist A E = dist A F) (h₂ : dist O E = dist O F) (h₃ : dist X E = dist X F) :
    Collinear ℝ ({A, O, X} : Set Pt) := by
  by_contra h
  let t : Triangle ℝ Pt := ⟨_, affineIndependent_iff_not_collinear_set.mpr h⟩
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  apply hef
  rw [← AffineSubspace.perpBisector_eq_top]
  apply top_unique
  rw [← t.affineSpan_eq_top Fact.out, affineSpan_le]
  rintro _ ⟨i, rfl⟩
  change t.points i ∈ AffineSubspace.perpBisector E F
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

snip end

problem imo2015_p4 [Fact (finrank ℝ V = 2)] (A B C D E F G K L X : Pt)
    (Ω Γ s t : Sphere Pt) (ha : A ∈ Ω) (hb : B ∈ Ω) (hc : C ∈ Ω) (hf : F ∈ Ω) (hg : G ∈ Ω)
    (hi : Function.Injective ![A,F,B,C,G]) (hΓ : Γ.center = A)
    (hd : D ∈ Γ) (he : E ∈ Γ) (hf' : F ∈ Γ) (hg' : G ∈ Γ)
    (hd' : Sbtw ℝ B D C) (he' : Sbtw ℝ B E C) (hde : D ≠ E)
    (hsb : B ∈ s) (hsd : D ∈ s) (hsf : F ∈ s) (hsk : K ∈ s)
    (htc : C ∈ t) (hte : E ∈ t) (htg : G ∈ t) (htl : L ∈ t)
    (hk : Wbtw ℝ A K B) (hl : Wbtw ℝ A L C) (hkb : K ≠ B) (hlc : L ≠ C)
    (hne : line[ℝ, F, K] ≠ line[ℝ, G, L])
    (hx : X ∈ line[ℝ, F, K]) (hy : X ∈ line[ℝ, G, L]) :
    X ∈ line[ℝ, A, Ω.center] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let : Module.Oriented ℝ V (Fin 2) :=
    ⟨(finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation⟩
  have hab : A ≠ B := hi.ne (by decide : (0 : Fin 5) ≠ 2)
  have hac : A ≠ C := hi.ne (by decide : (0 : Fin 5) ≠ 3)
  have haf : A ≠ F := hi.ne (by decide : (0 : Fin 5) ≠ 1)
  have hag : A ≠ G := hi.ne (by decide : (0 : Fin 5) ≠ 4)
  have hbf : B ≠ F := hi.ne (by decide : (2 : Fin 5) ≠ 1)
  have hcf : C ≠ F := hi.ne (by decide : (3 : Fin 5) ≠ 1)
  have hcg : C ≠ G := hi.ne (by decide : (3 : Fin 5) ≠ 4)
  have hfg : F ≠ G := hi.ne (by decide : (1 : Fin 5) ≠ 4)
  have hfk : F ≠ K := by
    rintro rfl
    exact affineIndependent_iff_not_collinear_set.mp
      (Ω.cospherical.affineIndependent_of_mem_of_ne ha hf hb haf hab hbf.symm) hk.collinear
  have hgl : G ≠ L := by
    rintro rfl
    exact affineIndependent_iff_not_collinear_set.mp
      (Ω.cospherical.affineIndependent_of_mem_of_ne ha hg hc hag hac hcg.symm) hl.collinear
  have diff {U V : Pt} (hu : Sbtw ℝ B U C) (hv : V ∈ Ω) : U ≠ V := by
    rintro rfl
    have h := hu.dist_lt_max_dist Ω.center
    rw [mem_sphere.mp hv, mem_sphere.mp hb, mem_sphere.mp hc, max_self] at h
    exact h.false
  have heq : dist A F = dist A G := by
    rw [← hΓ, dist_comm, mem_sphere.mp hf', dist_comm, mem_sphere.mp hg']
  have e := chase ha hb hc hf hg hd he hf' hg' heq hsb hsd hsf hsk htc hte htg htl
    hab hac haf hag hcf hfg hde (diff hd' hf) (diff he' hg)
    hfk hgl hkb hlc hd' he' hk hl
  have h := axis hfg heq (show dist Ω.center F = dist Ω.center G by
    rw [dist_comm, mem_sphere.mp hf, dist_comm, mem_sphere.mp hg])
    (isosceles hfg hfk hgl hne hx hy e)
  exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
    (Sphere.ne_center_of_mem_of_mem_of_ne ha hb hab)

end Imo2015P4
