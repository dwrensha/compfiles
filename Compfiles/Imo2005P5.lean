/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2005, Problem 5

Let ABCD be a fixed convex quadrilateral with BC = DA and BC not parallel
to DA. Choose E on BC and F on DA so that BE = DF. The diagonals meet
at P, and EF meets BD at Q and AC at R. Prove that the circumcircles
of triangles PQR all pass through a fixed second point.
-/

namespace Imo2005P5

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- A convex quadrilateral with diagonal intersection P. -/
def ConvexAt (A B C D P : Pt) : Prop :=
  Sbtw ℝ A P C ∧ Sbtw ℝ B P D ∧ A ∉ line[ℝ, P, B]

snip begin

-- We use the diagonal coordinates of https://eulersolve.org/imo/2005/5/.

/-- Opposite vertices in coordinates based at the intersection of the diagonals. -/
lemma ratio {A P C : Pt} (h : Sbtw ℝ A P C) :
    ∃ c : ℝ, 0 < c ∧ C -ᵥ P = -c • (A -ᵥ P) := by
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := h.mem_image_Ioo
  refine ⟨(1-t)/t, div_pos (sub_pos.mpr ht') ht, ?_⟩
  rw [AffineMap.right_vsub_lineMap, AffineMap.left_vsub_lineMap, smul_smul,
    neg_mul, div_mul_cancel₀ _ ht.ne', neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev]

lemma coordinates {A B P : Pt} (h : A ∉ line[ℝ, P, B]) (hb : B ≠ P)
    {x y x' y' : ℝ} (he : x • (A -ᵥ P) + y • (B -ᵥ P) =
      x' • (A -ᵥ P) + y' • (B -ᵥ P)) : x = x' ∧ y = y' := by
  have hx : x = x' := by
    by_contra hn
    have hv : (x-x') • (A -ᵥ P) = (y'-y) • (B -ᵥ P) := by
      rw [sub_smul, sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)
    apply h
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(x-x')⁻¹ * (y'-y), ?_⟩
    rw [AffineMap.lineMap_apply, mul_smul, ← hv, inv_smul_smul₀ (sub_ne_zero.mpr hn), vsub_vadd]
  subst x'
  exact ⟨rfl, smul_left_injective ℝ (vsub_ne_zero.mpr hb) (add_left_cancel he)⟩

/-- Circle equation based at P. -/
lemma chord {O X P : Pt} : dist X O = dist P O ↔
    2 * ⟪O -ᵥ P, X -ᵥ P⟫ = ‖X -ᵥ P‖ ^ 2 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm_vsub V, dist_comm P O,
    dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right X O P, norm_sub_sq_real, real_inner_comm]
  constructor <;> intro h <;> linarith

lemma projection {O X P : Pt} {a : V} {q : ℝ} (h : dist X O = dist P O)
    (hne : X ≠ P) (hx : X -ᵥ P = q • a) : 2 * ⟪O -ᵥ P, a⟫ = q * ‖a‖ ^ 2 := by
  have hq : q ≠ 0 := fun e ↦ vsub_ne_zero.mpr hne (by rw [hx, e, zero_smul])
  rw [chord, hx, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  apply mul_left_cancel₀ hq
  linear_combination h

snip end

problem imo2005_p5 [Fact (finrank ℝ V = 2)] (A B C D P : Pt) (hp : ConvexAt A B C D P)
    (hlen : dist B C = dist D A) (hpar : ¬ line[ℝ, B, C] ∥ line[ℝ, D, A]) :
    ∃ X : Pt, X ≠ P ∧ ∀ E F Q R : Pt, Wbtw ℝ B E C → Wbtw ℝ D F A →
      dist B E = dist D F → E ≠ F → Q ∈ line[ℝ, B, D] ⊓ line[ℝ, E, F] →
      R ∈ line[ℝ, A, C] ⊓ line[ℝ, E, F] →
      ∀ ht : AffineIndependent ℝ ![P, Q, R], X ∈ (⟨_, ht⟩ : Triangle ℝ Pt).circumsphere := by
  obtain ⟨hac, hbd, hab⟩ := hp
  have hbc : B ≠ C := by
    rintro rfl
    exact hab (by rw [Set.pair_comm, affineSpan_pair_eq_of_right_mem_of_ne
      hac.symm.wbtw.mem_affineSpan hac.ne_right]; exact right_mem_affineSpan_pair _ _ _)
  obtain ⟨c, hc, hC⟩ := ratio hac
  obtain ⟨d, hd, hD⟩ := ratio hbd
  let a := A -ᵥ P
  let b := B -ᵥ P
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hac.ne_left.symm)
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hbd.ne_left.symm)
  have hΔ : 1-c*d ≠ 0 := by
    intro h
    apply hpar
    rw [AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul]
    refine ⟨Units.mk0 (-c) (neg_ne_zero.mpr hc.ne'), ?_⟩
    change -c • (A -ᵥ D) = C -ᵥ B
    rw [← vsub_sub_vsub_cancel_right A D P, ← vsub_sub_vsub_cancel_right C B P,
      hC, hD, smul_sub, smul_smul, neg_mul_neg, (sub_eq_zero.mp h).symm, one_smul]
  let v := ((1+d) / ‖a‖^2) • a + ((1+c) / ‖b‖^2) • b
  have hv : v ≠ 0 := by
    intro h
    have he := coordinates hab hbd.ne_left.symm
      (x' := 0) (y' := 0) (x := (1+d)/‖a‖^2) (y := (1+c)/‖b‖^2)
      (by rw [zero_smul, zero_smul, add_zero]; exact h)
    exact (show 0 < (1+d)/‖a‖^2 by positivity).ne' he.1
  let k := (1-c*d) / ‖v‖^2
  have hk : k ≠ 0 := div_ne_zero hΔ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  refine ⟨k • v +ᵥ P, ?_, ?_⟩
  · exact vsub_ne_zero.mp (by rw [vadd_vsub]; exact smul_ne_zero hk hv)
  rintro E F Q R ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ he _ hq hr ht'
  rw [dist_left_lineMap, dist_left_lineMap, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg hs.1, ← hlen] at he
  have hts := mul_right_cancel₀ (dist_ne_zero.mpr hbc) he
  subst s
  -- E and F divide their respective sides in the same fraction t.
  have ef {Y : Pt} (h : Y ∈ line[ℝ, AffineMap.lineMap B C t, AffineMap.lineMap D A t]) :
      ∃ u : ℝ, Y -ᵥ P = (t*((1+c)*u-c)) • a + ((1-t)*(1-(1+d)*u)) • b := by
    obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    refine ⟨u, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right _ _ P,
      AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right C B P, ← vsub_sub_vsub_cancel_right A D P, hC, hD]
    unfold a b
    module
  obtain ⟨u, hu⟩ := ef hq.2
  obtain ⟨w, hw⟩ := ef hr.2
  have axis {Y U W : Pt} (h : Sbtw ℝ U P W) (hy : Y ∈ line[ℝ, U, W]) :
      ∃ z : ℝ, Y -ᵥ P = z • (U -ᵥ P) := by
    rw [← affineSpan_pair_eq_of_right_mem_of_ne h.wbtw.mem_affineSpan h.ne_left,
      Set.pair_comm] at hy
    obtain ⟨z, hz⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    exact ⟨z, by rw [← hz, AffineMap.lineMap_vsub_left]⟩
  obtain ⟨q, eq⟩ := axis hbd hq.1
  obtain ⟨r, er⟩ := axis hac hr.1
  have hQ : Q ≠ P := ht'.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hR : R ≠ P := ht'.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  rw [eq] at hu
  rw [er] at hw
  obtain ⟨h₁, h₂⟩ := coordinates hab hbd.ne_left.symm (x := 0) (y := q)
    (x' := t*((1+c)*u-c)) (y' := (1-t)*(1-(1+d)*u)) (by rw [zero_smul, zero_add]; exact hu)
  obtain ⟨h₃, h₄⟩ := coordinates hab hbd.ne_left.symm (x := r) (y := 0)
    (x' := t*((1+c)*w-c)) (y' := (1-t)*(1-(1+d)*w)) (by rw [zero_smul, add_zero]; exact hw)
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_mul] at h₃
    exact vsub_ne_zero.mpr hR (by rw [er, h₃, zero_smul])
  have ht1 : 1-t ≠ 0 := by
    intro h
    rw [h, zero_mul] at h₂
    exact vsub_ne_zero.mpr hQ (by rw [eq, h₂, zero_smul])
  have hu' := (mul_eq_zero.mp h₁.symm).resolve_left ht0
  have hw' := (mul_eq_zero.mp h₄.symm).resolve_left ht1
  -- This affine relation on the intercepts fixes one projection of every center.
  have rel : (1+c)*q + (1+d)*r = 1-c*d := by
    linear_combination (1+c)*h₂ + (1+d)*h₃ - (1-t)*(1+d)*hu' - t*(1+c)*hw'
  let T : Triangle ℝ Pt := ⟨_, ht'⟩
  have center : 2 * ⟪T.circumcenter -ᵥ P, v⟫ = 1-c*d := by
    have pq : 2 * ⟪T.circumcenter -ᵥ P, b⟫ = q * ‖b‖^2 :=
      projection ((mem_sphere.mp (T.mem_circumsphere 1)).trans
        (mem_sphere.mp (T.mem_circumsphere 0)).symm) hQ eq
    have pr : 2 * ⟪T.circumcenter -ᵥ P, a⟫ = r * ‖a‖^2 :=
      projection ((mem_sphere.mp (T.mem_circumsphere 2)).trans
        (mem_sphere.mp (T.mem_circumsphere 0)).symm) hR er
    unfold v
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      mul_add, ← mul_left_comm, pr, mul_left_comm 2, pq]
    field_simp
    linarith
  apply mem_sphere.mpr
  refine Eq.trans ?_ (mem_sphere.mp (T.mem_circumsphere 0))
  change dist _ T.circumcenter = dist P T.circumcenter
  rw [chord, vadd_vsub, real_inner_smul_right, mul_left_comm, center, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, sq k, mul_assoc]
  rw [show k * ‖v‖ ^ 2 = 1-c*d from div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]

end Imo2005P5
