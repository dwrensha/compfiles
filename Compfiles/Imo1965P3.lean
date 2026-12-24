/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1965, Problem 3

A plane parallel to opposite edges AB and CD cuts a tetrahedron.
Its distances to AB and CD are in ratio k. Find the ratio of the volumes
of the pieces containing AB and CD, respectively.
-/

namespace Imo1965P3

open MeasureTheory Set
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable determine answer (k : ℝ) : ℝ := k^2 * (k+3)/(3*k+1)

snip begin

-- Use x = λ_C + λ_D, y = λ_D, z = λ_B in barycentric coordinates.
-- A section at height x is the rectangle [0,x] × [0,1-x].
private abbrev Box := ℝ × ℝ × ℝ

private def slab (a b : ℝ) : Set Box :=
  {p | p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Icc 0 (1-p.1)}

private lemma meas (a b : ℝ) : MeasurableSet (slab a b) := by
  simp only [slab, mem_Icc, ofPred_and]
  measurability

private lemma vol (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume (slab a b) = ENNReal.ofReal ((b^2-a^2)/2 - (b^3-a^3)/3) := by
  let g (x : ℝ) := x*(1-x)
  have h (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ g x :=
    mul_nonneg (ha.trans hx.1) (sub_nonneg.mpr (hx.2.trans hb))
  have int : (∫ x in Icc a b, g x) = (b^2-a^2)/2 - (b^3-a^3)/3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      show g = (fun x : ℝ ↦ x - x^2) by ext; unfold g; ring,
      intervalIntegral.integral_sub
        ((show Continuous (fun x : ℝ ↦ x) from continuous_id).intervalIntegrable _ _)
        (intervalIntegral.intervalIntegrable_pow _), integral_id, integral_pow]
    norm_num
  have c : Continuous g := by unfold g; fun_prop
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_apply (meas a b), ← int,
    ofReal_integral_eq_lintegral_ofReal (c.integrableOn_Icc) ((ae_restrict_iff'
      measurableSet_Icc).mpr (Filter.Eventually.of_forall h)),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc a b
  · have eq : Prod.mk x ⁻¹' slab a b = Icc 0 x ×ˢ Icc 0 (1-x) := by
      ext; simp only [slab, mem_preimage, mem_ofPred_eq,hx, true_and, mem_prod]
    rw [eq, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, sub_zero, sub_zero, indicator_of_mem hx, ENNReal.ofReal_mul (ha.trans hx.1)]
  · have eq : Prod.mk x ⁻¹' slab a b = ∅ := by
      ext; simp only [slab, mem_preimage, mem_ofPred_eq, hx, false_and, notMem_empty]
    rw [eq, measure_empty, indicator_of_notMem hx]

variable (T : AffineBasis (Fin 4) ℝ Space)

private noncomputable def coord : Space →ᵃ[ℝ] Box :=
  (T.coord 2 + T.coord 3).prod ((T.coord 3).prod (T.coord 1))

private lemma onto : Function.Surjective (coord T) := by
  rintro ⟨x,y,z⟩
  let w : Fin 4 → ℝ := ![1-x-z,z,x-y,y]
  have hw : ∑ i, w i = 1 := by simp [Fin.sum_univ_succ, w]; ring
  refine ⟨Finset.univ.affineCombination ℝ T w, ?_⟩
  have eq (i : Fin 4) := T.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  simp [coord, AffineMap.prod_apply, eq, w]

private lemma scale :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ a b, volume ((coord T) ⁻¹' slab a b) = c * volume (slab a b) := by
  let F := coord T
  have surj : Function.Surjective F.linear := by
    intro p
    obtain ⟨v,h⟩ := onto T (p + F 0)
    change F v = p + F 0 at h
    exact ⟨v, add_right_cancel ((congrFun F.decomp v).symm.trans h)⟩
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure Box).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨c,hc,e⟩ := F.linear.exists_map_addHaar_eq_smul_addHaar volume volume surj
  refine ⟨c,hc,fun a b ↦ ?_⟩
  rw [← Measure.map_apply F.continuous_of_finiteDimensional.measurable (meas a b)]
  have eq : ⇑F = (· + F 0) ∘ F.linear := F.decomp
  rw [eq, ← Measure.map_map (by fun_prop) F.linear.continuous_of_finiteDimensional.measurable,
    e, Measure.map_smul, Measure.IsAddRightInvariant.map_add_right_eq_self,
    smul_apply, smul_eq_mul]
  fun_prop

private lemma full (P : Space) :
    P ∈ convexHull ℝ (range T) ↔ coord T P ∈ slab 0 1 := by
  have e := T.sum_coord_apply_eq_one P
  rw [Fin.sum_univ_four] at e
  rw [T.convexHull_eq_nonneg_coord]
  change (∀ i, 0 ≤ T.coord i P) ↔
    ((0 ≤ T.coord 2 P + T.coord 3 P ∧ T.coord 2 P + T.coord 3 P ≤ 1) ∧
      (0 ≤ T.coord 3 P ∧ T.coord 3 P ≤ T.coord 2 P + T.coord 3 P) ∧
      (0 ≤ T.coord 1 P ∧ T.coord 1 P ≤ 1-(T.coord 2 P + T.coord 3 P)))
  constructor
  · intro h; have := h 0; have := h 1; have := h 2; have := h 3
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · rintro ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ i
    fin_cases i <;> norm_num <;> linarith

private lemma level (d : Space →ᵃ[ℝ] ℝ) (k : ℝ)
    (hA : d (T 0) = -k) (hB : d (T 1) = -k) (hC : d (T 2) = 1) (hD : d (T 3) = 1)
    (P : Space) : d P = (coord T P).1 * (k+1) - k := by
  have e := T.sum_coord_apply_eq_one P
  have a := Finset.map_affineCombination Finset.univ T _ e d
  rw [T.affineCombination_coord_eq_self, Finset.affineCombination_eq_linear_combination
    _ _ _ e, Fin.sum_univ_four] at a
  simp only [Function.comp_apply, smul_eq_mul, hA, hB, hC, hD] at a
  rw [Fin.sum_univ_four] at e
  change d P = (T.coord 2 P + T.coord 3 P)*(k+1)-k
  rw [a]
  linear_combination -k * e

snip end

/-- Number the vertices A, B, C, D. The cutting plane is d = 0, where d
is signed distance scaled so that CD has level one. Equal levels at the
ends of each edge express parallelism. -/
problem imo1965_p3 (T : AffineBasis (Fin 4) ℝ Space) (d : Space →ᵃ[ℝ] ℝ) (k : ℝ)
    (hk : 0 < k) (hA : d (T 0) = -k) (hB : d (T 1) = -k)
    (hC : d (T 2) = 1) (hD : d (T 3) = 1) :
    volume.real {P ∈ convexHull ℝ (range T) | d P ≤ 0} /
      volume.real {P ∈ convexHull ℝ (range T) | 0 ≤ d P} = answer k := by
  let t := k/(k+1)
  have pos : 0 < k+1 := by positivity
  have ht : 0 < t := by unfold t; positivity
  have lt : t < 1 := (div_lt_one pos).mpr (by linarith)
  have low : {P ∈ convexHull ℝ (range T) | d P ≤ 0} = (coord T) ⁻¹' slab 0 t := by
    ext P
    rw [mem_ofPred_eq, full, level T d k hA hB hC hD, sub_nonpos, ← le_div_iff₀ pos]
    simp only [slab, mem_preimage, mem_ofPred_eq, mem_Icc, t]
    grind
  have high : {P ∈ convexHull ℝ (range T) | 0 ≤ d P} = (coord T) ⁻¹' slab t 1 := by
    ext P
    rw [mem_ofPred_eq, full, level T d k hA hB hC hD, sub_nonneg, ← div_le_iff₀ pos]
    simp only [slab, mem_preimage, mem_ofPred_eq, mem_Icc, t]
    grind
  obtain ⟨c,hc,scale⟩ := scale T
  have fin : c ≠ ∞ := by
    have e := scale 0 1
    rw [show (coord T) ⁻¹' slab 0 1 = convexHull ℝ (range T) from
      Set.ext (fun P ↦ (full T P).symm), vol 0 1 le_rfl zero_le_one le_rfl] at e
    intro eq
    rw [eq, ENNReal.top_mul (by norm_num)] at e
    exact ((finite_range T).isCompact_convexHull ℝ).measure_lt_top.ne e
  have cp := ENNReal.toReal_pos hc.ne' fin
  rw [low, high, Measure.real_def, Measure.real_def, scale, scale, vol 0 t le_rfl ht.le lt.le,
    vol t 1 ht.le lt.le le_rfl, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_left _ _ cp.ne']
  have e : (t^2 - 0^2)/2 - (t^3 - 0^3)/3 = k^2*(k+3)/(6*(k+1)^3) := by
    unfold t; field_simp; ring
  have e' : (1^2 - t^2)/2 - (1^3 - t^3)/3 = (3*k+1)/(6*(k+1)^3) := by
    unfold t; field_simp; ring
  rw [e,e',ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    div_div_div_cancel_right₀ (by positivity), answer]

end Imo1965P3
