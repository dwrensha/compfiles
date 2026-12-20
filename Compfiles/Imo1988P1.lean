/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Sphere.SecondInter
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1988, Problem 1

Two concentric circles have radii R > r. Fix P on the smaller circle
and vary B on the larger one. The line BP meets the larger circle again
at C. The perpendicular to BP at P meets the smaller circle again at A,
where A = P in the tangent case. Find
(i) all values of BC² + CA² + AB² and
(ii) the locus of the midpoint of BC.
-/

namespace Imo1988P1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry
open scoped Real

noncomputable section

determine values : ℝ → ℝ → Set ℝ := fun R r => {6 * R ^ 2 + 2 * r ^ 2}

determine locus {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (O p : P) : Set P :=
  (Sphere.ofDiameter p O : Set P)

variable [Fact (Module.finrank ℝ V = 2)]

snip begin

open scoped RealInnerProductSpace

omit [Fact (Module.finrank ℝ V = 2)] in
/-- The midpoint of BC is the foot of the perpendicular from O to BP.
Here we compute its displacement from P by projecting OP onto BP. -/
lemma foot (s : Sphere P) (p B : P) (hne : B ≠ p) :
    midpoint ℝ B (s.secondInter B (B -ᵥ p)) -ᵥ p =
      (-⟪B -ᵥ p, p -ᵥ s.center⟫ / ⟪B -ᵥ p, B -ᵥ p⟫) • (B -ᵥ p) := by
  have hn : ⟪B -ᵥ p, B -ᵥ p⟫ ≠ 0 := inner_self_ne_zero.mpr (vsub_ne_zero.mpr hne)
  rw [midpoint_vsub, Sphere.secondInter, vadd_vsub_assoc,
    ← vsub_add_vsub_cancel B p s.center, inner_add_right, smul_add, smul_smul,
    ← add_assoc, ← add_smul, ← add_smul, invOf_eq_inv]
  congr 1
  field_simp
  ring

omit [Fact (Module.finrank ℝ V = 2)] in
lemma perpendicular (s : Sphere P) (p B : P) (hne : B ≠ p) :
    let M := midpoint ℝ B (s.secondInter B (B -ᵥ p))
    ⟪M -ᵥ p, M -ᵥ s.center⟫ = 0 := by
  intro M
  rw [← vsub_add_vsub_cancel M p s.center]
  unfold M
  rw [foot s p B hne, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    div_mul_cancel₀ _ (inner_self_ne_zero.mpr (vsub_ne_zero.mpr hne)), neg_add_cancel, mul_zero]

/-- Resolve OP along BP and its perpendicular. The second intersection
on the smaller circle then satisfies PA = -2 OM as vectors. -/
lemma displacement (o : Orientation ℝ V (Fin 2)) (O p B : P) (R r : ℝ) (hne : B ≠ p) :
    let v := B -ᵥ p
    let M := midpoint ℝ B ((⟨O, R⟩ : Sphere P).secondInter B v)
    let A := (⟨O, r⟩ : Sphere P).secondInter p (o.rightAngleRotation v)
    A -ᵥ p = (-2 : ℝ) • (M -ᵥ O) := by
  intro v M A
  have hn : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr (vsub_ne_zero.mpr hne)
  have hm : M -ᵥ p = (-⟪v, p -ᵥ O⟫ / ⟪v, v⟫) • v := foot _ p B hne
  rw [← vsub_add_vsub_cancel M p O, hm]
  unfold A
  rw [Sphere.secondInter, vadd_vsub, o.inner_comp_rightAngleRotation]
  apply ext_inner_right ℝ
  intro x
  simp only [real_inner_smul_left, inner_add_left, o.inner_rightAngleRotation_left]
  have h := o.inner_mul_inner_add_areaForm_mul_areaForm v (p -ᵥ O) x
  rw [← real_inner_self_eq_norm_sq] at h
  field_simp
  linear_combination -h

lemma sum_sq (o : Orientation ℝ V (Fin 2)) (O p B : P) (R r : ℝ)
    (hp : dist p O = r) (hb : dist B O = R) (hne : B ≠ p) :
    let v := B -ᵥ p
    let C := (⟨O, R⟩ : Sphere P).secondInter B v
    let A := (⟨O, r⟩ : Sphere P).secondInter p (o.rightAngleRotation v)
    dist B C ^ 2 + dist C A ^ 2 + dist A B ^ 2 = 6 * R ^ 2 + 2 * r ^ 2 := by
  intro v C A
  let M := midpoint ℝ B C
  have hc : dist C O = R := ((⟨O, R⟩ : Sphere P).secondInter_dist B v).trans hb
  have hperp : ⟪M -ᵥ p, M -ᵥ O⟫ = 0 := perpendicular ⟨O, R⟩ p B hne
  have hpm : ⟪p -ᵥ O, M -ᵥ O⟫ = ‖M -ᵥ O‖ ^ 2 := by
    rw [← vsub_sub_vsub_cancel_right M p O, inner_sub_left, real_inner_self_eq_norm_sq] at hperp
    linarith
  have ham : dist A M ^ 2 = r ^ 2 + 3 * dist O M ^ 2 := by
    have hap : A -ᵥ p = (-2 : ℝ) • (M -ᵥ O) := displacement o O p B R r hne
    have he : A -ᵥ M = (p -ᵥ O) - (3 : ℝ) • (M -ᵥ O) := by
      rw [← vsub_add_vsub_cancel A p M, hap, ← vsub_sub_vsub_cancel_right p M O]
      module
    rw [dist_eq_norm_vsub V, he, norm_sub_sq_real, real_inner_smul_right, hpm,
      norm_smul, ← hp, dist_eq_norm_vsub V, dist_comm O M, dist_eq_norm_vsub V]
    norm_num
    ring
  have h₁ := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq A B C
  have h₂ := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq O B C
  rw [dist_comm O B, dist_comm O C, hb, hc] at h₂
  rw [dist_comm C A]
  unfold M at ham
  linarith

omit [Fact (Module.finrank ℝ V = 2)] in
/-- Every line through an interior point meets the circle. -/
lemma hit (p O : P) {R : ℝ} (hp : dist p O < R) (v : V) (hv : v ≠ 0) :
    ∃ B : P, dist B O = R ∧ ∃ t : ℝ, B -ᵥ p = t • v := by
  let t := (R + dist p O) / ‖v‖
  have hR := dist_nonneg.trans_lt hp
  have ht : 0 ≤ t := by unfold t; positivity
  let f (x : ℝ) := dist (x • v +ᵥ p) O
  have hf : R ≤ f t := by
    have h := dist_triangle (t • v +ᵥ p) O p
    rw [dist_vadd_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      show t * ‖v‖ = R + dist p O from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv),
      dist_comm O p] at h
    unfold f
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc ht (f := f) (by unfold f; fun_prop)
    (show R ∈ Set.Icc _ _ from ⟨by simpa [f] using hp.le, hf⟩)
  exact ⟨x • v +ᵥ p, hx, x, vadd_vsub _ _⟩

omit [Fact (Module.finrank ℝ V = 2)] in
lemma locus_iff (O p M : P) : M ∈ locus O p ↔ ⟪M -ᵥ p, M -ᵥ O⟫ = 0 := by
  change M ∈ Sphere.ofDiameter p O ↔ _
  rw [← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    ← neg_vsub_eq_vsub_rev M p, ← neg_vsub_eq_vsub_rev M O, inner_neg_left,
    inner_neg_right, neg_neg]

/-- For M on the circle of diameter OP, use line PM. At M = P use
the perpendicular to OP through P. -/
lemma attain (o : Orientation ℝ V (Fin 2)) (O p M : P) {R : ℝ}
    (hp : 0 < dist p O) (hlt : dist p O < R) (hm : M ∈ locus O p) :
    ∃ B : P, dist B O = R ∧
      midpoint ℝ B ((⟨O, R⟩ : Sphere P).secondInter B (B -ᵥ p)) = M := by
  have hv : ∃ v : V, v ≠ 0 ∧ ⟪v, M -ᵥ O⟫ = 0 ∧ ∃ k : ℝ, M -ᵥ p = k • v := by
    by_cases he : M = p
    · subst M
      refine ⟨o.rightAngleRotation (p -ᵥ O), ?_, o.inner_rightAngleRotation_self _, 0, by simp⟩
      exact (map_ne_zero_iff _ o.rightAngleRotation.injective).mpr
        (vsub_ne_zero.mpr (dist_pos.mp hp))
    exact ⟨M -ᵥ p, vsub_ne_zero.mpr he, (locus_iff O p M).mp hm, 1, by simp⟩
  obtain ⟨v, hv, hperp, k, hk⟩ := hv
  obtain ⟨B, hb, t, ht⟩ := hit p O hlt v hv
  have hne : B ≠ p := by rintro rfl; exact hlt.ne hb
  have ht' : t ≠ 0 := by
    rintro rfl
    exact vsub_ne_zero.mpr hne (by rw [ht, zero_smul])
  refine ⟨B, hb, vsub_left_injective p ?_⟩
  dsimp only
  rw [foot _ _ _ hne, ht, hk]
  rw [← vsub_add_vsub_cancel M p O, hk, inner_add_right, real_inner_smul_right] at hperp
  have hn : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.mpr hv
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 1
  field_simp
  linarith

snip end

problem imo1988_p1 (o : Orientation ℝ V (Fin 2)) (O p : P) (R r : ℝ)
    (hr : 0 < r) (hlt : r < R) (hp : dist p O = r) :
    let outer : Sphere P := ⟨O, R⟩
    let innerCircle : Sphere P := ⟨O, r⟩
    let C := fun B => outer.secondInter B (B -ᵥ p)
    let A := fun B => innerCircle.secondInter p (o.rightAngleRotation (B -ᵥ p))
    {x : ℝ | ∃ B ∈ outer, dist B (C B) ^ 2 + dist (C B) (A B) ^ 2 +
      dist (A B) B ^ 2 = x} = values R r ∧
    {M : P | ∃ B ∈ outer, midpoint ℝ B (C B) = M} = locus O p := by
  intro outer innerCircle C A
  have hne (B : P) (hb : B ∈ outer) : B ≠ p := by
    rintro rfl
    exact hlt.ne (hp.symm.trans (mem_sphere.mp hb))
  constructor
  · ext x
    constructor
    · rintro ⟨B, hb, rfl⟩
      exact sum_sq o O p B R r hp (mem_sphere.mp hb) (hne B hb)
    · rintro (rfl : x = 6 * R ^ 2 + 2 * r ^ 2)
      obtain ⟨B, hb, -⟩ := hit p O (hp.trans_lt hlt) (p -ᵥ O)
        (vsub_ne_zero.mpr (dist_pos.mp (hr.trans_eq hp.symm)))
      exact ⟨B, mem_sphere.mpr hb, sum_sq o O p B R r hp hb (hne B (mem_sphere.mpr hb))⟩
  · ext M
    rw [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, hb, rfl⟩
      exact (locus_iff _ _ _).mpr (perpendicular outer p B (hne B hb))
    · exact attain o O p M (hr.trans_eq hp.symm) (hp.trans_lt hlt)

end

end Imo1988P1
