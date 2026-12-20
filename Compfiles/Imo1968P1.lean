/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.MetricSpace.Congruence
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1968, Problem 1

Prove that there is one and only one triangle whose side lengths are
consecutive integers, and one of whose angles is twice as large as another.
-/

namespace Imo1968P1

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

open EuclideanGeometry Real

/-- Label the vertices so that the angle at A is twice the angle at B.
The order of the side lengths is unspecified. -/
def Qualifies (T : Affine.Triangle ℝ P) : Prop :=
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  ∠ B A C = 2 * ∠ C B A ∧
    ∃ n : ℕ, [dist B C, dist C A, dist A B].Perm [↑n, ↑n + 1, ↑n + 2]

snip begin

/-- The sine rule gives a = 2b cos B. The cosine rule then gives
(b - c) (a² - b(b + c)) = 0. -/
lemma double_angle {A B C : P} (hn : ¬Collinear ℝ {B,A,C})
    (h : ∠ B A C = 2 * ∠ C B A) (hne : dist C A ≠ dist A B) :
    dist B C ^ 2 = dist C A * (dist C A + dist A B) := by
  have hs := law_sin B A C
  rw [h, sin_two_mul, dist_comm A C, dist_comm C B] at hs
  have hn' : ¬Collinear ℝ {C,B,A} := by
    rwa [show ({C,B,A} : Set P) = {B,A,C} by ext; simp; tauto]
  have he : dist B C = 2 * dist C A * cos (∠ C B A) := by
    apply mul_left_cancel₀ (sin_ne_zero_of_not_collinear hn')
    linarith
  have hc := law_cos C B A
  rw [dist_comm C B] at hc
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination -dist A B * dist B C * he - dist C A * hc

lemma lengths {a b c : ℝ} {n : ℕ}
    (hp : [a,b,c].Perm [↑n, ↑n + 1, ↑n + 2])
    (ht : a < b + c) (hu : b < c + a) (hv : c < a + b)
    (he : a^2 = b * (b+c)) : a = 6 ∧ b = 4 ∧ c = 5 := by
  have ha := hp.mem_iff.mp (show a ∈ [a,b,c] by simp)
  have hb := hp.mem_iff.mp (show b ∈ [a,b,c] by simp)
  have hc := hp.mem_iff.mp (show c ∈ [a,b,c] by simp)
  have hsum := hp.sum_eq
  have hm := hp.mem_iff.mpr (show (n : ℝ) + 2 ∈ [↑n, ↑n + 1, ↑n + 2] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.sum_cons, List.sum_nil,
    add_zero] at ha hb hc hm hsum
  have h₁ : 1 < (n : ℝ) := by rcases hm with e|e|e <;> linarith
  have h₂ : (n : ℝ) ≤ 2 ∨ 3 ≤ (n : ℝ) := by exact_mod_cast (show n ≤ 2 ∨ 3 ≤ n by omega)
  have hba : b < a := by nlinarith
  have cases : (a = n+1 ∧ b = n ∧ c = n+2) ∨ (a = n+2 ∧ b = n ∧ c = n+1) ∨
      (a = n+2 ∧ b = n+1 ∧ c = n) := by grind
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · nlinarith
  · have : (n : ℝ) = 4 := by nlinarith
    norm_num [this]
  · rcases h₂ with h₂ | h₂ <;> nlinarith

lemma unique_lengths (T : Affine.Triangle ℝ P) (h : Qualifies T) :
    dist (T.points 1) (T.points 2) = 6 ∧ dist (T.points 2) (T.points 0) = 4 ∧
    dist (T.points 0) (T.points 1) = 5 := by
  let A := T.points 0
  let B := T.points 1
  let C := T.points 2
  obtain ⟨hangle,n,hp⟩ := h
  have hn : ¬Collinear ℝ {A,B,C} := (affineIndependent_iff_not_collinear_of_ne
    (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2) (by decide : (1:Fin 3) ≠ 2)).mp
    T.independent
  have h₁ : ¬Collinear ℝ {B,A,C} := by
    rwa [show ({B,A,C} : Set P) = {A,B,C} by ext; simp; tauto]
  have h₂ : ¬Collinear ℝ {C,B,A} := by
    rwa [show ({C,B,A} : Set P) = {A,B,C} by ext; simp; tauto]
  have h₃ : ¬Collinear ℝ {A,C,B} := by
    rwa [show ({A,C,B} : Set P) = {A,B,C} by ext; simp; tauto]
  have hne : dist C A ≠ dist A B := by
    have hd := hp.nodup_iff.mpr (by simp)
    simp at hd
    exact hd.2
  apply lengths hp _ _ _ (double_angle h₁ hangle hne)
  · change dist B C < dist C A + dist A B
    rw [add_comm, dist_comm A B, dist_comm C A, dist_lt_dist_add_dist_iff]
    exact fun h' => h₁ h'.collinear
  · change dist C A < dist A B + dist B C
    rw [add_comm, dist_comm B C, dist_comm A B, dist_lt_dist_add_dist_iff]
    exact fun h' => h₂ h'.collinear
  · change dist A B < dist B C + dist C A
    rw [add_comm, dist_comm C A, dist_comm B C, dist_lt_dist_add_dist_iff]
    exact fun h' => h₃ h'.collinear

lemma exists_triangle [hV : Fact (Module.finrank ℝ V = 2)] :
    ∃ T : Affine.Triangle ℝ P, Qualifies T := by
  have hdim : 1 < Module.finrank ℝ V := by rw [hV.out]; decide
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
  have : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨u,hu⟩ := exists_norm_eq V (show (0 : ℝ) ≤ 1 by norm_num)
  have d (r : ℝ) : dist ((5:ℝ) • u) (r • u) = |5-r| := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu, Real.norm_eq_abs, mul_one]
  have h₁ : (4:ℝ) • u ∈ Metric.sphere (0:V) 4 := by norm_num [norm_smul,hu]
  have h₂ : (-4:ℝ) • u ∈ Metric.sphere (0:V) 4 := by norm_num [norm_smul,hu]
  obtain ⟨v,hv,h₃⟩ := (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hdim)
    0 4).intermediate_value h₁ h₂ (f := dist ((5:ℝ) • u)) (by fun_prop)
    (show (6:ℝ) ∈ Set.Icc _ _ by rw [d,d]; norm_num)
  obtain ⟨A⟩ := (inferInstance : Nonempty P)
  let B := (5:ℝ) • u +ᵥ A
  let C := v +ᵥ A
  have ha : dist B C = 6 := by rw [dist_vadd_cancel_right, h₃]
  have hb : dist C A = 4 := by simpa [C] using hv
  have hc : dist A B = 5 := by norm_num [B,norm_smul,hu]
  have hi : AffineIndependent ℝ ![A,B,C] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro h
    rcases h.wbtw_or_wbtw_or_wbtw with h'|h'|h' <;>
      linarith [h'.dist_add_dist,dist_comm A B,dist_comm B C,dist_comm C A]
  refine ⟨⟨![A,B,C],hi⟩, ?_, 4, ?_⟩
  · change ∠ B A C = 2 * ∠ C B A
    have h₄ := law_cos B A C
    have h₅ := law_cos C B A
    rw [ha, hb, dist_comm B A, hc] at h₄
    rw [hb, hc, dist_comm C B, ha] at h₅
    have hlt : ∠ C B A < π/2 := by
      apply (strictAntiOn_cos.lt_iff_gt (a := π/2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨angle_nonneg C B A, angle_le_pi ..⟩).mp
      rw [cos_pi_div_two]; linarith
    apply injOn_cos ⟨angle_nonneg ..,angle_le_pi ..⟩
      ⟨mul_nonneg (by norm_num) (angle_nonneg ..), by linarith⟩
    rw [cos_two_mul, show cos (∠ C B A) = 3/4 by linarith]
    linarith
  · change [dist B C, dist C A, dist A B].Perm _
    norm_num [ha,hb,hc]
    exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))

snip end

problem imo1968_p1 [Fact (Module.finrank ℝ V = 2)] :
    ∃ T : Affine.Triangle ℝ P, Qualifies T ∧
      ∀ T' : Affine.Triangle ℝ P, Qualifies T' → Congruent T.points T'.points := by
  obtain ⟨T,h⟩ := exists_triangle (P := P)
  refine ⟨T,h,fun T' h' => congruent_iff_dist_eq.mpr ?_⟩
  obtain ⟨ha,hb,hc⟩ := unique_lengths T h
  obtain ⟨ha',hb',hc'⟩ := unique_lengths T' h'
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind [dist_comm]

end Imo1968P1
