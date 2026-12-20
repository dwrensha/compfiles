/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1978, Problem 2

Let P lie inside a sphere. Three mutually perpendicular rays from P meet
the sphere at U, V and W. Find the locus of the vertex Q opposite P in
the parallelepiped with edges PU, PV and PW, as the three rays vary.
-/

namespace Imo1978P2

open EuclideanGeometry
open scoped Real

noncomputable section

determine locus {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (s : Sphere P) (p : P) : Set P :=
  Metric.sphere s.center √(3 * s.radius ^ 2 - 2 * dist p s.center ^ 2)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

snip begin

open scoped RealInnerProductSpace

/-- Vary the projection of a onto a line in K. Its inner product with z
varies continuously from zero (a perpendicular line) to ⟪a,z⟫ (the line
through a). The projection and the remainder are orthogonal. -/
lemma split [FiniteDimensional ℝ V] (K : Submodule ℝ V) (hd : 1 < Module.finrank ℝ K)
    (a z : V) (ha : a ∈ K) {k : ℝ} (hk : 0 < k) (hlt : k < ⟪a, z⟫) :
    ∃ u ∈ K, ∃ v ∈ K, a = u + v ∧ ⟪u, v⟫ = 0 ∧ ⟪u, z⟫ = k := by
  have hne : a ≠ 0 := by
    rintro rfl
    simp at hlt
    linarith
  let b : K := ⟨a, ha⟩
  have hb : b ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hdim := (ℝ ∙ b).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hb] at hdim
  have : Nontrivial (ℝ ∙ b)ᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (ℝ ∙ b)ᗮ (show (0 : ℝ) ≤ 1 by norm_num)
  let f : K → ℝ := fun e => ⟪a, (e : V)⟫ * ⟪(e : V), z⟫
  have h₀ : (e₀ : K) ∈ Metric.sphere (0 : K) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact he₀
  have h₁ : ‖a‖⁻¹ • b ∈ Metric.sphere (0 : K) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), show ‖b‖ = ‖a‖ from rfl, inv_mul_cancel₀ (by positivity)]
  have hlow : f e₀ = 0 := by
    have h : ⟪a, ((e₀ : K) : V)⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right (u := b)).mp e₀.property
    simp [f, h]
  have hhigh : f (‖a‖⁻¹ • b) = ⟪a, z⟫ := by
    change ⟪a, ‖a‖⁻¹ • a⟫ * ⟪‖a‖⁻¹ • a, z⟫ = _
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨e, he, hf⟩ := (isPreconnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank hd) 0 1).intermediate_value h₀ h₁
    (f := f) (by unfold f; fun_prop)
    (show k ∈ Set.Icc _ _ by rw [hlow, hhigh]; exact ⟨hk.le, hlt.le⟩)
  rw [Metric.mem_sphere, dist_zero_right] at he
  change ‖(e : V)‖ = 1 at he
  let u := ⟪a, (e : V)⟫ • (e : V)
  have hu : u ∈ K := K.smul_mem _ e.property
  refine ⟨u, hu, a - u, K.sub_mem ha hu, by abel, ?_, ?_⟩
  · unfold u
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, real_inner_comm]
    ring
  · unfold u
    rw [real_inner_smul_left]
    exact hf

/-- With p as origin, the equation of a sphere with center c becomes
power c x = r² - ‖c‖². This expression is additive on orthogonal vectors. -/
def power (c x : V) : ℝ := ‖x‖ ^ 2 - 2 * ⟪x, c⟫

lemma sphere_iff (p o x : P) {r : ℝ} (hr : 0 ≤ r) :
    dist x o = r ↔ power (o -ᵥ p) (x -ᵥ p) = r ^ 2 - dist p o ^ 2 := by
  rw [← sq_eq_sq₀ dist_nonneg hr, dist_comm p o, dist_eq_norm_vsub V, dist_eq_norm_vsub V,
    ← vsub_sub_vsub_cancel_right x o p, norm_sub_sq_real, power]
  constructor <;> intro h <;> linarith

lemma power_add (c : V) {x y : V} (h : ⟪x, y⟫ = 0) :
    power c (x + y) = power c x + power c y := by
  unfold power
  rw [norm_add_sq_real, h, inner_add_left]
  ring

/-- Split off one edge, then work in the plane perpendicular to it. -/
lemma decompose (hd : Module.finrank ℝ V = 3) (c a : V) {k : ℝ}
    (hk : 0 < k) (h : power c a = 3 * k) :
    ∃ u v w : V, power c u = k ∧ power c v = k ∧ power c w = k ∧
      ⟪u, v⟫ = 0 ∧ ⟪u, w⟫ = 0 ∧ ⟪v, w⟫ = 0 ∧ a = u + v + w := by
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
  let z := a - (2 : ℝ) • c
  have haz : ⟪a, z⟫ = 3 * k := by
    unfold z
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact h
  obtain ⟨u, -, b, -, hu, hub, huz⟩ := split ⊤ (by simp [hd]) a z (by simp) hk (by linarith)
  have hne : u ≠ 0 := by
    rintro rfl
    simp at huz
    linarith
  have hdim := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, hd] at hdim
  have hbz : ⟪b, z⟫ = 2 * k := by
    rw [hu, inner_add_left] at haz
    linarith
  obtain ⟨v, hv, w, hw, hb, hvw, hvz⟩ := split (ℝ ∙ u)ᗮ (by omega) b z
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hub) hk (by linarith)
  have huv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  have huw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  have hpu : power c u = k := by
    unfold z at huz
    rw [hu, inner_sub_right, inner_add_right, hub, add_zero, real_inner_self_eq_norm_sq,
      real_inner_smul_right] at huz
    exact huz
  have hpv : power c v = k := by
    unfold z at hvz
    rw [hu, hb, inner_sub_right, inner_add_right, real_inner_comm u v, huv, zero_add,
      inner_add_right, hvw, add_zero, real_inner_self_eq_norm_sq, real_inner_smul_right] at hvz
    exact hvz
  refine ⟨u, v, w, hpu, hpv, ?_, huv, huw, hvw, by rw [hu, hb, add_assoc]⟩
  rw [hu, power_add c hub, hb, power_add c hvw] at h
  linarith

snip end

problem imo1978_p2 (hd : Module.finrank ℝ V = 3) (s : Sphere P) (p : P)
    (hp : dist p s.center < s.radius) :
    {q : P | ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s,
        u ≠ p ∧ v ≠ p ∧ w ≠ p ∧
        ∠ u p v = π / 2 ∧ ∠ u p w = π / 2 ∧ ∠ v p w = π / 2 ∧
        q -ᵥ p = (u -ᵥ p) + (v -ᵥ p) + (w -ᵥ p)} = locus s p := by
  let c := s.center -ᵥ p
  let k := s.radius ^ 2 - dist p s.center ^ 2
  have hr := dist_nonneg.trans hp.le
  have hk : 0 < k := sub_pos.mpr (sq_lt_sq₀ dist_nonneg hr |>.mpr hp)
  have hs (x : P) : x ∈ s ↔ power c (x -ᵥ p) = k :=
    mem_sphere.trans (sphere_iff p s.center x hr)
  have ha (x y : P) : ∠ x p y = π / 2 ↔ ⟪x -ᵥ p, y -ᵥ p⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).symm
  ext q
  rw [locus, Metric.mem_sphere, sphere_iff p _ _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (by unfold k at hk; linarith [sq_nonneg s.radius]),
    show 3 * s.radius ^ 2 - 2 * dist p s.center ^ 2 - dist p s.center ^ 2 = 3 * k by
      unfold k; ring]
  have hne {x : P} (hx : x ∈ s) : x ≠ p := by
    rintro rfl
    exact hp.ne (mem_sphere.mp hx)
  simp only [Set.mem_ofPred_eq, ha]
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, -, -, -, huv, huw, hvw, hq⟩
    have h : ⟪(u -ᵥ p) + (v -ᵥ p), w -ᵥ p⟫ = 0 := by rw [inner_add_left, huw, hvw, add_zero]
    rw [hq, power_add _ h, power_add _ huv, (hs _).mp hu, (hs _).mp hv, (hs _).mp hw]
    ring
  · intro h
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw, hq⟩ := decompose hd c (q -ᵥ p) hk h
    have hmem (x : V) (hx : power c x = k) : x +ᵥ p ∈ s := by
      rw [hs, vadd_vsub]
      exact hx
    refine ⟨u +ᵥ p, hmem u hu, v +ᵥ p, hmem v hv, w +ᵥ p, hmem w hw,
      hne (hmem u hu), hne (hmem v hv), hne (hmem w hw), ?_⟩
    simp [huv, huw, hvw, hq]

end

end Imo1978P2
