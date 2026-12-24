/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1983, Problem 2

Two circles of unequal radii, with centers O₁ and O₂, intersect at two
distinct points, one of which is A. Their common tangents touch the circles
at P₁, P₂ and Q₁, Q₂ respectively. Let Mᵢ be the midpoint of PᵢQᵢ.
Prove that ∠O₁AO₂ = ∠M₁AM₂.
-/

namespace Imo1983P2

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

snip begin

/-- On a common tangent both radii point the same way, since X lies inside
both circles. Their difference gives the projection of the line of centers. -/
lemma normal [Fact (finrank ℝ V = 2)] {s t : Sphere Pt} {X P Q : Pt}
    {l : AffineSubspace ℝ Pt} (hl : finrank ℝ l.direction = 1)
    (hp : s.IsTangentAt P l) (hq : t.IsTangentAt Q l)
    (hx : dist X s.center < s.radius) (hy : dist X t.center < t.radius) :
    ∃ n : V, ‖n‖ = 1 ∧ P -ᵥ s.center = s.radius • n ∧ Q -ᵥ t.center = t.radius • n ∧
      ⟪t.center -ᵥ s.center, n⟫ = s.radius - t.radius := by
  have hr := dist_nonneg.trans_lt hx
  have hs := dist_nonneg.trans_lt hy
  have hdim : finrank ℝ l.direction + 1 = finrank ℝ V := by
    rw [hl, (Fact.out : finrank ℝ V = 2)]
  have hle : (s.orthRadius P).direction ≤ (t.orthRadius Q).direction := by
    rw [← hp.eq_orthRadius_of_finrank_add_one_eq hr.ne' hdim,
      ← hq.eq_orthRadius_of_finrank_add_one_eq hs.ne' hdim]
  rw [Sphere.direction_orthRadius, Sphere.direction_orthRadius,
    Submodule.orthogonal_le_orthogonal_iff, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton] at hle
  obtain ⟨c, hc⟩ := hle
  have hp' := hp.inner_left_eq_zero_of_mem hq.mem_space
  have hcpos : 0 < c := by
    have h := inner_pos_of_dist_lt_radius hq.mem_sphere hy
    rw [← hc, real_inner_smul_right, ← vsub_add_vsub_cancel Q P X, inner_add_left,
      hp', zero_add] at h
    exact pos_of_mul_pos_left h (inner_pos_of_dist_lt_radius hp.mem_sphere hx).le
  have hpdist : ‖P -ᵥ s.center‖ = s.radius := by
    rw [← dist_eq_norm_vsub, mem_sphere.mp hp.mem_sphere]
  have hcr : c * s.radius = t.radius := by
    have h := congrArg norm hc
    rwa [norm_smul, Real.norm_of_nonneg hcpos.le, hpdist, ← dist_eq_norm_vsub,
      mem_sphere.mp hq.mem_sphere] at h
  let n := s.radius⁻¹ • (P -ᵥ s.center)
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      hpdist, inv_mul_cancel₀ hr.ne']
  have ep : P -ᵥ s.center = s.radius • n := (smul_inv_smul₀ hr.ne' _).symm
  have eq : Q -ᵥ t.center = t.radius • n := by rw [← hc, ep, smul_smul, hcr]
  refine ⟨n, hn, ep, eq, ?_⟩
  rw [ep, real_inner_smul_right] at hp'
  rw [← vsub_add_vsub_cancel t.center Q s.center, ← vsub_add_vsub_cancel Q P s.center,
    ← neg_vsub_eq_vsub_rev Q t.center, eq, ep, inner_add_left, inner_add_left, inner_neg_left,
    real_inner_smul_left, real_inner_smul_left _ _ s.radius,
    (mul_eq_zero.mp hp').resolve_left hr.ne', real_inner_self_eq_norm_sq, hn]
  ring

/-- The average v of the two unit normals is parallel to the line of
centers d, as both are perpendicular to the difference of the normals. -/
lemma projection [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))
    {n m d : V} {e : ℝ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hne : n ≠ m)
    (hp : ⟪d, n⟫ = e) (hq : ⟪d, m⟫ = e) :
    let v := (2 : ℝ)⁻¹ • (n + m)
    ⟪d, v⟫ = e ∧ ∀ w, ‖d‖ ^ 2 * ⟪v, w⟫ = e * ⟪d, w⟫ := by
  intro v
  have hd : ⟪d, v⟫ = e := by
    dsimp [v]
    rw [real_inner_smul_right, inner_add_right, hp, hq]
    ring
  have ha : o.areaForm d v = 0 := by
    have h := o.inner_mul_areaForm_sub (n - m) d v
    have h₁ : ⟪n - m, d⟫ = 0 := by
      rw [real_inner_comm, inner_sub_right, hp, hq, sub_self]
    have h₂ : ⟪n - m, v⟫ = 0 := by
      dsimp [v]
      rw [real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm n m, hn, hm]
      ring
    rw [h₁, h₂, zero_mul, mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  refine ⟨hd, fun w ↦ ?_⟩
  rw [← o.inner_mul_inner_add_areaForm_mul_areaForm, ha, hd, zero_mul, add_zero]

/-- With A as origin, the midpoint vectors are x + r v and y + s v.
They have equal length, and their cosine is the original cosine. -/
lemma angles {x y v : V} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (hx : ‖x‖ = r) (hy : ‖y‖ = s) (hne : x + r • v ≠ 0)
    (hd : ⟪y - x, v⟫ = r - s)
    (hp : ∀ w, ‖y - x‖ ^ 2 * ⟪v, w⟫ = (r - s) * ⟪y - x, w⟫) :
    y + s • v ≠ 0 ∧ InnerProductGeometry.angle x y =
      InnerProductGeometry.angle (x + r • v) (y + s • v) := by
  have hD : ‖y - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (fun h ↦ hrs (hx.symm.trans ((congrArg norm h.symm).trans hy)))))
  have px := hp x
  have py := hp y
  have pv := hp v
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hx, real_inner_comm x y] at px
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hy] at py
  rw [hd] at pv
  have d := norm_sub_sq_real y x
  rw [hx, hy, real_inner_comm x y] at d
  let k := ‖y - x‖ ^ 2 - (r - s)^2
  have h₁ : ‖y - x‖ ^ 2 * ‖x + r • v‖ ^ 2 = r * s * k := by
    unfold k
    rw [← real_inner_self_eq_norm_sq (x + _), inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx, real_inner_comm v x]
    linear_combination 2*r * px + r^2 * pv + r*(r-s) * d
  have h₂ : ‖y - x‖ ^ 2 * ‖y + s • v‖ ^ 2 = r * s * k := by
    unfold k
    rw [← real_inner_self_eq_norm_sq (y + _), inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hy, real_inner_comm v y]
    linear_combination 2*s * py + s^2 * pv - s*(r-s) * d
  have h₃ : ‖y - x‖ ^ 2 * ⟪x + r • v, y + s • v⟫ = ⟪x, y⟫ * k := by
    unfold k
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm v x]
    linear_combination s * px + r * py + r*s * pv
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (mul_left_cancel₀ hD (h₁.trans h₂.symm))
  have hn := norm_ne_zero_iff.mpr hne
  refine ⟨norm_ne_zero_iff.mp (he ▸ hn), ?_⟩
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hx, hy, ← he]
  congr 1
  rw [div_eq_div_iff (mul_ne_zero hr.ne' hs.ne') (mul_ne_zero hn hn)]
  apply mul_left_cancel₀ hD
  linear_combination ⟪x, y⟫ * h₁ - r*s * h₃

snip end

problem imo1983_p2 [Fact (finrank ℝ V = 2)] (s t : Sphere Pt) (hne : s.radius ≠ t.radius)
    (A B : Pt) (hab : A ≠ B) (ha : A ∈ s) (ha' : A ∈ t) (hb : B ∈ s) (hb' : B ∈ t)
    (l k : AffineSubspace ℝ Pt) (hl : finrank ℝ l.direction = 1)
    (hk : finrank ℝ k.direction = 1) (hlk : l ≠ k)
    (P₁ P₂ Q₁ Q₂ M₁ M₂ : Pt)
    (hp : s.IsTangentAt P₁ l) (hp' : t.IsTangentAt P₂ l)
    (hq : s.IsTangentAt Q₁ k) (hq' : t.IsTangentAt Q₂ k)
    (hm : M₁ = midpoint ℝ P₁ Q₁) (hm' : M₂ = midpoint ℝ P₂ Q₂) :
    s.center ≠ A ∧ t.center ≠ A ∧ M₁ ≠ A ∧ M₂ ≠ A ∧
      ∠ s.center A t.center = ∠ M₁ A M₂ := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have hx := Sphere.dist_center_midpoint_lt_radius ha hb hab
  have hy := Sphere.dist_center_midpoint_lt_radius ha' hb' hab
  rw [dist_comm] at hx hy
  have hr := dist_nonneg.trans_lt hx
  have hs := dist_nonneg.trans_lt hy
  obtain ⟨n, hn, h₁, h₂, h₃⟩ := normal hl hp hp' hx hy
  obtain ⟨m, hmn, g₁, g₂, g₃⟩ := normal hk hq hq' hx hy
  have hpq : P₁ ≠ Q₁ := by
    intro h
    apply hlk
    rw [hp.eq_orthRadius_of_finrank_add_one_eq hr.ne' (by rw [hl, (Fact.out : finrank ℝ V = 2)]),
      hq.eq_orthRadius_of_finrank_add_one_eq hr.ne' (by rw [hk, (Fact.out : finrank ℝ V = 2)]), h]
  have hnm : n ≠ m := fun h ↦ hpq (vsub_left_cancel (h₁.trans (h ▸ g₁.symm)))
  let v := (2 : ℝ)⁻¹ • (n + m)
  have mid {P Q : Pt} {c : Sphere Pt} (p : P -ᵥ c.center = c.radius • n)
      (q : Q -ᵥ c.center = c.radius • m) :
      midpoint ℝ P Q -ᵥ A = c.center -ᵥ A + c.radius • v := by
    rw [← vsub_add_vsub_cancel (midpoint ℝ P Q) c.center A, midpoint_vsub,
      p, q, invOf_eq_inv]
    unfold v
    module
  have hm₁ : M₁ -ᵥ A = s.center -ᵥ A + s.radius • v := hm.symm ▸ mid h₁ g₁
  have hm₂ : M₂ -ᵥ A = t.center -ᵥ A + t.radius • v := hm'.symm ▸ mid h₂ g₂
  have hmne : M₁ ≠ A := by
    intro h
    have hlt := Sphere.dist_center_midpoint_lt_radius hp.mem_sphere hq.mem_sphere hpq
    rw [← hm, h, dist_comm, mem_sphere.mp ha] at hlt
    exact lt_irrefl _ hlt
  have hpr := projection o hn hmn hnm h₃ g₃
  rw [← vsub_sub_vsub_cancel_right t.center s.center A] at hpr
  have hsa : dist s.center A = s.radius := (dist_comm _ _).trans (mem_sphere.mp ha)
  have hta : dist t.center A = t.radius := (dist_comm _ _).trans (mem_sphere.mp ha')
  have hx' : ‖s.center -ᵥ A‖ = s.radius := by rw [← dist_eq_norm_vsub, hsa]
  have hy' : ‖t.center -ᵥ A‖ = t.radius := by rw [← dist_eq_norm_vsub, hta]
  have hang := angles hr hs hne hx' hy' (by rw [← hm₁]; exact vsub_ne_zero.mpr hmne)
    hpr.1 hpr.2
  rw [← hm₂, ← hm₁] at hang
  exact ⟨dist_ne_zero.mp (hsa.trans_ne hr.ne'), dist_ne_zero.mp (hta.trans_ne hs.ne'),
    hmne, vsub_ne_zero.mp hang.1, hang.2⟩

end Imo1983P2
