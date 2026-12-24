/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2011, Problem 6

A line is tangent to the circumcircle of an acute triangle ABC.
Reflect it in BC, CA, AB. Show that the circumcircle of the triangle
formed by the reflected lines is tangent to the original circle.
-/

namespace Imo2011P6

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- X lies on the reflection of ℓ in AB. -/
def OnImage (ℓ : AffineSubspace ℝ Pt) (A B X : Pt) : Prop :=
  reflection line[ℝ,A,B] X ∈ ℓ

variable [Fact (finrank ℝ V = 2)]

snip begin

-- See https://eulersolve.org/imo/2011/6/ for the inversion approach.
-- Here we work directly with the reflected normals. The circumcenter
-- will be a linear combination of these normals and a unit direction.

omit [Fact (finrank ℝ V = 2)] in
lemma swap {a b : V} (h : ‖a‖ = ‖b‖) (hne : a ≠ b) :
    Submodule.reflection (ℝ ∙ (a-b)) a = -b := by
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have h₁ : ⟪a-b,a⟫ / ‖a-b‖^2 = (1:ℝ)/2 := by
    rw [div_eq_iff (pow_ne_zero 2 hd), norm_sub_sq_real, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm b a, h]
    ring
  rw [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id, h₁, two_smul]
  module

section

variable (o : Orientation ℝ V (Fin 2))

lemma flip {d : V} (hd : d ≠ 0) (x y : V) :
    o.areaForm (Submodule.reflection (ℝ ∙ d) x) (Submodule.reflection (ℝ ∙ d) y) =
      -o.areaForm x y := by
  have hn := norm_ne_zero_iff.mpr hd
  rw [Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply,
    two_smul, two_smul]
  simp only [RCLike.ofReal_real_eq_id, id, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    o.areaForm_apply_self, o.areaForm_swap x d]
  field_simp
  linear_combination -2 * ‖d‖^2 * o.inner_mul_areaForm_sub d x y

noncomputable def normal (a b n : V) := Submodule.reflection (ℝ ∙ (a-b)) n

omit [Fact (finrank ℝ V = 2)] in
lemma normal_comm (a b n : V) : normal a b n = normal b a n := by
  have h : (ℝ ∙ (a-b)) = ℝ ∙ (b-a) := by
    rw [← neg_sub b a, ← Set.neg_singleton, Submodule.span_neg]
  simp only [normal,h]

omit [Fact (finrank ℝ V = 2)] in
lemma normal_norm (a b n : V) : ‖normal a b n‖ = ‖n‖ := LinearIsometryEquiv.norm_map _ _

omit [Fact (finrank ℝ V = 2)] in
lemma normal_dot {a b : V} (n : V) (h : ‖a‖ = ‖b‖) (hne : a ≠ b) :
    ⟪b,normal a b n⟫ = -⟪a,n⟫ := by
  have he := (Submodule.reflection (ℝ ∙ (a-b))).inner_map_map a n
  rw [swap h hne, inner_neg_left] at he
  rw [← he,neg_neg]
  rfl

lemma normal_area {a b : V} (n : V) (h : ‖a‖ = ‖b‖) (hne : a ≠ b) :
    o.areaForm b (normal a b n) = o.areaForm a n := by
  have he := flip o (sub_ne_zero.mpr hne) a n
  rw [swap h hne, map_neg, LinearMap.neg_apply, neg_inj] at he
  exact he

-- The three reflected normals are the images of a,b,c under an indirect
-- linear isometry. We record both scalar products and signed areas.
lemma pair {a b c n : V} {r : ℝ} (hr : 0 < r)
    (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hc : ‖c‖ = r) (hn : ‖n‖ = r) (hac : a ≠ c) (hbc : b ≠ c) :
    ⟪normal b c n,normal c a n⟫ = ⟪a,b⟫ ∧
      o.areaForm (normal b c n) (normal c a n) = -o.areaForm a b := by
  rw [normal_comm c a]
  have hu := hb.trans hc.symm
  have hv := ha.trans hc.symm
  have h₁ := o.inner_mul_inner_add_areaForm_mul_areaForm c (normal b c n) (normal a c n)
  have h₂ := o.inner_mul_areaForm_sub c (normal b c n) (normal a c n)
  rw [normal_dot n hu hbc, normal_dot n hv hac, normal_area o n hu hbc,
    normal_area o n hv hac, hc] at h₁ h₂
  have h₃ := o.inner_mul_inner_add_areaForm_mul_areaForm n a b
  have h₄ := o.inner_mul_areaForm_sub n a b
  rw [hn, real_inner_comm a n, real_inner_comm b n, o.areaForm_swap n a,
    o.areaForm_swap n b] at h₃ h₄
  constructor <;> apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne') <;> linarith

noncomputable def transport (a u n : V) (r : ℝ) :=
  (⟪a,n⟫ / r^2) • u - (o.areaForm a n / r^2) • o.rightAngleRotation u

lemma transport_dot {a b u v : V} {r : ℝ} (n : V) (hr : 0 < r) (ha : ‖a‖ = r)
    (hp : ⟪u,v⟫ = ⟪a,b⟫) (hq : o.areaForm u v = -o.areaForm a b) :
    ⟪transport o a u n r,v⟫ = ⟪n,b⟫ := by
  rw [transport, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hp,
    o.inner_rightAngleRotation_left, hq]
  have h := o.inner_mul_inner_add_areaForm_mul_areaForm a n b
  rw [ha] at h
  field_simp
  linarith

lemma transport_norm {a u n : V} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ = r) (hu : ‖u‖ = r)
    (hn : ‖n‖ = r) : ‖transport o a u n r‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [transport, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    o.inner_rightAngleRotation_right, o.areaForm_apply_self, LinearIsometryEquiv.norm_map, hu]
  have h := o.inner_sq_add_areaForm_sq a n
  rw [ha,hn] at h
  field_simp
  linear_combination r^2 * h

end

omit [Fact (finrank ℝ V = 2)] in
lemma equation {Γ : Sphere Pt} {ℓ : AffineSubspace ℝ Pt} {A B N X : Pt}
    (h : Γ.IsTangentAt N ℓ) (ha : A ∈ Γ) (hb : B ∈ Γ) (hne : A ≠ B)
    (hx : OnImage ℓ A B X) :
    ⟪X -ᵥ Γ.center, normal (A -ᵥ Γ.center) (B -ᵥ Γ.center) (N -ᵥ Γ.center)⟫ =
      Γ.radius^2 - ⟪N -ᵥ Γ.center,A -ᵥ Γ.center⟫ - ⟪N -ᵥ Γ.center,B -ᵥ Γ.center⟫ := by
  have he : ‖A -ᵥ Γ.center‖ = ‖B -ᵥ Γ.center‖ := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.mp ha, mem_sphere.mp hb]
  have ht := h.inner_left_eq_zero_of_mem (show reflection line[ℝ,A,B] X ∈ ℓ from hx)
  have hl : (line[ℝ,A,B]).direction = ℝ ∙ ((A -ᵥ Γ.center) - (B -ᵥ Γ.center)) := by
    rw [direction_affineSpan, vectorSpan_pair, vsub_sub_vsub_cancel_right]
  rw [reflection_apply_of_mem _ _ (right_mem_affineSpan_pair ℝ A B), vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right X B Γ.center, ← vsub_sub_vsub_cancel_right B N Γ.center] at ht
  simp only [hl, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq,
    ← dist_eq_norm_vsub, mem_sphere.mp h.mem_sphere] at ht
  let f := Submodule.reflection (ℝ ∙ ((A -ᵥ Γ.center) - (B -ᵥ Γ.center)))
  have hs := f.inner_map_map (X -ᵥ Γ.center - (B -ᵥ Γ.center)) (f (N -ᵥ Γ.center))
  unfold f at hs
  rw [Submodule.reflection_reflection, inner_sub_left (X -ᵥ Γ.center),
    show Submodule.reflection _ (N -ᵥ Γ.center) = normal (A -ᵥ Γ.center) (B -ᵥ Γ.center)
      (N -ᵥ Γ.center) from rfl, normal_dot _ he ((vsub_left_injective Γ.center).ne hne)] at hs
  rw [real_inner_comm (A -ᵥ Γ.center) _, real_inner_comm (B -ᵥ Γ.center) _]
  linarith

-- If x is orthogonal to v-w it is a multiple of v+w.
lemma coeff {v w x : V} (he : ‖v‖ = ‖w‖) (hne : v ≠ w) (hp : v+w ≠ 0)
    (hx : ⟪x,v⟫ = ⟪x,w⟫) : ∃ t : ℝ, x = t • (v+w) := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  let u := v+w
  let d := v-w
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr hp
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdu : ⟪d,u⟫ = 0 := by
    unfold d u
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he]
    ring
  have hxd : ⟪x,d⟫ = 0 := by rw [show d = v-w from rfl, inner_sub_right, hx, sub_self]
  let t := ⟪x,u⟫ / ‖u‖^2
  refine ⟨t, sub_eq_zero.mp ?_⟩
  have h₁ : ⟪x - t • u,u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show t = ⟪x,u⟫ / ‖u‖^2 from rfl, div_mul_cancel₀ _ (pow_ne_zero 2 hu.ne'), sub_self]
  have h₂ : ⟪x - t • u,d⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm d u, hdu,hxd,mul_zero,sub_self]
  have h := o.inner_mul_areaForm_sub (x - t • u) d u
  rw [h₁,h₂,zero_mul,mul_zero,sub_zero] at h
  have h₃ := o.abs_areaForm_of_orthogonal hdu
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right
    (fun e ↦ by rw [e, abs_zero] at h₃; exact (mul_pos hd hu).ne h₃)))

omit [Fact (finrank ℝ V = 2)] in
lemma acute {A B C O : Pt} (h : ∠ A C B < π/2) :
    0 < ⟪(A -ᵥ O) - (C -ᵥ O),(B -ᵥ O) - (C -ᵥ O)⟫ := by
  rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right, ← not_le,
    InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle]
  exact h.not_ge

omit [Fact (finrank ℝ V = 2)] in
lemma nonzero {a b c : V} (h : 0 < ⟪a-c,b-c⟫) (he : ‖b‖ = ‖c‖) :
    a+b ≠ 0 := by
  intro h'
  rw [eq_neg_of_add_eq_zero_left h', inner_sub_left, inner_sub_right, inner_sub_right,
    inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm b c, he] at h
  nlinarith

lemma denom {a b c : V} {r : ℝ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hc : ‖c‖ = r)
    (hab : a ≠ b) (hp : a+b ≠ 0) (hk : b+c ≠ 0)
    (ht : 0 < ⟪a-b,c-b⟫) : ‖a+b+c‖^2 - r^2 ≠ 0 := by
  intro h
  have h₁ : ⟪b+c,a⟫ = ⟪b+c,-b⟫ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, ha,hb,hc] at h
    rw [inner_add_left, inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq,
      hb, real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
    linarith
  obtain ⟨t,he⟩ := coeff (ha.trans (by rw [norm_neg,hb]))
    (fun e ↦ hp (eq_neg_iff_add_eq_zero.mp e))
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hab) h₁
  rw [← sub_eq_add_neg] at he
  have h₂ : ⟪b+c,c-b⟫ = 0 := by
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hb,hc, real_inner_comm b c]
    ring
  rw [he, real_inner_smul_left] at h₂
  exact hk (by rw [he, (mul_eq_zero.mp h₂).resolve_right ht.ne', zero_smul])

lemma on_circle {u v w x : V} {r d k : ℝ} (hu : ‖u‖ = r)
    (he : ‖v‖ = ‖w‖) (hne : v ≠ w) (hp : v+w ≠ 0)
    (hv : ⟪x,v⟫ = d) (hw : ⟪x,w⟫ = d)
    (hk : k * (‖u+v+w‖^2 - r^2) = 2*d) :
    ‖x - k • (u+v+w)‖ = |k| * r := by
  obtain ⟨t,ht⟩ := coeff he hne hp (hv.trans hw.symm)
  have h₁ : t * ‖v+w‖^2 = 2*d := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← ht, inner_add_right,hv,hw,two_mul]
  have h₂ : ‖x‖^2 = t*(2*d) := by
    rw [← real_inner_self_eq_norm_sq, ht, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← h₁]
  have h₃ : 2 * ⟪x,u+v+w⟫ = t * (‖u+v+w‖^2-r^2) + 2*d := by
    rw [ht, real_inner_smul_left, add_assoc, norm_add_sq_real, hu, inner_add_right,
      real_inner_comm u (v+w), real_inner_self_eq_norm_sq]
    linear_combination h₁
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (hu ▸ norm_nonneg _))).mp
  rw [norm_sub_sq_real, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_smul_right]
  linear_combination h₂ - k*h₃ + (k-t)*hk

omit [Fact (finrank ℝ V = 2)] in
lemma preserve {a b c u v w : V} (ha : ‖u‖ = ‖a‖) (hc : ‖w‖ = ‖c‖)
    (hu : ⟪u,v⟫ = ⟪a,b⟫) (hv : ⟪v,w⟫ = ⟪b,c⟫) (hw : ⟪w,u⟫ = ⟪c,a⟫)
    (hne : a ≠ c) (hp : 0 < ⟪a-c,b-c⟫) :
    u ≠ w ∧ 0 < ⟪u-w,v-w⟫ := by
  constructor
  · have hn : ‖w-u‖^2 = ‖c-a‖^2 := by rw [norm_sub_sq_real, norm_sub_sq_real, hc,ha,hw]
    intro e
    rw [e, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))).ne hn
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hu, real_inner_comm w u,
    real_inner_comm v w, hw,hv, real_inner_self_eq_norm_sq,hc]
  rwa [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm c a,
    real_inner_comm b c, real_inner_self_eq_norm_sq] at hp

omit [Fact (finrank ℝ V = 2)] in
lemma tangent {Γ : Sphere Pt} {z s : V} {k d : ℝ} (hr : 0 < Γ.radius)
    (hz : ‖z‖ = Γ.radius) (hs : ‖s‖^2 - Γ.radius^2 ≠ 0)
    (hk : k * (‖s‖^2 - Γ.radius^2) = 2*d) (hd : ⟪z,s⟫ = Γ.radius^2 - d)
    (Ω : Sphere Pt) (hc : Ω.center = (z + k • s) +ᵥ Γ.center)
    (hr' : Ω.radius = |k| * Γ.radius) :
    Ω.center ≠ Γ.center ∧
      (Ω.IsExtTangent Γ ∨ Ω.IsIntTangent Γ ∨ Γ.IsIntTangent Ω) := by
  have he : dist Ω.center Γ.center = |1+k| * Γ.radius := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) hr.le)).mp
    rw [hc, dist_eq_norm_vsub V, vadd_vsub, norm_add_sq_real, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_right, hz, hd]
    linear_combination k*hk
  constructor
  · intro e
    have h : k = -1 := by
      rw [e, dist_self, eq_comm, mul_eq_zero, or_iff_left hr.ne', abs_eq_zero] at he
      linarith
    rw [hc,h, neg_smul, one_smul, eq_comm, eq_vadd_iff_vsub_eq, vsub_self, eq_comm,
      ← sub_eq_add_neg, sub_eq_zero] at e
    exact hs (by rw [← e, hz, sub_self])
  let _ : Nontrivial V := ⟨z,0,norm_ne_zero_iff.mp (hz.trans_ne hr.ne')⟩
  have hpos : 0 ≤ Ω.radius := hr'.symm ▸ mul_nonneg (abs_nonneg _) hr.le
  by_cases hk' : 0 ≤ k
  · left
    apply Sphere.isExtTangent_iff_dist_center.mpr
    refine ⟨?_,hpos,hr.le⟩
    rw [he,hr', abs_of_nonneg hk', abs_of_nonneg (by linarith : 0 ≤ 1+k)]
    ring
  right
  rw [abs_of_neg (not_le.mp hk')] at hr'
  rcases le_total 0 (1+k) with h|h
  · left
    apply Sphere.isIntTangent_iff_dist_center.mpr
    refine ⟨?_,hpos,hr.le⟩
    rw [he,hr',abs_of_nonneg h]
    ring
  right
  apply Sphere.isIntTangent_iff_dist_center.mpr
  refine ⟨?_,hr.le,hpos⟩
  rw [dist_comm,he,hr',abs_of_nonpos h]
  ring

snip end

problem imo2011_p6 (Γ : Sphere Pt) (A B C X Y Z : Pt) (ℓ : AffineSubspace ℝ Pt)
    (hr : 0 < Γ.radius) (ha : A ∈ Γ) (hb : B ∈ Γ) (hc : C ∈ Γ)
    (hn : AffineIndependent ℝ ![A,B,C]) (h₁ : ∠ B A C < π/2) (h₂ : ∠ C B A < π/2)
    (h₃ : ∠ A C B < π/2) (ht : Γ.IsTangent ℓ)
    (hx : OnImage ℓ C A X) (hx' : OnImage ℓ A B X)
    (hy : OnImage ℓ A B Y) (hy' : OnImage ℓ B C Y)
    (hz : OnImage ℓ B C Z) (hz' : OnImage ℓ C A Z)
    (_hxyz : AffineIndependent ℝ ![X,Y,Z]) :
    ∃ Ω : Sphere Pt, X ∈ Ω ∧ Y ∈ Ω ∧ Z ∈ Ω ∧ Ω.center ≠ Γ.center ∧
      (Ω.IsExtTangent Γ ∨ Ω.IsIntTangent Γ ∨ Γ.IsIntTangent Ω) := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  obtain ⟨N,ht⟩ := ht
  let a := A -ᵥ Γ.center
  let b := B -ᵥ Γ.center
  let c := C -ᵥ Γ.center
  let n := N -ᵥ Γ.center
  let r := Γ.radius
  have norm {P : Pt} (h : P ∈ Γ) : ‖P -ᵥ Γ.center‖ = r := by
    rw [← dist_eq_norm_vsub, mem_sphere.mp h]
  have hab : A ≠ B := hn.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hbc : B ≠ C := hn.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hca : C ≠ A := hn.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hab' : a ≠ b := (vsub_left_injective Γ.center).ne hab
  have hbc' : b ≠ c := (vsub_left_injective Γ.center).ne hbc
  have hca' : c ≠ a := (vsub_left_injective Γ.center).ne hca
  let u := normal b c n
  let v := normal c a n
  let w := normal a b n
  have hn' := norm ht.mem_sphere
  have hu : ‖u‖ = r := (normal_norm ..).trans hn'
  have hv : ‖v‖ = r := (normal_norm ..).trans hn'
  have hw : ‖w‖ = r := (normal_norm ..).trans hn'
  obtain ⟨huv,hae⟩ := pair o hr (norm ha) (norm hb) (norm hc) hn' hca'.symm hbc'
  obtain ⟨hvw,_⟩ := pair o hr (norm hb) (norm hc) (norm ha) hn' hab'.symm hca'
  obtain ⟨hwu,hce⟩ := pair o hr (norm hc) (norm ha) (norm hb) hn' hbc'.symm hab'
  obtain ⟨huw,h₄⟩ := preserve (hu.trans (norm ha).symm) (hw.trans (norm hc).symm)
    huv hvw hwu hca'.symm (acute h₃)
  obtain ⟨hvu,h₅⟩ := preserve (hv.trans (norm hb).symm) (hu.trans (norm ha).symm)
    hvw hwu huv hab'.symm (acute h₁)
  obtain ⟨hwv,h₆⟩ := preserve (hw.trans (norm hc).symm) (hv.trans (norm hb).symm)
    hwu huv hvw hbc'.symm (acute h₂)
  have hp := nonzero h₄ (hv.trans hw.symm)
  have hq := nonzero h₅ (hw.trans hu.symm)
  have hs := nonzero h₆ (hu.trans hv.symm)
  let s := u+v+w
  have hd : ‖s‖^2 - r^2 ≠ 0 :=
    denom hu hv hw hvu.symm hp hq (by rw [real_inner_comm]; exact h₆)
  let z := transport o a u n r
  have hzu : ⟪z,u⟫ = ⟪n,a⟫ := transport_dot o n hr (norm ha)
    (by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, norm ha]) (by simp)
  have hzv : ⟪z,v⟫ = ⟪n,b⟫ := transport_dot o n hr (norm ha) huv hae
  have hzw : ⟪z,w⟫ = ⟪n,c⟫ := transport_dot o n hr (norm ha)
    ((real_inner_comm ..).trans (hwu.trans (real_inner_comm ..)))
    (by rw [o.areaForm_swap u w, hce, o.areaForm_swap c a]; ring)
  let d := r^2 - ⟪n,a⟫ - ⟪n,b⟫ - ⟪n,c⟫
  let k := 2*d/(‖s‖^2-r^2)
  have hk : k * (‖s‖^2-r^2) = 2*d := div_mul_cancel₀ _ hd
  let Ω : Sphere Pt := ⟨(z + k • s) +ᵥ Γ.center, |k| * r⟩
  refine ⟨Ω,?_,?_,?_,tangent hr (transport_norm o hr (norm ha) hu hn') hd hk ?_ Ω rfl rfl⟩
  · rw [mem_sphere, dist_eq_norm_vsub V]
    change ‖X -ᵥ ((z + k • s) +ᵥ Γ.center)‖ = |k| * r
    rw [vsub_vadd_eq_vsub_sub, ← sub_sub]
    apply on_circle hu (hv.trans hw.symm) hwv.symm hq _ _ hk
    · rw [inner_sub_left, hzv]
      unfold v c a n d b r
      rw [equation ht hc ha hca hx]
      ring
    rw [inner_sub_left, hzw]
    unfold w a b n d c r
    rw [equation ht ha hb hab hx']
  · rw [mem_sphere, dist_eq_norm_vsub V]
    change ‖Y -ᵥ ((z + k • s) +ᵥ Γ.center)‖ = |k| * r
    rw [vsub_vadd_eq_vsub_sub, ← sub_sub, show s = v+w+u by unfold s; abel]
    apply on_circle (d := d) hv (hw.trans hu.symm) huw.symm hs
    · rw [inner_sub_left, hzw]
      unfold w a b n d c r
      rw [equation ht ha hb hab hy]
    · rw [inner_sub_left, hzu]
      unfold u b c n d a r
      rw [equation ht hb hc hbc hy']
      ring
    rwa [show v+w+u = s by unfold s; abel]
  · rw [mem_sphere, dist_eq_norm_vsub V]
    change ‖Z -ᵥ ((z + k • s) +ᵥ Γ.center)‖ = |k| * r
    rw [vsub_vadd_eq_vsub_sub, ← sub_sub, show s = w+u+v by unfold s; abel]
    apply on_circle (d := d) hw (hu.trans hv.symm) hvu.symm hp
    · rw [inner_sub_left, hzu]
      unfold u b c n d a r
      rw [equation ht hb hc hbc hz]
      ring
    · rw [inner_sub_left, hzv]
      unfold v c a n d b r
      rw [equation ht hc ha hca hz']
      ring
    rwa [show w+u+v = s by unfold s; abel]
  unfold s d
  rw [inner_add_right, inner_add_right, hzu, hzv, hzw]
  unfold r
  ring

end Imo2011P6
