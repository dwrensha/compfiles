/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2008, Problem 6

ABCD is convex with BA ≠ BC. A circle touches the rays BA and BC
beyond A and C, respectively, and the lines AD and CD. Prove that the
common external tangents of the incircles of ABC and ADC meet on this circle.
-/

namespace Imo2008P6

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

/-- The signs of the four turns in a clockwise convex quadrilateral. -/
def ConvexQuad (o : Orientation ℝ V (Fin 2)) (A B C D : Pt) : Prop :=
  0 < o.areaForm (C -ᵥ A) (B -ᵥ A) ∧ o.areaForm (C -ᵥ A) (D -ᵥ A) < 0 ∧
  0 < o.areaForm (D -ᵥ A) (B -ᵥ A) ∧ o.areaForm (D -ᵥ C) (B -ᵥ C) < 0

snip begin

/-- The circle is tangent to the interiors of the three sides. -/
structure Incircle (s : Sphere Pt) (A B C : Pt) : Prop where
  pos : 0 < s.radius
  first : ∃ X : Pt, Sbtw ℝ A X B ∧ s.IsTangentAt X line[ℝ,A,B]
  second : ∃ X : Pt, Sbtw ℝ C X B ∧ s.IsTangentAt X line[ℝ,C,B]
  base : ∃ X : Pt, Sbtw ℝ A X C ∧ s.IsTangentAt X line[ℝ,A,C]


-- We use the signed distance equations from https://eulersolve.org/imo/2008/6/.
-- Eliminating both base contact coordinates at once avoids having to order
-- the contact points of the given circle on AD and CD.

section

variable (o : Orientation ℝ V (Fin 2))

lemma zero {A B W : Pt} (h : W ∈ line[ℝ,A,B]) : o.areaForm (B -ᵥ A) (W -ᵥ A) = 0 := by
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_vsub_left,map_smul, o.areaForm_apply_self, smul_zero]

lemma move (A B W X : Pt) (hw : W ∈ line[ℝ,A,B]) :
    o.areaForm (B -ᵥ A) (X -ᵥ A) = o.areaForm (B -ᵥ A) (X -ᵥ W) := by
  rw [← vsub_sub_vsub_cancel_right X W A,map_sub, zero o hw, sub_zero]

lemma unsigned {A B : Pt} {s : Sphere Pt} (h : s.IsTangent line[ℝ,A,B]) :
    |o.areaForm (B -ᵥ A) (s.center -ᵥ A)| = dist B A * s.radius := by
  obtain ⟨X,h⟩ := h
  have hk : ⟪B -ᵥ A,s.center -ᵥ X⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev X s.center, inner_neg_right, ← vsub_sub_vsub_cancel_right B A X,
      inner_sub_left,h.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ..),
      h.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ..),sub_self, neg_zero]
  rw [move o A B X _ h.mem_space, o.abs_areaForm_of_orthogonal hk,
    ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere'.mp h.mem_sphere]

lemma signed_pos {A B P : Pt} {s : Sphere Pt} (h : s.IsTangent line[ℝ,A,B]) (hp : P ∈ s)
    (he : 0 < o.areaForm (B -ᵥ A) (P -ᵥ A)) :
    o.areaForm (B -ᵥ A) (s.center -ᵥ A) = dist B A * s.radius := by
  have hk := o.areaForm_le (B -ᵥ A) (P -ᵥ s.center)
  rw [← dist_eq_norm_vsub,← dist_eq_norm_vsub,mem_sphere.mp hp,
    ← vsub_sub_vsub_cancel_right P s.center A,map_sub] at hk
  have hx := unsigned o h
  rcases le_total 0 (o.areaForm (B -ᵥ A) (s.center -ᵥ A)) with ht|ht
  · rwa [abs_of_nonneg ht] at hx
  rw [abs_of_nonpos ht] at hx
  linarith

lemma signed_neg {A B P : Pt} {s : Sphere Pt} (h : s.IsTangent line[ℝ,A,B]) (hp : P ∈ s)
    (he : o.areaForm (B -ᵥ A) (P -ᵥ A) < 0) :
    o.areaForm (B -ᵥ A) (s.center -ᵥ A) = -(dist B A * s.radius) := by
  have hk := o.areaForm_le (B -ᵥ A) (s.center -ᵥ P)
  rw [← dist_eq_norm_vsub,← dist_eq_norm_vsub,mem_sphere'.mp hp,
    ← vsub_sub_vsub_cancel_right s.center P A,map_sub] at hk
  have hx := unsigned o h
  rcases le_total 0 (o.areaForm (B -ᵥ A) (s.center -ᵥ A)) with ht|ht
  · rw [abs_of_nonneg ht] at hx; linarith
  rw [abs_of_nonpos ht] at hx
  linarith

lemma along {A B C X : Pt} (hx : Sbtw ℝ A X C) :
    ∃ t : ℝ, 0 < t ∧ o.areaForm (B -ᵥ A) (X -ᵥ A) = t * o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  obtain ⟨t,ht,rfl⟩ := hx.mem_image_Ioo
  exact ⟨t,ht.1,by rw [AffineMap.lineMap_vsub_left,map_smul,smul_eq_mul]⟩

lemma beyond {A B C X : Pt} (hx : Sbtw ℝ B C X) :
    ∃ t : ℝ, 0 < t ∧ o.areaForm (B -ᵥ A) (X -ᵥ A) = t * o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  obtain ⟨t,ht,rfl⟩ := hx.right_mem_image_Ioi
  rw [move o A B B _ (right_mem_affineSpan_pair ..), move o A B B C (right_mem_affineSpan_pair ..)]
  exact ⟨t,lt_trans zero_lt_one ht,by rw [AffineMap.lineMap_vsub_left,map_smul,smul_eq_mul]⟩

lemma opposite {A B C X : Pt} (hx : Sbtw ℝ C A X) :
    ∃ t : ℝ, 0 < t ∧ o.areaForm (B -ᵥ A) (X -ᵥ A) = -t * o.areaForm (B -ᵥ A) (C -ᵥ A) := by
  obtain ⟨_,t,ht,he⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hx.angle₁₂₃_eq_pi
  exact ⟨-t,neg_pos.mpr ht,by rw [he,map_smul,smul_eq_mul,neg_neg]⟩

omit [Fact (finrank ℝ V = 2)] in
lemma axis {A C : Pt} {s : Sphere Pt}
    {X : Pt} (hx : Sbtw ℝ A X C) (ht : s.IsTangentAt X line[ℝ,A,C]) :
    0 < ⟪C -ᵥ A,s.center -ᵥ A⟫ / dist C A ∧
      ⟪C -ᵥ A,s.center -ᵥ A⟫ / dist C A < dist C A := by
  have hca := dist_pos.mpr hx.left_ne_right.symm
  obtain ⟨t,ht',rfl⟩ := hx.mem_image_Ioo
  have h₁ := ht.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A C)
  rw [← neg_vsub_eq_vsub_rev _ A, inner_neg_left, neg_eq_zero, AffineMap.lineMap_vsub_left,
    real_inner_smul_left, ← vsub_sub_vsub_cancel_right _ s.center A,
    AffineMap.lineMap_vsub_left,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← dist_eq_norm_vsub] at h₁
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left ht'.1.ne')
  rw [← h₂, mul_div_assoc, sq, mul_div_cancel_right₀ _ hca.ne']
  exact ⟨mul_pos ht'.1 hca, (mul_lt_of_lt_one_left hca ht'.2)⟩


-- Work in coordinates along AC and perpendicular to it, with every
-- length scaled by AC. This keeps the determinant identities polynomial.
lemma equation {A B C I O : Pt} {r R : ℝ}
    (hv : o.areaForm (C -ᵥ A) (B -ᵥ A) ≠ 0)
    (hi : o.areaForm (C -ᵥ A) (I -ᵥ A) = dist C A * r)
    (h₁ : o.areaForm (B -ᵥ A) (I -ᵥ A) = -(dist B A * r))
    (h₂ : o.areaForm (B -ᵥ A) (O -ᵥ A) = -(dist B A * R)) :
    2 * ⟪C -ᵥ A,I -ᵥ A⟫ * (dist C A * r) * ⟪C -ᵥ A,O -ᵥ A⟫ =
      ⟪C -ᵥ A,I -ᵥ A⟫^2 * (o.areaForm (C -ᵥ A) (O -ᵥ A) + dist C A * R) -
      (dist C A * r)^2 * (o.areaForm (C -ᵥ A) (O -ᵥ A) - dist C A * R) := by
  let u := ⟪C -ᵥ A,B -ᵥ A⟫
  let v := o.areaForm (C -ᵥ A) (B -ᵥ A)
  let p := ⟪C -ᵥ A,I -ᵥ A⟫
  let i := dist C A * r
  let j := dist C A * R
  let x := ⟪C -ᵥ A,O -ᵥ A⟫
  let y := o.areaForm (C -ᵥ A) (O -ᵥ A)
  have hu : u^2+v^2 = dist C A ^2 * dist B A^2 := by
    rw [dist_eq_norm_vsub V,dist_eq_norm_vsub V B]
    exact o.inner_sq_add_areaForm_sq _ _
  have hk : u*i-v*p = dist C A^2 * -(dist B A*r) := by
    have h := o.inner_mul_areaForm_sub (C -ᵥ A) (B -ᵥ A) (I -ᵥ A)
    rwa [hi,h₁,← dist_eq_norm_vsub] at h
  have hl : u*y-v*x = dist C A^2 * -(dist B A*R) := by
    have h := o.inner_mul_areaForm_sub (C -ᵥ A) (B -ᵥ A) (O -ᵥ A)
    rwa [h₂,← dist_eq_norm_vsub] at h
  have h₃ : (u*i-v*p)^2 = i^2*(u^2+v^2) := by rw [hk,hu]; unfold i; ring
  have h₄ : i*(u*y-v*x) = j*(u*i-v*p) := by rw [hk,hl]; unfold i j; ring
  have h₅ : v*(p^2-i^2) = 2*p*i*u := by
    apply mul_left_cancel₀ (show v ≠ 0 from hv)
    linear_combination h₃
  change 2*p*i*x = p^2*(y+j) - i^2*(y-j)
  apply mul_left_cancel₀ (show v ≠ 0 from hv)
  linear_combination -2*p*h₄ - (y-j)*h₅

lemma reverse {A C X : Pt} :
    ⟪A -ᵥ C,X -ᵥ C⟫ = dist C A^2 - ⟪C -ᵥ A,X -ᵥ A⟫ ∧
    o.areaForm (A -ᵥ C) (X -ᵥ C) = -o.areaForm (C -ᵥ A) (X -ᵥ A) := by
  rw [← vsub_sub_vsub_cancel_right X C A,← neg_vsub_eq_vsub_rev C A,
    inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,← dist_eq_norm_vsub]
  simp only [map_neg, LinearMap.neg_apply,map_sub,o.areaForm_apply_self,neg_zero,sub_zero,and_self,eq_self,neg_sub]

end

omit [Fact (finrank ℝ V = 2)] in
lemma contact_pos {A C X : Pt} {s : Sphere Pt} (hx : Sbtw ℝ A X C)
    (ht : s.IsTangentAt X line[ℝ,A,C]) :
    0 < ⟪C -ᵥ A,s.center -ᵥ A⟫ ∧ ⟪C -ᵥ A,s.center -ᵥ A⟫ < dist C A^2 := by
  have hl := dist_pos.mpr hx.left_ne_right.symm
  have h := axis hx ht
  exact ⟨(div_pos_iff_of_pos_right hl).mp h.1, by rw [sq]; exact (div_lt_iff₀ hl).mp h.2⟩

lemma solve {p q m n b x r s u v : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hb : p+q = b) (hb' : m+n = b)
    (h₁ : 2*p*r*x = p^2*u - r^2*v)
    (h₂ : 2*q*r*(b-x) = q^2*u - r^2*v)
    (h₃ : -(2*m*s*x) = m^2*u - s^2*v)
    (h₄ : -(2*n*s*(b-x)) = n^2*u - s^2*v) :
    s ≠ r ∧ (s-r)*x = s*p-r*m ∧ (s-r)*u = 2*r*s := by
  have k₁ : p*q*(u-2*r) = r^2*v := by
    apply mul_left_cancel₀ (add_pos hp hq).ne'
    linear_combination -q*h₁ - p*h₂ - 2*r*p*q*hb
  have k₂ : m*n*(u+2*s) = s^2*v := by
    apply mul_left_cancel₀ (add_pos hm hn).ne'
    linear_combination -n*h₃ - m*h₄ + 2*s*m*n*hb'
  have k₃ : 2*p*q*(x-p) = r*(p-q)*v := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination q*h₁ + p*k₁
  have k₄ : 2*m*n*(x-m) = -s*(m-n)*v := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination -n*h₃ - m*k₂
  have h₅ : 2*(r+s)*p*q*m*n = (s^2*p*q-r^2*m*n)*v := by
    linear_combination p*q*k₂ - m*n*k₁
  have hv : v ≠ 0 := by
    intro e
    rw [e,mul_zero] at h₅
    exact absurd h₅ (by positivity)
  -- The contacts with AC are symmetric about the midpoint.
  have he : p = n := by
    have eq : m = p+q-n := by linarith
    apply mul_right_cancel₀ (mul_ne_zero hv
      (show r^2*m*n + s^2*p*q + r*s*(p*n+q*m) ≠ 0 by positivity))
    subst m
    linear_combination ((p+q-n)-p)*h₅ - (r+s)*((p+q-n)*n*k₃ - p*q*k₄)
  subst n
  have eq : m = q := by linarith
  subst m
  have h₆ : (s-r)*v = 2*p*q := by
    apply mul_left_cancel₀ (add_pos hr hs).ne'
    linear_combination k₁ - k₂
  refine ⟨fun e ↦ ?_,?_,?_⟩
  · rw [e,sub_self,zero_mul] at h₆
    exact absurd h₆.symm (by positivity)
  · apply mul_left_cancel₀ (show 2*p*q ≠ 0 by positivity)
    linear_combination (s-r)*k₃ + r*(p-q)*h₆
  apply mul_left_cancel₀ (mul_pos hp hq).ne'
  linear_combination (s-r)*k₁ + r^2*h₆

omit [Fact (finrank ℝ V = 2)] in
open AffineSubspace in
/-- A positive homothety with center P takes one sphere to the other.
Its common external tangents are exactly the tangents from P. -/
private lemma homothety_tangents {s t : Sphere Pt} {P : Pt} {k : ℝ}
    (hs : 0 < s.radius) (hk : 0 < k) (hne : k ≠ 1)
    (hr : t.radius = k * s.radius) (hom : t.center -ᵥ P = k • (s.center -ᵥ P)) :
    s.commonExtTangents t = s.tangentsFrom P := by
  ext L
  rw [Sphere.mem_commonExtTangents_iff, Sphere.mem_commonTangents_iff,
    Sphere.mem_tangentsFrom_iff, and_assoc]
  apply and_congr_right
  rintro ⟨X,hx,rfl⟩
  change dist X s.center = s.radius at hx
  rw [dist_eq_norm_vsub V] at hx
  let f (Q : Pt) := ⟪Q -ᵥ X, X -ᵥ s.center⟫
  have fs : f s.center = -s.radius^2 := by
    unfold f
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left, real_inner_self_eq_norm_sq, hx]
  have ft : f t.center = k * f s.center + (1-k) * f P := by
    unfold f
    rw [← vsub_add_vsub_cancel t.center P X, hom, ← vsub_sub_vsub_cancel_right s.center P X,
      inner_add_left, real_inner_smul_left, inner_sub_left]
    ring
  have between (c : ℝ) : f (AffineMap.lineMap s.center t.center c) =
      (1-c)*f s.center + c*f t.center := by
    unfold f
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right t.center s.center X,
      inner_add_left, real_inner_smul_left, inner_sub_left]
    ring
  rw [Sphere.mem_orthRadius_iff_inner_left]
  change _ ↔ f P = 0
  constructor
  · rintro ⟨⟨Y,hy,eq⟩,ex⟩
    have mem : Y ∈ s.orthRadius X := eq ▸ t.self_mem_orthRadius Y
    have e : f Y = 0 := Sphere.mem_orthRadius_iff_inner_left.mp mem
    have le := congrArg AffineSubspace.direction eq.symm
    have v : ∃ a : ℝ, Y -ᵥ t.center = a • (X -ᵥ s.center) := by
      have sub := le.le
      simpa [Submodule.orthogonal_le_orthogonal_iff, Submodule.mem_span_singleton, eq_comm] using sub
    obtain ⟨a,ha⟩ := v
    change dist Y t.center = t.radius at hy
    rw [dist_eq_norm_vsub V, ha, norm_smul, Real.norm_eq_abs, hx, hr] at hy
    have norm : |a| = k := mul_right_cancel₀ hs.ne' hy
    have fa : f t.center = a * f s.center := by
      have h : f Y = a * s.radius^2 + f t.center := by
        unfold f
        rw [← vsub_add_vsub_cancel Y t.center X, ha, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hx]
      rw [fs]; linarith
    rcases le_total 0 a with pos|neg
    · rw [abs_of_nonneg pos] at norm
      rw [norm] at fa
      exact (mul_eq_zero.mp (show (1-k)*f P = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hne.symm)
    · rw [abs_of_nonpos neg] at norm
      rw [show a = -k by linarith] at fa
      have n : s.center ≠ t.center := by
        intro he
        rw [← he,fs] at fa
        nlinarith [mul_pos hk (sq_pos_of_pos hs)]
      let c := 1/(1+k)
      apply (ex (AffineMap.lineMap s.center t.center c) _
        (sbtw_lineMap_iff.mpr ⟨n,by unfold c; exact ⟨by positivity,
          (div_lt_one (by positivity)).mpr (by linarith)⟩⟩)).elim
      rw [Sphere.mem_orthRadius_iff_inner_left]
      change f _ = 0
      rw [between, fa]
      unfold c; field_simp; ring
  · intro e
    rw [e,mul_zero,add_zero] at ft
    let Y := k • (X -ᵥ P) +ᵥ P
    have y : Y -ᵥ t.center = k • (X -ᵥ s.center) := by
      rw [← vsub_sub_vsub_cancel_right Y t.center P, hom, show Y -ᵥ P = _ from
        vadd_vsub _ P, ← smul_sub, vsub_sub_vsub_cancel_right]
    have yy : f Y = 0 := by
      unfold f at e ⊢
      rw [vadd_vsub_assoc, inner_add_left, real_inner_smul_left,
        ← neg_vsub_eq_vsub_rev P X, inner_neg_left, e]
      ring
    constructor
    · refine ⟨Y, ?_, ?_⟩
      · change dist Y t.center = t.radius
        rw [dist_eq_norm_vsub V, y, norm_smul, Real.norm_eq_abs, abs_of_pos hk, hx, hr]
      ext Q
      rw [Sphere.mem_orthRadius_iff_inner_left, Sphere.mem_orthRadius_iff_inner_left, y,
        ← vsub_sub_vsub_cancel_right Q Y X, real_inner_smul_right, inner_sub_left]
      unfold f at yy
      rw [yy,sub_zero,mul_eq_zero,or_iff_right hk.ne']
    · intro Q hQ sb
      obtain ⟨c,⟨l,h⟩,rfl⟩ := sb.mem_image_Ioo
      have z : f _ = 0 := Sphere.mem_orthRadius_iff_inner_left.mp hQ
      rw [between,ft,fs] at z
      exact (add_neg (mul_neg_of_pos_of_neg (by linarith : 0 < 1-c)
        (neg_neg_of_pos (sq_pos_of_pos hs)))
        (mul_neg_of_pos_of_neg l (mul_neg_of_pos_of_neg hk
          (neg_neg_of_pos (sq_pos_of_pos hs))))).ne z

private lemma external {s t : Sphere Pt} {P : Pt}
    (hs : 0 < s.radius) (ht : 0 < t.radius) (hne : s.radius ≠ t.radius)
    (sep : s.radius + t.radius ≤ dist s.center t.center)
    (hom : t.center -ᵥ P = (t.radius/s.radius) • (s.center -ᵥ P)) :
    (s.commonExtTangents t).ncard = 2 ∧ ∀ L ∈ s.commonExtTangents t, P ∈ L := by
  let k := t.radius/s.radius
  have pos : 0 < k := div_pos ht hs
  have kr : t.radius = k * s.radius := (div_mul_cancel₀ _ hs.ne').symm
  have ne : k ≠ 1 := by intro e; rw [e, one_mul] at kr; exact hne kr.symm
  rw [homothety_tangents hs pos ne kr hom]
  refine ⟨Sphere.ncard_tangentsFrom_eq_two_of_radius_lt_dist hs ?_,
    fun _ h ↦ (Sphere.mem_tangentsFrom_iff.mp h).2⟩
  have e : dist s.center t.center = |1-k| * dist P s.center := by
    rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right s.center t.center P, hom]
    rw [show s.center -ᵥ P - k • (s.center -ᵥ P) = (1-k) • (s.center -ᵥ P) by module,
      norm_smul, Real.norm_eq_abs, dist_comm P, dist_eq_norm_vsub V]
  rw [e] at sep
  have a : |1-k| < 1+k := abs_lt.mpr ⟨by linarith,by linarith⟩
  have b := mul_lt_mul_of_pos_right a hs
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (1-k))]

lemma conclude (o : Orientation ℝ V (Fin 2)) {A C : Pt} {s t ω : Sphere Pt}
    (hb : 0 < dist C A) (hs : 0 < s.radius) (ht : 0 < t.radius) (hw : 0 < ω.radius)
    (hi : o.areaForm (C -ᵥ A) (s.center -ᵥ A) = dist C A * s.radius)
    (hj : o.areaForm (C -ᵥ A) (t.center -ᵥ A) = -(dist C A * t.radius))
    {r S : ℝ} (hr : r = dist C A*s.radius) (hS : S = dist C A*t.radius) (hne : S ≠ r)
    (hx : (S-r)*⟪C -ᵥ A,ω.center -ᵥ A⟫ =
      S*⟪C -ᵥ A,s.center -ᵥ A⟫ - r*⟪C -ᵥ A,t.center -ᵥ A⟫)
    (hy : (S-r)*(o.areaForm (C -ᵥ A) (ω.center -ᵥ A) + dist C A*ω.radius) = 2*r*S) :
    ∃ P ∈ ω, (s.commonExtTangents t).ncard = 2 ∧ ∀ L ∈ s.commonExtTangents t, P ∈ L := by
  have sep : s.radius + t.radius ≤ dist s.center t.center := by
    have hk := o.areaForm_le (C -ᵥ A) (s.center -ᵥ t.center)
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      ← vsub_sub_vsub_cancel_right s.center t.center A, map_sub, hi,hj] at hk
    exact le_of_mul_le_mul_left (by linarith) hb
  let P := (S-r)⁻¹ • (S • (s.center -ᵥ A) - r • (t.center -ᵥ A)) +ᵥ A
  have hp : (S-r) • (P -ᵥ A) = S • (s.center -ᵥ A) - r • (t.center -ᵥ A) := by
    unfold P
    rw [vadd_vsub,smul_inv_smul₀ (sub_ne_zero.mpr hne)]
  have hom : t.center -ᵥ P = (t.radius/s.radius) • (s.center -ᵥ P) := by
    apply smul_right_injective V (show r ≠ 0 by rw [hr]; positivity)
    dsimp only
    rw [smul_smul,show r * (t.radius/s.radius) = S by rw [hr,hS]; field_simp,
      ← vsub_sub_vsub_cancel_right t.center P A,← vsub_sub_vsub_cancel_right s.center P A]
    linear_combination (norm := module) hp
  have ne : s.radius ≠ t.radius := fun h ↦ hne (by rw [hr,hS,h])
  refine ⟨P,?_,external hs ht ne sep hom⟩
  have hx' : ⟪C -ᵥ A,P -ᵥ ω.center⟫ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [← vsub_sub_vsub_cancel_right P ω.center A,inner_sub_right,mul_sub,← real_inner_smul_right,
      hp,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hx,sub_self,mul_zero]
  have hy' : o.areaForm (C -ᵥ A) (P -ᵥ ω.center) = dist C A * ω.radius := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [← vsub_sub_vsub_cancel_right P ω.center A,map_sub,mul_sub,
      ← smul_eq_mul,← map_smul,hp,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      hi,hj,← hr,← hS]
    linarith
  have hv := o.inner_sq_add_areaForm_sq (C -ᵥ A) (P -ᵥ ω.center)
  rw [hx',hy',← dist_eq_norm_vsub,← dist_eq_norm_vsub,zero_pow (by decide : 2 ≠ 0),
    zero_add,mul_pow] at hv
  exact mem_sphere.mpr ((sq_eq_sq₀ dist_nonneg hw.le).mp
    (mul_left_cancel₀ (pow_ne_zero 2 hb.ne') hv.symm))

lemma triangle (o : Orientation ℝ V (Fin 2)) {A B C : Pt} {s : Sphere Pt}
    (h : Incircle s A B C) (hb : 0 < o.areaForm (C -ᵥ A) (B -ᵥ A)) :
    o.areaForm (C -ᵥ A) (s.center -ᵥ A) = dist C A * s.radius ∧
    o.areaForm (B -ᵥ A) (s.center -ᵥ A) = -(dist B A * s.radius) ∧
    o.areaForm (B -ᵥ C) (s.center -ᵥ C) = dist B C * s.radius := by
  obtain ⟨X,hx,tx⟩ := h.base
  obtain ⟨Y,hy,ty⟩ := h.first
  obtain ⟨Z,hz,tz⟩ := h.second
  obtain ⟨p,hp,h₁⟩ := along o (B := C) hy
  obtain ⟨q,hq,h₂⟩ := along o (B := B) hx
  obtain ⟨r,hr,h₃⟩ := along o (B := B) hx.symm
  refine ⟨signed_pos o tx.isTangent ty.mem_sphere (h₁.symm ▸ mul_pos hp hb),
    signed_neg o ty.isTangent tx.mem_sphere ?_,signed_pos o tz.isTangent tx.mem_sphere ?_⟩
  · rw [h₂,o.areaForm_swap]
    exact mul_neg_of_pos_of_neg hq (neg_neg_of_pos hb)
  rw [h₃,o.areaForm_swap, (reverse o).2,neg_neg]
  exact mul_pos hr hb

lemma concurrence (o : Orientation ℝ V (Fin 2)) (A B C D E F : Pt) (s t ω : Sphere Pt)
    (h : ConvexQuad o A B C D) (hs : Incircle s A B C) (ht : Incircle t A D C)
    (hw : 0 < ω.radius) (he : Sbtw ℝ B A E) (hf : Sbtw ℝ B C F)
    (te : ω.IsTangentAt E line[ℝ,A,B]) (tf : ω.IsTangentAt F line[ℝ,C,B])
    (hd : ω.IsTangent line[ℝ,A,D]) (hd' : ω.IsTangent line[ℝ,C,D]) :
    ∃ P ∈ ω, (s.commonExtTangents t).ncard = 2 ∧ ∀ L ∈ s.commonExtTangents t, P ∈ L := by
  obtain ⟨hb,hdc,ha,hc⟩ := h
  have hb' : o.areaForm (A -ᵥ C) (B -ᵥ C) < 0 := by
    rw [(reverse o).2]; exact neg_neg_of_pos hb
  have hdc' : 0 < o.areaForm (A -ᵥ C) (D -ᵥ C) := by
    rw [(reverse o).2]; exact neg_pos.mpr hdc
  have ht' : Incircle t C D A := by
    obtain ⟨X,hx,tx⟩ := ht.base
    exact ⟨ht.pos, ht.second, ht.first, X, hx.symm, by rw [Set.pair_comm]; exact tx⟩
  obtain ⟨hi,hbi,hci⟩ := triangle o hs hb
  obtain ⟨hj',hdj',hdj⟩ := triangle o ht' hdc'
  have hj : o.areaForm (C -ᵥ A) (t.center -ᵥ A) = -(dist C A * t.radius) := by
    rw [(reverse o).2,dist_comm A C] at hj'
    exact neg_eq_iff_eq_neg.mp hj'
  have hi' : o.areaForm (A -ᵥ C) (s.center -ᵥ C) = -(dist A C * s.radius) := by
    rw [(reverse o).2,hi,dist_comm A C]
  have hbo := signed_neg o te.isTangent tf.mem_sphere (by
    obtain ⟨p,hp,e⟩ := beyond o (A := A) hf
    rw [e,o.areaForm_swap]
    exact mul_neg_of_pos_of_neg hp (neg_neg_of_pos hb))
  have hco := signed_pos o tf.isTangent te.mem_sphere (by
    obtain ⟨p,hp,e⟩ := beyond o (A := C) he
    rw [e,o.areaForm_swap]
    exact mul_pos hp (neg_pos.mpr hb'))
  have hdo := signed_neg o hd te.mem_sphere (by
    obtain ⟨p,hp,e⟩ := opposite o (B := D) he
    rw [e]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp) ha)
  have hdo' := signed_pos o hd' tf.mem_sphere (by
    obtain ⟨p,hp,e⟩ := opposite o (B := D) hf
    rw [e]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hc)
  have h₁ := equation o hb.ne' hi hbi hbo
  have h₂ := equation o (r := -s.radius) (R := -ω.radius) hb'.ne
    (by rw [mul_neg,hi']) (by rw [mul_neg,neg_neg,hci]) (by rw [mul_neg,neg_neg,hco])
  have h₃ := equation o (r := -t.radius) hdc.ne (by rw [mul_neg,hj])
    (by rw [mul_neg,neg_neg,hdj]) hdo
  have h₄ := equation o (R := -ω.radius) hdc'.ne' hj' hdj' (by rw [mul_neg,neg_neg,hdo'])
  rw [(reverse o (A := A) (C := C)).1, (reverse o (X := ω.center)).1, (reverse o).2,
    dist_comm A C] at h₂ h₄
  obtain ⟨X,hx,tx⟩ := hs.base
  obtain ⟨Y,hy,ty⟩ := ht.base
  obtain ⟨hp,hq⟩ := contact_pos hx tx
  obtain ⟨hm,hn⟩ := contact_pos hy ty
  have hca := dist_pos.mpr hx.left_ne_right.symm
  obtain ⟨hne,hx',hy'⟩ := solve hp (sub_pos.mpr hq) hm (sub_pos.mpr hn)
    (mul_pos hca hs.pos) (mul_pos hca ht.pos) (add_sub_cancel ..) (add_sub_cancel ..)
    h₁ (by linear_combination -h₂) (by linear_combination h₃) (by linear_combination -h₄)
  exact conclude o hca hs.pos ht.pos hw hi hj rfl rfl hne hx' hy'

omit [Fact (finrank ℝ V = 2)] in
private lemma inscribed (T : Triangle ℝ Pt) :
    Incircle T.insphere (T.points 0) (T.points 1) (T.points 2) := by
  have h (i : Fin 3) := T.isTangentAt_insphere_touchpoint i
  have two (f : Fin 2 → Pt) : Set.range f = {f 0, f 1} := by
    ext p; simp [Fin.exists_fin_two, eq_comm]
  simp only [two, Simplex.faceOpposite_point_eq_point_succAbove] at h
  refine ⟨T.inradius_pos, ⟨_,T.sbtw_touchpoint_empty (i₂ := 2) (by decide)
    (by decide) (by decide), h 2⟩, ⟨_,T.sbtw_touchpoint_empty (i₂ := 0) (by decide)
    (by decide) (by decide), ?_⟩, ⟨_,T.sbtw_touchpoint_empty (i₂ := 1) (by decide)
    (by decide) (by decide), h 1⟩⟩
  rw [Set.pair_comm]
  exact h 0

snip end

problem imo2008_p6 (o : Orientation ℝ V (Fin 2)) (A B C D E F : Pt) (ω : Sphere Pt)
    (h : ConvexQuad o A B C D) (_hne : dist B A ≠ dist B C)
    (abc : AffineIndependent ℝ ![A,B,C]) (adc : AffineIndependent ℝ ![A,D,C])
    (hw : 0 < ω.radius) (he : Sbtw ℝ B A E) (hf : Sbtw ℝ B C F)
    (te : ω.IsTangentAt E line[ℝ,A,B]) (tf : ω.IsTangentAt F line[ℝ,C,B])
    (hd : ω.IsTangent line[ℝ,A,D]) (hd' : ω.IsTangent line[ℝ,C,D]) :
    let s := (⟨_,abc⟩ : Triangle ℝ Pt).insphere
    let t := (⟨_,adc⟩ : Triangle ℝ Pt).insphere
    ∃ P ∈ ω, (s.commonExtTangents t).ncard = 2 ∧ ∀ L ∈ s.commonExtTangents t, P ∈ L := by
  exact concurrence o A B C D E F _ _ ω h (inscribed (⟨_,abc⟩ : Triangle ℝ Pt))
    (inscribed (⟨_,adc⟩ : Triangle ℝ Pt)) hw he hf te tf hd hd'

end Imo2008P6
