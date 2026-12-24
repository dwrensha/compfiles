/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2019, Problem 6

The incircle of an acute triangle ABC with AB ≠ AC touches BC, CA, AB at
D, E, F. Let R be its second intersection with the perpendicular to EF
through D, and P the second intersection with AR. If the circumcircles of
PCE and PBF intersect again at Q, show that DI and PQ meet on the
perpendicular to AI through A, where I is the incenter.
-/

namespace Imo2019P6

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

snip begin

-- As in https://eulersolve.org/imo/2019/6/ we compute the radical axis.
-- We use the orthogonal basis a = IA, v = FE/2 with origin I.

lemma perpendicular {a v w : V} (ha : a ≠ 0) (hv : v ≠ 0) (ho : ⟪a,v⟫ = 0)
    (hw : ⟪w,v⟫ = 0) : w = (⟪w,a⟫ / ‖a‖^2) • a := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have h := o.inner_mul_areaForm_sub v w a
  rw [real_inner_comm w v, real_inner_comm a v, hw, ho, zero_mul, mul_zero, sub_zero] at h
  have h₁ := (mul_eq_zero.mp h.symm).resolve_left
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
  let z := w - (⟪w,a⟫ / ‖a‖^2) • a
  have h₂ : ⟪z,a⟫ = 0 := by
    unfold z
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)), sub_self]
  have h₃ : o.areaForm z a = 0 := by
    simp [z,map_sub,map_smul,h₁]
  have h₄ := o.inner_sq_add_areaForm_sq z a
  rw [h₂,h₃,zero_pow (by decide : 2 ≠ 0),zero_add] at h₄
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h₄.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)))))

omit [Fact (finrank ℝ V = 2)] in
lemma ratio {A E C : Pt} (h : Sbtw ℝ A E C) :
    dist C E • (A -ᵥ E) = -(dist A E • (C -ᵥ E)) := by
  obtain ⟨t, ⟨ht,ht'⟩,rfl⟩ := h.mem_image_Ioo
  rw [dist_eq_norm_vsub V, dist_eq_norm_vsub V A, AffineMap.left_vsub_lineMap,
    AffineMap.right_vsub_lineMap, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ht, abs_of_pos (sub_pos.mpr ht'), ← neg_vsub_eq_vsub_rev C A, norm_neg]
  module

omit [Fact (finrank ℝ V = 2)] in
lemma tangent {s : Sphere Pt} {A E C : Pt} (h : s.IsTangentAt E line[ℝ,A,C]) :
    ⟪E -ᵥ s.center,A -ᵥ s.center⟫ = s.radius^2 := by
  have ht := h.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A C)
  rw [← vsub_sub_vsub_cancel_right A E s.center, inner_sub_right, real_inner_self_eq_norm_sq,
    ← dist_eq_norm_vsub, mem_sphere.mp h.mem_sphere] at ht
  exact sub_eq_zero.mp ht

lemma contacts {a e f : V} {h r : ℝ} (ha : a ≠ 0)
    (he : ‖e‖ = r) (hf : ‖f‖ = r) (hne : e ≠ f)
    (he' : ⟪e,a⟫ = r^2) (hf' : ⟪f,a⟫ = r^2) (hh : h = r^2 / ‖a‖^2) :
    ∃ v : V, v ≠ 0 ∧ ⟪a,v⟫ = 0 ∧ e = h • a + v ∧ f = h • a - v ∧
      ‖v‖^2 = h*(1-h)*‖a‖^2 := by
  have ho : ⟪a,e-f⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, he',hf',sub_self]
  have hw : ⟪e+f,e-f⟫ = 0 := by
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_comm f e,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he,hf]
    ring
  have hk := perpendicular ha (sub_ne_zero.mpr hne) ho hw
  rw [inner_add_left, he', hf', add_div, ← hh] at hk
  let v := (2:ℝ)⁻¹ • (e-f)
  have h₁ : e = h • a + v := by
    unfold v
    linear_combination (norm := module) (2:ℝ)⁻¹ • hk
  have h₂ : f = h • a - v := by
    unfold v
    linear_combination (norm := module) (2:ℝ)⁻¹ • hk
  have h₃ : ⟪a,v⟫ = 0 := by unfold v; rw [real_inner_smul_right,ho,mul_zero]
  refine ⟨v,smul_ne_zero (by norm_num) (sub_ne_zero.mpr hne),h₃,h₁,h₂,?_⟩
  have h₄ : ‖e‖^2 = r^2 := by rw [he]
  rw [h₁,norm_add_sq_real,norm_smul, Real.norm_eq_abs,real_inner_smul_left,h₃,
    mul_zero, mul_zero, add_zero] at h₄
  have h₅ := (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))).mp hh
  rw [mul_pow,sq_abs] at h₄
  linarith

omit [Fact (finrank ℝ V = 2)] in
lemma coord {A B C D E F I : Pt} {v : V}
    (hd : Sbtw ℝ B D C) (he : Sbtw ℝ A E C) (hf : Sbtw ℝ A F B)
    (ha : dist A F = dist A E) (hb : dist B D = dist B F) (hc : dist C D = dist C E)
    (ho : ⟪A -ᵥ I,v⟫ = 0) (he' : ⟪E -ᵥ I,v⟫ = ‖v‖^2) (hf' : ⟪F -ᵥ I,v⟫ = -‖v‖^2) :
    ⟪D -ᵥ I,v⟫ = ((dist B F - dist C E)/(dist B F + dist C E))*‖v‖^2 := by
  have eq {X Y Z : Pt} (h : Sbtw ℝ X Y Z) :
      dist Z Y * (⟪X -ᵥ I,v⟫ - ⟪Y -ᵥ I,v⟫) =
        -(dist X Y * (⟪Z -ᵥ I,v⟫ - ⟪Y -ᵥ I,v⟫)) := by
    rw [← inner_sub_left, ← inner_sub_left, vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      ← real_inner_smul_left, ← real_inner_smul_left, ratio h, inner_neg_left]
  have h₁ := eq hd
  have h₂ := eq he
  have h₃ := eq hf
  rw [hb,hc] at h₁
  rw [ho,he'] at h₂
  rw [ho,hf',ha] at h₃
  rw [div_mul_eq_mul_div, eq_div_iff (add_pos (dist_pos.mpr hf.right_ne)
    (dist_pos.mpr he.right_ne)).ne']
  apply mul_left_cancel₀ (dist_ne_zero.mpr he.left_ne)
  linear_combination -dist A E*h₁ + dist B F*h₂ + dist C E*h₃

lemma second {a v d r : V} {z : ℝ} (ha : a ≠ 0) (hv : v ≠ 0) (ho : ⟪a,v⟫ = 0)
    (hd : ⟪d,v⟫ = z*‖v‖^2) (hr : ⟪r-d,v⟫ = 0) (he : ‖d‖ = ‖r‖) (hne : d ≠ r) :
    ∃ k : ℝ, k ≠ 0 ∧ d = (-k) • a + z • v ∧ r = k • a + z • v := by
  have line {x : V} (hx : ⟪x,v⟫ = z*‖v‖^2) : ∃ k : ℝ, x = k • a + z • v := by
    have hy : ⟪x - z • v,v⟫ = 0 := by
      rw [inner_sub_left, hx, real_inner_smul_left, real_inner_self_eq_norm_sq,sub_self]
    exact ⟨_, sub_eq_iff_eq_add.mp (perpendicular ha hv ho hy)⟩
  rw [inner_sub_left,hd,sub_eq_zero] at hr
  obtain ⟨l,hl⟩ := line hd
  obtain ⟨k,hk⟩ := line hr
  have h : ‖d‖^2 = ‖r‖^2 := by rw [he]
  rw [hl,hk,norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,norm_smul k,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow |k|,
    sq_abs,sq_abs] at h
  have h' : (l-k)*(l+k) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    linarith
  have hl' := (mul_eq_zero.mp h').resolve_left
    (sub_ne_zero.mpr (fun e ↦ hne (by rw [hl,hk,e])))
  rw [eq_neg_of_add_eq_zero_left hl'] at hl
  exact ⟨k,fun e ↦ hne (by rw [hl,hk,e,neg_zero]),hl,hk⟩

omit [Fact (finrank ℝ V = 2)] in
lemma parameter {A R P I : Pt} {v : V} {h k t : ℝ}
    (ha : A ≠ I) (hp : P -ᵥ A = t • (R -ᵥ A)) (he : dist P I = dist R I)
    (hr : R -ᵥ I = k • (A -ᵥ I) + v) (ho : ⟪A -ᵥ I,v⟫ = 0)
    (hh : dist R I ^ 2 = h * ‖A -ᵥ I‖^2) (hne : R ≠ P) :
    t*(1+h-2*k) = 1-h ∧ k ≠ h := by
  have ht : t ≠ 1 := fun e ↦ hne ((vsub_left_injective A) (by dsimp only; rw [hp,e,one_smul]))
  have he' : ‖P -ᵥ I‖^2 = h * ‖A -ᵥ I‖^2 := by rw [← dist_eq_norm_vsub, he, hh]
  have hr' : ⟪R -ᵥ I,A -ᵥ I⟫ = k * ‖A -ᵥ I‖^2 := by
    rw [hr, inner_add_left,real_inner_smul_left,real_inner_comm _ v,
      real_inner_self_eq_norm_sq,ho,add_zero]
  have hn := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr ha)
  have hn' : 0 < ‖R -ᵥ A‖^2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr
      (show R ≠ A from fun e ↦ hne (by
        have ht' : P = A := vsub_eq_zero_iff_eq.mp (by rw [hp,e,vsub_self,smul_zero])
        exact e.trans ht'.symm))))
  have hd : ‖R -ᵥ A‖^2 = (1+h-2*k)*‖A -ᵥ I‖^2 := by
    rw [← vsub_sub_vsub_cancel_right R A I,norm_sub_sq_real,hr',← dist_eq_norm_vsub,hh]
    ring
  rw [← vsub_add_vsub_cancel P A I,hp,norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,hd,real_inner_smul_left,← vsub_sub_vsub_cancel_right R A I,inner_sub_left,
    hr',real_inner_self_eq_norm_sq] at he'
  have hx : t*(1+h-2*k) = 1-h := by
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ht) (pow_ne_zero 2 hn))
    linear_combination he'
  refine ⟨hx,?_⟩
  intro e
  rw [e, show 1+h-2*h = 1-h by ring] at hx hd
  rw [hd] at hn'
  exact ht (mul_right_cancel₀ (left_ne_zero_of_mul hn'.ne') (by rw [hx,one_mul]))

noncomputable def form (I O : Pt) : V →ₗ[ℝ] ℝ := (2:ℝ) • innerₛₗ ℝ (I -ᵥ O)

omit [Fact (finrank ℝ V = 2)] in
lemma form_apply (I O : Pt) (x : V) : form I O x = 2*⟪I -ᵥ O,x⟫ := rfl

omit [Fact (finrank ℝ V = 2)] in
lemma chord {s : Sphere Pt} {X P : Pt} (hx : X ∈ s) (hp : P ∈ s) (I : Pt) :
    form I s.center (X -ᵥ P) = -(‖X -ᵥ I‖^2 - ‖P -ᵥ I‖^2) := by
  have he := (mem_sphere.mp hx).trans (mem_sphere.mp hp).symm
  have h : ‖X -ᵥ s.center‖^2 = ‖P -ᵥ s.center‖^2 := by
    rw [← dist_eq_norm_vsub,← dist_eq_norm_vsub,he]
  rw [← vsub_add_vsub_cancel X I s.center, ← vsub_add_vsub_cancel P I s.center,
    norm_add_sq_real,norm_add_sq_real,real_inner_comm (I -ᵥ s.center) _,
    real_inner_comm (I -ᵥ s.center) _] at h
  rw [form_apply, ← vsub_sub_vsub_cancel_right X P I, inner_sub_right]
  linarith

omit [Fact (finrank ℝ V = 2)] in
lemma projection {s Γ : Sphere Pt} {A C E P : Pt} (he : Sbtw ℝ A E C)
    (ht : s.IsTangentAt E line[ℝ,A,C]) (hp : P ∈ s)
    (hp' : P ∈ Γ) (he' : E ∈ Γ) (hc' : C ∈ Γ) :
    form s.center Γ.center (A -ᵥ P) = dist A E * dist C E ∧
      form s.center Γ.center (E -ᵥ P) = 0 := by
  have h₁ := chord hc' he' s.center
  have h₂ := chord he' hp' s.center
  rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.mp ht.mem_sphere,
    ht.dist_sq_eq_of_mem (right_mem_affineSpan_pair ℝ A C)] at h₁
  rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.mp ht.mem_sphere,
    mem_sphere.mp hp, sub_self,neg_zero] at h₂
  have h := congrArg (form s.center Γ.center) (ratio he)
  rw [map_smul, map_neg, map_smul, smul_eq_mul, smul_eq_mul,h₁] at h
  rw [← vsub_add_vsub_cancel A E P, map_add, h₂, add_zero]
  refine ⟨?_,rfl⟩
  apply mul_left_cancel₀ (dist_ne_zero.mpr he.right_ne)
  linear_combination h

omit [Fact (finrank ℝ V = 2)] in
lemma slope {A E P I : Pt} {v : V} {h k t z m : ℝ}
    (he : E -ᵥ I = h • (A -ᵥ I) + v)
    (hp : P -ᵥ A = t • (((k-1) • (A -ᵥ I)) + z • v))
    (ht : t*(1+h-2*k) = 1-h) (ht' : t ≠ 0)
    (f : V →ₗ[ℝ] ℝ) (hm : f (A -ᵥ P) = m) (hf : f (E -ᵥ P) = 0) :
    (k-1+(1-h)*z) * f v = (k-h)*m := by
  have h₁ : f (E -ᵥ A) = -m := by
    rw [← vsub_sub_vsub_cancel_right E A P,map_sub,hf,hm,zero_sub]
  rw [← vsub_sub_vsub_cancel_right E A I, he, map_sub, map_add, map_smul, smul_eq_mul] at h₁
  rw [← neg_vsub_eq_vsub_rev P A, hp,map_neg,map_smul,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at hm
  apply mul_left_cancel₀ ht'
  linear_combination t*(k-1)*h₁ + (h-1)*hm + m*ht

lemma algebra {h k z m n g j : ℝ} (hk : k ≠ h)
    (hz : z*(m+n) = n-m)
    (h₁ : k^2+z^2*h*(1-h)=h)
    (h₂ : (k-1+(1-h)*z)*g = (k-h)*m)
    (h₃ : (k-1-(1-h)*z)*(-j) = (k-h)*n) :
    g-j = -k*(m+n) := by
  have h₄ : h*(k-1+(1-h)*z)*(k-1-(1-h)*z) = (k-h)^2 := by
    linear_combination -(1-h)*h₁
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hk))
  rw [← h₄]
  linear_combination h*(k-1-(1-h)*z)*h₂ + h*(k-1+(1-h)*z)*h₃ +
    k*(m+n)*h₄ - h*(1-h)*z*(k-h)*hz + (k-h)*(m+n)*h₁

lemma axis {A P Q X : Pt} {f g : V →ₗ[ℝ] ℝ}
    (hne : P ≠ Q) (ha : f (A -ᵥ P) ≠ g (A -ᵥ P))
    (hq : f (Q -ᵥ P) = g (Q -ᵥ P)) (hx : f (X -ᵥ P) = g (X -ᵥ P)) :
    X ∈ line[ℝ,P,Q] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let s := {Y : Pt | f (Y -ᵥ P) = g (Y -ᵥ P)}
  have hc : Collinear ℝ s := by
    rw [collinear_iff_finrank_le_one]
    have hn : vectorSpan ℝ s ≠ ⊤ := by
      have hl : vectorSpan ℝ s ≤ LinearMap.ker (f-g) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨U,hU,W,hW,rfl⟩
        dsimp only
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
          ← vsub_sub_vsub_cancel_right U W P,map_sub,map_sub,sub_eq_zero]
        exact congrArg₂ (· - ·) hU hW
      intro e
      have h := hl (show A -ᵥ P ∈ vectorSpan ℝ s by rw [e]; trivial)
      exact ha (sub_eq_zero.mp (LinearMap.mem_ker.mp h))
    simpa only [show finrank ℝ V = 2 from Fact.out, Nat.lt_succ_iff] using Submodule.finrank_lt hn
  exact hc.mem_affineSpan_of_mem_of_ne (by simp [s]) hq hx hne

snip end

problem imo2019_p6 (s Γ Δ : Sphere Pt) (A B C D E F R P Q : Pt)
    (hs : 0 < s.radius) (ha : dist A B ≠ dist A C)
    (hd : Sbtw ℝ B D C) (he : Sbtw ℝ A E C) (hf : Sbtw ℝ A F B)
    (td : s.IsTangentAt D line[ℝ,B,C]) (te : s.IsTangentAt E line[ℝ,A,C])
    (tf : s.IsTangentAt F line[ℝ,A,B])
    (hef : E ≠ F) (hr : R ∈ s) (hr' : R ≠ D) (ho : ⟪R -ᵥ D,E -ᵥ F⟫ = 0)
    (hp : P ∈ s) (hp' : R ≠ P) (hp'' : P ∈ line[ℝ,A,R])
    (h₁ : P ∈ Γ) (h₂ : C ∈ Γ) (h₃ : E ∈ Γ)
    (h₄ : P ∈ Δ) (h₅ : B ∈ Δ) (h₆ : F ∈ Δ)
    (hq : Q ∈ Γ) (hq' : Q ∈ Δ) (hne : P ≠ Q) :
    ∃ X : Pt, X ∈ line[ℝ,D,s.center] ∧ X ∈ line[ℝ,P,Q] ∧
      ⟪X -ᵥ A,A -ᵥ s.center⟫ = 0 := by
  let I := s.center
  let a := A -ᵥ I
  let h := s.radius^2 / ‖a‖^2
  let m := dist C E
  let n := dist B F
  let l := dist A E
  let z := (n-m)/(n+m)
  have hA := left_mem_affineSpan_pair ℝ A C
  have hB := left_mem_affineSpan_pair ℝ A B
  have h₇ := tf.dist_eq_of_mem_of_mem te hB hA
  have h₈ := td.dist_eq_of_mem_of_mem tf (left_mem_affineSpan_pair ℝ B C)
    (right_mem_affineSpan_pair ℝ A B)
  have h₉ := td.dist_eq_of_mem_of_mem te (right_mem_affineSpan_pair ℝ B C)
    (right_mem_affineSpan_pair ℝ A C)
  have hl : 0 < l := dist_pos.mpr he.left_ne
  have hm : 0 < m := dist_pos.mpr he.right_ne
  have hn : 0 < n := dist_pos.mpr hf.right_ne
  have hmn : m ≠ n := by
    intro e
    apply ha
    rw [← hf.wbtw.dist_add_dist,← he.wbtw.dist_add_dist,h₇,dist_comm F B,dist_comm E C]
    exact congrArg _ e.symm
  have hai : A ≠ I := dist_pos.mp (lt_trans hs (te.radius_lt_dist_center hA he.left_ne))
  have han : a ≠ 0 := vsub_ne_zero.mpr hai
  have norm {Y : Pt} (hy : Y ∈ s) : ‖Y -ᵥ I‖ = s.radius := by
    rw [← dist_eq_norm_vsub]; exact mem_sphere.mp hy
  obtain ⟨v,hv,hav,ve,vf,hvv⟩ := contacts (h := h) han (norm te.mem_sphere)
    (norm tf.mem_sphere) ((vsub_left_injective I).ne hef) (tangent te) (tangent tf) rfl
  have hdz : ⟪D -ᵥ I,v⟫ = z*‖v‖^2 := coord hd he hf h₇ h₈ h₉ hav
    (by rw [ve,inner_add_left,real_inner_smul_left,hav,mul_zero,zero_add,real_inner_self_eq_norm_sq])
    (by rw [vf,inner_sub_left,real_inner_smul_left,hav,mul_zero,zero_sub,real_inner_self_eq_norm_sq])
  have hrv : ⟪(R -ᵥ I) - (D -ᵥ I),v⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right E F I,ve,vf,inner_sub_right,inner_add_right,inner_sub_right] at ho
    rw [vsub_sub_vsub_cancel_right]
    linarith
  obtain ⟨k,hk,vd,vr⟩ := second han hv hav hdz hrv
    ((norm td.mem_sphere).trans (norm hr).symm) ((vsub_left_injective I).ne hr'.symm)
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp''
  have vp : P -ᵥ A = t • (R -ᵥ A) := by rw [← ht,AffineMap.lineMap_vsub_left]
  have ht' : t ≠ 0 := by
    intro e
    have hpa := vsub_eq_zero_iff_eq.mp (show P -ᵥ A = (0:V) by rw [vp,e,zero_smul])
    exact he.left_ne (te.eq_of_mem_of_mem (hpa ▸ hp) hA)
  have hrh : dist R I ^ 2 = h * ‖a‖^2 := by
    rw [show dist R I = s.radius from mem_sphere.mp hr]
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr han))).symm
  obtain ⟨ht₁,hkh⟩ := parameter hai vp ((mem_sphere.mp hp).trans (mem_sphere.mp hr).symm)
    vr (by rw [real_inner_smul_right,hav,mul_zero]) hrh hp'
  have hrel : k^2+z^2*h*(1-h)=h := by
    rw [dist_eq_norm_vsub V, vr, norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      hav,mul_zero,mul_zero,mul_zero,add_zero,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,hvv] at hrh
    apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr han))
    linear_combination hrh
  let f := form I Γ.center
  let g := form I Δ.center
  obtain ⟨hfa,hfe⟩ := projection he te hp h₁ h₃ h₂
  obtain ⟨hga,hgf⟩ := projection hf tf hp h₄ h₆ h₅
  rw [h₇] at hga
  have vp' : P -ᵥ A = t • ((k-1) • a + z • v) := by
    rw [vp,← vsub_sub_vsub_cancel_right R A I,vr]
    module
  have hsl := slope ve vp' ht₁ ht' f hfa hfe
  have hsr := slope (v := -v) (z := -z) (t := t) (k := k) (h := h) (E := F)
    (I := I) (A := A) (P := P) (by rw [vf, sub_eq_add_neg])
    (by rw [neg_smul,smul_neg,neg_neg]; exact vp') ht₁ ht' g hga hgf
  rw [mul_neg (1-h),map_neg,← sub_eq_add_neg] at hsr
  have hz : z*(n+m) = n-m := div_mul_cancel₀ _ (add_pos hn hm).ne'
  have hdiff : f v - g v = -k*(l*m+l*n) := algebra hkh
    (by linear_combination l*hz) hrel hsl hsr
  let X := (-k)⁻¹ • (D -ᵥ I) +ᵥ I
  have hx : X -ᵥ A = (-z/k) • v := by
    rw [← vsub_sub_vsub_cancel_right X A I, show X -ᵥ I = (-k)⁻¹ • (D -ᵥ I) from vadd_vsub ..,
      vd,smul_add,inv_smul_smul₀ (neg_ne_zero.mpr hk),add_sub_cancel_left,smul_smul,
      inv_neg,neg_mul,div_eq_inv_mul,mul_neg]
  refine ⟨X,?_,?_,?_⟩
  · rw [Set.pair_comm]
    exact vadd_left_mem_affineSpan_pair.mpr ⟨_,rfl⟩
  · apply axis (A := A) (f := f) (g := g) hne
    · exact fun e ↦ hmn (mul_left_cancel₀ hl.ne' (hfa.symm.trans (e.trans hga)))
    · exact (chord hq h₁ I).trans (chord hq' h₄ I).symm
    rw [← vsub_add_vsub_cancel X A P,hx,map_add,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,show f (A -ᵥ P) = l*m from hfa, show g (A -ᵥ P) = l*n from hga]
    field_simp
    linear_combination -z*hdiff + k*l*hz
  rw [hx,real_inner_smul_left,real_inner_comm]
  exact mul_eq_zero_of_right _ hav

end Imo2019P6
