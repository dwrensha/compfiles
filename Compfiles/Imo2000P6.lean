/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2000, Problem 6

Let H, K, L be the altitude feet of an acute triangle ABC, and X, Y, Z
the points where its incircle touches BC, CA, AB respectively. Show that
reflecting HK in XY, KL in YZ, and LH in ZX gives the sides of a triangle
inscribed in the incircle.
-/

namespace Imo2000P6

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

/-- Altitude foot H and contact point X on BC. The strict betweenness
of all three feet expresses acuteness. -/
structure Side (s : Sphere Pt) (A B C H X : Pt) : Prop where
  foot : Sbtw ℝ B H C
  alt : ∀ W ∈ line[ℝ,B,C], ⟪W -ᵥ H, A -ᵥ H⟫ = 0
  touch : Sbtw ℝ B X C
  tan : s.IsTangentAt X line[ℝ,B,C]

variable [Fact (finrank ℝ V = 2)]

snip begin

-- The reflected line is homothetic to AB, as in https://eulersolve.org/imo/2000/6/.
-- Instead of using the circumcenter we construct each vertex by reflecting a radius.

omit [Fact (finrank ℝ V = 2)] in
lemma Side.symm {s : Sphere Pt} {A B C H X : Pt} (h : Side s A B C H X) :
    Side s A C B H X := by
  refine ⟨h.foot.symm, ?_, h.touch.symm, ?_⟩
  · rw [Set.pair_comm]; exact h.alt
  rw [Set.pair_comm]; exact h.tan

omit [Fact (finrank ℝ V = 2)] in
lemma distinct {A B C H K : Pt} (hn : ¬ Collinear ℝ ({A,B,C} : Set Pt))
    (h : Sbtw ℝ B H C) (k : Sbtw ℝ A K C) : H ≠ K := by
  rintro rfl
  exact hn (collinear_triple_of_mem_affineSpan_pair k.left_mem_affineSpan
    h.left_mem_affineSpan (left_mem_affineSpan_pair ℝ C H))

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

lemma area {a b : V} {r : ℝ} (ha : ‖a‖ = r) (hb : ‖b‖ = r)
    (hne : a ≠ b) (hne' : a+b ≠ 0) : o.areaForm a b ≠ 0 := by
  have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne')
  have k := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_add_sq_real, ha, hb] at h
  rw [norm_sub_sq_real, ha, hb] at k
  intro e
  have h₁ := o.inner_sq_add_areaForm_sq a b
  rw [e,ha,hb] at h₁
  nlinarith [mul_pos h k]

include o in
lemma total {a b w : V} {q r : ℝ} (ha : ‖a‖ = r) (hb : ‖b‖ = r) (hr : 0 < r)
    (hne : a ≠ b) (hwa : ⟪w,a⟫ = -r^2) (hwb : ⟪w,b⟫ = -r^2)
    (hq : ⟪a,b⟫ = -q * r^2) : a+b = (q-1) • w := by
  have hne' : a+b ≠ 0 := by
    intro h
    have ht := congrArg (fun z ↦ ⟪w,z⟫) h
    simp [inner_add_right, hwa, hwb] at ht
    nlinarith
  let z := a+b-(q-1) • w
  have h₁ : ⟪z,a⟫ = 0 := by
    unfold z
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, hwa,
      real_inner_comm a b, hq, real_inner_self_eq_norm_sq, ha]
    ring
  have h₂ : ⟪z,b⟫ = 0 := by
    unfold z
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, hwb, hq,
      real_inner_self_eq_norm_sq, hb]
    ring
  have h₃ := o.inner_mul_areaForm_sub z a b
  rw [h₁, h₂, zero_mul, mul_zero, sub_zero] at h₃
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h₃.symm).resolve_right (area o ha hb hne hne'))))

end

omit [Fact (finrank ℝ V = 2)] in
lemma side_dot {s : Sphere Pt} {A B C H X : Pt} (h : Side s A B C H X) :
    ⟪s.center -ᵥ C, X -ᵥ s.center⟫ = -s.radius ^ 2 := by
  have ht := h.tan.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ B C)
  rw [← vsub_sub_vsub_cancel_right C X s.center, inner_sub_left, real_inner_self_eq_norm_sq,
    ← dist_eq_norm_vsub, mem_sphere.mp h.tan.mem_sphere] at ht
  rw [← neg_vsub_eq_vsub_rev C s.center, inner_neg_left, sub_eq_zero.mp ht]

omit [Fact (finrank ℝ V = 2)] in
lemma scale {A C H X : Pt} {a b w : V} {q : ℝ}
    (ha : A -ᵥ C = a) (hx : X -ᵥ C = b)
    (hh : H -ᵥ C = w) (hne : X ≠ C) (h : ⟪C -ᵥ H,A -ᵥ H⟫ = 0)
    (h' : H ∈ line[ℝ,C,X]) (hh' : H ≠ C) (hk : ⟪a,b⟫ = q*‖b‖^2) :
    w = q • b := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h'
  have he : w = t • b := by rw [← hh, ← ht, AffineMap.lineMap_vsub_left,hx]
  have hn : t ≠ 0 := fun e ↦ hh' (vsub_eq_zero_iff_eq.mp (hh.trans
    (he.trans (by rw [e,zero_smul]))))
  have hb : ‖b‖ ≠ 0 := by rw [← hx, ← dist_eq_norm_vsub]; exact dist_ne_zero.mpr hne
  rw [← neg_vsub_eq_vsub_rev H C, ← vsub_sub_vsub_cancel_right A H C, ha, hh, he,
    inner_neg_left, neg_eq_zero, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b, hk] at h
  rw [he, mul_right_cancel₀ (pow_ne_zero 2 hb) (sub_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left hn)).symm]

lemma reflected {s : Sphere Pt} {A B C H K X Y : Pt} (hr : 0 < s.radius)
    (h : Side s A B C H X) (k : Side s B A C K Y) (hne : X ≠ Y) {q : ℝ}
    (hq : ⟪X -ᵥ s.center,Y -ᵥ s.center⟫ = -q * s.radius^2) :
    reflection line[ℝ,X,Y] H -ᵥ s.center = (-q) • (A -ᵥ s.center) := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have h₁ : ‖X -ᵥ s.center‖ = s.radius := by rw [← dist_eq_norm_vsub, mem_sphere.mp h.tan.mem_sphere]
  have h₂ : ‖Y -ᵥ s.center‖ = s.radius := by rw [← dist_eq_norm_vsub, mem_sphere.mp k.tan.mem_sphere]
  have ht := total o h₁ h₂ hr ((vsub_left_injective s.center).ne hne)
    (side_dot h) (side_dot k) hq
  let x := X -ᵥ C
  let y := Y -ᵥ C
  let w := s.center -ᵥ C
  have ht' : y = (1+q) • w - x := by
    rw [← vsub_sub_vsub_cancel_right X s.center C, ← vsub_sub_vsub_cancel_right Y s.center C] at ht
    unfold x y w
    linear_combination (norm := module) ht
  have hk : ⟪y,x⟫ = q * ‖x‖^2 := by
    have hw := h.tan.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ B C)
    rw [← neg_vsub_eq_vsub_rev X C, ← vsub_sub_vsub_cancel_right X s.center C, inner_neg_left,
      neg_eq_zero, inner_sub_right, real_inner_self_eq_norm_sq] at hw
    rw [ht', inner_sub_left, real_inner_smul_left, real_inner_comm x w,
      real_inner_self_eq_norm_sq, show ⟪x,w⟫ = ‖x‖^2 from (sub_eq_zero.mp hw).symm]
    ring
  obtain ⟨t,he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp k.touch.left_mem_affineSpan
  have ha : A -ᵥ C = t • y := by rw [← he, AffineMap.lineMap_vsub_left]
  have hm : H ∈ line[ℝ,C,X] := by
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ B C)
      h.touch.wbtw.mem_affineSpan h.touch.right_ne]
    exact h.foot.wbtw.mem_affineSpan
  have hp : H -ᵥ C = (t*q) • x := scale ha rfl rfl h.touch.ne_right
    (h.alt C (right_mem_affineSpan_pair ..)) hm h.foot.ne_right
    (by rw [real_inner_smul_left, hk, mul_assoc])
  have hx : ‖x‖ = ‖y‖ := by
    rw [show x = X -ᵥ C from rfl, show y = Y -ᵥ C from rfl,
      ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm X C, dist_comm Y C]
    exact h.tan.dist_eq_of_mem_of_mem k.tan (right_mem_affineSpan_pair ..)
      (right_mem_affineSpan_pair ..)
  have hxy := swap hx ((vsub_left_injective C).ne hne)
  have hl : (line[ℝ,X,Y]).direction = ℝ ∙ (x-y) := by
    rw [direction_affineSpan, vectorSpan_pair, ← vsub_sub_vsub_cancel_right X Y C]
  rw [reflection_apply_of_mem _ _ (left_mem_affineSpan_pair ℝ X Y)]
  simp only [hl]
  rw [ ← vsub_sub_vsub_cancel_right H X C, hp,
    map_sub, map_smul, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right X s.center C,
    ← vsub_sub_vsub_cancel_right A s.center C, ha]
  change (t*q) • Submodule.reflection (ℝ ∙ (x-y)) x -
    Submodule.reflection (ℝ ∙ (x-y)) x + (x-w) = (-q) • (t • y - w)
  rw [hxy, ht']
  module

noncomputable def vertex (I X Y Z : Pt) : Pt :=
  -Submodule.reflection (ℝ ∙ (Y -ᵥ Z)) (X -ᵥ I) +ᵥ I

omit [Fact (finrank ℝ V = 2)] in
lemma vertex_comm (I X Y Z : Pt) : vertex I X Y Z = vertex I X Z Y := by
  have h : (ℝ ∙ (Y -ᵥ Z)) = ℝ ∙ (Z -ᵥ Y) := by
    rw [← neg_vsub_eq_vsub_rev Z Y, ← Set.neg_singleton, Submodule.span_neg]
  simp only [vertex, h]

omit [Fact (finrank ℝ V = 2)] in
lemma vertex_mem {s : Sphere Pt} {X : Pt} (h : X ∈ s) (Y Z : Pt) :
    vertex s.center X Y Z ∈ s := by
  rw [vertex, mem_sphere, dist_eq_norm_vsub V, vadd_vsub, norm_neg,
    LinearIsometryEquiv.norm_map, ← dist_eq_norm_vsub, mem_sphere.mp h]

omit [Fact (finrank ℝ V = 2)] in
lemma vertex_dot {s : Sphere Pt} {Y Z : Pt} (X : Pt) (hy : Y ∈ s) (hz : Z ∈ s) (hne : Y ≠ Z) :
    ⟪vertex s.center X Y Z -ᵥ s.center, Z -ᵥ s.center⟫ = ⟪X -ᵥ s.center,Y -ᵥ s.center⟫ := by
  have h := swap (show ‖Y -ᵥ s.center‖ = ‖Z -ᵥ s.center‖ by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, mem_sphere.mp hy, mem_sphere.mp hz])
    ((vsub_left_injective s.center).ne hne)
  rw [vsub_sub_vsub_cancel_right] at h
  have he := (Submodule.reflection (ℝ ∙ (Y -ᵥ Z))).inner_map_map (X -ᵥ s.center) (Y -ᵥ s.center)
  rw [h, inner_neg_right] at he
  rw [vertex, vadd_vsub, inner_neg_left, he]

lemma vertex_ne {s : Sphere Pt} {A B C H K X Y Z : Pt} (hr : 0 < s.radius)
    (h : Side s A B C H X) (k : Side s B A C K Y) (hz : Z ∈ s)
    (hxy : X ≠ Y) (hyz : Y ≠ Z) (hxz : X ≠ Z) :
    vertex s.center X Y Z ≠ vertex s.center Y Z X := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let o := (finBasisOfFinrankEq ℝ V (Fact.out : finrank ℝ V = 2)).orientation
  have hx : ‖X -ᵥ s.center‖ = s.radius := by rw [← dist_eq_norm_vsub, mem_sphere.mp h.tan.mem_sphere]
  have hy : ‖Y -ᵥ s.center‖ = s.radius := by rw [← dist_eq_norm_vsub, mem_sphere.mp k.tan.mem_sphere]
  have hz' : ‖Z -ᵥ s.center‖ = s.radius := by rw [← dist_eq_norm_vsub, mem_sphere.mp hz]
  have hne : (X -ᵥ s.center) + (Y -ᵥ s.center) ≠ 0 := by
    intro e
    have he := congrArg (fun z ↦ ⟪s.center -ᵥ C,z⟫) e
    simp [inner_add_right, side_dot h, side_dot k] at he
    nlinarith
  have h₁ := flip o (vsub_ne_zero.mpr hyz) (X -ᵥ s.center) (Y -ᵥ s.center)
  have h₂ := flip o (vsub_ne_zero.mpr hxz) (Y -ᵥ s.center) (X -ᵥ s.center)
  have h₃ := swap (hy.trans hz'.symm) ((vsub_left_injective s.center).ne hyz)
  have h₄ := swap (hx.trans hz'.symm) ((vsub_left_injective s.center).ne hxz)
  rw [vsub_sub_vsub_cancel_right] at h₃ h₄
  rw [vertex_comm _ Y, vertex, vertex, ne_eq, vadd_right_cancel_iff, neg_inj]
  intro e
  rw [h₃,e] at h₁
  rw [h₄, o.areaForm_swap (Y -ᵥ s.center)] at h₂
  exact area o hx hy ((vsub_left_injective s.center).ne hxy) hne (by linarith)

lemma level {P Q X Y I : Pt} {n : V} {c : ℝ} (hn : n ≠ 0) (hpq : P ≠ Q) (hxy : X ≠ Y)
    (hp : ⟪P -ᵥ I,n⟫ = c) (hq : ⟪Q -ᵥ I,n⟫ = c)
    (hx : ⟪X -ᵥ I,n⟫ = c) (hy : ⟪Y -ᵥ I,n⟫ = c) :
    line[ℝ,P,Q] = line[ℝ,X,Y] := by
  let := FiniteDimensional.of_fact_finrank_eq_two (V := V) (K := ℝ)
  let s := {W : Pt | ⟪W -ᵥ I,n⟫ = c}
  have h : Collinear ℝ s := by
    rw [collinear_iff_finrank_le_one]
    have hl : vectorSpan ℝ s ≤ (ℝ ∙ n)ᗮ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨U,hU,W,hW,rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        ← vsub_sub_vsub_cancel_right U W I, inner_sub_left]
      exact sub_eq_zero.mpr ((show ⟪U -ᵥ I,n⟫ = c from hU).trans
        (show ⟪W -ᵥ I,n⟫ = c from hW).symm)
    have hne : (ℝ ∙ n)ᗮ ≠ ⊤ := by simp [hn]
    exact (Submodule.finrank_mono hl).trans (by
      simpa only [show finrank ℝ V = 2 from Fact.out, Nat.lt_succ_iff] using
        Submodule.finrank_lt hne)
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne
    (h.mem_affineSpan_of_mem_of_ne hx hy hp hxy) (h.mem_affineSpan_of_mem_of_ne hx hy hq hxy) hpq

lemma side_line {s : Sphere Pt} {A B C H K L X Y Z : Pt} (hr : 0 < s.radius)
    (h : Side s A B C H X) (k : Side s B C A K Y) (l : Side s C A B L Z)
    (hn : ¬ Collinear ℝ ({A,B,C} : Set Pt)) (hxy : X ≠ Y) (hyz : Y ≠ Z) (hzx : Z ≠ X)
    (hne : vertex s.center X Y Z ≠ vertex s.center Y Z X) :
    line[ℝ,reflection line[ℝ,X,Y] H,reflection line[ℝ,X,Y] K] =
      line[ℝ,vertex s.center X Y Z,vertex s.center Y Z X] := by
  let q := -⟪X -ᵥ s.center,Y -ᵥ s.center⟫ / s.radius^2
  have hq : ⟪X -ᵥ s.center,Y -ᵥ s.center⟫ = -q * s.radius^2 := by
    unfold q
    rw [neg_div, neg_neg, div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  have hq' : ⟪Y -ᵥ s.center,X -ᵥ s.center⟫ = -q * s.radius^2 := (real_inner_comm ..).trans hq
  have h₁ := reflected hr h k.symm hxy hq
  have h₂ := reflected hr k.symm h hxy.symm hq'
  simp only [Set.pair_comm Y X] at h₂
  have hz : Z -ᵥ s.center ≠ (0 : V) := norm_ne_zero_iff.mp (by
    rw [← dist_eq_norm_vsub, mem_sphere.mp l.tan.mem_sphere]; exact hr.ne')
  apply level (c := -q*s.radius^2) (I := s.center) hz
    ((reflection line[ℝ,X,Y]).injective.ne (distinct hn h.foot k.foot.symm)) hne
  · rw [h₁, real_inner_smul_left, ← neg_vsub_eq_vsub_rev s.center A, inner_neg_left,
      side_dot l.symm]
    ring
  · rw [h₂, real_inner_smul_left, ← neg_vsub_eq_vsub_rev s.center B, inner_neg_left,
      side_dot l]
    ring
  · rw [vertex_dot X k.tan.mem_sphere l.tan.mem_sphere hyz, hq]
  rw [vertex_comm _ Y, vertex_dot Y h.tan.mem_sphere l.tan.mem_sphere hzx.symm, hq']

snip end

problem imo2000_p6 (s : Sphere Pt) (A B C H K L X Y Z : Pt) (hr : 0 < s.radius)
    (hn : ¬ Collinear ℝ ({A,B,C} : Set Pt)) (h : Side s A B C H X)
    (k : Side s B C A K Y) (l : Side s C A B L Z) :
    ∃ P Q R : Pt, AffineIndependent ℝ ![P,Q,R] ∧ P ∈ s ∧ Q ∈ s ∧ R ∈ s ∧
      line[ℝ,reflection line[ℝ,X,Y] H,reflection line[ℝ,X,Y] K] = line[ℝ,P,Q] ∧
      line[ℝ,reflection line[ℝ,Y,Z] K,reflection line[ℝ,Y,Z] L] = line[ℝ,Q,R] ∧
      line[ℝ,reflection line[ℝ,Z,X] L,reflection line[ℝ,Z,X] H] = line[ℝ,R,P] := by
  have hn' : ¬ Collinear ℝ ({B,C,A} : Set Pt) := by
    rw [Set.pair_comm C A, Set.insert_comm B A]; exact hn
  have hn'' : ¬ Collinear ℝ ({C,A,B} : Set Pt) := by
    rw [Set.pair_comm A B, Set.insert_comm C B]; exact hn'
  have hx := h.tan.mem_sphere
  have hy := k.tan.mem_sphere
  have hz := l.tan.mem_sphere
  have hxy := distinct hn h.touch k.touch.symm
  have hyz := distinct hn' k.touch l.touch.symm
  have hzx := distinct hn'' l.touch h.touch.symm
  have hpq := vertex_ne hr h k.symm hz hxy hyz hzx.symm
  have hqr := vertex_ne hr k l.symm hx hyz hzx hxy.symm
  have hrp := vertex_ne hr l h.symm hy hzx hxy hyz.symm
  have hp := vertex_mem hx Y Z
  have hq := vertex_mem hy Z X
  have hr' := vertex_mem hz X Y
  exact ⟨_,_,_,s.cospherical.affineIndependent_of_mem_of_ne hp hq hr' hpq hrp.symm hqr,
    hp,hq,hr',side_line hr h k l hn hxy hyz hzx hpq,side_line hr k l h hn' hyz hzx hxy hqr,
    side_line hr l h k hn'' hzx hxy hyz hrp⟩

end Imo2000P6
