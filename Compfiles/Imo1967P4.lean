/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1967, Problem 4

Given two acute triangles A₀B₀C₀ and A₁B₁C₁, determine and construct the
triangle ABC of greatest area similar to A₁B₁C₁ in the indicated order,
with A₀ on BC, B₀ on CA and C₀ on AB.

Start with the six vertices in the order A₀, B₀, C₀, A₁, B₁, C₁.
The area comparison ranges over all admissible triangles.
-/

namespace Imo1967P4

open Affine EuclideanGeometry

abbrev Point := EuclideanSpace ℝ (Fin 2)

open scoped RealInnerProductSpace
noncomputable section

abbrev Hand := Orientation ℝ Point (Fin 2)
local instance : Fact (Module.finrank ℝ Point = 2) := ⟨by simp [Point]⟩

/-- Choose the sense of rotation so that a positive quarter turn takes AB
towards the side of AB containing C. If ABC is collinear either sense is allowed. -/
def hand (o : Hand) (A B C : Point) : Hand :=
  if 0 < o.areaForm (B - A) (C - A) then o else -o

/-- A finite straightedge-and-compass expression. The only leaves are given points.
Each move abbreviates a familiar construction.
* `slide X Y Z` translates X by YZ (copy a segment along a parallel).
* `foot X Y Z` drops a perpendicular from X to YZ.
* `right X Y P Q R` completes a right triangle XYZ, right at X, with angle
  XZY equal to QPR. Erect the positive perpendicular at X and copy the
  complement of QPR at Y. This uses an acute reference angle.
* `copy X Y P Q R` erects the positive copy of triangle PQR on XY by copying
  the two base angles. Copy each angle by transferring a chord between equal circles.

The formulas below give the resulting marks, including the following conventions.
For an obtuse reference angle, `right` uses its supplement and the opposite
perpendicular. Right, zero and straight angles give zero offset, since Lean
takes cotangent to be zero there. For collinear PQR both cotangents vanish,
so `copy` returns X. A collapsed base returns its first endpoint. -/
inductive Mark (n : ℕ) where
  | given (i : Fin n)
  | slide (x y z : Mark n)
  | foot (x y z : Mark n)
  | right (x y p q r : Mark n)
  | copy (x y p q r : Mark n)

def project (X Y Z : Point) : Point :=
  Y + (⟪Z - Y, X - Y⟫ / ⟪Z - Y, Z - Y⟫) • (Z - Y)

/-- For base cotangents k and l, dropping the altitude splits the base
into signed lengths k and l times the altitude. This gives the intersection
of the two copied rays in terms of the base and its quarter turn. -/
def apex (o : Hand) (X Y : Point) (k l : ℝ) : Point :=
  X + (k + l)⁻¹ • (k • (Y - X) + o.rightAngleRotation (Y - X))

def Mark.eval {n : ℕ} (o : Hand) (p : Fin n → Point) : Mark n → Point
  | .given i => p i
  | .slide x y z => eval o p x + (eval o p z - eval o p y)
  | .foot x y z => project (eval o p x) (eval o p y) (eval o p z)
  | .right x y a b c =>
    eval o p x + Real.cot (∠ (eval o p b) (eval o p a) (eval o p c)) •
      o.rightAngleRotation (eval o p y - eval o p x)
  | .copy x y a b c =>
    apex o (eval o p x) (eval o p y)
      (Real.cot (∠ (eval o p b) (eval o p a) (eval o p c)))
      (Real.cot (∠ (eval o p a) (eval o p b) (eval o p c)))

/-- Choose the positive side using three given points, then return three marks. -/
structure Recipe (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  A : Mark n
  B : Mark n
  C : Mark n

/-- The construction must work for either initial orientation of the plane. -/
def Recipe.Wins {n : ℕ} (r : Recipe n) (goal : Point → Point → Point → Prop)
    (p : Fin n → Point) : Prop :=
  ∀ e : Hand,
  let o := hand e (p r.i) (p r.j) (p r.k)
  goal (r.A.eval o p) (r.B.eval o p) (r.C.eval o p)

abbrev Tri := Triangle ℝ Point

def Admissible (T₀ T₁ T : Tri) : Prop :=
  Similar T.points T₁.points ∧
    ∀ i : Fin 3, Wbtw ℝ (T.points (i + 1)) (T₀.points i) (T.points (i + 2))

open Mark in
determine vertices : Recipe 6 :=
  let X : Mark 6 := given 0
  let Y : Mark 6 := given 1
  let Z : Mark 6 := given 2
  let P : Mark 6 := given 3
  let Q : Mark 6 := given 4
  let R : Mark 6 := given 5
  -- Construct the directed base of maximum length, starting at Z.
  let D := right Z X Q P R
  let E := right Z Y P Q R
  let F := slide (slide (slide Z Y X) D Z) E Z
  -- Locate A on this line using the prescribed angle at A and the mark Y.
  let H := foot Y Z F
  let A := right H Y P Q R
  let B := slide A Z F
  ⟨2, 0, 1, A, B, copy A B P Q R⟩

snip begin

/- Write X,Y,Z for the first three given points. Put a = X − Z, b = Y − Z
and let J be the quarter turn taking a towards b. Let k,l be the cotangents
of the first two angles of the template. The area is the squared length of
the base divided by 2(k + l).

For any admissible triangle of positive orientation, project the three
contact conditions onto the base AB. They imply that the vector AB is the
projection of the fixed vector a − b − l Ja − k Jb onto the base line.
Equality in the length bound forces AB to be this vector and determines
the other coordinates. Reversing the orientation negates k and l in this
vector and strictly decreases its length. Acuteness guarantees that the
contacts for the maximizing base lie on the actual side segments. -/

variable (o : Hand)

lemma det_sin (X Y Z : Point) :
    |o.areaForm (Y - X) (Z - X)| =
      Real.sin (∠ Y X Z) * (‖Y - X‖ * ‖Z - X‖) := by
  change _ = Real.sin (InnerProductGeometry.angle (Y - X) (Z - X)) * _
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← o.inner_sq_add_areaForm_sq, ← sq, add_sub_cancel_left,
    Real.sqrt_sq_eq_abs]

lemma det_nonzero {X Y Z : Point} :
    o.areaForm (Y - X) (Z - X) ≠ 0 ↔ ¬Collinear ℝ {Y, X, Z} := by
  rw [← abs_pos, det_sin]
  constructor
  · intro h hc
    rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp hc with h' | h' | h' | h' <;>
      simp [h'] at h
  · intro h
    have h₁ := sin_pos_of_not_collinear h
    have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne₁₂_of_not_collinear h))
    have h₃ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne₂₃_of_not_collinear h).symm)
    positivity

lemma det_pos (T : Tri) :
    0 < |o.areaForm (T.points 1 - T.points 0) (T.points 2 - T.points 0)| := by
  apply abs_pos.mpr
  exact (det_nonzero o).mpr ((affineIndependent_iff_not_collinear_of_ne
    (show (1 : Fin 3) ≠ 0 by decide) (by decide) (show (0 : Fin 3) ≠ 2 by decide)).mp T.independent)

lemma det_volume (T : Tri) :
    |o.areaForm (T.points 1 - T.points 0) (T.points 2 - T.points 0)| = 2 * T.volume := by
  rw [det_sin, T.volume_eq_mul_sin (show (1 : Fin 3) ≠ 0 by decide)
    (show (1 : Fin 3) ≠ 2 by decide) (by decide), dist_comm (T.points 0), dist_eq_norm,
    dist_eq_norm]
  ring

lemma acute_inner {X Y Z : Point} (h : ∠ Y X Z < Real.pi / 2) :
    0 < ⟪Y - X, Z - X⟫ := by
  change Real.arccos (⟪Y - X, Z - X⟫ / (‖Y - X‖ * ‖Z - X‖)) < _ at h
  by_contra! hn
  exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hn (by positivity)))
    (Real.arccos_lt_pi_div_two.mp h)

lemma cot_inner {X Y Z : Point} (h : o.areaForm (Y - X) (Z - X) ≠ 0) :
    Real.cot (∠ Y X Z) = ⟪Y - X, Z - X⟫ / |o.areaForm (Y - X) (Z - X)| := by
  rw [Real.cot_eq_cos_div_sin, det_sin, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  have hn : ‖Y - X‖ * ‖Z - X‖ ≠ 0 := by
    have := abs_pos.mpr h
    rw [det_sin] at this
    exact right_ne_zero_of_mul this.ne'
  exact (mul_div_mul_right _ _ hn).symm

lemma angle_eq_of_cot {X Y Z X' Y' Z' : Point}
    (h : o.areaForm (Y - X) (Z - X) ≠ 0)
    (h' : o.areaForm (Y' - X') (Z' - X') ≠ 0)
    (he : Real.cot (∠ Y X Z) = Real.cot (∠ Y' X' Z')) : ∠ Y X Z = ∠ Y' X' Z' := by
  have h₁ := (det_nonzero o).mp h
  have h₂ := (det_nonzero o).mp h'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_eq_div_iff
    (sin_ne_zero_of_not_collinear h₁) (sin_ne_zero_of_not_collinear h₂)] at he
  apply sub_eq_zero.mp
  rw [← Real.sin_eq_zero_iff_of_lt_of_lt, Real.sin_sub]
  · linarith
  · linarith [angle_nonneg Y X Z, angle_lt_pi_of_not_collinear h₂]
  · linarith [angle_nonneg Y' X' Z', angle_lt_pi_of_not_collinear h₁]

/-- The two base cotangents specify the shape, allowing either orientation. -/
structure Shape (v w : Point) (k l : ℝ) : Prop where
  nd : o.areaForm v w ≠ 0
  dot : ⟪v, w⟫ = k * |o.areaForm v w|
  base : ⟪v, v⟫ = (k + l) * |o.areaForm v w|

variable {o} {v w a b : Point} {k l : ℝ}

lemma shape_iff {X Y Z : Point} (hn : o.areaForm (Y - X) (Z - X) ≠ 0) :
    Shape o (Y - X) (Z - X) k l ↔
    Real.cot (∠ Y X Z) = k ∧ Real.cot (∠ X Y Z) = l := by
  have hd : o.areaForm (X - Y) (Z - Y) = -o.areaForm (Y - X) (Z - X) := by
    rw [← neg_sub Y X, show Z - Y = (Z - X) - (Y - X) by abel, map_neg,
      LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero]
  rw [cot_inner o hn, cot_inner o (by rw [hd]; exact neg_ne_zero.mpr hn), hd, abs_neg,
    div_eq_iff (abs_ne_zero.mpr hn), div_eq_iff (abs_ne_zero.mpr hn)]
  have hdot : ⟪X - Y, Z - Y⟫ = ⟪Y - X, Y - X⟫ - ⟪Y - X, Z - X⟫ := by
    rw [← neg_sub Y X, show Z - Y = (Z - X) - (Y - X) by abel,
      inner_neg_left, inner_sub_right, neg_sub]
  rw [hdot]
  constructor
  · intro h
    exact ⟨h.dot, by linarith [h.base, h.dot]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨hn, h₁, by linarith⟩

lemma asTriple (T : Tri) : T.points = ![T.points 0, T.points 1, T.points 2] := by
  funext i
  fin_cases i <;> rfl

lemma shape_similar (o : Hand) {S T : Tri} (hs : Similar S.points T.points) :
    Shape o (S.points 1 - S.points 0) (S.points 2 - S.points 0)
      (Real.cot (∠ (T.points 1) (T.points 0) (T.points 2)))
      (Real.cot (∠ (T.points 0) (T.points 1) (T.points 2))) := by
  rw [shape_iff (abs_pos.mp (det_pos o S))]
  rw [asTriple S, asTriple T] at hs
  exact ⟨congrArg _ hs.comm_left.angle_eq, congrArg _ hs.angle_eq⟩

lemma similar_shape {S T : Tri}
    (hs : Shape o (S.points 1 - S.points 0) (S.points 2 - S.points 0)
      (Real.cot (∠ (T.points 1) (T.points 0) (T.points 2)))
      (Real.cot (∠ (T.points 0) (T.points 1) (T.points 2)))) :
    Similar S.points T.points := by
  obtain ⟨h₁, h₂⟩ := (shape_iff hs.nd).mp hs
  have ha := angle_eq_of_cot o hs.nd (abs_pos.mp (det_pos o T)) h₁
  have nd (U : Tri) : o.areaForm (U.points 0 - U.points 1) (U.points 2 - U.points 1) ≠ 0 :=
    (det_nonzero o).mpr ((affineIndependent_iff_not_collinear_of_ne (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (by decide)).mp U.independent)
  have hb := angle_eq_of_cot o (nd S) (nd T) h₂
  rw [angle_comm, angle_comm (T.points 1)] at ha
  rw [asTriple S, asTriple T]
  exact (similar_of_angle_angle
    ((affineIndependent_iff_not_collinear_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide) (by decide)).mp S.independent) ha hb).comm_left.comm_right

lemma acute_bounds {X Y Z : Point} (h₁ : ∠ Y X Z < Real.pi / 2)
    (h₂ : ∠ X Y Z < Real.pi / 2) (h₃ : ∠ X Z Y < Real.pi / 2) :
    0 < ⟪Y - X, Z - X⟫ ∧ ⟪Y - X, Z - X⟫ < ⟪Y - X, Y - X⟫ ∧ ⟪Y - X, Z - X⟫ < ⟪Z - X, Z - X⟫ := by
  have h := acute_inner h₂
  have g := acute_inner h₃
  rw [← neg_sub Y X, show Z - Y = (Z - X) - (Y - X) by abel, inner_neg_left, inner_sub_right] at h
  rw [← neg_sub Z X, show Y - Z = (Y - X) - (Z - X) by abel, inner_neg_left, inner_sub_right,
    real_inner_comm (Y - X)] at g
  exact ⟨acute_inner h₁, by linarith, by linarith⟩

lemma cot_bounds (s : Shape o v w k l)
    (h : 0 < ⟪v, w⟫ ∧ ⟪v, w⟫ < ⟪v, v⟫ ∧ ⟪v, w⟫ < ⟪w, w⟫) :
    0 < k ∧ 0 < l ∧ k * l < 1 := by
  have hd := abs_pos.mpr s.nd
  have hk : 0 < k := pos_of_mul_pos_left (s.dot ▸ h.1) hd.le
  have hl : 0 < l := pos_of_mul_pos_left (by linarith [s.dot, s.base, h.2.1] :
    0 < l * |o.areaForm v w|) hd.le
  have hg := o.inner_sq_add_areaForm_sq v w
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← sq_abs (o.areaForm v w)] at hg
  have hi := mul_lt_mul_of_pos_left h.2.2 (h.1.trans h.2.1)
  rw [s.dot, s.base] at hg hi
  refine ⟨hk, hl, (mul_lt_mul_iff_left₀ (sq_pos_of_pos hd)).mp ?_⟩
  linarith

/-- In a frame with first axis v, the two scalar coordinates determine a point. -/
lemma coordinates (o : Hand) (hv : 0 < ⟪v, v⟫)
    {x y : Point} (h : ⟪v, x⟫ = ⟪v, y⟫) (g : o.areaForm v x = o.areaForm v y) : x = y := by
  have hs := o.inner_sq_add_areaForm_sq v (x - y)
  rw [inner_sub_right, map_sub, h, g, sub_self, sub_self, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq] at hs
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply (mul_eq_zero.mp (by linarith : ⟪v, v⟫ * ⟪x - y, x - y⟫ = 0)).resolve_left hv.ne'

def edge (o : Hand) (a b : Point) (k l : ℝ) : Point :=
  a - b - l • o.rightAngleRotation a - k • o.rightAngleRotation b

lemma edge_dot (o : Hand) (a b v : Point) (k l : ℝ) :
    ⟪v, edge o a b k l⟫ =
    ⟪v, a⟫ + l * o.areaForm v a - (⟪v, b⟫ - k * o.areaForm v b) := by
  simp only [edge, inner_sub_right, real_inner_smul_right, o.inner_rightAngleRotation_right]
  ring

lemma edge_projections (o : Hand) (a b : Point) (k l : ℝ) :
    let v := edge o a b k l
    ⟪v, a⟫ = ⟪a, a⟫ - ⟪a, b⟫ + k * o.areaForm a b ∧
    ⟪v, b⟫ = ⟪a, b⟫ - ⟪b, b⟫ - l * o.areaForm a b ∧
    o.areaForm v a = o.areaForm a b + l * ⟪a, a⟫ + k * ⟪a, b⟫ ∧
    o.areaForm v b = o.areaForm a b + l * ⟪a, b⟫ + k * ⟪b, b⟫ := by
  dsimp only [edge]
  simp only [inner_sub_left, real_inner_smul_left, o.inner_rightAngleRotation_left,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    o.areaForm_rightAngleRotation_left, o.areaForm_apply_self, o.areaForm_swap b a,
    real_inner_comm a b]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

lemma edge_length (o : Hand) (a b : Point) (k l : ℝ) :
    let v := edge o a b k l
    ⟪v, v⟫ = (1 + l ^ 2) * ⟪a, a⟫ + (1 + k ^ 2) * ⟪b, b⟫ - 2 * (1 - k * l) * ⟪a, b⟫ +
      2 * (k + l) * o.areaForm a b := by
  obtain ⟨ha, hb, hc, hd⟩ := edge_projections o a b k l
  dsimp only
  rw [edge_dot, ha, hb, hc, hd]
  ring

/-- Numerators of the affine parameters for the three marks, with a common
denominator equal to the squared length of the base. -/
structure Fits (o : Hand) (a b v : Point) (k l : ℝ) : Prop where
  len : 0 < ⟪v, v⟫
  left : ⟪v, b⟫ - k * o.areaForm v b ≤ 0
  right : 0 ≤ ⟪v, a⟫ + l * o.areaForm v a
  eq : ⟪v, v⟫ = ⟪v, a⟫ + l * o.areaForm v a - (⟪v, b⟫ - k * o.areaForm v b)
  fst : (k + l) * o.areaForm v a ∈ Set.Icc 0 ⟪v, v⟫
  snd : (k + l) * o.areaForm v b ∈ Set.Icc 0 ⟪v, v⟫

lemma fits (ha : 0 < ⟪a, b⟫ ∧ ⟪a, b⟫ < ⟪a, a⟫ ∧ ⟪a, b⟫ < ⟪b, b⟫)
    (hd : 0 < o.areaForm a b) (hk : 0 < k) (hl : 0 < l) (hkl : k * l < 1) :
    Fits o a b (edge o a b k l) k l := by
  obtain ⟨h, hu, hv⟩ := ha
  have hua := h.trans hu
  have hvb := h.trans hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := edge_projections o a b k l
  let e := edge o a b k l
  have he := edge_dot o a b e k l
  have hq : 0 < o.areaForm e a := by rw [h₃]; positivity
  have hr : 0 < o.areaForm e b := by rw [h₄]; positivity
  have hx : 0 < ⟪e, a⟫ + l * o.areaForm e a := by
    rw [h₁]
    exact add_pos (add_pos (sub_pos.mpr hu) (by positivity)) (by positivity)
  have hy : ⟪e, b⟫ - k * o.areaForm e b < 0 := by
    rw [h₂]
    linarith only [hv, mul_pos hl hd, mul_pos hk hr]
  refine ⟨?_, hy.le, hx.le, he, ⟨(mul_pos (add_pos hk hl) hq).le, ?_⟩,
    ⟨(mul_pos (add_pos hk hl) hr).le, ?_⟩⟩
  · exact he.symm ▸ sub_pos.mpr (hy.trans hx)
  · rw [edge_length, h₃]
    linarith only [mul_pos (sub_pos.mpr hkl) (sub_pos.mpr hu),
      mul_pos (show 0 < 1 + k ^ 2 by positivity) (sub_pos.mpr hv), mul_pos (add_pos hk hl) hd]
  · rw [edge_length, h₄]
    linarith only [mul_pos (sub_pos.mpr hkl) (sub_pos.mpr hv),
      mul_pos (show 0 < 1 + l ^ 2 by positivity) (sub_pos.mpr hu), mul_pos (add_pos hk hl) hd]

/-- Specify all three vertices in the frame of the base vector v. -/
structure Placed (o : Hand) (Z b v A B C : Point) (k l : ℝ) : Prop where
  start : ⟪v, A - Z⟫ = ⟪v, b⟫ - k * o.areaForm v b
  axis : o.areaForm v (A - Z) = 0
  edge : B - A = v
  dot : (k + l) * ⟪v, C - A⟫ = k * ⟪v, v⟫
  det : (k + l) * o.areaForm v (C - A) = ⟪v, v⟫

variable {X Y Z A B C : Point}

lemma place (o : Hand) (Y Z F : Point) (h : 0 < k + l)
    (hv : 0 < ⟪F - Z, F - Z⟫) :
    let H := project Y Z F
    let A := H + k • o.rightAngleRotation (Y - H)
    let B := A + (F - Z)
    Placed o Z (Y - Z) (F - Z) A B (apex o A B k l) k l := by
  let v := F - Z
  let H := project Y Z F
  have hH : ⟪v, H - Z⟫ = ⟪v, Y - Z⟫ := by
    dsimp only [H, project, v]
    rw [add_sub_cancel_left, real_inner_smul_right, div_mul_cancel₀ _ hv.ne']
  have hD : o.areaForm v (H - Z) = 0 := by
    dsimp only [H, project, v]
    rw [add_sub_cancel_left, map_smul, o.areaForm_apply_self, smul_zero]
  constructor
  · rw [add_sub_right_comm, inner_add_right, hH, real_inner_smul_right,
      o.inner_rightAngleRotation_right, show Y - H = (Y - Z) - (H - Z) by abel, map_sub, hD]
    ring
  · rw [add_sub_right_comm, map_add, hD, map_smul, o.areaForm_rightAngleRotation_right,
      show Y - H = (Y - Z) - (H - Z) by abel, inner_sub_right, hH, sub_self, smul_zero, add_zero]
  · exact add_sub_cancel_left _ _
  · simp only [apex, add_sub_cancel_left, real_inner_smul_right, inner_add_right,
      o.inner_rightAngleRotation_right, o.areaForm_apply_self, neg_zero, add_zero]
    field_simp
  · simp only [apex, add_sub_cancel_left, map_smul, map_add, o.areaForm_apply_self,
      o.areaForm_rightAngleRotation_right, mul_zero, zero_add, smul_eq_mul]
    field_simp

lemma placed_shape (p : Placed o Z b v A B C k l) (hp : 0 < k + l) (hv : 0 < ⟪v, v⟫) :
    Shape o (B - A) (C - A) k l := by
  rw [p.edge]
  have hd : 0 < o.areaForm v (C - A) :=
    pos_of_mul_pos_right (p.det.symm ▸ hv) hp.le
  refine ⟨hd.ne', ?_, ?_⟩
  · rw [abs_of_pos hd]
    apply mul_left_cancel₀ hp.ne'
    linear_combination p.dot - k * p.det
  · rw [abs_of_pos hd, p.det]

lemma between (o : Hand) (Z : Point) (hv : 0 < ⟪v, v⟫)
    {t : ℝ} (ht : t ∈ Set.Icc 0 ⟪v, v⟫)
    (hd : ⟪v, v⟫ * ⟪v, X - Z⟫ = ⟪v, v⟫ * ⟪v, A - Z⟫ + t * ⟪v, B - A⟫)
    (hc : ⟪v, v⟫ * o.areaForm v (X - Z) =
      ⟪v, v⟫ * o.areaForm v (A - Z) + t * o.areaForm v (B - A)) :
    Wbtw ℝ A X B := by
  refine ⟨t/⟪v, v⟫, ⟨div_nonneg ht.1 hv.le, (div_le_one hv).mpr ht.2⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply (sub_left_inj (a := Z)).mp
  apply coordinates o hv
  · rw [add_sub_assoc, inner_add_right, real_inner_smul_right]
    field_simp
    linarith only [hd]
  · rw [add_sub_assoc, map_add, map_smul, smul_eq_mul]
    field_simp
    linarith only [hc]

lemma contacts (p : Placed o Z (Y - Z) v A B C k l) (f : Fits o (X - Z) (Y - Z) v k l) :
    Wbtw ℝ B X C ∧ Wbtw ℝ C Y A ∧ Wbtw ℝ A Z B := by
  have hB : ⟪v, B - Z⟫ = ⟪v, X - Z⟫ + l * o.areaForm v (X - Z) := by
    rw [show B - Z = B - A + (A - Z) by abel, inner_add_right, p.edge, p.start]
    linarith only [f.eq]
  have hD : o.areaForm v (B - Z) = 0 := by
    rw [show B - Z = B - A + (A - Z) by abel, map_add, p.edge, p.axis,
      o.areaForm_apply_self, add_zero]
  refine ⟨between o Z f.len f.fst ?_ ?_, (between o Z f.len f.snd ?_ ?_).symm,
    between o Z f.len (t := -(⟪v, Y - Z⟫ - k * o.areaForm v (Y - Z)))
      ⟨neg_nonneg.mpr f.left, by linarith only [f.eq, f.right]⟩ ?_ ?_⟩
  · rw [hB, show C - B = C - A - (B - A) by abel,
      inner_sub_right (𝕜 := ℝ) v (C - A) (B - A), p.edge]
    linear_combination -o.areaForm v (X - Z) * p.dot
  · rw [hD, show C - B = C - A - (B - A) by abel,
      map_sub _ (C - A) (B - A), p.edge, o.areaForm_apply_self]
    linear_combination -o.areaForm v (X - Z) * p.det
  · rw [p.start]
    linear_combination -o.areaForm v (Y - Z) * p.dot
  · rw [p.axis]
    linear_combination -o.areaForm v (Y - Z) * p.det
  · rw [p.start, p.edge, sub_self, inner_zero_right]
    ring
  · rw [p.axis, p.edge, o.areaForm_apply_self, sub_self, map_zero]
    ring

/-- Conversely, each contact imposes a linear condition on the base.
In particular, the directed base is the orthogonal projection of the
fixed vector `edge` onto the line containing the base. -/
lemma projection
    (hx : Wbtw ℝ B X C) (hy : Wbtw ℝ C Y A) (hz : Wbtw ℝ A Z B)
    (he : B - A = v)
    (hd : ⟪v, C - A⟫ = k * o.areaForm v (C - A))
    (hn : ⟪v, v⟫ = (k + l) * o.areaForm v (C - A)) :
    ⟪v, v⟫ = ⟪v, edge o (X - Z) (Y - Z) k l⟫ ∧ Placed o Z (Y - Z) v A B C k l := by
  obtain ⟨x, _, hX⟩ := hx
  obtain ⟨y, _, hY⟩ := hy.symm
  obtain ⟨z, _, hZ⟩ := hz
  rw [AffineMap.lineMap_apply_module', he] at hZ
  rw [AffineMap.lineMap_apply_module', show C - B = C - A - (B - A) by abel, he] at hX
  rw [AffineMap.lineMap_apply_module'] at hY
  have hA : o.areaForm v (A - Z) = 0 := by
    rw [← hZ, sub_add_cancel_right, map_neg, map_smul, o.areaForm_apply_self, smul_zero, neg_zero]
  have hB : o.areaForm v (B - Z) = 0 := by
    rw [show B - Z = B - A + (A - Z) by abel, map_add, he, hA, o.areaForm_apply_self, add_zero]
  have ha : ⟪v, A - Z⟫ = ⟪v, Y - Z⟫ - k * o.areaForm v (Y - Z) := by
    rw [← hY, add_sub_assoc, inner_add_right, real_inner_smul_right,
      map_add, map_smul, hA, hd, smul_eq_mul]
    ring
  have hb : ⟪v, B - Z⟫ = ⟪v, X - Z⟫ + l * o.areaForm v (X - Z) := by
    rw [← hX, add_sub_assoc, inner_add_right, real_inner_smul_right,
      inner_sub_right (𝕜 := ℝ) v (C - A) v,
      map_add, map_smul, map_sub, o.areaForm_apply_self, hB, hd, hn, smul_eq_mul]
    ring
  refine ⟨?_, ha, hA, he, ?_, hn.symm⟩
  · rw [edge_dot, ← hb, ← ha, ← inner_sub_right, sub_sub_sub_cancel_right, he]
  · rw [hd, hn]
    ring

lemma max_length {u v : Point} (h : ⟪u, u⟫ = ⟪u, v⟫) :
    ⟪u, u⟫ ≤ ⟪v, v⟫ ∧ (⟪u, u⟫ = ⟪v, v⟫ → u = v) := by
  have hd : ⟪u - v, u - v⟫ = ⟪v, v⟫ - ⟪u, u⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm u v]
    linarith
  refine ⟨sub_nonneg.mp (hd ▸ real_inner_self_nonneg (x := u - v)), fun he => ?_⟩
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd.trans (sub_eq_zero.mpr he.symm)))

lemma placed_unique {A' B' C' : Point}
    (p : Placed o Z b v A B C k l) (q : Placed o Z b v A' B' C' k l)
    (hp : 0 < k + l) (hv : 0 < ⟪v, v⟫) : A = A' ∧ B = B' ∧ C = C' := by
  have h : A = A' := sub_left_inj.mp (coordinates o hv (p.start.trans q.start.symm)
    (p.axis.trans q.axis.symm))
  subst A'
  exact ⟨rfl, sub_left_inj.mp (p.edge.trans q.edge.symm), sub_left_inj.mp (coordinates o hv
    (mul_left_cancel₀ hp.ne' (p.dot.trans q.dot.symm))
    (mul_left_cancel₀ hp.ne' (p.det.trans q.det.symm)))⟩

lemma optimum {A' B' C' : Point}
    (hd : 0 < o.areaForm (X - Z) (Y - Z)) (hp : 0 < k + l)
    (he : v = edge o (X - Z) (Y - Z) k l)
    (hv : 0 < ⟪v, v⟫) (p : Placed o Z (Y - Z) v A B C k l)
    (s : Shape o (B' - A') (C' - A') k l)
    (hx : Wbtw ℝ B' X C') (hy : Wbtw ℝ C' Y A') (hz : Wbtw ℝ A' Z B') :
    ⟪B' - A', B' - A'⟫ ≤ ⟪v, v⟫ ∧ (⟪B' - A', B' - A'⟫ = ⟪v, v⟫ → A' = A ∧ B' = B ∧ C' = C) := by
  have h₁ := s.dot
  have h₂ := s.base
  rcases lt_or_gt_of_ne s.nd with hn|hn
  · -- Reversing orientation strictly shortens the longest possible base.
    rw [abs_of_neg hn] at h₁ h₂
    have q := projection (o := o) (k := -k) (l := -l) hx hy hz rfl
      (by linarith only [h₁]) (by linarith only [h₂])
    have hlt : ⟪B' - A', B' - A'⟫ < ⟪v, v⟫ := by
      apply lt_of_le_of_lt (max_length q.1).1
      rw [he, edge_length, edge_length]
      linarith only [mul_pos hp hd]
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩
  · rw [abs_of_pos hn] at h₁ h₂
    obtain ⟨hm, hq⟩ := projection hx hy hz rfl h₁ h₂
    rw [← he] at hm
    refine ⟨(max_length hm).1, fun h => ?_⟩
    rw [(max_length hm).2 h] at hq
    exact placed_unique hq p hp hv

lemma best {T₀ T₁ : Tri}
    (hd : 0 < o.areaForm (T₀.points 0 - T₀.points 2) (T₀.points 1 - T₀.points 2))
    (hk : k = Real.cot (∠ (T₁.points 1) (T₁.points 0) (T₁.points 2)))
    (hl : l = Real.cot (∠ (T₁.points 0) (T₁.points 1) (T₁.points 2)))
    (hp : 0 < k + l)
    (he : v = edge o (T₀.points 0 - T₀.points 2) (T₀.points 1 - T₀.points 2) k l)
    (f : Fits o (T₀.points 0 - T₀.points 2) (T₀.points 1 - T₀.points 2) v k l)
    (p : Placed o (T₀.points 2) (T₀.points 1 - T₀.points 2) v A B C k l) :
    ∃ T : Tri, T.points = ![A, B, C] ∧ Admissible T₀ T₁ T ∧
      ∀ U : Tri, Admissible T₀ T₁ U → U.volume ≤ T.volume ∧ (U.volume = T.volume → U = T) := by
  have s := placed_shape p hp f.len
  have ind : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_not_collinear_set, Set.insert_comm]
    exact (det_nonzero o).mp s.nd
  let T : Tri := ⟨![A, B, C], ind⟩
  have st : Shape o (T.points 1 - T.points 0) (T.points 2 - T.points 0) k l := s
  obtain ⟨hx, hy, hz⟩ := contacts p f
  refine ⟨T, rfl, ⟨similar_shape (hk ▸ hl ▸ st), ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · rintro U ⟨hu, hb⟩
    have su := shape_similar o hu
    rw [← hk, ← hl] at su
    obtain ⟨hmax, heq⟩ := optimum hd hp he f.len p su (hb 0) (hb 1) (hb 2)
    have hvol := st.base
    have ht : T.points 1 - T.points 0 = v := p.edge
    rw [det_volume, ht] at hvol
    have huv := su.base
    rw [det_volume] at huv
    rw [huv, hvol, mul_le_mul_iff_right₀ hp] at hmax
    refine ⟨by linarith, fun h => ?_⟩
    obtain ⟨hA, hB, hC⟩ := heq (by rw [huv, hvol, h])
    apply Simplex.ext
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC

snip end
problem imo1967_p4 (T₀ T₁ : Tri) (h₀ : T₀.AcuteAngled) (h₁ : T₁.AcuteAngled) :
    vertices.Wins (fun A B C => ∃ T : Tri, T.points = ![A, B, C] ∧
      Admissible T₀ T₁ T ∧
      ∀ U : Tri, Admissible T₀ T₁ U → U.volume ≤ T.volume ∧ (U.volume = T.volume → U = T))
      ![T₀.points 0, T₀.points 1, T₀.points 2, T₁.points 0, T₁.points 1, T₁.points 2] := by
  intro e
  let X := T₀.points 0
  let Y := T₀.points 1
  let Z := T₀.points 2
  let o := hand e Z X Y
  have hd : 0 < o.areaForm (X - Z) (Y - Z) := by
    have hn : e.areaForm (X - Z) (Y - Z) ≠ 0 :=
      (det_nonzero e).mpr ((affineIndependent_iff_not_collinear_of_ne
        (show (0 : Fin 3) ≠ 2 by decide) (show (0 : Fin 3) ≠ 1 by decide) (by decide)).mp
        T₀.independent)
    change 0 < (if 0 < e.areaForm (X - Z) (Y - Z) then e else -e).areaForm (X - Z) (Y - Z)
    split
    · assumption
    · rw [e.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) hn)
  let k := Real.cot (∠ (T₁.points 1) (T₁.points 0) (T₁.points 2))
  let l := Real.cot (∠ (T₁.points 0) (T₁.points 1) (T₁.points 2))
  have hs : Shape o (T₁.points 1 - T₁.points 0) (T₁.points 2 - T₁.points 0) k l :=
    (shape_iff (abs_pos.mp (det_pos o T₁))).mpr ⟨rfl, rfl⟩
  have ha := acute_bounds (h₀ 0 2 1 (by decide) (by decide) (by decide))
    (h₀ 2 0 1 (by decide) (by decide) (by decide)) (h₀ 2 1 0 (by decide) (by decide) (by decide))
  have hb := acute_bounds (h₁ 1 0 2 (by decide) (by decide) (by decide))
    (h₁ 0 1 2 (by decide) (by decide) (by decide)) (h₁ 0 2 1 (by decide) (by decide) (by decide))
  obtain ⟨hk, hl, hkl⟩ := cot_bounds hs hb
  let D := Z + l • o.rightAngleRotation (X - Z)
  let E := Z + k • o.rightAngleRotation (Y - Z)
  let F := Z + (X - Y) + (Z - D) + (Z - E)
  have he : F - Z = edge o (X - Z) (Y - Z) k l := by
    dsimp only [F, D, E, edge]
    abel
  have f := fits ha hd hk hl hkl
  rw [← he] at f
  have hp := add_pos hk hl
  exact best (T₀ := T₀) (T₁ := T₁) hd rfl rfl hp he f (place o Y Z F hp f.len)

end
end Imo1967P4
