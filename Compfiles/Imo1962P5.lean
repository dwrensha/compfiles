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
# International Mathematical Olympiad 1962, Problem 5

Given three distinct points A, B, C on a circle K, construct a fourth point
D on K using only straightedge and compasses so that ABCD has an incircle.

Only A, B and C are initially marked. The construction must recover any
other points it needs, including the center if it uses one.
-/

namespace Imo1962P5

open Affine EuclideanGeometry

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Only previously marked points may be used. A circle is specified
by its center and a point on its circumference, or by opening the
compass to the distance between two marked points. -/
inductive Curve (n : ℕ) where
  | line (a b : Fin n)
  | circle (center through : Fin n)
  | compass (center a b : Fin n)

def Curve.locus {n : ℕ} (p : Fin n → Point) : Curve n → Set Point
  | .line a b => {X | p a ≠ p b ∧ X ∈ line[ℝ, p a, p b]}
  | .circle a b => {X | p a ≠ p b ∧ dist X (p a) = dist (p b) (p a)}
  | .compass o a b => {X | p a ≠ p b ∧ dist X (p o) = dist (p a) (p b)}

/-- Starting with n marked points, return one or append a new point at index n.
The move `meet` accepts any intersection. `other` excludes one known point.
`onRay` selects on the ray IJ. Side tests compare with K across the line IJ. -/
inductive Recipe : ℕ → Type where
  | done {n} (i : Fin n) : Recipe n
  | meet {n} (a b : Curve n) (next : Recipe (n + 1)) : Recipe n
  | other {n} (a b : Curve n) (skip : Fin n) (next : Recipe (n + 1)) : Recipe n
  | onRay {n} (a b : Curve n) (i j : Fin n) (next : Recipe (n + 1)) : Recipe n
  | sameSide {n} (a b : Curve n) (i j k : Fin n) (next : Recipe (n + 1)) : Recipe n
  | opposite {n} (a b : Curve n) (i j k : Fin n) (next : Recipe (n + 1)) : Recipe n
  | ifSame {n} (i j : Fin n) (yes no : Recipe n) : Recipe n

/-- Every allowed choice must let us finish, and there must be at least one. -/
def step (a b skip : Set Point) (k : Point → Prop) : Prop :=
  let S := (a ∩ b) \ skip
  a ≠ b ∧ S.Nonempty ∧ ∀ X ∈ S, k X

/-- The final point must satisfy the goal for every possible execution. -/
def Recipe.Wins {n : ℕ} (goal : Point → Prop) :
    Recipe n → (Fin n → Point) → Prop
  | .done i, p => goal (p i)
  | .meet a b next, p => step (a.locus p) (b.locus p) ∅ fun X => next.Wins goal (Fin.snoc p X)
  | .other a b i next, p =>
    step (a.locus p) (b.locus p) {p i} fun X => next.Wins goal (Fin.snoc p X)
  | .onRay a b i j next, p =>
    p i ≠ p j ∧ step (a.locus p) (b.locus p) {X | ¬ SameRay ℝ (p j - p i) (X - p i)}
      fun X => next.Wins goal (Fin.snoc p X)
  | .sameSide a b i j k next, p =>
    p i ≠ p j ∧ step (a.locus p) (b.locus p) {X | ¬ line[ℝ, p i, p j].SSameSide (p k) X}
      fun X => next.Wins goal (Fin.snoc p X)
  | .opposite a b i j k next, p =>
    p i ≠ p j ∧ step (a.locus p) (b.locus p) {X | ¬ line[ℝ, p i, p j].SOppSide (p k) X}
      fun X => next.Wins goal (Fin.snoc p X)
  | .ifSame i j yes no, p => if p i = p j then yes.Wins goal p else no.Wins goal p

def Touches (s : Sphere Point) (X Y : Point) : Prop :=
  ∃ T, Sbtw ℝ X T Y ∧ s.IsTangentAt T line[ℝ, X, Y]

/-- Crossing diagonals specify the vertex order on the circle. -/
def Solves (K : Sphere Point) (A B C D : Point) : Prop :=
  D ∈ K ∧ D ≠ A ∧ D ≠ B ∧ D ≠ C ∧ (∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) ∧
    ∃ s : Sphere Point, 0 < s.radius ∧ s.center ∈ convexHull ℝ {A, B, C, D} ∧
      Touches s A B ∧ Touches s B C ∧ Touches s C D ∧ Touches s D A

snip begin

/- Let M bisect the arc AC opposite B and let w = (AB − BC) / AC.
The construction makes MD = |w| · MA and places D on the same side of
the diameter through M as B. When w = 0 it returns M immediately.

To verify this, use coordinates with M at the origin and the diameter
as unit length. The parameters in Data give formulas for B and D in
terms of w. We exhibit the incenter on the segment joining the midpoints
of the diagonals and compute all four pairs of tangent lengths. -/

open Curve Recipe

/-- Mark two points on the perpendicular bisector of IJ. -/
def bisect {n : ℕ} (i j : Fin n) (next : Recipe (n + 2)) : Recipe n :=
  meet (circle i j) (circle j i) <|
  other (circle i.castSucc j.castSucc) (circle j.castSucc i.castSucc) (Fin.last n) next

open AffineSubspace AffineMap Module

noncomputable section

lemma dsq (X Y : Point) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

lemma stewart (X Y Z : Point) (t : ℝ) :
    dist (lineMap X Y t) Z ^ 2 =
    (1 - t) * dist X Z ^ 2 + t * dist Y Z ^ 2 - t * (1 - t) * dist X Y ^ 2 := by
  simp [dsq, lineMap_apply_module]
  ring

/-- The point splitting XY in the ratio x to y is a point of tangency
if the two right triangles with hypotenuses XI and YI fit together. -/
lemma touches {X Y I : Point} {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hxy : dist X Y = x + y) (hxi : dist X I ^ 2 = x^2 + r^2) (hyi : dist Y I ^ 2 = y^2 + r^2) :
    Touches ⟨I, r⟩ X Y := by
  let t := x / (x + y)
  have ht : t ∈ Set.Ioo 0 1 :=
    ⟨by unfold t; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  let T := lineMap X Y t
  have hT : Sbtw ℝ X T Y :=
    sbtw_lineMap_iff.2 ⟨dist_pos.1 (by rw [hxy]; positivity), ht⟩
  have hti : dist T I = r := by
    apply (sq_eq_sq₀ dist_nonneg hr.le).1
    unfold T
    rw [stewart, hxi, hyi, hxy]
    unfold t
    field_simp
    ring
  refine ⟨T, hT, hti, hT.wbtw.mem_affineSpan, affineSpan_le.mpr ?_⟩
  rintro Z (rfl | h)
  · apply Sphere.dist_sq_eq_iff_mem_orthRadius.mp
    change dist Z I ^ 2 = dist T I ^ 2 + dist Z (lineMap Z Y t) ^ 2
    rw [hti, hxi, dist_left_lineMap, Real.norm_of_nonneg ht.1.le, hxy]
    unfold t
    field_simp
    ring
  · obtain rfl : Z = Y := h
    apply Sphere.dist_sq_eq_iff_mem_orthRadius.mp
    change dist Z I ^ 2 = dist T I ^ 2 + dist Z (lineMap X Z t) ^ 2
    rw [hti, hyi, dist_right_lineMap, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le), hxy]
    unfold t
    field_simp
    ring

lemma perp_collinear {X Y : Point} (h : X ≠ Y) :
    Collinear ℝ (perpBisector X Y : Set Point) := by
  have ht : (perpBisector X Y).direction ≠ ⊤ := by
    rw [Ne, direction_eq_top_iff_of_nonempty perpBisector_nonempty, perpBisector_eq_top]
    exact h
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [collinear_iff_finrank_le_one, ← direction_affineSpan, affineSpan_coe]
  simp [Point] at hlt
  omega

lemma perp_eq {X Y U V : Point} (h : X ≠ Y) (hu : dist U X = dist U Y)
    (hv : dist V X = dist V Y) (hne : U ≠ V) :
    line[ℝ, U, V] = perpBisector X Y := by
  have hU := mem_perpBisector_iff_dist_eq.mpr hu
  have hV := mem_perpBisector_iff_dist_eq.mpr hv
  refine le_antisymm (affineSpan_le.mpr ?_) ?_
  · simp [Set.insert_subset_iff, hU, hV]
  · intro P hp
    exact (perp_collinear h).mem_affineSpan_of_mem_of_ne hU hV hp hne

lemma unique_circles {U V X Y : Point} (hne : U ≠ V)
    (hu : dist X U = dist Y U) (hv : dist X V = dist Y V)
    (hs : line[ℝ, U, V].SSameSide X Y) : X = Y := by
  by_contra h
  rw [perp_eq h (by rwa [dist_comm U, dist_comm U]) (by rwa [dist_comm V, dist_comm V]) hne] at hs
  have ho := sOppSide_pointReflection (midpoint_mem_perpBisector X Y) hs.left_notMem
  rw [AffineEquiv.pointReflection_midpoint_left] at ho
  exact hs.not_sOppSide ho

-- The two kinds of loci used in the construction, without point indices.
def ln (X Y : Point) := {Z | X ≠ Y ∧ Z ∈ line[ℝ, X, Y]}
def cir (O X Y : Point) := {Z | X ≠ Y ∧ dist Z O = dist X Y}

lemma equilateral {X Y : Point} (h : X ≠ Y) :
    ∃ U V : Point, U ≠ V ∧ dist U X = dist Y X ∧ dist U Y = dist X Y ∧
      dist V X = dist Y X ∧ dist V Y = dist X Y := by
  let a := (X 0 + Y 0) / 2
  let b := (X 1 + Y 1) / 2
  let c := (Y 0 - X 0) / 2
  let d := (Y 1 - X 1) / 2
  let U : Point := !₂[a - d * √3, b + c * √3]
  let V : Point := !₂[a + d * √3, b - c * √3]
  have h3 : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have h0 := congrArg (fun P : Point => P 0) e
    have h1 := congrArg (fun P : Point => P 1) e
    simp [U, V] at h0 h1
    have h2 : √3 ≠ 0 := by positivity
    have hd : d = 0 := (mul_eq_zero.mp (show d * √3 = 0 by linarith)).resolve_right h2
    have hc : c = 0 := (mul_eq_zero.mp (show c * √3 = 0 by linarith)).resolve_right h2
    apply h
    ext i
    fin_cases i <;> simp [c, d] at * <;> linarith
  all_goals
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [dsq, U, V, a, b, c, d]
    linear_combination (((Y 0 - X 0) / 2)^2 + ((Y 1 - X 1) / 2)^2) * h3

lemma bisect_step {X Y : Point} (h : X ≠ Y) (k : Point → Point → Prop)
    (hk : ∀ U V, U ≠ V → line[ℝ, U, V] = perpBisector X Y → k U V) :
    step (cir X Y X) (cir Y X Y) ∅ fun U =>
      step (cir X Y X) (cir Y X Y) {U} (k U) := by
  obtain ⟨P, Q, hpq, hp, hp', hq, hq'⟩ := equilateral h
  have hne : cir X Y X ≠ cir Y X Y := by
    intro e
    have hz : Y ∈ cir X Y X := ⟨h.symm, rfl⟩
    rw [e] at hz
    exact h (dist_eq_zero.mp (hz.2.symm.trans (dist_self _)))
  refine ⟨hne, ⟨P, ⟨⟨h.symm, hp⟩, h, hp'⟩, by simp⟩, ?_⟩
  rintro U ⟨⟨⟨_, hu⟩, _, hu'⟩, _⟩
  refine ⟨hne, ?_, ?_⟩
  · by_cases he : U = P
    · exact ⟨Q, ⟨⟨h.symm, hq⟩, h, hq'⟩, by simp [he, hpq.symm]⟩
    · exact ⟨P, ⟨⟨h.symm, hp⟩, h, hp'⟩, Ne.symm he⟩
  · rintro V ⟨⟨⟨_, hv⟩, _, hv'⟩, he⟩
    have huv : U ≠ V := Ne.symm he
    exact hk U V huv (perp_eq h (hu.trans ((dist_comm Y X).trans hu'.symm))
      (hv.trans ((dist_comm Y X).trans hv'.symm)) huv)

lemma center_step {A B C O P Q U V : Point} (hbc : B ≠ C) (hac : A ≠ C)
    (hab : A ≠ B) (he : dist A O = dist C O) (hf : dist A O = dist B O)
    (hp : P ≠ Q) (hl : line[ℝ, P, Q] = perpBisector A C)
    (hu : U ≠ V) (hm : line[ℝ, U, V] = perpBisector A B)
    (k : Point → Prop) (hk : k O) : step (ln P Q) (ln U V) ∅ k := by
  have hlm : perpBisector A C ≠ perpBisector A B := by
    intro e
    have h := reflection_perpBisector_left A C
    simp only [e, reflection_perpBisector_left] at h
    exact hbc h
  simp only [ln, Ne, hp, hu, not_false_eq_true, hl, hm, true_and]
  refine ⟨fun e => hlm (by ext; exact Set.ext_iff.mp e _),
    ⟨O, ⟨mem_perpBisector_iff_dist_eq'.mpr he, mem_perpBisector_iff_dist_eq'.mpr hf⟩,
    by simp⟩, ?_⟩
  rintro X ⟨⟨hx, hy⟩, _⟩
  have hx' := mem_perpBisector_iff_dist_eq'.mp hx
  have hy' := mem_perpBisector_iff_dist_eq'.mp hy
  suffices X = O by rwa [this]
  by_contra h
  exact hlm ((perp_eq hac (by rwa [dist_comm X, dist_comm X])
    (by rwa [dist_comm O, dist_comm O]) h).symm.trans
    (perp_eq hab (by rwa [dist_comm X, dist_comm X]) (by rwa [dist_comm O, dist_comm O]) h))

lemma ray_step {A C X Y : Point} (hac : A ≠ C) (hxy : X ≠ Y)
    {t : ℝ} (ht : t * dist A C = dist X Y) (k : Point → Prop)
    (hk : k (lineMap A C t)) :
    step (ln A C) (cir A X Y) {Z | ¬ SameRay ℝ (C - A) (Z - A)} k := by
  have hp : 0 < dist A C := dist_pos.mpr hac
  have hq : 0 < dist X Y := dist_pos.mpr hxy
  have ht' : 0 < t := pos_of_mul_pos_left (ht.symm ▸ hq) hp.le
  have ha : A ∈ ln A C := ⟨hac, left_mem_affineSpan_pair _ _ _⟩
  refine ⟨?_, ⟨lineMap A C t, ⟨⟨hac, lineMap_mem_affineSpan_pair _ _ _⟩, hxy, ?_⟩, ?_⟩, ?_⟩
  · intro h
    rw [h] at ha
    exact hq.ne ((dist_self A).symm.trans ha.2)
  · rw [dist_lineMap_left, Real.norm_of_nonneg ht'.le, ht]
  · apply not_not.mpr
    rw [lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right]
    exact SameRay.sameRay_pos_smul_right _ ht'
  · rintro Z ⟨⟨_, _, hz⟩, hs⟩
    obtain ⟨s, hs', he⟩ := (not_not.mp hs).exists_nonneg_left (sub_ne_zero.mpr hac.symm)
    have he' : lineMap A C s = Z := by
      rw [lineMap_apply, vadd_eq_add, vsub_eq_sub, he, sub_add_cancel]
    rw [← he', dist_lineMap_left, Real.norm_of_nonneg hs', ← ht] at hz
    rwa [← he', mul_right_cancel₀ hp.ne' hz]

/-- A circle with a given point cannot have two distinct centers.
Apply the median identity to the two diameters through the point. -/
lemma circlesDistinct {O P A B E F Y : Point} (hop : O ≠ P)
    (hy : Y ∈ cir O A B ∩ cir P E F) : cir O A B ≠ cir P E F := by
  have aux {O P A B E F : Point} (h : cir O A B = cir P E F)
      (hm : Y ∈ cir O A B) : dist Y P ^ 2 = dist O P ^ 2 + dist Y O ^ 2 := by
    let Z := O - Y + O
    have hz : Z ∈ cir O A B := by
      refine ⟨hm.1, ?_⟩
      rw [← hm.2, dist_comm Y, dist_eq_norm, dist_eq_norm O, show Z - O = O - Y by unfold Z; abel]
    rw [h] at hz hm
    have e := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq P Y Z
    have m : midpoint ℝ Y Z = O := midpoint_eq_iff.mpr rfl
    have d := dist_left_midpoint (𝕜 := ℝ) Y Z
    rw [m] at d
    norm_num at d
    rw [m, dist_comm P Y, dist_comm P Z, hz.2.trans hm.2.symm, dist_comm P O] at e
    rw [d]
    linarith
  intro h
  have h₁ := aux h hy.1
  have h₂ := aux h.symm hy.2
  rw [dist_comm P O] at h₂
  linarith [sq_pos_of_pos (dist_pos.mpr hop)]

lemma parallelogram_step {A C M : Point} (hac : A ≠ C) (hm : M ∉ line[ℝ, A, C])
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (X : Point) (hx : X = lineMap A C t) (k : Point → Prop)
    (hk : k (lineMap A M t)) :
    M ≠ X ∧ step (cir M C X) (cir X C M) {Y | ¬ line[ℝ, M, X].SOppSide C Y}
      fun Y => step (ln X Y) (ln A M) ∅ k := by
  have hax : A ≠ X := by
    apply dist_pos.mp
    rw [dist_comm, hx, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_pos ht.1 (dist_pos.mpr hac)
  have hcx : C ≠ X := by
    apply dist_pos.mp
    rw [dist_comm, hx, dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2)]
    exact mul_pos (sub_pos.mpr ht.2) (dist_pos.mpr hac)
  have hx' : X ∈ line[ℝ, A, C] := hx.symm ▸ lineMap_mem_affineSpan_pair _ _ _
  have hmx : M ≠ X := fun e => hm (e.symm ▸ hx')
  have ham : A ≠ M := fun e => hm (e ▸ left_mem_affineSpan_pair _ _ _)
  have hcm : C ≠ M := fun e => hm (e ▸ right_mem_affineSpan_pair _ _ _)
  have hc : C ∉ line[ℝ, M, X] := by
    intro h
    have e := affineSpan_pair_eq_of_left_mem_of_ne h hcx
    rw [← affineSpan_pair_eq_of_left_mem_of_ne hx' hcx.symm, affineSpan_pair_comm, e] at hm
    exact hm (left_mem_affineSpan_pair _ _ _)
  have hxa : X ∉ line[ℝ, A, M] := by
    intro h
    have e := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) h hax
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hx' hax, e] at hm
    exact hm (right_mem_affineSpan_pair _ _ _)
  let Y := M - C + X
  have hy : Y ∈ cir M C X ∩ cir X C M := by
    refine ⟨⟨hcx, ?_⟩, hcm, ?_⟩
    · rw [dist_comm C, dist_eq_norm, dist_eq_norm X, show Y - M = X - C by unfold Y; abel]
    · rw [dist_comm C, dist_eq_norm, dist_eq_norm M, show Y - X = M - C by unfold Y; abel]
  have opp : line[ℝ, M, X].SOppSide C Y := by
    have mid : midpoint ℝ C Y = midpoint ℝ M X := by
      rw [midpoint_eq_smul_add, midpoint_eq_smul_add, show C + Y = M + X by unfold Y; abel]
    rw [← midpoint_eq_iff.mp mid]
    exact sOppSide_pointReflection (lineMap_mem_affineSpan_pair _ _ _) hc
  refine ⟨hmx, circlesDistinct hmx hy, ⟨Y, hy, fun h => h opp⟩, ?_⟩
  rintro Z ⟨⟨hz, hz'⟩, hs⟩
  have e := unique_circles hmx (hz.2.trans hy.1.2.symm) (hz'.2.trans hy.2.2.symm)
    (not_not.mp hs |>.symm.trans opp)
  subst Z
  have hxy : X ≠ Y := fun e => hcm (dist_eq_zero.mp
    (hy.2.2.symm.trans (dist_eq_zero.mpr e.symm)))
  have h₁ : lineMap A M t ∈ line[ℝ, X, Y] := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
    unfold Y
    rw [hx, lineMap_apply_module', lineMap_apply_module', lineMap_apply_module']
    module
  have h₂ : lineMap A M t ∈ line[ℝ, A, M] := lineMap_mem_affineSpan_pair _ _ _
  refine ⟨?_, ⟨_, ⟨⟨hxy, h₁⟩, ham, h₂⟩, by simp⟩, ?_⟩
  · intro e
    exact hxa (show X ∈ ln A M from e ▸ (show X ∈ ln X Y from
      ⟨hxy, left_mem_affineSpan_pair _ _ _⟩)).2
  · rintro W ⟨⟨⟨_, hw⟩, _, hw'⟩, _⟩
    suffices W = lineMap A M t by rwa [this]
    by_contra h
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hw' h₂ h,
      affineSpan_pair_eq_of_mem_of_mem_of_ne hw h₁ h] at hxa
    exact hxa (left_mem_affineSpan_pair _ _ _)

/-- Coordinates in units of one diameter, with the circle centered at (0, 1 / 2). -/
structure Frame where
  O : Point
  U : Point
  V : Point
  L : ℝ
  pos : 0 < L
  u : U 0 ^ 2 + U 1 ^ 2 = L ^ 2
  v : V 0 ^ 2 + V 1 ^ 2 = L ^ 2
  orth : U 0 * V 0 + U 1 * V 1 = 0

namespace Frame
variable (g : Frame)

def p (x y : ℝ) := g.O + x • g.U + (y - 1 / 2) • g.V

lemma center : g.p 0 (1 / 2) = g.O := by simp [p]

lemma coords (P : Point) : ∃ x y, P = g.p x y := by
  let d := g.U 0 * g.V 1 - g.V 0 * g.U 1
  have hd : d ≠ 0 := by
    have he : d ^ 2 = g.L ^ 4 := by
      unfold d
      linear_combination (g.V 0 ^ 2 + g.V 1 ^ 2) * g.u + g.L ^ 2 * g.v -
        (g.U 0 * g.V 0 + g.U 1 * g.V 1) * g.orth
    exact fun h => by rw [h] at he; have := g.pos; nlinarith [pow_pos this 4]
  refine ⟨((P 0 - g.O 0) * g.V 1 - (P 1 - g.O 1) * g.V 0) / d,
    (g.U 0 * (P 1 - g.O 1) - g.U 1 * (P 0 - g.O 0)) / d + 1 / 2, ?_⟩
  ext i
  fin_cases i <;> simp [p] <;> field_simp <;> unfold d <;> ring

lemma dist_sq (x y z t : ℝ) :
    dist (g.p x y) (g.p z t) ^ 2 = ((x - z)^2 + (y - t)^2) * g.L ^ 2 := by
  simp [dsq, p]
  linear_combination (x - z)^2 * g.u + (y - t)^2 * g.v + 2 * (x - z) * (y - t) * g.orth

lemma eq {x y z t : ℝ} : g.p x y = g.p z t ↔ x = z ∧ y = t := by
  constructor
  · intro e
    have h := g.dist_sq x y z t
    rw [e, dist_self, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    have hh := (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ g.pos.ne')
    constructor <;> nlinarith [sq_nonneg (x - z), sq_nonneg (y - t)]
  · rintro ⟨rfl, rfl⟩
    rfl

lemma circle {x y : ℝ} : dist (g.p x y) g.O = g.L / 2 ↔ x^2 + y^2 = y := by
  have := g.pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ g.L / 2), ← g.center, dist_sq]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 g.pos.ne')
    linear_combination h
  · intro h
    linear_combination g.L^2 * h

lemma lm (x y z t r : ℝ) :
    lineMap (g.p x y) (g.p z t) r = g.p ((1 - r) * x + r * z) ((1 - r) * y + r * t) := by
  rw [lineMap_apply_module]
  unfold p
  module

lemma horiz {x z : ℝ} (h : x ≠ z) (a b y : ℝ) :
    g.p a b ∈ line[ℝ, g.p x y, g.p z y] ↔ b = y := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [lm, g.eq]
  constructor
  · rintro ⟨r, _, hr⟩
    linarith
  · rintro rfl
    refine ⟨(a - x) / (z - x), ?_, by ring⟩
    have := sub_ne_zero.mpr h.symm
    field_simp
    ring

lemma vertical (a b : ℝ) :
    g.p a b ∈ line[ℝ, g.O, g.p 0 0] ↔ a = 0 := by
  rw [← g.center, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [lm, g.eq]
  constructor
  · rintro ⟨r, h, _⟩
    linarith
  · rintro rfl
    exact ⟨1 - 2 * b, by ring, by ring⟩

lemma opp {x z a b c d y : ℝ} (h : x ≠ z) (hab : y < b) (hcd : d < y) :
    line[ℝ, g.p x y, g.p z y].SOppSide (g.p a b) (g.p c d) := by
  refine sOppSide_of_vsub_eq_smul ((g.horiz h a y y).2 rfl) ((g.horiz h c y y).2 rfl)
    (m := g.V) (c₁ := b - y) (c₂ := d - y) ?_ ?_
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    (mt (g.horiz h a b y).1 hab.ne') (mt (g.horiz h c d y).1 hcd.ne)
  all_goals rw [vsub_eq_sub]; unfold p; module

lemma same {a b c d : ℝ} (h : 0 < a * c) :
    line[ℝ, g.O, g.p 0 0].SSameSide (g.p a b) (g.p c d) := by
  have he := ne_zero_and_ne_zero_of_mul h.ne'
  refine sSameSide_of_vsub_eq_smul ((g.vertical 0 b).2 rfl) ((g.vertical 0 d).2 rfl)
    (m := g.U) (c₁ := a) (c₂ := c) ?_ ?_ h.le
    (mt (g.vertical a b).1 he.1) (mt (g.vertical c d).1 he.2)
  all_goals rw [vsub_eq_sub]; unfold p; module

def flip : Frame := ⟨g.O, g.U, -g.V, g.L, g.pos, g.u, by simpa using g.v, by
  simp; linear_combination -g.orth⟩

lemma flip_p (x y : ℝ) : g.flip.p x (1 - y) = g.p x y := by
  simp only [p, flip]
  module

end Frame

/-- Take AC horizontal with B above it. The origin M is then the midpoint
of the arc AC opposite B. Choosing these coordinates is only for the proof. -/
lemma oriented_frame {A B C O : Point} {R : ℝ}
    (ha : dist A O = R) (hb : dist B O = R) (hc : dist C O = R)
    (hab : A ≠ B) (hbc : B ≠ C) (hac : A ≠ C) :
    ∃ (g : Frame) (p q x y : ℝ), g.O = O ∧ g.L / 2 = R ∧
      A = g.p (-p) q ∧ C = g.p p q ∧ B = g.p x y ∧ 0 < p ∧ q < y := by
  have h : 0 < dist A C := dist_pos.mpr hac
  have hr : 0 < R := by linarith [dist_triangle A O C, dist_comm O C]
  let L := 2 * R
  have hl : 0 < L := by unfold L; positivity
  let U := (L / dist A C) • (C - A)
  have hu : U 0 ^ 2 + U 1 ^ 2 = L ^ 2 := by
    simp only [U, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    rw [dsq]
    ring
  let g : Frame := ⟨O, U, !₂[-U 1, U 0], L, hl, hu,
    by simp; linarith [hu], by simp; ring⟩
  obtain ⟨z, q, hA⟩ := g.coords A
  let p := dist A C / (2 * L)
  have hp : 0 < p := by unfold p; positivity
  have hC : C = g.p (z + 2 * p) q := by
    have e : (2 * p) • U = C - A := by
      unfold U p
      rw [smul_smul, show 2 * (dist A C / (2 * L)) * (L / dist A C) = 1 by field_simp,
        one_smul]
    calc C = A + (2 * p) • U := by rw [e]; abel
         _ = _ := by rw [hA]; simp only [Frame.p, g]; module
  have hg : g.L / 2 = R := by change 2 * R / 2 = R; ring
  have ha' : z^2 + q^2 = q := g.circle.mp (hA ▸ ha.trans hg.symm)
  have hc' : (z + 2 * p)^2 + q^2 = q := g.circle.mp (hC ▸ hc.trans hg.symm)
  have hz : z = -p := by apply mul_right_cancel₀ hp.ne'; linarith
  rw [hz] at hA
  rw [hz, show -p + 2 * p = p by ring] at hC
  obtain ⟨x, y, hB⟩ := g.coords B
  have hne : q ≠ y := by
    intro e
    have hb' : x^2 + y^2 = y := g.circle.mp (hB ▸ hb.trans hg.symm)
    rw [hz, e] at ha'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show x^2 = p^2 by linarith) with h1|h1
    · exact hbc (by rw [hB, hC, h1, e])
    · exact hab (by rw [hA, hB, h1, e])
  rcases lt_or_gt_of_ne hne with he | he
  · exact ⟨g, p, q, x, y, rfl, hg, hA, hC, hB, hp, he⟩
  · exact ⟨g.flip, p, 1 - q, x, 1 - y, rfl, hg, by rwa [g.flip_p], by rwa [g.flip_p],
      by rwa [g.flip_p], hp, by linarith⟩

/-- Half-angle parameters. The two points off AC are paired by the
signed parameter w, the difference of AB and BC divided by AC. -/
structure Data where
  a : ℝ
  c : ℝ
  b : ℝ
  f : ℝ
  w : ℝ
  ha : 0 < a
  hc : 0 < c
  hab : a < b
  hcf : c < f
  hw : w^2 < 1
  ac : a^2 + c^2 = 1
  bc : b^2 + c^2 * w^2 = 1
  fa : f^2 + a^2 * w^2 = 1

lemma parameters {p q x y : ℝ} (hp : 0 < p) (hy : q < y)
    (hpq : (-p)^2 + q^2 = q) (hxy : x^2 + y^2 = y) :
    ∃ s : Data, p = s.a * s.c ∧ q = s.a^2 ∧ x = s.b * s.c * s.w ∧ y = s.b^2 := by
  have hq : 0 < q := by nlinarith
  have hq' : q < 1 := by nlinarith
  have hy' : 0 < y := hq.trans hy
  let a := √q
  let c := √(1 - q)
  let b := √y
  have ha : 0 < a := Real.sqrt_pos.mpr hq
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr hy'
  have ea : a^2 = q := Real.sq_sqrt hq.le
  have ec : c^2 = 1 - q := Real.sq_sqrt (by linarith)
  have eb : b^2 = y := Real.sq_sqrt hy'.le
  have hab : a < b := (sq_lt_sq₀ ha.le hb.le).mp (by linarith)
  let w := x / (b * c)
  have ex : x = b * c * w := by unfold w; field_simp
  have bc : b^2 + c^2 * w^2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
    rw [ex, ← eb] at hxy
    linear_combination hxy
  have hw : w^2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
    linarith
  let f := √(1 - a^2 * w^2)
  have hcf : c < f := by
    have e : c^2 < 1 - a^2 * w^2 := by nlinarith [mul_lt_mul_of_pos_left hw (sq_pos_of_pos ha)]
    exact (sq_lt_sq₀ hc.le (Real.sqrt_nonneg _)).mp
      (by rwa [Real.sq_sqrt (by linarith : 0 ≤ 1 - a^2 * w^2)])
  have fa : f^2 + a^2 * w^2 = 1 := by
    have e : 0 ≤ 1 - a^2 * w^2 := by nlinarith [mul_lt_mul_of_pos_left hw (sq_pos_of_pos ha)]
    unfold f
    rw [Real.sq_sqrt e]
    ring
  refine ⟨⟨a, c, b, f, w, ha, hc, hab, hcf, hw, by linarith, bc, fa⟩, ?_, ea.symm, ex, eb.symm⟩
  change p = a * c
  apply (sq_eq_sq₀ hp.le (by positivity)).mp
  rw [mul_pow, ea, ec]
  linarith

/-!
The circle in these coordinates is x² + y² = y. Write A = (−ac, a²),
C = (ac, a²) and B = (bcw, b²). Then AB = bc + acw and BC = bc − acw
in units of the diameter. If w = 0 the recipe returns M. Otherwise it
constructs D with MD = |w| · MA on the same side of the vertical diameter
as B. In both cases D = (faw, a²w²).

Let N = (0, 1) be the antipode of M. We take the intersection I of the
angle bisectors BM and DN. The two expressions for I below also work
when those lines coincide. The tangent lengths at B and D are c²z and
a²z, respectively, and the inradius is acz. We verify the four tangencies
directly by Pythagoras, including positivity of every tangent length.
-/

namespace Data
variable (s : Data) (g : Frame)

def A := g.p (-(s.a * s.c)) (s.a^2)
def B := g.p (s.b * s.c * s.w) (s.b^2)
def C := g.p (s.a * s.c) (s.a^2)
def D := g.p (s.f * s.a * s.w) (s.a^2 * s.w^2)
def l := s.a * s.b + s.c * s.f
def h := s.b * s.c + s.a * s.f
def z := (s.b * s.f - s.a * s.c * s.w^2) / s.l
def I := g.p ((s.b - s.c * s.z) * s.c * s.w) ((s.b - s.c * s.z) * s.b)

lemma hb : 0 < s.b := s.ha.trans s.hab
lemma hf : 0 < s.f := s.hc.trans s.hcf
lemma hl : 0 < s.l := add_pos (mul_pos s.ha s.hb) (mul_pos s.hc s.hf)
lemma hh : 0 < s.h := add_pos (mul_pos s.hb s.hc) (mul_pos s.ha s.hf)

lemma zh : s.z * s.h = 1 - s.w^2 := by
  unfold z
  have := s.hl
  field_simp
  unfold l h
  linear_combination s.c * s.f * s.bc + s.a * s.b * s.fa -
    (s.a * s.b + s.c * s.f) * s.w^2 * s.ac

lemma hz : 0 < s.z := pos_of_mul_pos_left (s.zh.symm ▸ sub_pos.mpr s.hw) s.hh.le

lemma bz : s.b - s.c * s.z = s.a / s.l := by
  unfold z
  have := s.hl
  field_simp
  unfold l
  linear_combination s.a * s.bc

lemma fz : s.f - s.a * s.z = s.c / s.l := by
  unfold z
  have := s.hl
  field_simp
  unfold l
  linear_combination s.c * s.fa

lemma bal : s.b * s.c - s.c^2 * s.z = s.f * s.a - s.a^2 * s.z := by
  rw [show s.b * s.c - s.c^2 * s.z = s.c * (s.b - s.c * s.z) by ring,
    show s.f * s.a - s.a^2 * s.z = s.a * (s.f - s.a * s.z) by ring, s.bz, s.fz]
  ring

lemma I_flip : s.I g =
    g.flip.p ((s.f - s.a * s.z) * s.a * s.w) ((s.f - s.a * s.z) * s.f) := by
  unfold I
  rw [s.bz, s.fz, ← g.flip_p]
  have := s.hl
  apply g.flip.eq.mpr
  constructor
  · ring
  · field_simp
    unfold l
    ring

lemma bounds : -(s.a * s.c) < s.a * s.c * s.w ∧ s.a * s.c * s.w < s.a * s.c := by
  have hp := mul_pos s.ha s.hc
  constructor
  · simpa using mul_lt_mul_of_pos_left (show -1 < s.w by nlinarith [s.hw]) hp
  · simpa using mul_lt_mul_of_pos_left (show s.w < 1 by nlinarith [s.hw]) hp

lemma tangent_pos {v : ℝ} (h1 : -(s.a * s.c) < v) (hv : v^2 = (s.a * s.c * s.w)^2) :
    0 < s.b * s.c + v - s.c^2 * s.z := by
  have h2 : 0 < s.b * s.c + v := by linarith [mul_lt_mul_of_pos_right s.hab s.hc]
  have h3 : 0 < s.f * s.a + v := by linarith [mul_lt_mul_of_pos_right s.hcf s.ha]
  apply pos_of_mul_pos_left _ s.hh.le
  convert mul_pos h2 h3 using 1
  rw [sub_mul, mul_assoc (s.c^2), s.zh]
  unfold h
  linear_combination s.c^2 * s.bc - hv - s.c^2 * s.w^2 * s.ac

end Data

/-- One side of the upper triangle. By varying the sign of x and
then turning the frame upside down this also gives the other three sides. -/
lemma face (g : Frame) {a c b w x z : ℝ}
    (ac : a^2 + c^2 = 1) (bc : b^2 + c^2 * w^2 = 1) (hx : x^2 = (a * c)^2)
    (hs : 0 < b * c - x * w) :
    let X := g.p x (a^2)
    let B := g.p (b * c * w) (b^2)
    let I := g.p ((b - c * z) * c * w) ((b - c * z) * b)
    dist X B = (b * c - x * w) * g.L ∧
    dist X I^2 = ((b * c - x * w - c^2 * z) * g.L)^2 + (a * c * z * g.L)^2 ∧
    dist B I^2 = (c^2 * z * g.L)^2 + (a * c * z * g.L)^2 := by
  dsimp only
  refine ⟨(sq_eq_sq₀ dist_nonneg (mul_pos hs g.pos).le).mp ?_, ?_, ?_⟩
  · rw [g.dist_sq]
    linear_combination g.L^2 * ((a^2 - b^2) * (ac - bc) + (1 - w^2) * hx)
  · rw [g.dist_sq]
    linear_combination g.L^2 * ((a^2 - b^2 + 2 * c * z * b - c^2 * z^2) * (ac - bc) + (1 - w^2) * hx)
  · rw [g.dist_sq]
    linear_combination g.L^2 * c^2 * z^2 * (bc - ac)

namespace Data
variable (s : Data) (g : Frame)

/-- The incenter lies on the segment joining the midpoints of the diagonals. -/
lemma inside : s.I g ∈ convexHull ℝ {s.A g, s.B g, s.C g, s.D g} := by
  have h1 : s.l * s.h - 2 * s.a * s.c = s.z * s.l := by
    have h2 : s.z * s.l = s.b * s.f - s.a * s.c * s.w^2 := by
      unfold z
      exact div_mul_cancel₀ _ s.hl.ne'
    rw [h2]
    unfold l h
    linear_combination s.a * s.c * (s.bc + s.fa) + (s.b * s.f - s.a * s.c * s.w^2) * s.ac
  have hl := s.hl
  have hh := s.hh
  have hz := s.hz
  have hlt : s.z < s.h := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith [mul_pos s.ha s.hc]
  have E : s.I g = lineMap (lineMap (s.B g) (s.D g) (1 / 2 : ℝ))
      (lineMap (s.A g) (s.C g) (1 / 2 : ℝ)) (s.z / s.h) := by
    unfold I B D A C
    rw [s.bz, g.lm, g.lm, g.lm,
      show 1 - s.z / s.h = 2 * s.a * s.c / (s.l * s.h) by field_simp; linarith]
    apply g.eq.mpr
    constructor
    · field_simp
      unfold h
      ring
    · field_simp
      have h2 : s.z * s.l = s.b * s.f - s.a * s.c * s.w^2 := div_mul_cancel₀ _ hl.ne'
      unfold h
      linear_combination -2 * s.a^2 * h2
  rw [E]
  have H := convex_convexHull ℝ ({s.A g, s.B g, s.C g, s.D g} : Set Point)
  have hmid : (1 / 2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine H.lineMap_mem (H.lineMap_mem ?_ ?_ hmid) (H.lineMap_mem ?_ ?_ hmid)
    ⟨by positivity, (div_le_one hh).mpr hlt.le⟩
  all_goals apply subset_convexHull ℝ; simp

lemma sideA :
    dist (s.A g) (s.B g) = (s.b * s.c + s.a * s.c * s.w) * g.L ∧
    dist (s.A g) (s.I g)^2 = ((s.b * s.c + s.a * s.c * s.w - s.c^2 * s.z) * g.L)^2 +
      (s.a * s.c * s.z * g.L)^2 ∧
    dist (s.B g) (s.I g)^2 = (s.c^2 * s.z * g.L)^2 + (s.a * s.c * s.z * g.L)^2 := by
  simpa only [A, B, I, neg_mul, sub_neg_eq_add] using
    face g (z := s.z) s.ac s.bc (neg_sq (s.a * s.c))
      (by linarith [s.bounds.1, mul_lt_mul_of_pos_right s.hab s.hc])

lemma sideC :
    dist (s.C g) (s.B g) = (s.b * s.c - s.a * s.c * s.w) * g.L ∧
    dist (s.C g) (s.I g)^2 = ((s.b * s.c - s.a * s.c * s.w - s.c^2 * s.z) * g.L)^2 +
      (s.a * s.c * s.z * g.L)^2 ∧
    dist (s.B g) (s.I g)^2 = (s.c^2 * s.z * g.L)^2 + (s.a * s.c * s.z * g.L)^2 :=
  face g (x := s.a * s.c) s.ac s.bc rfl
    (by linarith [s.bounds.2, mul_lt_mul_of_pos_right s.hab s.hc])

lemma sideD :
    dist (s.A g) (s.D g) = (s.f * s.a + s.a * s.c * s.w) * g.L ∧
    dist (s.C g) (s.D g) = (s.f * s.a - s.a * s.c * s.w) * g.L ∧
    dist (s.D g) (s.I g)^2 = (s.a^2 * s.z * g.L)^2 + (s.a * s.c * s.z * g.L)^2 := by
  have ac : s.c^2 + s.a^2 = 1 := by linarith [s.ac]
  have h1 := face g.flip (z := s.z) ac s.fa (neg_sq (s.c * s.a))
    (by linarith [s.bounds.1, mul_lt_mul_of_pos_right s.hcf s.ha])
  have h2 := face g.flip (z := s.z) (x := s.c * s.a) ac s.fa rfl
    (by linarith [s.bounds.2, mul_lt_mul_of_pos_right s.hcf s.ha])
  have ha : s.A g = g.flip.p (-(s.c * s.a)) (s.c^2) := by
    unfold A
    rw [← g.flip_p, mul_comm s.a, show 1 - s.a^2 = s.c^2 by linarith]
  have hc : s.C g = g.flip.p (s.c * s.a) (s.c^2) := by
    unfold C
    rw [← g.flip_p, mul_comm s.a, show 1 - s.a^2 = s.c^2 by linarith]
  have hd : s.D g = g.flip.p (s.f * s.a * s.w) (s.f^2) := by
    unfold D
    rw [← g.flip_p, show 1 - s.a^2 * s.w^2 = s.f^2 by linarith [s.fa]]
  rw [ha, hc, hd, s.I_flip]
  refine ⟨h1.1.trans ?_, h2.1.trans ?_, h1.2.2.trans ?_⟩
  all_goals simp only [Frame.flip]; ring

lemma incircle :
    ∃ S : Sphere Point, 0 < S.radius ∧ S.center ∈ convexHull ℝ {s.A g, s.B g, s.C g, s.D g} ∧
      Touches S (s.A g) (s.B g) ∧ Touches S (s.B g) (s.C g) ∧
      Touches S (s.C g) (s.D g) ∧ Touches S (s.D g) (s.A g) := by
  have hr := mul_pos (mul_pos (mul_pos s.ha s.hc) s.hz) g.pos
  have hx := mul_pos (s.tangent_pos s.bounds.1 rfl) g.pos
  have hy := mul_pos (mul_pos (sq_pos_of_pos s.hc) s.hz) g.pos
  have hz := mul_pos (s.tangent_pos (neg_lt_neg s.bounds.2) (neg_sq _)) g.pos
  rw [← sub_eq_add_neg] at hz
  have hu := mul_pos (mul_pos (sq_pos_of_pos s.ha) s.hz) g.pos
  obtain ⟨ha, hai, hbi⟩ := s.sideA g
  obtain ⟨hc, hci, _⟩ := s.sideC g
  obtain ⟨had, hcd, hdi⟩ := s.sideD g
  refine ⟨⟨s.I g, _⟩, hr, s.inside g,
    touches hx hy hr (by rw [ha]; ring) hai hbi,
    touches hy hz hr (by rw [dist_comm, hc]; ring) hbi hci,
    touches hz hu hr ?_ hci hdi, touches hu hx hr ?_ hdi hai⟩
  · rw [hcd]
    linear_combination -g.L * s.bal
  · rw [dist_comm, had]
    linear_combination -g.L * s.bal
lemma solved {K : Sphere Point} (ho : g.O = K.center) (hr : g.L / 2 = K.radius)
    (ha : s.A g ∈ K) (hb : s.B g ∈ K) (hc : s.C g ∈ K) (hac : s.A g ≠ s.C g)
    (hi : ∃ S : Sphere Point, 0 < S.radius ∧ S.center ∈ convexHull ℝ {s.A g, s.B g, s.C g, s.D g} ∧
      Touches S (s.A g) (s.B g) ∧ Touches S (s.B g) (s.C g) ∧
      Touches S (s.C g) (s.D g) ∧ Touches S (s.D g) (s.A g)) :
    Solves K (s.A g) (s.B g) (s.C g) (s.D g) := by
  have hd : s.D g ∈ K := by
    rw [mem_sphere, ← ho, ← hr, D, g.circle]
    linear_combination s.a^2 * s.w^2 * s.fa
  have hh : s.a^2 * s.w^2 < s.a^2 :=
    (mul_lt_mul_of_pos_left s.hw (sq_pos_of_pos s.ha)).trans_eq (mul_one _)
  have hs : line[ℝ, s.A g, s.C g].SOppSide (s.B g) (s.D g) :=
    g.opp (by linarith [mul_pos s.ha s.hc]) (pow_lt_pow_left₀ s.hab s.ha.le (by decide)) hh
  obtain ⟨X, hx, hbt⟩ := hs.exists_sbtw
  have hx' := Sphere.dist_center_lt_radius_of_sbtw hb hd hbt
  rw [dist_comm] at hx'
  refine ⟨hd, ?_, hbt.left_ne_right.symm, ?_, ⟨X, ?_, hbt⟩, hi⟩
  · exact fun e => hs.right_notMem (e.symm ▸ left_mem_affineSpan_pair _ _ _)
  · exact fun e => hs.right_notMem (e.symm ▸ right_mem_affineSpan_pair _ _ _)
  · exact sbtw_of_collinear_of_dist_center_lt_radius
      (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair _ _ _) hx
        (right_mem_affineSpan_pair _ _ _)) ha hx' hc hac

lemma arc_radius : dist (s.A g) g.O = g.L / 2 := by
  apply g.circle.mpr
  linear_combination s.a ^ 2 * s.ac

/-- Of the two ends of the diameter bisecting AC, only the lower
one lies across AC from B. -/
lemma arc_step {U V : Point} (huv : U ≠ V) (hl : line[ℝ, U, V] = perpBisector (s.A g) (s.C g))
    (k : Point → Prop) (hk : k (g.p 0 0)) :
    step (ln U V) (cir g.O (s.A g) g.O)
      {M | ¬ line[ℝ, s.A g, s.C g].SOppSide (s.B g) M} k := by
  have hp := mul_pos s.ha s.hc
  have hn : -(s.a * s.c) ≠ s.a * s.c := by linarith
  have hq := sq_pos_of_pos s.ha
  have hqb := (sq_lt_sq₀ s.ha.le s.hb.le).mpr s.hab
  have hao : s.A g ≠ g.O := dist_pos.mp (by rw [s.arc_radius]; exact half_pos g.pos)
  have bis (x y : ℝ) : g.p x y ∈ ln U V ↔ x = 0 := by
    simp only [ln, Set.mem_ofPred_eq, and_iff_right huv, hl, mem_perpBisector_iff_dist_eq',
      ← sq_eq_sq₀ dist_nonneg dist_nonneg, A, C, g.dist_sq,
      mul_left_inj' (pow_ne_zero 2 g.pos.ne')]
    constructor
    · intro h
      apply mul_left_cancel₀ hp.ne'
      linear_combination h / 4
    · rintro rfl
      ring
  have onK (x y : ℝ) : g.p x y ∈ cir g.O (s.A g) g.O ↔ x^2 + y^2 = y := by
    simp only [cir, Set.mem_ofPred_eq, and_iff_right hao, s.arc_radius, g.circle]
  refine ⟨?_, ⟨g.p 0 0, ⟨(bis _ _).mpr rfl, (onK _ _).mpr (by norm_num)⟩, ?_⟩, ?_⟩
  · intro eq
    have ha : s.A g ∈ cir g.O (s.A g) g.O := ⟨hao, rfl⟩
    rw [← eq] at ha
    exact (neg_neg_of_pos hp).ne ((bis _ _).mp ha)
  · exact not_not.mpr (g.opp hn hqb hq)
  rintro P ⟨⟨hu, hv⟩, he⟩
  obtain ⟨x, y, rfl⟩ := g.coords P
  obtain rfl := (bis _ _).mp hu
  have hy := (onK _ _).mp hv
  rcases (mul_eq_zero.mp (show y * (y - 1) = 0 by linarith)) with h|h
  · rwa [h]
  have ht : s.a^2 < y := by linarith [s.ac, sq_pos_of_pos s.hc]
  apply False.elim
  apply (not_not.mp he).not_sSameSide
  refine sSameSide_of_vsub_eq_smul
    ((g.horiz hn (s.b * s.c * s.w) (s.a^2) (s.a^2)).2 rfl)
    ((g.horiz hn 0 (s.a^2) (s.a^2)).2 rfl)
    (m := g.V) (c₁ := s.b^2 - s.a^2) (c₂ := y - s.a^2) ?_ ?_
    (mul_nonneg (sub_nonneg.mpr hqb.le) (sub_nonneg.mpr ht.le))
    (mt (g.horiz hn _ _ _).1 hqb.ne') (mt (g.horiz hn _ _ _).1 ht.ne')
  all_goals rw [vsub_eq_sub]; simp only [B, Frame.p]; module

lemma final_step {F : Point} (hw : s.w ≠ 0)
    (hF : dist (s.A g) F = dist (s.D g) (g.p 0 0))
    (k : Point → Prop) (hk : k (s.D g)) :
    g.O ≠ g.p 0 0 ∧ step (cir g.O (s.A g) g.O) (cir (g.p 0 0) (s.A g) F)
      {D | ¬ line[ℝ, g.O, g.p 0 0].SSameSide (s.B g) D} k := by
  have hm : g.O ≠ g.p 0 0 := by rw [← g.center, Ne, g.eq]; norm_num
  have hd : dist (s.D g) g.O = g.L / 2 := by
    apply g.circle.mpr
    linear_combination s.a^2 * s.w^2 * s.fa
  have hs : line[ℝ, g.O, g.p 0 0].SSameSide (s.B g) (s.D g) := by
    apply g.same
    rw [show s.b * s.c * s.w * (s.f * s.a * s.w) =
      s.b * s.c * s.f * s.a * s.w^2 by ring]
    exact mul_pos (mul_pos (mul_pos (mul_pos s.hb s.hc) s.hf) s.ha) (sq_pos_of_ne_zero hw)
  have hdf : s.D g ≠ g.p 0 0 := fun e =>
    hs.right_notMem (e.symm ▸ right_mem_affineSpan_pair _ _ _)
  have hd' : s.D g ∈ cir g.O (s.A g) g.O ∩ cir (g.p 0 0) (s.A g) F := by
    refine ⟨⟨dist_pos.mp ?_, hd.trans (s.arc_radius g).symm⟩, dist_pos.mp ?_, hF.symm⟩
    · rw [s.arc_radius]
      exact half_pos g.pos
    · rw [hF]
      exact dist_pos.mpr hdf
  refine ⟨hm, circlesDistinct hm hd', ⟨_, hd', not_not.mpr hs⟩, ?_⟩
  rintro P ⟨⟨hp, hq⟩, he⟩
  have eq := unique_circles hm (hp.2.trans hd'.1.2.symm) (hq.2.trans hd'.2.2.symm)
    ((not_not.mp he).symm.trans hs)
  rwa [eq]

/-- Laying off the two sides on a ray gives the absolute value of w. -/
lemma difference :
    dist (s.B g) (s.A g) / dist (s.A g) (s.C g) -
    dist (s.B g) (s.C g) / dist (s.A g) (s.C g) = s.w := by
  have hp := mul_pos s.ha s.hc
  have hL := g.pos
  have h : dist (s.A g) (s.C g) = 2 * (s.a * s.c) * g.L := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [A, C, g.dist_sq]
    ring
  rw [h, dist_comm, (s.sideA g).1, dist_comm (s.B g), (s.sideC g).1]
  have := s.ha
  have := s.hc
  field_simp
  ring

lemma radius :
    dist (s.A g) (lineMap (s.A g) (g.p 0 0) |s.w|) = dist (s.D g) (g.p 0 0) := by
  rw [dist_left_lineMap, Real.norm_of_nonneg (abs_nonneg _)]
  apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) dist_nonneg) dist_nonneg).mp
  rw [mul_pow, sq_abs, A, D, g.dist_sq, g.dist_sq]
  linear_combination g.L^2 * s.a^2 * s.w^2 * (s.ac - s.fa)

end Data

lemma after_center {K : Sphere Point} {A B C U V : Point}
    (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K)
    (hab : A ≠ B) (hbc : B ≠ C) (hac : A ≠ C)
    (huv : U ≠ V) (hl : line[ℝ, U, V] = perpBisector A C) :
    step (ln U V) (cir K.center A K.center) {M | ¬ line[ℝ, A, C].SOppSide B M} fun M =>
    step (ln A C) (cir A B A) {P | ¬ SameRay ℝ (C - A) (P - A)} fun P =>
    step (ln A C) (cir A B C) {Q | ¬ SameRay ℝ (C - A) (Q - A)} fun Q =>
    if P = Q then Solves K A B C M else
    step (ln A C) (cir A P Q) {X | ¬ SameRay ℝ (C - A) (X - A)} fun X =>
    M ≠ X ∧ step (cir M C X) (cir X C M) {Y | ¬ line[ℝ, M, X].SOppSide C Y} fun Y =>
    step (ln X Y) (ln A M) ∅ fun F =>
    K.center ≠ M ∧ step (cir K.center A K.center) (cir M A F)
      {D | ¬ line[ℝ, K.center, M].SSameSide B D} (Solves K A B C) := by
  obtain ⟨g, p, q, x, y, ho, hr, hA, hC, hB, hp, hy⟩ :=
    oriented_frame (mem_sphere.mp ha) (mem_sphere.mp hb) (mem_sphere.mp hc) hab hbc hac
  have hpq : (-p)^2 + q^2 = q := g.circle.mp (by rw [← hA, ho, hr]; exact ha)
  have hxy : x^2 + y^2 = y := g.circle.mp (by rw [← hB, ho, hr]; exact hb)
  obtain ⟨s, rfl, rfl, rfl, rfl⟩ := parameters hp hy hpq hxy
  change A = s.A g at hA
  change B = s.B g at hB
  change C = s.C g at hC
  subst A B C
  have sol := s.solved g ho hr ha hb hc hac (s.incircle g)
  rw [← ho]
  refine s.arc_step g huv hl _ ?_
  have hne := (dist_pos.mpr hac).ne'
  let u := dist (s.B g) (s.A g) / dist (s.A g) (s.C g)
  let v := dist (s.B g) (s.C g) / dist (s.A g) (s.C g)
  refine ray_step (t := u) hac hab.symm (div_mul_cancel₀ _ hne) _ ?_
  refine ray_step (t := v) hac hbc (div_mul_cancel₀ _ hne) _ ?_
  have hd : dist (lineMap (s.A g) (s.C g) u) (lineMap (s.A g) (s.C g) v) =
      |s.w| * dist (s.A g) (s.C g) := by
    rw [dist_lineMap_lineMap, Real.dist_eq, show u - v = s.w from s.difference g]
  split
  next h =>
    rw [h, dist_self] at hd
    have hw := abs_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hne)
    have hd' : s.D g = g.p 0 0 := by simp [Data.D, hw]
    rwa [← hd']
  next h =>
    have hw : s.w ≠ 0 := by
      intro e
      rw [e, abs_zero, zero_mul] at hd
      exact h (dist_eq_zero.mp hd)
    have ht : |s.w| ∈ Set.Ioo (0:ℝ) 1 := by
      refine ⟨abs_pos.mpr hw, ?_⟩
      exact (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using s.hw)
    have hm : g.p 0 0 ∉ line[ℝ, s.A g, s.C g] := by
      have hpos := mul_pos s.ha s.hc
      have hne' : -(s.a * s.c) ≠ s.a * s.c := by linarith
      rw [Data.A, Data.C, g.horiz hne']
      exact (sq_pos_of_pos s.ha).ne
    refine ray_step hac h hd.symm _ ?_
    refine parallelogram_step hac hm ht _ rfl _ ?_
    exact s.final_step g hw (s.radius g) _ sol

end

snip end

open Curve Recipe in
determine vertex : Recipe 3 :=
  -- 0 = A, 1 = B, 2 = C. Construct O and the midpoint M of arc AC opposite B.
  -- Adapted from https://eulersolve.org / imo / 1962 / 5/.
  bisect 0 2 <|                                    -- 3, 4
  bisect 0 1 <|                                    -- 5, 6
  meet (line 3 4) (line 5 6) <|                     -- 7 = O
  opposite (line 3 4) (circle 7 0) 0 2 1 <|         -- 8 = M
  -- Lay off AB and BC on the same ray so their difference is PQ.
  onRay (line 0 2) (circle 0 1) 0 2 <|              -- 9 = P
  onRay (line 0 2) (compass 0 1 2) 0 2 <|           -- 10 = Q
  ifSame 9 10 (done 8) <|
  onRay (line 0 2) (compass 0 9 10) 0 2 <|          -- 11 = X, AX = PQ
  -- Complete parallelogram XCMY. Then XY is parallel to CM, so
  -- its intersection F with AM satisfies AF / AM = AX / AC.
  opposite (compass 8 2 11) (compass 11 2 8) 8 11 2 <| -- 12 = Y
  meet (line 11 12) (line 0 8) <|                   -- 13 = F
  sameSide (circle 7 0) (compass 8 0 13) 7 8 1 <|   -- 14 = D
  done 14

problem imo1962_p5 (K : Sphere Point) (A B C : Point)
    (ha : A ∈ K) (hb : B ∈ K) (hc : C ∈ K)
    (hab : A ≠ B) (hbc : B ≠ C) (hca : C ≠ A) :
    vertex.Wins (Solves K A B C) ![A, B, C] := by
  let cc (O X : Point) := {Z : Point | O ≠ X ∧ dist Z O = dist X O}
  have eq (O X : Point) : cc O X = cir O X O := by
    unfold cc cir
    rw [ne_comm]
  change step (cc A C) (cc C A) ∅ fun U =>
    step (cc A C) (cc C A) {U} fun V =>
    step (cc A B) (cc B A) ∅ fun R =>
    step (cc A B) (cc B A) {R} fun S =>
    step (ln U V) (ln R S) ∅ fun O =>
    A ≠ C ∧ step (ln U V) (cc O A) {Z | ¬ line[ℝ, A, C].SOppSide B Z} fun M =>
    A ≠ C ∧ step (ln A C) (cc A B) {Z | ¬ SameRay ℝ (C - A) (Z - A)} fun P =>
    A ≠ C ∧ step (ln A C) (cir A B C) {Z | ¬ SameRay ℝ (C - A) (Z - A)} fun Q =>
    if P = Q then Solves K A B C M else
    A ≠ C ∧ step (ln A C) (cir A P Q) {Z | ¬ SameRay ℝ (C - A) (Z - A)} fun X =>
    M ≠ X ∧ step (cir M C X) (cir X C M) {Z | ¬ line[ℝ, M, X].SOppSide C Z} fun Y =>
    step (ln X Y) (ln A M) ∅ fun F =>
    O ≠ M ∧ step (cc O A) (cir M A F) {Z | ¬ line[ℝ, O, M].SSameSide B Z} (Solves K A B C)
  simp only [eq]
  refine bisect_step hca.symm _ ?_
  intro U V huv hl
  refine bisect_step hab _ ?_
  intro R S hrs hm
  have tail := after_center ha hb hc hab hbc hca.symm huv hl
  rw [mem_sphere] at ha hb hc
  refine center_step hbc hca.symm hab (ha.trans hc.symm) (ha.trans hb.symm) huv hl hrs hm _ ?_
  simpa only [and_iff_right hca.symm] using tail

end Imo1962P5
