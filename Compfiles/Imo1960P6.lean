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
# International Mathematical Olympiad 1960, Problem 6

A right circular cone contains an inscribed sphere tangent to its base.
A cylinder circumscribes the sphere with one base in the cone's base plane.
Show that their volumes V₁ and V₂ cannot be equal, find the smallest k
with V₁ = k V₂, and construct the cone's vertex angle in the minimizing case.

The construction starts from a unit segment independent of the cone.
It returns three points, with the vertex of the angle listed second.
-/

namespace Imo1960P6

open Affine InnerProductGeometry
open scoped Real

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Only previously marked points may be used. A circle is specified
by its center and a point on its circumference. -/
inductive Curve (n : ℕ) where
  | line (a b : Fin n)
  | circle (center through : Fin n)

def Curve.locus {n : ℕ} (p : Fin n → Point) : Curve n → Set Point
  | .line a b => {X | p a ≠ p b ∧ X ∈ line[ℝ, p a, p b]}
  | .circle a b => {X | p a ≠ p b ∧ dist X (p a) = dist (p b) (p a)}

/-- Starting with n marked points, return three or append a new point at index n.
The move `meet` accepts any intersection. `other` excludes one known point. -/
inductive Recipe : ℕ → Type where
  | done {n} (i j k : Fin n) : Recipe n
  | meet {n} (a b : Curve n) (next : Recipe (n + 1)) : Recipe n
  | other {n} (a b : Curve n) (skip : Fin n) (next : Recipe (n + 1)) : Recipe n

/-- Every allowed choice must let us finish, and there must be at least one. -/
def step (a b skip : Set Point) (k : Point → Prop) : Prop :=
  let S := (a ∩ b) \ skip
  a ≠ b ∧ S.Nonempty ∧ ∀ X ∈ S, k X

/-- The returned points must satisfy the goal for every possible execution. -/
def Recipe.Wins {n : ℕ} (goal : Point → Point → Point → Prop) :
    Recipe n → (Fin n → Point) → Prop
  | .done i j k, p => goal (p i) (p j) (p k)
  | .meet a b next, p => step (a.locus p) (b.locus p) ∅ fun X => next.Wins goal (Fin.snoc p X)
  | .other a b i next, p =>
    step (a.locus p) (b.locus p) {p i} fun X => next.Wins goal (Fin.snoc p X)

/-- In an axial section, place the base center at (0,0), the apex at (0,h)
and the sphere center at (0,r). Its distance to the slant line hx + Ry = Rh
must be r. The circumscribed cylinder has radius r and height 2r. -/
structure Cone where
  R : ℝ
  h : ℝ
  r : ℝ
  base_pos : 0 < R
  radius_pos : 0 < r
  inside : r < h
  tangent : R * (h - r) = r * √(h ^ 2 + R ^ 2)

noncomputable def Cone.V₁ (c : Cone) := π * c.R ^ 2 * c.h / 3
noncomputable def Cone.V₂ (c : Cone) := π * c.r ^ 2 * (2 * c.r)

/-- Directions from the apex to the endpoints of a base diameter. -/
noncomputable def Cone.apexAngle (c : Cone) :=
  angle (!₂[-c.R, -c.h] : Point) !₂[c.R, -c.h]

noncomputable determine minimumRatio : ℝ := 4 / 3

open Curve Recipe in
determine rays : Recipe 2 :=
  -- Extend the unit segment (-1,0), (0,0) along its line.
  other (line 0 1) (circle 1 0) 0 <|  -- 2 at x = 1
  other (line 0 1) (circle 2 1) 1 <|  -- 3 at x = 2
  other (line 0 1) (circle 0 1) 1 <|  -- 4 at x = -2
  -- Either intersection makes a triangle of side lengths 3, 3, 2.
  meet (circle 0 3) (circle 2 4) <|
  done 0 5 2

snip begin

lemma dimensions (c : Cone) : c.R ^ 2 * (c.h - 2 * c.r) = c.r ^ 2 * c.h := by
  have h := congrArg (fun x : ℝ => x ^ 2) c.tangent
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h
  apply mul_left_cancel₀ (c.radius_pos.trans c.inside).ne'
  linear_combination h

lemma gap (c : Cone) :
    (c.h - 2 * c.r) * (c.V₁ - minimumRatio * c.V₂) =
      π * c.r ^ 2 * (c.h - 4 * c.r) ^ 2 / 3 := by
  unfold Cone.V₁ Cone.V₂ minimumRatio
  linear_combination π * c.h / 3 * dimensions c

lemma lower (c : Cone) : minimumRatio * c.V₂ ≤ c.V₁ := by
  have hr := c.radius_pos
  have hh := hr.trans c.inside
  have hd : 0 < c.h - 2 * c.r := by
    apply pos_of_mul_pos_right _ (sq_nonneg c.R)
    rw [dimensions]
    positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hd
  rw [gap]
  positivity

lemma optimal (c : Cone) (hc : c.V₁ = minimumRatio * c.V₂) :
    c.h = 4 * c.r ∧ c.R = √2 * c.r := by
  have hr := c.radius_pos
  have hg := gap c
  rw [hc, sub_self, mul_zero, eq_comm, div_eq_zero_iff] at hg
  have hh : c.h = 4 * c.r := by
    simpa [Real.pi_ne_zero, hr.ne', sub_eq_zero] using hg
  refine ⟨hh, (sq_eq_sq₀ c.base_pos.le (by positivity)).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h := dimensions c
  rw [hh] at h
  apply mul_left_cancel₀ hr.ne'
  linear_combination h / 2

def L (A B : Point) : Set Point := {X | A ≠ B ∧ X ∈ line[ℝ, A, B]}
def K (A B : Point) : Set Point := {X | A ≠ B ∧ dist X A = dist B A}

lemma kmem {A B X : Point} (h : A ≠ B) :
    X ∈ K A B ↔ (X 0 - A 0)^2 + (X 1 - A 1)^2 =
      (B 0 - A 0)^2 + (B 1 - A 1)^2 := by
  change A ≠ B ∧ _ ↔ _
  rw [and_iff_right h, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

noncomputable def axis (x : ℝ) : Point := !₂[x, 0]

lemma on_axis {a b : ℝ} (h : a ≠ b) :
    L (axis a) (axis b) = {X | X 1 = 0} := by
  have hn : axis a ≠ axis b := fun e => h (congrArg (fun x : Point => x 0) e)
  ext X
  simp only [L, Set.mem_ofPred_eq, and_iff_right hn, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module, axis]
  · intro hx
    refine ⟨(X 0 - a) / (b - a), ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, axis, hx]
    field_simp
    ring

/-- The other point on the axis is the reflection of b across a. -/
lemma extend {a b : ℝ} (h : a ≠ b) (f : Point → Prop) (hf : f (axis (2 * a - b))) :
    step {X | X 1 = 0} (K (axis a) (axis b)) {axis b} f := by
  have hn : axis a ≠ axis b := fun e => h (congrArg (fun x : Point => x 0) e)
  refine ⟨?_, ⟨axis (2 * a - b), ⟨rfl, ?_⟩, ?_⟩, ?_⟩
  · intro e
    have ha : axis a ∈ K (axis a) (axis b) := e ▸ (show axis a ∈ {X : Point | X 1 = 0} from rfl)
    exact hn.symm (dist_eq_zero.mp (ha.2.symm.trans (dist_self _)))
  · rw [kmem hn]
    simp [axis]
    ring
  · intro e
    have he : 2 * a - b = b := congrArg (fun x : Point => x 0) (show axis _ = axis b from e)
    exact h (by linarith)
  rintro X ⟨⟨hx, he⟩, hne⟩
  change X 1 = 0 at hx
  rw [kmem hn] at he
  simp [axis, hx, sq_eq_sq_iff_eq_or_eq_neg] at he
  have eq (x : ℝ) (h₀ : X 0 = x) : X = axis x := by
    ext i
    fin_cases i
    · exact h₀
    · exact hx
  rcases he with he | he
  · exact (hne (eq _ (by linarith))).elim
  · exact (eq _ (show X 0 = 2 * a - b by linarith)).symm ▸ hf

def Correct (A T B : Point) : Prop :=
  A ≠ T ∧ B ≠ T ∧ ∀ c : Cone, c.V₁ = minimumRatio * c.V₂ →
    angle (A - T) (B - T) = c.apexAngle

/-- Both intersections have abscissa 0 and squared height 8. -/
lemma finish :
    step (K (axis (-1)) (axis 2)) (K (axis 1) (axis (-2))) ∅
      (fun T => Correct (axis (-1)) T (axis 1)) := by
  have ne (x y : ℝ) (h : x ≠ y) : axis x ≠ axis y :=
    fun e => h (congrArg (fun p : Point => p 0) e)
  have ha := ne (-1) 2 (by norm_num)
  have hb := ne 1 (-2) (by norm_num)
  refine ⟨?_, ⟨!₂[0, √8], ⟨(kmem ha).mpr ?_, (kmem hb).mpr ?_⟩, by simp⟩, ?_⟩
  · intro e
    have h : axis 2 ∈ K (axis 1) (axis (-2)) :=
      e ▸ (show axis 2 ∈ K (axis (-1)) (axis 2) from ⟨ha, rfl⟩)
    rw [kmem hb] at h
    norm_num [axis] at h
  · norm_num [axis]
  · norm_num [axis]
  rintro T ⟨⟨h₁, h₂⟩, -⟩
  rw [kmem ha] at h₁
  rw [kmem hb] at h₂
  norm_num [axis] at h₁ h₂
  have hx : T 0 = 0 := by linarith
  rw [hx] at h₁
  have hy : T 1 ^ 2 = 8 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [← e] at hx
    norm_num [axis] at hx
  · intro e
    rw [← e] at hx
    norm_num [axis] at hx
  intro c hc
  obtain ⟨hh, hR⟩ := optimal c hc
  have hu : (!₂[-c.R, -c.h] : Point) = c.r • (!₂[-√2, -4] : Point) := by
    ext i
    fin_cases i <;> simp [hh, hR] <;> ring
  have hv : (!₂[c.R, -c.h] : Point) = c.r • (!₂[√2, -4] : Point) := by
    ext i
    fin_cases i <;> simp [hh, hR] <;> ring
  rw [Cone.apexAngle, hu, hv, angle_smul_smul c.radius_pos.ne']
  have norm (x : Point) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [angle, angle, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    norm, norm, norm, norm]
  norm_num [axis, hx, hy]

lemma construct : rays.Wins Correct ![axis (-1), axis 0] := by
  change step (L (axis (-1)) (axis 0)) (K (axis 0) (axis (-1))) {axis (-1)} fun X =>
    step (L (axis (-1)) (axis 0)) (K X (axis 0)) {axis 0} fun Y =>
    step (L (axis (-1)) (axis 0)) (K (axis (-1)) (axis 0)) {axis 0} fun Z =>
    step (K (axis (-1)) Y) (K X Z) ∅ (fun T => Correct (axis (-1)) T X)
  rw [on_axis (by norm_num : (-1 : ℝ) ≠ 0)]
  apply extend (by norm_num)
  norm_num
  apply extend (by norm_num)
  norm_num
  apply extend (by norm_num)
  norm_num
  exact finish

snip end

problem imo1960_p6 :
    (∀ c : Cone, c.V₁ ≠ c.V₂) ∧
    IsLeast {k : ℝ | ∃ c : Cone, c.V₁ = k * c.V₂} minimumRatio ∧
    rays.Wins (fun A T B => A ≠ T ∧ B ≠ T ∧
      ∀ c : Cone, c.V₁ = minimumRatio * c.V₂ → angle (A - T) (B - T) = c.apexAngle)
      ![!₂[-1, 0], !₂[0, 0]] := by
  have pos (c : Cone) : 0 < c.V₂ := by
    have := c.radius_pos
    unfold Cone.V₂
    positivity
  refine ⟨fun c => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h := lower c
    unfold minimumRatio at h
    linarith [pos c]
  · let c : Cone := ⟨√2, 4, 1, by positivity, by norm_num, by norm_num, by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      norm_num⟩
    exact ⟨c, by norm_num [Cone.V₁, Cone.V₂, c, minimumRatio]; ring⟩
  · rintro k ⟨c, hc⟩
    exact (mul_le_mul_iff_left₀ (pos c)).mp (hc ▸ lower c)
  · exact construct

end Imo1960P6
