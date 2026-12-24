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

To construct the angle, draw two rays from a common origin through the
points specified by the recipes. Any unit segment works. The angle is
unchanged by scaling, so `Recipe Empty` needs no input from a particular cone.
-/

namespace Imo1960P6

open InnerProductGeometry
open scoped Real

/-- A finite straightedge-and-compass construction of a signed length.
The labels in `ι` name the given lengths. A fixed recipe must work across
all admissible inputs.

With a unit segment, we can add and subtract by copying lengths along a line.
Similar triangles give products and quotients. For x > 0, split a diameter
into lengths 1 and x. The perpendicular from the split to the semicircle
has length √x.
`ifLe` allows a case split by comparing two constructed positions on a line.

Conversely, intersecting lines and circles in the plane requires only
linear and quadratic equations. We use this classical correspondence
without formalizing it here. See Chapter 11, Theorems 32–33 of
[Koch’s notes](https://pages.uoregon.edu/koch/Galois.pdf#page=89). -/
inductive Recipe (ι : Type) where
  | input (i : ι)
  | nat (n : ℕ)
  | add (a b : Recipe ι)
  | sub (a b : Recipe ι)
  | mul (a b : Recipe ι)
  | div (a b : Recipe ι)
  | sqrt (a : Recipe ι)
  | ifLe (a b yes no : Recipe ι)

instance {ι : Type} (n : ℕ) : OfNat (Recipe ι) n := ⟨.nat n⟩
instance {ι : Type} : Add (Recipe ι) := ⟨.add⟩
instance {ι : Type} : Sub (Recipe ι) := ⟨.sub⟩
instance {ι : Type} : Mul (Recipe ι) := ⟨.mul⟩
instance {ι : Type} : Div (Recipe ι) := ⟨.div⟩

/-- Failed steps invalidate the recipe. Only the selected branch is run. -/
noncomputable def Recipe.run {ι : Type} (x : ι → ℝ) : Recipe ι → Option ℝ
  | .input i => some (x i)
  | .nat n => some n
  | .add a b => return (← a.run x) + (← b.run x)
  | .sub a b => return (← a.run x) - (← b.run x)
  | .mul a b => return (← a.run x) * (← b.run x)
  | .div a b => do
    let u ← a.run x
    let v ← b.run x
    if v = 0 then none else some (u / v)
  | .sqrt a => do
    let u ← a.run x
    if 0 ≤ u then some (√u) else none
  | .ifLe a b yes no => do
    if (← a.run x) ≤ (← b.run x) then yes.run x else no.run x

abbrev Point := EuclideanSpace ℝ (Fin 2)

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

/-- Two rays specified by nonzero direction vectors. -/
determine rays : Fin 2 → Fin 2 → Recipe Empty :=
  ![![0 - Recipe.sqrt 2, 0 - 4], ![Recipe.sqrt 2, 0 - 4]]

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

snip end

problem imo1960_p6 :
    (∀ c : Cone, c.V₁ ≠ c.V₂) ∧
    IsLeast {k : ℝ | ∃ c : Cone, c.V₁ = k * c.V₂} minimumRatio ∧
    ∃ u v : Point, u ≠ 0 ∧ v ≠ 0 ∧
      (∀ i j, (rays i j).run Empty.elim = some (![u, v] i j)) ∧
      ∀ c : Cone, c.V₁ = minimumRatio * c.V₂ → angle u v = c.apexAngle := by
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
  · let u : Point := !₂[-√2, -4]
    let v : Point := !₂[√2, -4]
    refine ⟨u, v, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg (fun x : Point => x 1) h
      norm_num [u] at this
    · intro h
      have := congrArg (fun x : Point => x 1) h
      norm_num [v] at this
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [rays, Recipe.run, u, v,
        OfNat.ofNat, HSub.hSub, Sub.sub]
    · intro c hc
      obtain ⟨hh, hR⟩ := optimal c hc
      have hu : (!₂[-c.R, -c.h] : Point) = c.r • u := by
        ext i
        fin_cases i <;> simp [u, hh, hR] <;> ring
      have hv : (!₂[c.R, -c.h] : Point) = c.r • v := by
        ext i
        fin_cases i <;> simp [v, hh, hR] <;> ring
      rw [Cone.apexAngle, hu, hv, angle_smul_smul c.radius_pos.ne']

end Imo1960P6
