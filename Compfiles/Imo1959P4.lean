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
# International Mathematical Olympiad 1959, Problem 4

Given a hypotenuse of length c, construct a right triangle in which the
median to the hypotenuse is the geometric mean of the legs.

We use straightedge-and-compass arithmetic in a frame along the given segment.
The segment itself can serve as the unit. The two output coordinates are
fractions of its length. Thus `Recipe Empty` needs no further inputs.
To place the vertex, mark its first coordinate along the hypotenuse line
and its second along the perpendicular through that mark.
-/

namespace Imo1959P4

open EuclideanGeometry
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

def Solves (A B C : Point) : Prop :=
  C ≠ A ∧ C ≠ B ∧ ∠ A C B = π / 2 ∧
    dist C (midpoint ℝ A B) = √(dist A C * dist B C)

determine vertex : Recipe Empty × Recipe Empty :=
  ((2 + Recipe.sqrt 3) / 4, 1 / 4)

snip begin

/- To draw this vertex, take the midpoint M of AB and draw the circle with
diameter AB. Let T be its top point on the perpendicular bisector of AB.
Draw the circle with center T through M. Its right-hand intersection C with
the first circle makes MTC equilateral, giving the coordinates above. -/
lemma dist_sq (a b x y : ℝ) :
    dist (!₂[a, b] : Point) !₂[x, y] ^ 2 = (a - x)^2 + (b - y)^2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one]

snip end

problem imo1959_p4 (c : ℝ) (hc : 0 < c) :
    ∃ x y : ℝ, vertex.1.run Empty.elim = some x ∧ vertex.2.run Empty.elim = some y ∧
      Solves !₂[0, 0] !₂[c, 0] !₂[c * x, c * y] := by
  refine ⟨(2 + √3) / 4, 1 / 4, ?_, ?_, ?_⟩
  · change Recipe.run Empty.elim (.div (.add (.nat 2) (.sqrt (.nat 3))) (.nat 4)) = _
    norm_num [Recipe.run]
  · change Recipe.run Empty.elim (.div (.nat 1) (.nat 4)) = _
    norm_num [Recipe.run]
  let A : Point := !₂[0, 0]
  let B : Point := !₂[c, 0]
  let C : Point := !₂[c * ((2 + √3) / 4), c * (1 / 4)]
  change Solves A B C
  have hs : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : dist A C ^ 2 = c^2 * (2 + √3) / 4 := by
    unfold A C
    rw [dist_sq]
    linear_combination c^2 / 16 * hs
  have hb : dist B C ^ 2 = c^2 * (2 - √3) / 4 := by
    unfold B C
    rw [dist_sq]
    linear_combination c^2 / 16 * hs
  have hp : dist A C * dist B C = c^2 / 4 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, ha, hb]
    linear_combination -c^4 / 16 * hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, dist_self, zero_mul] at hp
    exact (by positivity : 0 < c^2 / 4).ne hp
  · intro h
    rw [h, dist_self, mul_zero] at hp
    exact (by positivity : 0 < c^2 / 4).ne hp
  · apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).mp
    rw [← sq, ← sq, ← sq, ha, hb, dist_sq]
    ring
  · rw [hp]
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    have hm : midpoint ℝ A B = !₂[c / 2, 0] := by
      ext i
      fin_cases i <;> simp [A, B, midpoint_eq_smul_add, invOf_eq_inv]
      ring
    rw [Real.sq_sqrt (by positivity), hm, dist_sq]
    linear_combination c^2 / 16 * hs

end Imo1959P4
