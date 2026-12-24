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
# International Mathematical Olympiad 1961, Problem 5

Construct a triangle ABC with AC = b, AB = c and ∠AMB = ω, where M is
the midpoint of BC and ω is acute. Show that a solution exists precisely
when b tan(ω/2) ≤ c < b, and characterize equality in the lower bound.

Place A at the origin and C on the positive horizontal axis. Use b as the
unit. To obtain cos ω and sin ω, copy the given angle onto the horizontal
axis, mark a unit length on the other ray and project its endpoint onto
both axes. The construction never needs a segment of length ω in radians.
-/

namespace Imo1961P5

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

def Solves (b c ω : ℝ) (A B C : Point) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A C = b ∧ dist A B = c ∧
    ∠ A (midpoint ℝ B C) B = ω

/-- Coordinates of B in units of b, given c/b, cos ω and sin ω. -/
determine vertex : Recipe (Fin 3) × Recipe (Fin 3) :=
  -- With A = (0,0), C = (1,0) and B = (x,y) above AC, the dot product
  -- of 2MA and 2MB is 1-u² and their absolute determinant is 2y.
  -- Thus tan ω determines y, and the circle about A determines x.
  let u := Recipe.input (0 : Fin 3)
  let y := (1 - u * u) * Recipe.input (2 : Fin 3) / (2 * Recipe.input (1 : Fin 3))
  (Recipe.sqrt (u * u - y * y), y)

determine equalityCase (A B C : Point) : Prop := ∠ B A C = π / 2

problem imo1961_p5 (b c ω : ℝ) (_hb : 0 < b) (_hc : 0 < c) (_hω : 0 < ω) (_hω' : ω < π / 2) :
    let data := ![c / b, Real.cos ω, Real.sin ω]
    let feasible := b * Real.tan (ω / 2) ≤ c ∧ c < b
    ((∃ A B C, Solves b c ω A B C) ↔ feasible) ∧
    (feasible → ∃ x y, vertex.1.run data = some x ∧ vertex.2.run data = some y ∧
      Solves b c ω 0 !₂[b * x, b * y] !₂[b, 0]) ∧
    (∀ A B C, Solves b c ω A B C →
      (b * Real.tan (ω / 2) = c ↔ equalityCase A B C)) := by
  sorry

end Imo1961P5
