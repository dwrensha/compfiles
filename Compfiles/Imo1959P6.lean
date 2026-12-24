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
# International Mathematical Olympiad 1959, Problem 6

Two planes P and Q meet in a line p. Given A in P and C in Q, both off p,
construct an isosceles trapezoid ABCD with AB parallel to CD, B in P and
D in Q, admitting an inscribed circle.

We allow the square. Some data admit no solution, so the construction must
succeed whenever a solution exists. Take A as the origin and use any two
distinct marks U, V on p to specify its direction.

For this spatial problem we assume we can project onto perpendicular axes
and transfer lengths between planes. This lets us construct the components
of AC and UV, do the arithmetic in one plane, then lay off the resulting
displacements from A in space.
-/

namespace Imo1959P6

open Affine EuclideanGeometry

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

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Tangency to the side itself, away from its endpoints. -/
def Touches (s : Sphere Point) (X Y : Point) : Prop :=
  ∃ T, Sbtw ℝ X T Y ∧ s.IsTangentAt T line[ℝ, X, Y]

/-- The diagonals cross, and their equal lengths exclude oblique parallelograms.
The sphere cuts the plane of the trapezoid in the inscribed circle. -/
def Solves (P Q : AffineSubspace ℝ Point) (A B C D : Point) : Prop :=
  B ∈ P ∧ D ∈ Q ∧ line[ℝ, A, B] ∥ line[ℝ, C, D] ∧
    (∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) ∧
    dist A D = dist B C ∧ dist A C = dist B D ∧
    ∃ s : Sphere Point, 0 < s.radius ∧ s.center ∈ convexHull ℝ {A, B, C, D} ∧
      Touches s A B ∧ Touches s B C ∧ Touches s C D ∧ Touches s D A

/-- Components of AC and UV in an orthonormal frame. -/
inductive Input where
  | diagonal (i : Fin 3)
  | axis (i : Fin 3)

def inputs (A C U V : Point) : Input → ℝ
  | .diagonal i => (C - A) i
  | .axis i => (V - U) i

-- Displacements AB and AD.
determine vertices : (Fin 3 → Recipe Input) × (Fin 3 → Recipe Input) :=
  -- Draw the parallels to p through A and C. They lie in P and Q respectively
  -- and determine a single plane in which we can finish the construction.
  -- In that plane, project AC onto the unit direction e along the parallels.
  -- The signed projection d has magnitude equal to the mean base length and
  -- hence to the leg length. The horizontal offset t of a leg satisfies
  -- t² = d² - (AC² - d²). See https://eulersolve.org/imo/1959/6/.
  let w := fun i => Recipe.input (Input.diagonal i)
  let v := fun i => Recipe.input (Input.axis i)
  let dot := fun f g : Fin 3 → Recipe Input => f 0 * g 0 + f 1 * g 1 + f 2 * g 2
  let e := fun i => v i / Recipe.sqrt (dot v v)
  let d := dot w e
  let t := Recipe.sqrt (2 * d * d - dot w w)
  (fun i => (d + t) * e i, fun i => w i + (t - d) * e i)

problem imo1959_p6 (P Q : AffineSubspace ℝ Point) (U V A C : Point)
    (_hp : Module.finrank ℝ P.direction = 2) (_hq : Module.finrank ℝ Q.direction = 2)
    (_huv : U ≠ V) (_hit : P ⊓ Q = line[ℝ, U, V])
    (_ha : A ∈ P) (_hc : C ∈ Q) (_ha' : A ∉ Q) (_hc' : C ∉ P)
    (_possible : ∃ B D, Solves P Q A B C D) :
    ∃ B D : Point, (∀ i, (vertices.1 i).run (inputs A C U V) = some ((B - A) i)) ∧
      (∀ i, (vertices.2 i).run (inputs A C U V) = some ((D - A) i)) ∧
      Solves P Q A B C D := by
  sorry

end Imo1959P6
