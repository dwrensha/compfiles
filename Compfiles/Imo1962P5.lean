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

Recover the center O of K by intersecting the perpendicular bisectors of
AB and BC. Use O as the origin and the radius as unit. For example, take
OA as the positive horizontal axis. Perpendicular projections give the
input coordinates of A, B and C in this frame.
-/

namespace Imo1962P5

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

abbrev Point := EuclideanSpace ℝ (Fin 2)

def Touches (s : Sphere Point) (X Y : Point) : Prop :=
  ∃ T, Sbtw ℝ X T Y ∧ s.IsTangentAt T line[ℝ, X, Y]

/-- Crossing diagonals specify the vertex order on the circle. -/
def Solves (K : Sphere Point) (A B C D : Point) : Prop :=
  D ∈ K ∧ D ≠ A ∧ D ≠ B ∧ D ≠ C ∧ (∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) ∧
    ∃ s : Sphere Point, 0 < s.radius ∧ s.center ∈ convexHull ℝ {A, B, C, D} ∧
      Touches s A B ∧ Touches s B C ∧ Touches s C D ∧ Touches s D A

abbrev Input := Fin 3 × Fin 2

noncomputable def coords (K : Sphere Point) (X : Point) (i : Fin 2) : ℝ :=
  (X i - K.center i) / K.radius

snip begin

-- Following https://eulersolve.org/imo/1962/5/, start at the midpoint M of
-- the arc AC opposite B. Use a signed chord MD to select the correct subarc.
abbrev Vec := Fin 2 → Recipe Input

def length (u : Vec) : Recipe Input := .sqrt (u 0 * u 0 + u 1 * u 1)

snip end

determine vertex : Fin 2 → Recipe Input :=
  let a : Vec := fun i => .input (0, i)
  let b : Vec := fun i => .input (1, i)
  let c : Vec := fun i => .input (2, i)
  let e := fun i => (c i - a i) / length (c - a)
  let n : Vec := ![0 - e 1, e 0]
  let side := n 0 * (b 0 - a 0) + n 1 * (b 1 - a 1)
  let m : Vec := fun i => .ifLe side 0 (n i) (0 - n i)
  let d := length (m - a) * (length (b - a) - length (b - c)) / length (c - a)
  fun i => (1 - d * d / 2) * m i + d * Recipe.sqrt (1 - d * d / 4) * e i

problem imo1962_p5 (K : Sphere Point) (A B C : Point)
    (_ha : A ∈ K) (_hb : B ∈ K) (_hc : C ∈ K)
    (_hab : A ≠ B) (_hbc : B ≠ C) (_hca : C ≠ A) :
    let data := fun p : Input => coords K (![A, B, C] p.1) p.2
    ∃ D, (∀ i, (vertex i).run data = some (coords K D i)) ∧ Solves K A B C D := by
  sorry

end Imo1962P5
