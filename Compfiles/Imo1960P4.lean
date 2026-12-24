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
# International Mathematical Olympiad 1960, Problem 4

Construct a triangle ABC given the lengths of its altitudes from A and B
and its median from A. The construction must work for every realizable
triple of positive lengths. With the first altitude as unit, the other two
given segments represent hb/ha and ma/ha. Plot the three output points
using that same unit.
-/

namespace Imo1960P4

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

def Solves (ha hb ma : ℝ) (A B C : Point) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧
    Metric.infDist A (line[ℝ, B, C] : Set Point) = ha ∧
    Metric.infDist B (line[ℝ, A, C] : Set Point) = hb ∧
    dist A (midpoint ℝ B C) = ma

/-- One pair of coordinates for each of A, B and C. Inputs are hb/ha and ma/ha. -/
determine vertices : Fin 3 → Fin 2 → Recipe (Fin 2) :=
  -- Put A at (0,1) and the midpoint of BC at (-t,0). Write s for half of BC.
  -- Computing the area using BC and AC gives s² = k² ((s-t)² + 1).
  -- Rationalizing the smaller positive root also covers k = 1.
  let k := Recipe.input (0 : Fin 2) / 2
  let m := Recipe.input (1 : Fin 2)
  let t := Recipe.sqrt (m * m - 1)
  let s := k * m * m / (k * t + Recipe.sqrt (m * m - k * k))
  ![![0, 1], ![0 - t - s, 0], ![s - t, 0]]

problem imo1960_p4 (ha hb ma : ℝ) (_ha_pos : 0 < ha) (_hb_pos : 0 < hb) (_ma_pos : 0 < ma)
    (_possible : ∃ A B C, Solves ha hb ma A B C) :
    ∃ T : Fin 3 → Point,
      (∀ i j, (vertices i j).run ![hb / ha, ma / ha] = some (T i j / ha)) ∧
      Solves ha hb ma (T 0) (T 1) (T 2) := by
  sorry

end Imo1960P4
