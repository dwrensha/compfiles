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

The inputs are the coordinates of both triangles in an orthonormal frame.
For example, take A₀ as origin and A₀B₀ as the horizontal unit segment.
Project the vertices onto the axes and plot the outputs in the same frame.
The area comparison ranges over all admissible triangles.
-/

namespace Imo1967P4

open Affine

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
abbrev Tri := Triangle ℝ Point

def Admissible (T₀ T₁ T : Tri) : Prop :=
  Similar T.points T₁.points ∧
    ∀ i : Fin 3, Wbtw ℝ (T.points (i + 1)) (T₀.points i) (T.points (i + 2))

/-- Triangle, vertex, coordinate. -/
abbrev Input := Fin 2 × Fin 3 × Fin 2

def inputs (T₀ T₁ : Tri) (p : Input) : ℝ :=
  (![T₀, T₁] p.1).points p.2.1 p.2.2

snip begin

-- Use the three exterior circle centers of https://eulersolve.org/imo/1967/4/.
-- Their common point P is the reflection of C₀ across the first two centers'
-- line. The three diameters starting at P end at the required vertices.
abbrev Vec := Fin 2 → Recipe Input

def dot (u v : Vec) := u 0 * v 0 + u 1 * v 1
def det (u v : Vec) := u 0 * v 1 - u 1 * v 0
def absVal (x : Recipe Input) : Recipe Input := .ifLe 0 x x (0 - x)

def center (i : Fin 3) : Vec :=
  let x := fun j k => Recipe.input ((0, j, k) : Input)
  let y := fun j k => Recipe.input ((1, j, k) : Input)
  let u := y (i + 1) - y i
  let v := y (i + 2) - y i
  let cot := dot u v / absVal (det u v)
  let b := x (i + 1)
  let c := x (i + 2)
  let w := c - b
  let sign : Recipe Input := .ifLe 0 (det w (x i - b)) 1 (0 - 1)
  let normal : Vec := ![w 1, 0 - w 0]
  fun k => (b k + c k + sign * cot * normal k) / 2

snip end

determine vertices : Fin 3 → Fin 2 → Recipe Input :=
  let c : Vec := fun k => .input (0, 2, k)
  let w := center 1 - center 0
  let t := dot (c - center 0) w / dot w w
  let p := fun k => 2 * (center 0 k + t * w k) - c k
  fun i k => 2 * center i k - p k

problem imo1967_p4 (T₀ T₁ : Tri) (_h₀ : T₀.AcuteAngled) (_h₁ : T₁.AcuteAngled) :
    ∃ T : Tri, (∀ i j, (vertices i j).run (inputs T₀ T₁) = some (T.points i j)) ∧
      Admissible T₀ T₁ T ∧
      ∀ U : Tri, Admissible T₀ T₁ U → U.volume ≤ T.volume ∧ (U.volume = T.volume → U = T) := by
  sorry

end Imo1967P4
