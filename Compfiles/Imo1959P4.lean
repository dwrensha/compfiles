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

Place the endpoints at (-r, 0) and (r, 0), where r is half the given length.
The construction can use only the two endpoints.
-/

namespace Imo1959P4

open Affine EuclideanGeometry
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

/-- Starting with n marked points, return one or append a new point at index n.
The move `meet` accepts any intersection. `other` excludes one known point. -/
inductive Recipe : ℕ → Type where
  | done {n} (i : Fin n) : Recipe n
  | meet {n} (a b : Curve n) (next : Recipe (n + 1)) : Recipe n
  | other {n} (a b : Curve n) (skip : Fin n) (next : Recipe (n + 1)) : Recipe n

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

def Solves (A B C : Point) : Prop :=
  C ≠ A ∧ C ≠ B ∧ ∠ A C B = π / 2 ∧
    dist C (midpoint ℝ A B) = √(dist A C * dist B C)

open Curve Recipe in
determine vertex : Recipe 2 :=
  -- The endpoints have indices 0 and 1. Each step adds one new point.
  meet  (circle 0 1) (circle 1 0) <|     -- 2 = U
  other (circle 0 1) (circle 1 0) 2 <|   -- 3 = V
  meet  (line 0 1) (line 2 3) <|         -- 4 = M
  meet  (line 2 3) (circle 4 0) <|       -- 5 = T
  meet  (circle 4 0) (circle 5 4) <|     -- 6 = C
  done 6

snip begin

def L (A B : Point) : Set Point := {X | A ≠ B ∧ X ∈ line[ℝ, A, B]}
def K (A B : Point) : Set Point := {X | A ≠ B ∧ dist X A = dist B A}

lemma kmem {A B X : Point} (h : A ≠ B) :
    X ∈ K A B ↔ (X 0 - A 0)^2 + (X 1 - A 1)^2 =
      (B 0 - A 0)^2 + (B 1 - A 1)^2 := by
  change A ≠ B ∧ _ ↔ _
  rw [and_iff_right h, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma circles_ne {A B : Point} (h : A ≠ B) : K A B ≠ K B A := by
  intro e
  have ha : A ∈ K A B := e.symm ▸ (show A ∈ K B A from ⟨h.symm, rfl⟩)
  exact h.symm (dist_eq_zero.mp (ha.2.symm.trans (dist_self _)))

lemma vertical {U V : Point} (hu : U 0 = 0) (hv : V 0 = 0) (hne : U ≠ V) :
    L U V = {X | X 0 = 0} := by
  have hn : V 1 - U 1 ≠ 0 := by
    intro e
    apply hne
    ext i
    fin_cases i
    · exact hu.trans hv.symm
    · exact (sub_eq_zero.mp e).symm
  ext X
  simp only [L, Set.mem_ofPred_eq, and_iff_right hne, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply_module, hu, hv]
  · intro hx
    refine ⟨(X 1 - U 1) / (V 1 - U 1), ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module, hu, hv, hx]
    field_simp
    ring

snip end

problem imo1959_p4 (r : ℝ) (hr : 0 < r) :
    vertex.Wins (Solves !₂[-r, 0] !₂[r, 0]) ![!₂[-r, 0], !₂[r, 0]] := by
  let A : Point := !₂[-r, 0]
  let B : Point := !₂[r, 0]
  change step (K A B) (K B A) ∅ fun U =>
    step (K A B) (K B A) {U} fun V =>
    step (L A B) (L U V) ∅ fun M =>
    step (L U V) (K M A) ∅ fun T =>
    step (K M A) (K T M) ∅ (Solves A B)
  have hab : A ≠ B := by
    intro e
    have h : -r = r := congrArg (fun x : Point => x 0) e
    linarith
  have ha : (0 : Point) ≠ A := by
    intro e
    have h : (0 : ℝ) = -r := congrArg (fun x : Point => x 0) e
    linarith
  have hs : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  -- The two equal circles meet on the vertical axis.
  have pair (X : Point) : X ∈ K A B ∩ K B A ↔ X 0 = 0 ∧ X 1 ^ 2 = 3 * r ^ 2 := by
    rw [Set.mem_inter_iff, kmem hab, kmem hab.symm]
    simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨e, f⟩
      have h : X 0 = 0 := by
        apply mul_left_cancel₀ hr.ne'
        linear_combination (e - f) / 4
      rw [h] at e
      exact ⟨h, by linarith⟩
    · rintro ⟨h, g⟩
      rw [h]
      constructor <;> linarith
  refine ⟨circles_ne hab, ⟨!₂[0, r * √3], (pair _).mpr ⟨rfl, ?_⟩, by simp⟩, ?_⟩
  · change (r * √3)^2 = _
    rw [mul_pow, hs, mul_comm]
  rintro U ⟨hu, -⟩
  obtain ⟨hu, eu⟩ := (pair U).mp hu
  refine ⟨circles_ne hab, ⟨-U, (pair _).mpr ?_, ?_⟩, ?_⟩
  · simp [hu, eu]
  · intro e
    have h : -(U 1) = U 1 := congrArg (fun x : Point => x 1) (show -U = U from e)
    rw [show U 1 = 0 by linarith] at eu
    nlinarith
  rintro V ⟨hv, hvu⟩
  rw [vertical hu ((pair V).mp hv).1 (Ne.symm (show V ≠ U from hvu))]
  -- Intersect this perpendicular bisector with the horizontal axis.
  have ma : A ∈ L A B := ⟨hab, left_mem_affineSpan_pair _ _ _⟩
  have mm : midpoint ℝ A B = 0 := by
    ext i
    fin_cases i <;> simp [midpoint_eq_smul_add, A, B]
  have hm : (0 : Point) ∈ L A B := ⟨hab, mm ▸ (wbtw_midpoint ℝ A B).mem_affineSpan⟩
  refine ⟨?_, ⟨0, ⟨hm, rfl⟩, by simp⟩, ?_⟩
  · intro e
    rw [e] at ma
    exact (neg_ne_zero.mpr hr.ne') (show -r = 0 from ma)
  rintro M ⟨⟨hm', hx⟩, -⟩
  have hy : M 1 = 0 := by
    obtain ⟨t, e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm'.2
    rw [← e]
    simp [AffineMap.lineMap_apply_module, A, B]
  have : M = 0 := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
  subst M
  -- Either endpoint T of the vertical diameter works.
  have k (X : Point) : X ∈ K 0 A ↔ X 0 ^ 2 + X 1 ^ 2 = r ^ 2 := by
    rw [kmem ha]
    simp [A]
  refine ⟨?_, ⟨!₂[0, r], ⟨rfl, (k _).mpr (by simp)⟩, by simp⟩, ?_⟩
  · intro e
    have h : (0 : Point) ∈ K 0 A := e ▸ (show (0 : Point) ∈ {X : Point | X 0 = 0} from rfl)
    exact (sq_pos_of_pos hr).ne (by simpa using (k _).mp h)
  rintro T ⟨⟨ht, ht'⟩, -⟩
  change T 0 = 0 at ht
  have et : T 1 ^ 2 = r ^ 2 := by simpa [ht] using (k T).mp ht'
  have tn : T ≠ 0 := by
    intro e
    simp [e] at et
    nlinarith
  -- The two circles through each other's centers construct an equilateral MTC.
  have kt : K 0 A = K 0 T := by
    ext X
    simp only [K, Set.mem_ofPred_eq, ht'.2, and_iff_right ha, and_iff_right tn.symm]
  refine ⟨kt ▸ circles_ne tn.symm, ⟨!₂[r * √3 / 2, T 1 / 2], ⟨(k _).mpr ?_, (kmem tn).mpr ?_⟩,
    by simp⟩, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination r^2 / 4 * hs + et / 4
  · simp [ht]
    linear_combination r^2 / 4 * hs - 3 / 4 * et
  rintro C ⟨⟨hc, hct⟩, -⟩
  have ec := (k C).mp hc
  have htC := (kmem tn).mp hct
  simp only [ht, PiLp.zero_apply] at htC
  have ey : C 1 = T 1 / 2 := by
    have h : T 1 ≠ 0 := by
      intro h
      rw [h] at et
      nlinarith
    apply mul_left_cancel₀ h
    linear_combination (ec - htC - et) / 2
  have ex : C 0 ^ 2 = 3 * r ^ 2 / 4 := by
    rw [ey] at ec
    linear_combination ec - et / 4
  -- Both possibilities for C have the required metric properties.
  have d (X Y : Point) : dist X Y ^ 2 = (X 0 - Y 0)^2 + (X 1 - Y 1)^2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have hp : dist A C * dist B C = r^2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, d, d]
    simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (2 * r ^ 2 + 2 * r * C 0) * (2 * r ^ 2 - 2 * r * C 0) := by
        congr 1 <;> linarith
      _ = _ := by linear_combination -4 * r ^ 2 * ex
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    rw [e, dist_self, zero_mul] at hp
    exact (sq_pos_of_pos hr).ne hp
  · intro e
    rw [e, dist_self, mul_zero] at hp
    exact (sq_pos_of_pos hr).ne hp
  · apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).mp
    rw [← sq, ← sq, ← sq, d, d, d]
    simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · rw [mm, hp]
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [d, Real.sq_sqrt (sq_nonneg _)]
    simpa using ec

end Imo1959P4
