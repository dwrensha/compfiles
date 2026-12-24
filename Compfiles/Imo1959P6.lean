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
succeed whenever a solution exists. The two given points and any two
distinct marks U, V on p specify the data. In space we may draw a parallel
to a marked line and intersect it with a plane or a sphere. A line cuts
a sphere just as it cuts a circle in a plane containing its center.
-/

namespace Imo1959P6

open Affine EuclideanGeometry
open scoped RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- The plane through O normal to AB, the perpendicular bisector plane
of AB, or the sphere centered at O with radius AB. -/
inductive Surface (n : ℕ) where
  | normal (o a b : Fin n)
  | bisector (a b : Fin n)
  | sphere (o a b : Fin n)

def Surface.locus {n : ℕ} (p : Fin n → Point) : Surface n → Set Point
  | .normal o a b => {X | p a ≠ p b ∧ ⟪X - p o, p b - p a⟫ = 0}
  | .bisector a b => {X | p a ≠ p b ∧ dist X (p a) = dist X (p b)}
  | .sphere o a b => {X | p a ≠ p b ∧ dist X (p o) = dist (p a) (p b)}

/-- Draw the line through P parallel to UV and append an intersection
with a surface at index n. The optional index excludes a known point.
All references are to previously marked points. -/
inductive Recipe : ℕ → Type where
  | done {n} (i j : Fin n) : Recipe n
  | meet {n} (P U V : Fin n) (s : Surface n) (skip : Option (Fin n))
      (next : Recipe (n + 1)) : Recipe n

/-- Reject empty intersections and lines contained in a plane.
Every remaining choice must give a successful construction. -/
def Recipe.Wins {n : ℕ} (goal : Point → Point → Prop) :
    Recipe n → (Fin n → Point) → Prop
  | .done i j, p => goal (p i) (p j)
  | .meet i u v s skip next, p =>
    let L := {X | ∃ t : ℝ, X = p i + t • (p v - p u)}
    let S := {X ∈ L ∩ s.locus p | ∀ j ∈ skip, X ≠ p j}
    p u ≠ p v ∧ S.Finite ∧ S.Nonempty ∧ ∀ X ∈ S, next.Wins goal (Fin.snoc p X)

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

open Surface Recipe in
determine vertices : Recipe 4 :=
  -- 0 = A, 1 = C, 2 = U, 3 = V. The two bases must be parallel to UV.
  -- Project C onto the line of the first base. The projection length AH
  -- equals the mean base length and hence the leg length.
  -- See https://eulersolve.org/imo/1959/6/.
  meet 0 2 3 (normal 1 2 3) none <|       -- 4 = H
  meet 0 2 3 (sphere 1 0 4) none <|       -- 5 = B
  meet 1 2 3 (bisector 0 5) none <|       -- 6, midpoint of CD
  meet 1 2 3 (sphere 6 6 1) (some 1) <|   -- 7 = D, the reflection of C
  done 5 7

snip begin

open AffineSubspace

variable {P Q : AffineSubspace ℝ Point} {A B C D U V : Point}

/- Start from a feasible trapezoid and measure both bases in units of AB.
If CD has length t in those units, the projection of C onto AB has
coordinate (1 + t) / 2. Pitot's theorem gives the same length for BC.
Thus the sphere in the recipe cuts the first line at coordinates 1 and t.
The two resulting trapezoids are exchanged by reflection in the midpoint
of AC, so either choice works even when the roots coincide. -/

lemma pitot {s : Sphere Point} (a : Touches s A B) (b : Touches s B C)
    (c : Touches s C D) (d : Touches s D A) :
    dist A B + dist C D = dist B C + dist D A := by
  obtain ⟨W, hw, tw⟩ := a
  obtain ⟨X, hx, tx⟩ := b
  obtain ⟨Y, hy, ty⟩ := c
  obtain ⟨Z, hz, tz⟩ := d
  rw [← hw.wbtw.dist_add_dist, ← hx.wbtw.dist_add_dist,
    ← hy.wbtw.dist_add_dist, ← hz.wbtw.dist_add_dist,
    dist_comm W B, dist_comm X C, dist_comm Y D, dist_comm Z A]
  rw [tw.dist_eq_of_mem_of_mem tx (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _),
    tx.dist_eq_of_mem_of_mem ty (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _),
    ty.dist_eq_of_mem_of_mem tz (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _),
    tz.dist_eq_of_mem_of_mem tw (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _)]
  ring

noncomputable def turn (O : Point) : Point →ᵃ[ℝ] Point :=
  AffineMap.const ℝ Point O - AffineMap.id ℝ Point

lemma turnDist (O X Y : Point) : dist (turn O X) (turn O Y) = dist X Y := by
  change dist (O - X) (O - Y) = _
  rw [dist_eq_norm, show O - X - (O - Y) = Y - X by abel, ← dist_eq_norm, dist_comm]

lemma turnSbtw (O : Point) (h : Sbtw ℝ A B C) :
    Sbtw ℝ (turn O A) (turn O B) (turn O C) := by
  have hi : Function.Injective (turn O) := fun x y e => sub_right_inj.mp (show O - x = O - y from e)
  exact ⟨h.wbtw.map _, hi.ne h.ne_left, hi.ne h.ne_right⟩

lemma turnTouches (O : Point) {s : Sphere Point} (h : Touches s A B) :
    Touches ⟨turn O s.center, s.radius⟩ (turn O A) (turn O B) := by
  obtain ⟨T, ht, t⟩ := h
  refine ⟨_, turnSbtw O ht, ⟨?_, (turnSbtw O ht).wbtw.mem_affineSpan, affineSpan_le.mpr ?_⟩⟩
  · rw [mem_sphere]
    exact (turnDist _ _ _).trans (mem_sphere.mp t.mem_sphere)
  · have he (X : Point) (hx : X ∈ line[ℝ, A, B]) :
        turn O X ∈ (⟨turn O s.center, s.radius⟩ : Sphere Point).orthRadius (turn O T) := by
      rw [Sphere.mem_orthRadius_iff_inner_left]
      change ⟪O - X - (O - T), O - T - (O - s.center)⟫ = 0
      rw [show O - X - (O - T) = -(X - T) by abel,
        show O - T - (O - s.center) = -(T - s.center) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
      exact t.inner_left_eq_zero_of_mem hx
    rintro X (rfl | hX)
    · exact he A (left_mem_affineSpan_pair _ _ _)
    · rw [Set.mem_singleton_iff.mp hX]
      exact he B (right_mem_affineSpan_pair _ _ _)

/-- Reflect in the midpoint of AC and relabel the vertices starting at A. -/
lemma swapSolution (h : Solves P Q A B C D) (ha : A ∈ P) (hc : C ∈ Q) :
    Solves P Q A (A + C - D) C (A + C - B) := by
  obtain ⟨hb, hd, hpar, ⟨X, hx, hx'⟩, he, hf, s, hr, ho, ta, tb, tc, td'⟩ := h
  let f := turn (A + C)
  have fa : f A = C := by change A + C - A = C; abel
  have fc : f C = A := by change A + C - C = A; abel
  have pq := hpar.direction_eq
  have hp : (C - D) ∈ P.direction := by
    apply (direction_le (show line[ℝ, A, B] ≤ P from affineSpan_pair_le_of_mem_of_mem ha hb))
    rw [pq]
    exact vsub_mem_direction (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _)
  have hq : (A - B) ∈ Q.direction := by
    apply (direction_le (show line[ℝ, C, D] ≤ Q from affineSpan_pair_le_of_mem_of_mem hc hd))
    rw [← pq]
    exact vsub_mem_direction (left_mem_affineSpan_pair _ _ _) (right_mem_affineSpan_pair _ _ _)
  have pp : A + C - D ∈ P := by
    rw [show A + C - D = (C - D) +ᵥ A by rw [vadd_eq_add]; abel]
    exact vadd_mem_of_mem_direction hp ha
  have qq : A + C - B ∈ Q := by
    rw [show A + C - B = (A - B) +ᵥ C by rw [vadd_eq_add]; abel]
    exact vadd_mem_of_mem_direction hq hc
  refine ⟨pp, qq, ?_, ⟨f X, ?_, turnSbtw _ hx'.symm⟩, ?_, ?_,
    ⟨f s.center, s.radius⟩, hr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev, vectorSpan_pair_rev,
      vsub_eq_sub, vsub_eq_sub, show A + C - D - A = C - D by abel,
      show A + C - B - C = A - B by abel]
    simpa only [vectorSpan_pair, vsub_eq_sub] using
      (affineSpan_pair_parallel_iff_vectorSpan_eq.mp hpar).symm
  · simpa only [show turn (A + C) C = A from fc, show turn (A + C) A = C from fa] using
      turnSbtw (A + C) hx.symm
  · change dist A (f B) = dist (f D) C
    calc
      _ = dist (f C) (f B) := by rw [fc]
      _ = dist C B := turnDist _ _ _
      _ = dist D A := by rw [dist_comm C, ← he, dist_comm]
      _ = dist (f D) (f A) := (turnDist _ _ _).symm
      _ = _ := by rw [fa]
  · exact hf.trans ((dist_comm _ _).trans (turnDist _ _ _).symm)
  · have hmem := Set.mem_image_of_mem f ho
    rw [f.image_convexHull] at hmem
    simp only [Set.image_insert_eq, Set.image_singleton, fa, fc] at hmem
    convert hmem using 2
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change _ ↔ _ = C ∨ _ = A + C - B ∨ _ = A ∨ _ = A + C - D
    tauto
  · simpa only [show turn (A + C) C = A from fc] using! turnTouches (A + C) tc
  · simpa only [show turn (A + C) A = C from fa] using! turnTouches (A + C) td'
  · simpa only [show turn (A + C) A = C from fa] using! turnTouches (A + C) ta
  · simpa only [show turn (A + C) C = A from fc] using! turnTouches (A + C) tb

/-- The crossing of the diagonals forces DC and AB to point the same way. -/
lemma shape (h : Solves P Q A B C D) (ha : A ∈ P) (hc : C ∉ P) :
    A ≠ B ∧ ∃ t : ℝ, 0 < t ∧ C - D = t • (B - A) ∧
      dist B C = ((1 + t) / 2) * ‖B - A‖ ∧
      ⟪C - A, B - A⟫ = ((1 + t) / 2) * ‖B - A‖ ^ 2 := by
  obtain ⟨hb, _, hp, ⟨X, hx, hx'⟩, he, hf, s, _, _, ta, tb, tc, td'⟩ := h
  have hab : A ≠ B := ta.choose_spec.1.left_ne_right
  have hn : B - A ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [show line[ℝ, C, D] = line[ℝ, D, C] by rw [Set.pair_comm]] at hp
  obtain ⟨u, hu⟩ := affineSpan_pair_parallel_iff_exists_unit_smul'.mp hp
  rw [Units.smul_def, vsub_eq_sub, vsub_eq_sub] at hu
  let t := (u : ℝ)
  have hd : D = C - t • (B - A) := by rw [show t • (B - A) = C - D from hu]; abel
  have ht : 0 < t := by
    obtain ⟨r, _, er⟩ := hx.mem_image_Ioo
    obtain ⟨q, ⟨hq, hq'⟩, eq⟩ := hx'.mem_image_Ioo
    have e := er.trans eq.symm
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', hd] at e
    have e' : (r - q) • (C - A) = (1 - q * (1 + t)) • (B - A) := by
      linear_combination (norm := module) e
    have hrq : r = q := by
      by_contra! hne
      have hv : C - A ∈ P.direction := by
        apply (P.direction.smul_mem_iff (sub_ne_zero.mpr hne)).mp
        rw [e']
        exact P.direction.smul_mem _ (vsub_mem_direction hb ha)
      exact hc (by simpa using vadd_mem_of_mem_direction hv ha)
    rw [hrq, sub_self, zero_smul] at e'
    have := (smul_eq_zero.mp e'.symm).resolve_right hn
    nlinarith
  refine ⟨hab, t, ht, hu.symm, ?_, ?_⟩
  · have eq := pitot ta tb tc td'
    rw [dist_comm D, he, dist_comm A B, dist_eq_norm B A, dist_eq_norm C D,
      ← hu, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at eq
    linarith
  · have hd' : B - D = (1 + t) • (B - A) - (C - A) := by rw [hd]; module
    rw [dist_comm A, dist_eq_norm C A, dist_eq_norm B D, hd'] at hf
    have e := congrArg (fun x : ℝ => x^2) hf
    change ‖C - A‖^2 = ‖(1 + t) • (B - A) - (C - A)‖^2 at e
    rw [norm_sub_sq_real ((1 + t) • (B - A)), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm] at e
    apply mul_left_cancel₀ (by positivity : (1 + t) ≠ 0)
    linarith

/-- The common direction of the two bases belongs to both planes. -/
lemma axis (h : Solves P Q A B C D) (ha : A ∈ P) (hc : C ∈ Q)
    (hit : P ⊓ Q = line[ℝ, U, V]) (hne : A ≠ B) :
    ∃ u : ℝ, u ≠ 0 ∧ B - A = u • (V - U) := by
  have hu : U ∈ P ⊓ Q := hit.symm ▸ left_mem_affineSpan_pair ℝ U V
  have hv : B - A ∈ (P ⊓ Q).direction := by
    rw [direction_inf_of_mem_inf hu]
    refine ⟨vsub_mem_direction h.1 ha, ?_⟩
    apply (direction_le (show line[ℝ, C, D] ≤ Q from affineSpan_pair_le_of_mem_of_mem hc h.2.1))
    rw [← h.2.2.1.direction_eq]
    exact vsub_mem_direction (right_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _)
  rw [hit, direction_affineSpan, mem_vectorSpan_pair_rev] at hv
  obtain ⟨u, hu⟩ := hv
  exact ⟨u, fun hu' => hne.symm (sub_eq_zero.mp (by rw [← hu, hu', zero_smul])), hu.symm⟩

def parallelLine (A v : Point) : Set Point := {X | ∃ t : ℝ, X = A + t • v}

lemma scaleLine {u : ℝ} (hu : u ≠ 0) (X v : Point) :
    parallelLine X v = parallelLine X (u • v) := by
  ext Z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t / u, by rw [smul_smul, div_mul_cancel₀ _ hu]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * u, by rw [smul_smul]⟩

def reaches (S : Set Point) (k : Point → Prop) : Prop :=
  S.Finite ∧ S.Nonempty ∧ ∀ X ∈ S, k X

lemma onlyPoint {S : Set Point} {k : Point → Prop} (X : Point) (hx : X ∈ S)
    (uniq : ∀ Y ∈ S, Y = X) (hk : k X) : reaches S k :=
  ⟨(Set.finite_singleton X).subset fun Y hy => uniq Y hy, ⟨X, hx⟩, fun Y hy => (uniq Y hy).symm ▸ hk⟩

lemma bisectTest (X : Point) :
    dist X A = dist X B ↔ 2 * ⟪X - A, B - A⟫ = ‖B - A‖ ^ 2 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm X B,
    show X - B = (X - A) - (B - A) by abel, norm_sub_sq_real (X - A)]
  constructor <;> intro h <;> linarith

/-- The bisector fixes the midpoint of CD. The last sphere recovers D. -/
lemma finish (h : Solves P Q A B C D) (ha : A ∈ P) (hc : C ∈ Q)
    (hc' : C ∉ P) (hit : P ⊓ Q = line[ℝ, U, V]) (huv : U ≠ V) :
    reaches (parallelLine C (V - U) ∩ {X | A ≠ B ∧ dist X A = dist X B}) fun M =>
      U ≠ V ∧
      reaches {X ∈ parallelLine C (V - U) ∩ {Y | M ≠ C ∧ dist Y M = dist M C} | X ≠ C}
        (fun X => Solves P Q A B C X) := by
  obtain ⟨hab, t, ht, hd, _, hi⟩ := shape h ha hc'
  obtain ⟨u, hu, he⟩ := axis h ha hc hit hab
  rw [scaleLine hu C (V - U), ← he]
  let v := B - A
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let M := C + (-t / 2) • v
  have eq (r : ℝ) : dist (C + r • v) A = dist (C + r • v) B ↔ r = -t / 2 := by
    rw [bisectTest, show C + r • v - A = (C - A) + r • v by abel,
      inner_add_left, hi, real_inner_smul_left, show B - A = v from rfl, real_inner_self_eq_norm_sq]
    constructor
    · intro he'
      apply mul_right_cancel₀ (sq_pos_of_pos hn).ne'
      linarith
    · intro hr
      rw [hr]
      ring
  refine onlyPoint M ?_ ?_ ?_
  · exact ⟨⟨-t / 2, rfl⟩, hab, (eq _).mpr rfl⟩
  · rintro _ ⟨⟨r, rfl⟩, _, hx⟩
    rw [(eq r).mp hx]
  refine ⟨huv, ?_⟩
  have hd' : D = C + (-t) • v := by rw [neg_smul, ← show C - D = t • v from hd]; abel
  have nz (x : ℝ) (hx : x ≠ 0) : C + x • v ≠ C := by
    simpa using (smul_ne_zero hx hv : x • v ≠ 0)
  have de (x : ℝ) : dist (C + x • v) M = dist M C ↔ x = 0 ∨ x = -t := by
    rw [dist_comm M C, ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm C M,
      show C + x • v - M = (x + t / 2) • v by unfold M; module,
      show C - M = (t / 2) • v by unfold M; module,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      mul_left_inj' (sq_pos_of_pos hn).ne', sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (e|e) <;> [left; right; left; right] <;> linarith
  refine onlyPoint D ?_ ?_ ?_
  · rw [hd']
    exact ⟨⟨⟨-t, rfl⟩, nz _ (by linarith), (de _).mpr (.inr rfl)⟩, nz _ (by linarith)⟩
  · rintro _ ⟨⟨⟨r, rfl⟩, _, e⟩, ne⟩
    rcases (de r).mp e with rfl | hr
    · simp at ne
    · rw [hr, hd']
  · exact h

/-- The two roots for the first base are the original base lengths.
The second root gives the half-turn of the original solution. -/
lemma construct (h : Solves P Q A B C D) (ha : A ∈ P) (hc : C ∈ Q)
    (hc' : C ∉ P) (hit : P ⊓ Q = line[ℝ, U, V]) (huv : U ≠ V) :
    U ≠ V ∧ reaches (parallelLine A (V - U) ∩ {X | U ≠ V ∧ ⟪X - C, V - U⟫ = 0}) fun H =>
      U ≠ V ∧ reaches (parallelLine A (V - U) ∩ {X | A ≠ H ∧ dist X C = dist A H}) fun B =>
        U ≠ V ∧ reaches (parallelLine C (V - U) ∩ {X | A ≠ B ∧ dist X A = dist X B}) fun M =>
          U ≠ V ∧ reaches {X ∈ parallelLine C (V - U) ∩ {Y | M ≠ C ∧ dist Y M = dist M C} | X ≠ C}
            (fun X => Solves P Q A B C X) := by
  obtain ⟨hab, t, ht, hd, hlen, hi⟩ := shape h ha hc'
  obtain ⟨u, hu, he⟩ := axis h ha hc hit hab
  rw [scaleLine hu A (V - U), ← he]
  let v := B - A
  let a := (1 + t) / 2
  have hv : v ≠ 0 := sub_ne_zero.mpr hab.symm
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hp : 0 < a := by unfold a; positivity
  let H := A + a • v
  have eq (x : ℝ) : ⟪A + x • v - C, V - U⟫ = 0 ↔ x = a := by
    rw [← mul_eq_zero_iff_left hu, ← real_inner_smul_right, ← he,
      show A + x • v - C = x • v - (C - A) by abel, inner_sub_left, real_inner_smul_left, hi,
      show B - A = v from rfl, real_inner_self_eq_norm_sq, sub_eq_zero,
      mul_left_inj' (sq_pos_of_pos hn).ne']
  refine ⟨huv, onlyPoint H ?_ ?_ ?_⟩
  · exact ⟨⟨a, rfl⟩, huv, (eq a).mpr rfl⟩
  · rintro _ ⟨⟨r, rfl⟩, _, hr⟩
    rw [(eq r).mp hr]
  have hAH : dist A H = dist B C := by
    rw [dist_comm, dist_eq_norm, show H = A + a • v from rfl, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hp, hlen]
  have roots (X : Point) (hx : X ∈ parallelLine A v ∩ {X | A ≠ H ∧ dist X C = dist A H}) :
      X = B ∨ X = A + C - D := by
    obtain ⟨⟨x, rfl⟩, _, e⟩ := hx
    change dist (A + x • v) C = dist A H at e
    rw [hAH, dist_eq_norm, dist_eq_norm B, show A + x • v - C = x • v - (C - A) by abel,
      show B - C = v - (C - A) by unfold v; abel] at e
    have e' := congrArg (fun y : ℝ => y^2) e
    change ‖x • v - (C - A)‖^2 = ‖v - (C - A)‖^2 at e'
    change ⟪C - A, v⟫ = ((1 + t) / 2) * ‖v‖^2 at hi
    rw [norm_sub_sq_real (x • v), norm_sub_sq_real v, real_inner_smul_left,
      real_inner_comm (C - A) v, hi, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e'
    have : (x - 1) * (x - t) * ‖v‖^2 = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sq_pos_of_pos hn).ne') with h1 | h2
    · left
      simp [sub_eq_zero.mp h1, v]
    · right
      rw [sub_eq_zero.mp h2, ← show C - D = t • v from hd]
      abel
  refine ⟨huv, (Set.Finite.subset (Set.finite_singleton (A + C - D) |>.insert B) ?_), ⟨B, ?_⟩, ?_⟩
  · exact fun X hx => (roots X hx : X ∈ ({B, A + C - D} : Set Point))
  · exact ⟨⟨1, by simp⟩, dist_pos.mp (by rw [hAH, hlen]; positivity), hAH.symm⟩
  · intro X hx
    rcases roots X hx with rfl | rfl
    · exact ⟨huv, finish h ha hc hc' hit huv⟩
    · exact ⟨huv, finish (swapSolution h ha hc) ha hc hc' hit huv⟩

snip end

problem imo1959_p6 (P Q : AffineSubspace ℝ Point) (U V A C : Point)
    (_hp : Module.finrank ℝ P.direction = 2) (_hq : Module.finrank ℝ Q.direction = 2)
    (huv : U ≠ V) (hit : P ⊓ Q = line[ℝ, U, V])
    (ha : A ∈ P) (hc : C ∈ Q) (_ha' : A ∉ Q) (hc' : C ∉ P)
    (possible : ∃ B D, Solves P Q A B C D) :
    vertices.Wins (fun B D => Solves P Q A B C D) ![A, C, U, V] := by
  obtain ⟨B, D, h⟩ := possible
  simp only [Recipe.Wins, Surface.locus, Option.mem_def, reduceCtorEq,
    false_implies, forall_const, Option.some.injEq, forall_eq', and_true]
  exact construct h ha hc hc' hit huv

end Imo1959P6
