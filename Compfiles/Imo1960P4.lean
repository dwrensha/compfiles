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
triple of positive lengths. Mark the median AM and supply the two altitudes
as segments AX and MY of arbitrary direction. The recipe returns A, B, C.
-/

namespace Imo1960P4

open Affine EuclideanGeometry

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
  /-- Keep intersections Z for which PZ is not parallel to UV. -/
  | transverse {n} (a b : Curve n) (P U V : Fin n) (next : Recipe (n + 1)) : Recipe n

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
  | .transverse a b i j k next, p =>
    p j ≠ p k ∧ step (a.locus p) (b.locus p)
      {Z | Z = p i ∨ line[ℝ, p i, Z] ∥ line[ℝ, p j, p k]}
      fun X => next.Wins goal (Fin.snoc p X)

def Solves (ha hb ma : ℝ) (A B C : Point) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧
    Metric.infDist A (line[ℝ, B, C] : Set Point) = ha ∧
    Metric.infDist B (line[ℝ, A, C] : Set Point) = hb ∧
    dist A (midpoint ℝ B C) = ma

open Curve Recipe in
determine vertices : Recipe 4 :=
  -- 0 = A, 1 = M, 2 = X, 3 = Y. Find U, the reflection of A across BC.
  other (line 0 2) (circle 2 0) 0 <|        -- 4 at distance 2ha from A
  meet (circle 0 4) (circle 1 0) <|         -- 5 = U
  -- The distance from M to AC is hb/2. Reflect M across AC to get V,
  -- choosing the intersection so the two perpendicular bisectors meet.
  transverse (circle 1 3) (circle 0 1) 1 0 5 <| -- 6 = V
  meet (circle 0 5) (circle 5 0) <|         -- 7, 8 define BC
  other (circle 0 5) (circle 5 0) 7 <|
  meet (circle 1 6) (circle 6 1) <|         -- 9, 10 define AC
  other (circle 1 6) (circle 6 1) 9 <|
  meet (line 7 8) (line 9 10) <|            -- 11 = C
  other (line 1 11) (circle 1 11) 11 <|     -- 12 = B
  done 0 12 11

snip begin

open AffineSubspace
open scoped RealInnerProductSpace

variable {A B C M U V X Y : Point} {ha hb ma : ℝ}

/- Reflection turns the two altitude conditions into distances between
marked points. First transport a feasible configuration to the given
median AM. If the first reflection U differs from the one we get this
way, reflect the configuration across the bisector of the two choices.
This fixes A and M, and supplies a compatible V. Finally check that every
V permitted by the recipe gives the required altitudes. -/

lemma half (X Y Z : Point) :
    2 * dist (midpoint ℝ X Z) (midpoint ℝ Y Z) = dist X Y := by
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, dist_eq_norm, dist_eq_norm X,
    ← smul_sub, add_sub_add_right_eq_sub, norm_smul]
  norm_num
  ring

/-- Twice the distance to a line is the displacement under reflection. -/
lemma altitude (s : AffineSubspace ℝ Point) [Nonempty s] (X : Point) :
    2 * Metric.infDist X (s : Set Point) = dist X (reflection s X) := by
  have hm : midpoint ℝ X (reflection s X) ∈ s := by
    rw [reflection_apply', vsub_eq_sub, vadd_eq_add, midpoint_eq_smul_add, invOf_eq_inv]
    convert (orthogonalProjection s X).property using 1
    module
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (s := (s : Set Point)) (x := X) hm
    rw [dist_left_midpoint] at h
    norm_num at h
    linarith
  · rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ) < 2), Metric.le_infDist ⟨_, hm⟩]
    intro Y hy
    have e := mem_perpBisector_iff_dist_eq.mp (le_perpBisector_self_reflection s X hy)
    linarith [dist_triangle X Y (reflection s X), dist_comm X Y]

/-- Since C is fixed, reflecting the midpoint moves it half as far as B. -/
lemma secondAltitude (hm : midpoint ℝ B C = M) :
    Metric.infDist B (line[ℝ, A, C] : Set Point) = dist M (reflection line[ℝ, A, C] M) := by
  let s := line[ℝ, A, C]
  have e : reflection s M = midpoint ℝ (reflection s B) C := by
    have h := (reflection s).toAffineEquiv.toAffineMap.map_midpoint B C
    change reflection s (midpoint ℝ B C) = midpoint ℝ (reflection s B) (reflection s C) at h
    rw [hm, (reflection_eq_self_iff _).mpr (show C ∈ s from right_mem_affineSpan_pair _ _ _)] at h
    exact h
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [altitude, e, ← hm, half]

/-- Reflection data include a common point of the two perpendicular
bisectors. This lets us carry the configuration by any isometry. -/
def ReflectionData (ha hb : ℝ) (A M U V C : Point) : Prop :=
  dist A U = 2 * ha ∧ dist M V = hb ∧ dist M U = dist M A ∧
  dist A V = dist A M ∧ dist C A = dist C U ∧ dist C M = dist C V

lemma ReflectionData.map {f : Point → Point} (h : ReflectionData ha hb A M U V C) (hf : Isometry f) :
    ReflectionData ha hb (f A) (f M) (f U) (f V) (f C) := by
  simpa only [ReflectionData, hf.dist_eq] using h

lemma realize (hp : ∃ A B C, Solves ha hb ma A B C) (hm : dist A M = ma) :
    ∃ U V C, ReflectionData ha hb A M U V C := by
  obtain ⟨P, B, Q, _, ha', hb', hm'⟩ := hp
  let N := midpoint ℝ B Q
  let U := reflection line[ℝ, B, Q] P
  let V := reflection line[ℝ, P, Q] N
  have h : ReflectionData ha hb P N U V Q := by
    have hN : N ∈ line[ℝ, B, Q] := AffineMap.lineMap_mem_affineSpan_pair _ B Q
    have h₁ := le_perpBisector_self_reflection line[ℝ, B, Q] P
    have h₂ := le_perpBisector_self_reflection line[ℝ, P, Q] N
    refine ⟨(altitude _ _).symm.trans (by rw [ha']),
      (secondAltitude (A := P) (B := B) (C := Q) rfl).symm.trans hb',
      (mem_perpBisector_iff_dist_eq.mp (h₁ hN)).symm,
      (mem_perpBisector_iff_dist_eq.mp (h₂ (left_mem_affineSpan_pair _ _ _))).symm,
      mem_perpBisector_iff_dist_eq.mp (h₁ (right_mem_affineSpan_pair _ _ _)),
      mem_perpBisector_iff_dist_eq.mp (h₂ (right_mem_affineSpan_pair _ _ _))⟩
  let f := reflection (perpBisector P A)
  let g := reflection (perpBisector (f N) M)
  have hf : f P = A := reflection_perpBisector_left _ _
  have hg : g A = A := by
    apply (reflection_eq_self_iff _).mpr
    rw [mem_perpBisector_iff_dist_eq, ← hf, f.isometry.dist_eq, hf, hm]
    exact hm'
  have h' := (h.map f.isometry).map g.isometry
  rw [hf, hg, show g (f N) = M from reflection_perpBisector_left _ _] at h'
  exact ⟨_, _, _, h'⟩

/-- Align the first reflection without moving either endpoint of the median. -/
lemma matchFirst (h : ReflectionData ha hb A M U V C)
    (hx : dist A X = 2 * ha) (hx' : dist M X = dist M A) :
    ∃ Y Z, ReflectionData ha hb A M X Y Z := by
  let f := reflection (perpBisector U X)
  have fa : f A = A :=
    (reflection_eq_self_iff _).mpr (mem_perpBisector_iff_dist_eq.mpr (h.1.trans hx.symm))
  have fm : f M = M :=
    (reflection_eq_self_iff _).mpr (mem_perpBisector_iff_dist_eq.mpr (h.2.2.1.trans hx'.symm))
  have h' := h.map f.isometry
  rw [fa, fm, show f U = X from reflection_perpBisector_left _ _] at h'
  exact ⟨_, _, h'⟩

lemma rankOne (hne : A ≠ U) :
    Module.finrank ℝ (perpBisector A U).direction = 1 := by
  rw [direction_perpBisector]
  have h := (ℝ ∙ (U -ᵥ A)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (vsub_ne_zero.mpr hne.symm),
    show Module.finrank ℝ Point = 2 by simp [Point]] at h
  omega

lemma bisectorLine (hne : A ≠ U) (hxy : X ≠ Y)
    (hx : X ∈ perpBisector A U) (hy : Y ∈ perpBisector A U) :
    line[ℝ, X, Y] = perpBisector A U := by
  have h := affineSpan_pair_le_of_mem_of_mem hx hy
  refine eq_of_direction_eq_of_nonempty_of_le ?_ ⟨X, left_mem_affineSpan_pair _ _ _⟩ h
  apply Submodule.eq_of_le_of_finrank_le (direction_le h)
  rw [rankOne hne, direction_affineSpan, vectorSpan_pair,
    finrank_span_singleton (vsub_ne_zero.mpr hxy)]

lemma parallelNormals :
    line[ℝ, M, V] ∥ line[ℝ, A, U] ↔
    (perpBisector M V).direction = (perpBisector A U).direction := by
  rw [affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev, vectorSpan_pair_rev,
    direction_perpBisector, direction_perpBisector]
  constructor
  · intro h; rw [h]
  · intro h
    simpa using congrArg (fun s : Submodule ℝ Point => sᗮ) h

lemma transverse (h : ReflectionData ha hb A M U V C) (hu : A ≠ U) :
    ¬line[ℝ, M, V] ∥ line[ℝ, A, U] := by
  intro hp
  apply hu
  rw [← left_mem_perpBisector, ← vsub_right_mem_direction_iff_mem
    (mem_perpBisector_iff_dist_eq.mpr h.2.2.2.2.1), ← parallelNormals.mp hp]
  exact vsub_mem_direction (mem_perpBisector_iff_dist_eq.mpr h.2.2.2.1.symm)
    (mem_perpBisector_iff_dist_eq.mpr h.2.2.2.2.2)

/-- Two lines of different directions span the plane. -/
lemma meetBisectors (hu : A ≠ U) (hv : M ≠ V) (hp : ¬line[ℝ, M, V] ∥ line[ℝ, A, U])
    (hm : M ∈ perpBisector A U) (ha : A ∈ perpBisector M V) :
    ∃ C, C ∈ perpBisector A U ∧ C ∈ perpBisector M V := by
  let s := (perpBisector A U).direction
  let t := (perpBisector M V).direction
  have hs : Module.finrank ℝ s = 1 := rankOne hu
  have ht : Module.finrank ℝ t = 1 := rankOne hv
  have lt : s < s ⊔ t := by
    refine lt_of_le_of_ne le_sup_left fun e => hp (parallelNormals.mpr ?_)
    exact Submodule.eq_of_le_of_finrank_le (show t ≤ s from e.symm ▸ le_sup_right) (le_of_eq (hs.trans ht.symm))
  have top : s ⊔ t = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_lt_finrank_of_lt lt
    have b := Submodule.finrank_le (s ⊔ t)
    rw [show Module.finrank ℝ Point = 2 by simp [Point]] at b ⊢
    omega
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp (show A - M ∈ s ⊔ t by rw [top]; trivial)
  refine ⟨x +ᵥ M, vadd_mem_of_mem_direction hx hm, ?_⟩
  rw [show x +ᵥ M = (-y) +ᵥ A by rw [vadd_eq_add, vadd_eq_add]; linear_combination (norm := abel) e]
  exact vadd_mem_of_mem_direction (t.neg_mem hy) ha

def K (A B : Point) : Set Point :=
  {X | A ≠ B ∧ dist X A = dist B A}

def L (A B : Point) : Set Point :=
  {X | A ≠ B ∧ X ∈ line[ℝ, A, B]}

/-- The two equilateral triangles on AU give two different marks
on its perpendicular bisector. -/
lemma pair (hu : A ≠ U) :
    ∃ X ∈ K A U ∩ K U A, ∃ Y ∈ K A U ∩ K U A, X ≠ Y := by
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (perpBisector A U).direction ≠ ⊥ by rw [ne_eq, ← Submodule.finrank_eq_zero, rankOne hu]; decide)
  have hn := norm_pos_iff.mpr hw'
  have hd := dist_pos.mpr hu
  let t := Real.sqrt 3 * dist A U / 2 / ‖w‖
  have ht : 0 < t := by unfold t; positivity
  let Z := fun r : ℝ => r • w +ᵥ midpoint ℝ A U
  have mem (r : ℝ) (hr : |r| = t) : Z r ∈ K A U ∩ K U A := by
    have hz : Z r ∈ perpBisector A U :=
      vadd_mem_of_mem_direction ((perpBisector A U).direction.smul_mem _ hw)
        (midpoint_mem_perpBisector _ _)
    have e := mem_perpBisector_iff_dist_eq.mp hz
    have d : dist (Z r) (midpoint ℝ A U) = Real.sqrt 3 * dist A U / 2 := by
      rw [show Z r = r • w +ᵥ midpoint ℝ A U from rfl, dist_vadd_left, norm_smul,
        Real.norm_eq_abs, hr]
      exact div_mul_cancel₀ _ hn.ne'
    have eq := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq (Z r) A U
    rw [d, e, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at eq
    have he : dist (Z r) U = dist A U := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      linarith
    exact ⟨⟨hu, by rw [e, he, dist_comm]⟩, hu.symm, he⟩
  refine ⟨_, mem t (abs_of_pos ht), _, mem (-t) (by rw [abs_neg, abs_of_pos ht]), ?_⟩
  intro h
  change t • w + midpoint ℝ A U = (-t) • w + midpoint ℝ A U at h
  have e : (t - -t) • w = 0 := by rw [sub_smul, add_right_cancel h, sub_self]
  exact smul_ne_zero (by linarith : t - -t ≠ 0) hw' e

lemma bisect (hu : A ≠ U) {k : Point → Point → Prop}
    (hk : ∀ X Y, X ≠ Y → line[ℝ, X, Y] = perpBisector A U → k X Y) :
    step (K A U) (K U A) ∅ fun X => step (K A U) (K U A) {X} (k X) := by
  obtain ⟨P, hp, Q, hq, hne⟩ := pair hu
  have ne : K A U ≠ K U A := by
    intro h
    have : U ∈ K U A := h ▸ (show U ∈ K A U from ⟨hu, rfl⟩)
    exact hu <| dist_eq_zero.mp (this.2.symm.trans (dist_self _))
  have mem (Z : Point) (hz : Z ∈ K A U ∩ K U A) : Z ∈ perpBisector A U :=
    mem_perpBisector_iff_dist_eq.mpr (hz.1.2.trans ((dist_comm U A).trans hz.2.2.symm))
  refine ⟨ne, ⟨P, hp, by simp⟩, fun X hx => ⟨ne, ?_, ?_⟩⟩
  · by_cases h : P = X
    · exact ⟨Q, hq, h ▸ hne.symm⟩
    · exact ⟨P, hp, h⟩
  · intro Y hy
    have h : X ≠ Y := Ne.symm hy.2
    exact hk X Y h (bisectorLine hu h (mem X hx.1) (mem Y hy.1))

/-- Extend TO through O by its own length. -/
lemma extend {O T : Point} (h : O ≠ T) {k : Point → Prop}
    (hk : ∀ X, midpoint ℝ X T = O → k X) :
    step (L O T) (K O T) {T} k := by
  let X := fun r : ℝ => r • (T - O) + O
  have ht := dist_pos.mpr h.symm
  have d (r : ℝ) : dist (X r) O = |r| * dist T O := by
    rw [dist_eq_norm, dist_eq_norm T, show X r = _ + O from rfl,
      add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
  have e : midpoint ℝ (X (-1)) T = O := by
    unfold X
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  refine ⟨?_, ⟨X (-1), ⟨⟨h, ?_⟩, h, ?_⟩, ?_⟩, ?_⟩
  · intro he
    have ho : O ∈ L O T := ⟨h, left_mem_affineSpan_pair _ _ _⟩
    rw [he] at ho
    exact ht.ne (by rw [← ho.2, dist_self])
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨-1, by rw [AffineMap.lineMap_apply_module']⟩
  · rw [d]; norm_num
  · intro he
    rw [Set.mem_singleton_iff] at he
    rw [he, midpoint_self] at e
    exact h e.symm
  · rintro Z ⟨⟨⟨_, hz⟩, _, hd⟩, hne⟩
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    rw [AffineMap.lineMap_apply_module'] at hd hne ⊢
    change dist (X r) O = dist T O at hd
    rw [d] at hd
    have hr : |r| = 1 := mul_right_cancel₀ ht.ne' (hd.trans (one_mul _).symm)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hr with rfl | rfl
    · simp at hne
    · exact hk _ e

lemma solve (hu : A ≠ U) (hv : M ≠ V)
    (du : dist A U = 2 * ha) (dv : dist M V = hb) (dm : dist A M = ma)
    (hm : M ∈ perpBisector A U) (ha' : A ∈ perpBisector M V)
    (hc : C ∈ perpBisector A U) (hc' : C ∈ perpBisector M V)
    (hb' : midpoint ℝ B C = M) : Solves ha hb ma A B C := by
  have hmc : M ≠ C := by
    rintro rfl
    exact hv (left_mem_perpBisector.mp hc')
  have hbc : B ≠ C := by
    rintro rfl
    rw [midpoint_self] at hb'
    exact hmc hb'.symm
  have hac : A ≠ C := by
    rintro rfl
    exact hu (left_mem_perpBisector.mp hc)
  have hbmem : B ∈ perpBisector A U := by
    have e : B = (M - C) +ᵥ M := by
      rw [← hb', midpoint_eq_smul_add, invOf_eq_inv, vadd_eq_add]; module
    rw [e]
    exact vadd_mem_of_mem_direction (vsub_mem_direction hm hc) hm
  have e₁ := bisectorLine hu hbc hbmem hc
  have e₂ := bisectorLine hv hac ha' hc'
  refine ⟨affineIndependent_iff_not_collinear_set.mpr ?_, ?_, ?_, by rw [hb', dm]⟩
  · intro h
    have hA : A ∈ line[ℝ, B, C] :=
      h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbc
    rw [e₁, left_mem_perpBisector] at hA
    exact hu hA
  · apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    simp only [altitude, e₁, reflection_perpBisector_left, du]
  · rw [secondAltitude hb']
    simp only [e₂, reflection_perpBisector_left, dv]

lemma finalSteps (hu : A ≠ U) (hv : M ≠ V)
    (du : dist A U = 2 * ha) (dv : dist M V = hb) (dm : dist A M = ma)
    (hm : M ∈ perpBisector A U) (ha' : A ∈ perpBisector M V)
    (hp : ¬line[ℝ, M, V] ∥ line[ℝ, A, U]) :
    step (K A U) (K U A) ∅ fun P => step (K A U) (K U A) {P} fun Q =>
    step (K M V) (K V M) ∅ fun R => step (K M V) (K V M) {R} fun S =>
    step (L P Q) (L R S) ∅ fun C => step (L M C) (K M C) {C} fun B =>
      A = A ∧ midpoint ℝ B C = M ∧ Solves ha hb ma A B C := by
  refine bisect hu fun P Q hpq epq => bisect hv fun R S hrs ers => ?_
  have e {P Q : Point} (hne : P ≠ Q) : L P Q = (line[ℝ, P, Q] : Set Point) := by
    ext
    simp [L, hne]
  rw [e hpq, e hrs, epq, ers]
  obtain ⟨Z, hz, hz'⟩ := meetBisectors hu hv hp hm ha'
  refine ⟨?_, ⟨Z, ⟨hz, hz'⟩, by simp⟩, ?_⟩
  · intro he
    exact hu (left_mem_perpBisector.mp (show A ∈ (perpBisector A U : Set Point) by
      rw [he]; exact ha'))
  · rintro C ⟨⟨hc, hc'⟩, _⟩
    have hmc : M ≠ C := fun h => hv (left_mem_perpBisector.mp (h ▸ hc' : M ∈ perpBisector M V))
    exact extend hmc fun B hb' => ⟨rfl, hb', solve hu hv du dv dm hm ha' hc hc' hb'⟩

lemma construct (h₁ : 0 < ha) (h₂ : 0 < hb) (h₃ : 0 < ma)
    (hp : ∃ A B C, Solves ha hb ma A B C)
    (dm : dist A M = ma) (dx : dist A X = ha) (dy : dist M Y = hb) :
    step (L A X) (K X A) {A} fun T =>
    step (K A T) (K M A) ∅ fun U =>
    A ≠ U ∧ step (K M Y) (K A M) {Z | Z = M ∨ line[ℝ, M, Z] ∥ line[ℝ, A, U]} fun V =>
    step (K A U) (K U A) ∅ fun P => step (K A U) (K U A) {P} fun Q =>
    step (K M V) (K V M) ∅ fun R => step (K M V) (K V M) {R} fun S =>
    step (L P Q) (L R S) ∅ fun C => step (L M C) (K M C) {C} fun B =>
      A = A ∧ midpoint ℝ B C = M ∧ Solves ha hb ma A B C := by
  have hx := dist_pos.mp (dx ▸ h₁ : 0 < dist A X)
  have hy := dist_pos.mp (dy ▸ h₂ : 0 < dist M Y)
  have ham := dist_pos.mp (dm ▸ h₃ : 0 < dist A M)
  rw [show L A X = L X A by unfold L; rw [affineSpan_pair_comm (p₁ := A), ne_comm]]
  refine extend hx.symm fun T ht => ?_
  have dt : dist T A = 2 * ha := by
    rw [← ht, dist_right_midpoint] at dx
    norm_num at dx
    linarith
  have hat := dist_pos.mp (by rw [dt]; positivity : 0 < dist T A)
  obtain ⟨U₀, V₀, C₀, h⟩ := realize hp dm
  refine ⟨?_, ⟨U₀, ⟨⟨hat.symm, by rw [dist_comm, h.1, dt]⟩,
    ham.symm, by rw [dist_comm, h.2.2.1, dist_comm]⟩, by simp⟩, ?_⟩
  · intro he
    have hA : A ∈ K A T := he.symm ▸ (show A ∈ K M A from ⟨ham.symm, rfl⟩)
    exact hat (dist_eq_zero.mp (hA.2.symm.trans (dist_self _)))
  rintro U ⟨⟨⟨_, du⟩, _, hu⟩, _⟩
  rw [dt, dist_comm U A] at du
  rw [dist_comm U M, dist_comm A M] at hu
  have hau := dist_pos.mp (by rw [du]; positivity : 0 < dist A U)
  obtain ⟨V₁, C₁, h'⟩ := matchFirst h du hu
  have hv := dist_pos.mp (by rw [h'.2.1]; exact h₂ : 0 < dist M V₁)
  refine ⟨hau, ?_, ⟨V₁, ⟨⟨hy, by rw [dist_comm, h'.2.1, ← dy, dist_comm]⟩,
    ham, by rw [dist_comm, h'.2.2.2.1, dist_comm]⟩, not_or.mpr ⟨hv.symm, transverse h' hau⟩⟩, ?_⟩
  · intro he
    have hM : M ∈ K M Y := he.symm ▸ (show M ∈ K A M from ⟨ham, rfl⟩)
    exact hy.symm (dist_eq_zero.mp (hM.2.symm.trans (dist_self _)))
  rintro V ⟨⟨⟨_, dv⟩, _, ha'⟩, hne⟩
  rw [dist_comm Y M, dy, dist_comm V M] at dv
  rw [dist_comm V A, dist_comm M A] at ha'
  exact finalSteps hau (Ne.symm (not_or.mp hne).1) du dv dm
    (mem_perpBisector_iff_dist_eq.mpr hu.symm) (mem_perpBisector_iff_dist_eq.mpr ha'.symm)
    (not_or.mp hne).2

snip end

problem imo1960_p4 (ha hb ma : ℝ) (ha_pos : 0 < ha) (hb_pos : 0 < hb) (ma_pos : 0 < ma)
    (possible : ∃ A B C, Solves ha hb ma A B C) :
    ∀ A M X Y : Point, dist A M = ma → dist A X = ha → dist M Y = hb →
      vertices.Wins (fun A' B C => A' = A ∧ midpoint ℝ B C = M ∧ Solves ha hb ma A' B C)
        ![A, M, X, Y] := by
  intro A M X Y dm dx dy
  exact construct ha_pos hb_pos ma_pos possible dm dx dy

end Imo1960P4
