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

Give the construction four marked points A, C, X, W with AC = b, AX = c
and ∠CAW = ω. Only the length AX and the ray AW matter, so the recipe must
work for every such placement of X and W.
-/

namespace Imo1961P5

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

def Solves (b c ω : ℝ) (A B C : Point) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A C = b ∧ dist A B = c ∧
    ∠ A (midpoint ℝ B C) B = ω

open Curve Recipe in
determine vertex : Recipe 4 :=
  -- 0 = A, 1 = C, 2 = X, 3 = W. Reflect C through A to get D.
  other (line 0 1) (circle 0 1) 1 <|       -- 4 = D
  meet (circle 1 4) (circle 4 1) <|        -- 5, 6 define the perpendicular
  other (circle 1 4) (circle 4 1) 5 <|     -- bisector of CD
  -- Reflect C across AW. The line joining C to its image is perpendicular
  -- to AW, so its intersection O with the bisector has AO = b cot ω.
  other (circle 0 1) (circle 3 1) 1 <|     -- 7
  meet (line 5 6) (line 1 7) <|            -- 8 = O
  meet (circle 8 1) (circle 0 2) <|        -- 9 = B, including tangency
  done 9

determine equalityCase (A B C : Point) : Prop := ∠ B A C = π / 2

snip begin

open scoped RealInnerProductSpace

variable {b c ω : ℝ}

/-- Apollonius's theorem and the cosine rule at the midpoint. -/
lemma median (A B C : Point) (hac : dist A C = b) (hab : dist A B = c) :
    let M := midpoint ℝ B C
    c ^ 2 + b ^ 2 = 2 * (dist A M ^ 2 + dist B M ^ 2) ∧
    b ^ 2 - c ^ 2 = 4 * dist A M * dist B M * Real.cos (∠ A M B) := by
  have h := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq A B C
  have k := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    A (midpoint ℝ B C) B
  rw [hab, hac, div_eq_inv_mul, ← Real.norm_two, ← dist_left_midpoint, Real.norm_two] at h
  rw [hab] at k
  exact ⟨h, by linarith only [h, k]⟩

lemma bounds (hb : 0 < b) (hc : 0 < c) (hω : 0 < ω) (hω' : ω < π / 2)
    {A B C : Point} (sol : Solves b c ω A B C) :
    (b * Real.tan (ω / 2) ≤ c ∧ c < b) ∧
    (b * Real.tan (ω / 2) = c ↔ equalityCase A B C) := by
  obtain ⟨-, hac, hab, ang⟩ := sol
  obtain ⟨hs, hd⟩ := median A B C hac hab
  rw [ang] at hd
  let M := midpoint ℝ B C
  have ha : 0 < dist A M := dist_pos.mpr fun e => by
    change ∠ A M B = ω at ang
    rw [e, angle_self_left] at ang
    exact hω'.ne ang.symm
  have hm : 0 < dist B M := dist_pos.mpr fun e => by
    change ∠ A M B = ω at ang
    rw [e, angle_self_right] at ang
    exact hω'.ne ang.symm
  have ht := Real.cos_pos_of_mem_Ioo (x := ω) ⟨by linarith, hω'⟩
  have hlt : c < b := by
    have hpos : 0 < b ^ 2 - c ^ 2 := hd.symm ▸ (by positivity)
    exact (sq_lt_sq₀ hc.le hb.le).mp (sub_pos.mp hpos)
  let q := Real.tan (ω / 2)
  have hq : 0 < q := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have he : Real.cos ω * (1 + q ^ 2) = 1 - q ^ 2 :=
    (eq_div_iff (by positivity : 1 + q ^ 2 ≠ 0)).mp
      (Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ω (by linarith))
  -- Completing the square gives the lower bound. Equality says AM = BM,
  -- so Thales' theorem gives exactly the right triangles at A.
  have key : (1 + Real.cos ω) * (c ^ 2 - (b * q) ^ 2) =
      2 * Real.cos ω * (dist A M - dist B M) ^ 2 := by
    dsimp [M]
    linear_combination Real.cos ω * hs - hd - b ^ 2 * he
  have hpos : 0 < 1 + Real.cos ω := by positivity
  refine ⟨⟨(sq_le_sq₀ (mul_pos hb hq).le hc.le).mp (sub_nonneg.mp ?_), hlt⟩, ?_⟩
  · exact nonneg_of_mul_nonneg_right (key.trans_ge (by positivity)) hpos
  · have iff : b * q = c ↔ dist A M = dist B M := by
      rw [← sq_eq_sq₀ (mul_pos hb hq).le hc.le, eq_comm, ← sub_eq_zero,
        ← mul_right_inj' hpos.ne', mul_zero, key, mul_eq_zero,
        or_iff_right (show 2 * Real.cos ω ≠ 0 by positivity), sq_eq_zero_iff, sub_eq_zero]
    rw [equalityCase, Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, mem_sphere]
    simpa [M, q, Sphere.ofDiameter, dist_left_midpoint, div_eq_inv_mul] using iff

/-- Coordinates in an arbitrary orthonormal frame of the plane. -/
structure Frame where
  pt : ℝ → ℝ → Point
  dsq : ∀ x y u v, dist (pt x y) (pt u v) ^ 2 = (x - u) ^ 2 + (y - v) ^ 2
  line : ∀ x y u v (t : ℝ), AffineMap.lineMap (pt x y) (pt u v) t =
    pt (x + t * (u - x)) (y + t * (v - y))
  coords : ∀ P, ∃ x y, pt x y = P

instance : CoeFun Frame (fun _ => ℝ → ℝ → Point) := ⟨Frame.pt⟩

lemma Frame.inj (F : Frame) {x y u v : ℝ} (h : F x y = F u v) : x = u ∧ y = v := by
  have e := F.dsq x y u v
  rw [h, dist_self] at e
  constructor <;> nlinarith [sq_nonneg (x - u), sq_nonneg (y - v)]

noncomputable def standard : Frame where
  pt x y := !₂[x, y]
  dsq x y u v := by simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
  line x y u v t := by
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module'] <;> ring
  coords P := ⟨P 0, P 1, by ext i; fin_cases i <;> rfl⟩

/-- Choose the x-axis along AC and the positive y direction towards W.
These coordinates are for the proof alone. The recipe only draws lines and circles. -/
lemma frameOfAngle (A C W : Point) (hb : 0 < b) (hω : 0 < ω) (hω' : ω < π / 2)
    (hac : dist A C = b) (hang : ∠ C A W = ω) :
    ∃ (F : Frame) (r : ℝ), 0 < r ∧ F 0 0 = A ∧ F b 0 = C ∧
      F (r * Real.cos ω) (r * Real.sin ω) = W := by
  let r := dist W A
  have hr : 0 < r := dist_pos.mpr fun e => by
    rw [e, angle_self_right] at hang
    exact hω'.ne hang.symm
  have hs := Real.sin_pos_of_pos_of_lt_pi hω (by linarith)
  have hca : ‖C - A‖ = b := by rw [← dist_eq_norm, dist_comm, hac]
  have hwa : ‖W - A‖ = r := (dist_eq_norm _ _).symm
  let e := b⁻¹ • (C - A)
  let w := r⁻¹ • (W - A)
  let f := (Real.sin ω)⁻¹ • (w - Real.cos ω • e)
  have he : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [e, norm_smul, hca, abs_of_pos hb, hb.ne']
  have hw : ⟪w, w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [w, norm_smul, hwa, abs_of_pos hr, hr.ne']
  have hew : ⟪e, w⟫ = Real.cos ω := by
    rw [← hang, angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, hca, hwa]
    simp only [e, w, real_inner_smul_left, real_inner_smul_right]
    ring
  have hfe : ⟪e, f⟫ = 0 := by
    simp only [f, inner_sub_right, hew, he, real_inner_smul_right, mul_one, sub_self, mul_zero]
  have hf : ⟪f, f⟫ = 1 := by
    simp only [f, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      inner_sub_left, hew, (show ⟪w, e⟫ = Real.cos ω by rw [real_inner_comm, hew]), hw, he]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq ω]
  have hfe' : ⟪f, e⟫ = 0 := by rw [real_inner_comm, hfe]
  have hon : Orthonormal ℝ ![e, f] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact he
    · exact hfe
    · exact hfe'
    · exact hf
  let F := fun x y : ℝ => A + x • e + y • f
  refine ⟨⟨F, ?_, ?_, ?_⟩, r, hr, ?_, ?_, ?_⟩
  · intro x y u v
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq,
      show F x y - F u v = (x - u) • e + (y - v) • f by dsimp [F]; module]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he, hf, hfe, hfe']
    ring
  · intro x y u v t
    rw [AffineMap.lineMap_apply_module']
    dsimp [F]
    module
  · intro P
    let E := OrthonormalBasis.mk hon
      (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Point])).ge
    have h := E.sum_repr (P - A)
    rw [Fin.sum_univ_two] at h
    refine ⟨E.repr (P - A) 0, E.repr (P - A) 1, ?_⟩
    dsimp [F]
    rw [add_assoc]
    simpa [E, OrthonormalBasis.coe_mk] using congrArg (A + ·) h
  · simp [F]
  · simp [F, e, smul_smul, hb.ne']
  · change F _ _ = W
    simp only [F, f, smul_smul, mul_inv_cancel_right₀ hs.ne']
    rw [smul_sub, smul_smul r (Real.cos ω), add_assoc, add_sub_cancel]
    simp [w, smul_smul, hr.ne']

def L (A B : Point) : Set Point := {X | A ≠ B ∧ X ∈ line[ℝ, A, B]}
def K (A B : Point) : Set Point := {X | A ≠ B ∧ dist X A = dist B A}

namespace Frame

variable (F : Frame)

lemma kmem {x y a d u v : ℝ} (h : F a d ≠ F u v) :
    F x y ∈ K (F a d) (F u v) ↔ (x - a) ^ 2 + (y - d) ^ 2 = (u - a) ^ 2 + (v - d) ^ 2 := by
  change _ ∧ _ ↔ _
  rw [and_iff_right h, ← sq_eq_sq₀ dist_nonneg dist_nonneg, F.dsq, F.dsq]

lemma vertical {u v : ℝ} (h : F 0 u ≠ F 0 v) (x y : ℝ) :
    F x y ∈ L (F 0 u) (F 0 v) ↔ x = 0 := by
  simp only [L, Set.mem_ofPred_eq, and_iff_right h, mem_affineSpan_pair_iff_exists_lineMap_eq,
    F.line, sub_zero, mul_zero, zero_add]
  constructor
  · rintro ⟨t, ht⟩
    exact (F.inj ht).1.symm
  · rintro rfl
    have hn : v - u ≠ 0 := sub_ne_zero.mpr fun e => h (e ▸ rfl)
    refine ⟨(y - u) / (v - u), ?_⟩
    rw [div_mul_cancel₀ _ hn, add_sub_cancel]

/-- Either choice of the first intersection gives the same perpendicular bisector. -/
lemma bisector (hb : 0 < b) (k : Set Point → Prop)
    (hk : ∀ S, (∀ x y, F x y ∈ S ↔ x = 0) → k S) :
    step (K (F b 0) (F (-b) 0)) (K (F (-b) 0) (F b 0)) ∅ fun U =>
    step (K (F b 0) (F (-b) 0)) (K (F (-b) 0) (F b 0)) {U} fun V =>
      k (L U V) := by
  have h : F b 0 ≠ F (-b) 0 := fun e => by linarith [(F.inj e).1]
  have hne : K (F b 0) (F (-b) 0) ≠ K (F (-b) 0) (F b 0) := by
    intro he
    have hm : F b 0 ∈ K (F b 0) (F (-b) 0) := he.symm ▸
      (show F b 0 ∈ K (F (-b) 0) (F b 0) from ⟨h.symm, rfl⟩)
    exact h.symm (dist_eq_zero.mp (hm.2.symm.trans (dist_self _)))
  have pair (x y : ℝ) :
      F x y ∈ K (F b 0) (F (-b) 0) ∩ K (F (-b) 0) (F b 0) ↔
        x = 0 ∧ y ^ 2 = 3 * b ^ 2 := by
    rw [Set.mem_inter_iff, F.kmem h, F.kmem h.symm]
    constructor
    · rintro ⟨l, r⟩
      have hx : x = 0 := by
        apply mul_left_cancel₀ hb.ne'
        linear_combination (r - l) / 4
      rw [hx] at l
      exact ⟨hx, by linarith⟩
    · rintro ⟨rfl, hy⟩
      constructor <;> linarith
  refine ⟨hne, ⟨F 0 (√(3 * b ^ 2)), (pair _ _).mpr ⟨rfl, Real.sq_sqrt (by positivity)⟩,
    by simp⟩, ?_⟩
  rintro U ⟨hu, -⟩
  obtain ⟨x, u, rfl⟩ := F.coords U
  obtain ⟨rfl, eu⟩ := (pair x u).mp hu
  refine ⟨hne, ⟨F 0 (-u), (pair _ _).mpr ⟨rfl, by simpa using eu⟩, ?_⟩, ?_⟩
  · intro eq
    have j := (F.inj (show F 0 (-u) = F 0 u from eq)).2
    rw [show u = 0 by linarith] at eu
    nlinarith
  rintro V ⟨hv, hne'⟩
  obtain ⟨y, v, rfl⟩ := F.coords V
  obtain ⟨rfl, -⟩ := (pair y v).mp hv
  exact hk _ (F.vertical (Ne.symm (show F 0 v ≠ F 0 u from hne')))

/-- The only other point of the circle on AC is the reflection of C through A. -/
lemma opposite (hb : 0 < b) {k : Point → Prop} (hk : k (F (-b) 0)) :
    step (L (F 0 0) (F b 0)) (K (F 0 0) (F b 0)) {F b 0} k := by
  have h : F 0 0 ≠ F b 0 := fun e => hb.ne (F.inj e).1
  refine ⟨?_, ⟨F (-b) 0, ⟨⟨h, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro eq
    have hm : F 0 0 ∈ L (F 0 0) (F b 0) := ⟨h, left_mem_affineSpan_pair ..⟩
    rw [eq] at hm
    exact h.symm (dist_eq_zero.mp (hm.2.symm.trans (dist_self _)))
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨-1, by simp [F.line]⟩
  · simp [F.kmem h]
  · intro e
    linarith [(F.inj (show F (-b) 0 = F b 0 from e)).1]
  · rintro P ⟨⟨⟨-, hp⟩, hc⟩, hn⟩
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    simp only [F.line, sub_zero, mul_zero, zero_add] at *
    have hs : (t * b) ^ 2 = b ^ 2 := by simpa [F.kmem h] using hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e | e
    · exact (hn (by rw [e]; rfl)).elim
    · rwa [e]

/-- The chord through C and its reflection in AW meets the vertical
axis at height b cos ω / sin ω. -/
lemma center (hb : 0 < b) {r t s : ℝ} (hr : 0 < r) (ht : 0 < t) (hs : 0 < s)
    (trig : s ^ 2 + t ^ 2 = 1) (S : Set Point) (hS : ∀ x y, F x y ∈ S ↔ x = 0)
    (k : Point → Prop) (hk : k (F 0 (b * t / s))) :
    step (K (F 0 0) (F b 0)) (K (F (r * t) (r * s)) (F b 0)) {F b 0} fun P =>
    step S (L (F b 0) P) ∅ k := by
  have h : F 0 0 ≠ F b 0 := fun e => hb.ne (F.inj e).1
  have hw : F (r * t) (r * s) ≠ F b 0 := fun e => (mul_pos hr hs).ne' (F.inj e).2
  have chord (x y : ℝ) :
      F x y ∈ K (F 0 0) (F b 0) ∩ K (F (r * t) (r * s)) (F b 0) ↔
        x ^ 2 + y ^ 2 = b ^ 2 ∧ y * s = (b - x) * t := by
    rw [Set.mem_inter_iff, F.kmem h, F.kmem hw]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨by simpa using h₁, ?_⟩
      apply mul_left_cancel₀ hr.ne'
      linear_combination (h₁ - h₂) / 2
    · rintro ⟨h₁, h₂⟩
      exact ⟨by simpa using h₁, by linear_combination h₁ - 2 * r * h₂⟩
  refine ⟨?_, ⟨F (b * (1 - 2 * s ^ 2)) (2 * b * t * s), (chord _ _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro eq
    have hm : F (-b) 0 ∈ K (F 0 0) (F b 0) := by simp [F.kmem h]
    have e := ((chord _ _).mp ⟨hm, eq ▸ hm⟩).2
    nlinarith
  · linear_combination 4 * b ^ 2 * s ^ 2 * trig
  · ring
  · intro eq
    have hx := (F.inj (show F (b * (1 - 2 * s ^ 2)) (2 * b * t * s) = F b 0 from eq)).2
    exact (show 0 < 2 * b * t * s by positivity).ne' hx
  rintro P ⟨hp, hn⟩
  obtain ⟨x, y, rfl⟩ := F.coords P
  obtain ⟨-, he⟩ := (chord x y).mp hp
  have hnp : F b 0 ≠ F x y := Ne.symm hn
  have hx : b - x ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at he
    have hy := (mul_eq_zero.mp he).resolve_right hs.ne'
    exact hnp (by rw [hy, sub_eq_zero.mp hzero])
  refine ⟨?_, ⟨F 0 (b * t / s), ⟨(hS _ _).mpr rfl, ⟨hnp, ?_⟩⟩, by simp⟩, ?_⟩
  · intro eq
    have hm : F b 0 ∈ S := eq.symm ▸
      (show F b 0 ∈ L (F b 0) (F x y) from ⟨hnp, left_mem_affineSpan_pair ..⟩)
    exact hb.ne' ((hS _ _).mp hm)
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨b / (b - x), ?_⟩
    rw [F.line]
    congr 1
    · field_simp
      ring
    · field_simp
      linear_combination b * he
  rintro O ⟨⟨ho, -, hl⟩, -⟩
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  rw [F.line] at ho ⊢
  have hz := (hS _ _).mp ho
  have hy : 0 + u * (y - 0) = b * t / s := by
    rw [eq_div_iff hs.ne']
    linear_combination u * he - t * hz
  rwa [hy, hz]

lemma axis_dist (hb : 0 < b) : dist (F 0 0) (F b 0) = b := by
  rw [← sq_eq_sq₀ dist_nonneg hb.le, F.dsq]
  simp

/-- On the two final circles, the ordinate y is fixed. It is nonzero
and determines the cosine of the angle at the midpoint. -/
lemma solution (hb : 0 < b) (hc : 0 < c) (hω : 0 < ω) (hω' : ω < π / 2) (hlt : c < b)
    {x y : ℝ} (hsq : x ^ 2 + y ^ 2 = c ^ 2)
    (hy : 2 * b * y * Real.cos ω = (c ^ 2 - b ^ 2) * Real.sin ω) :
    Solves b c ω (F 0 0) (F x y) (F b 0) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hω (by linarith)
  have ht := Real.cos_pos_of_mem_Ioo (x := ω) ⟨by linarith, hω'⟩
  have hdiff : 0 < b ^ 2 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc.le hb.le).mpr hlt)
  have hac := F.axis_dist hb
  have hab : dist (F 0 0) (F x y) = c := by
    rw [← sq_eq_sq₀ dist_nonneg hc.le, F.dsq]
    simpa using hsq
  refine ⟨affineIndependent_iff_not_collinear_set.mpr ?_, hac, hab, ?_⟩
  · intro hcol
    have hn : F 0 0 ≠ F b 0 := fun e => hb.ne (F.inj e).1
    have hline := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
      (show F x y ∈ _ from by simp) hn
    obtain ⟨t, he⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    rw [F.line] at he
    have hzero : 0 = y := by simpa using (F.inj he).2
    rw [← hzero, mul_zero, zero_mul] at hy
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr (sub_pos.mp hdiff)) hs).ne hy.symm
  let M := midpoint ℝ (F x y) (F b 0)
  let a := dist (F 0 0) M
  let m := dist (F x y) M
  obtain ⟨hsum, hd⟩ := median _ _ _ hac hab
  change c ^ 2 + b ^ 2 = 2 * (a ^ 2 + m ^ 2) at hsum
  have hm : 4 * m ^ 2 = (x - b) ^ 2 + y ^ 2 := by
    dsimp [m, M]
    rw [dist_left_midpoint, Real.norm_two, mul_pow, F.dsq]
    ring
  have hprod : (4 * a * m) ^ 2 = (b ^ 2 - c ^ 2) ^ 2 + (2 * b * y) ^ 2 := by
    have hsub : 2 * (a ^ 2 + m ^ 2) - 4 * m ^ 2 = 2 * b * x := by linarith only [hsum, hm, hsq]
    calc
      _ = (2 * (a ^ 2 + m ^ 2)) ^ 2 - (2 * (a ^ 2 + m ^ 2) - 4 * m ^ 2) ^ 2 := by ring
      _ = _ := by
        rw [hsub, ← hsum]
        linear_combination -4 * b ^ 2 * hsq
  have ha : 0 ≤ a := dist_nonneg
  have hm' : 0 ≤ m := dist_nonneg
  have he : 4 * a * m * Real.cos ω = b ^ 2 - c ^ 2 := by
    rw [← sq_eq_sq₀ (by positivity) hdiff.le, mul_pow, hprod, add_mul, ← mul_pow (2 * b * y), hy,
      mul_pow (c ^ 2 - b ^ 2), ← neg_sub (b ^ 2) (c ^ 2), neg_sq, ← mul_add,
      add_comm (Real.cos ω ^ 2), Real.sin_sq_add_cos_sq, mul_one]
  have hp : 4 * a * m ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact hdiff.ne he
  apply Real.injOn_cos ⟨angle_nonneg .., angle_le_pi ..⟩ ⟨hω.le, by linarith⟩
  exact mul_left_cancel₀ hp (hd.symm.trans he.symm)

/-- The last circles intersect exactly when the required ordinate
has magnitude at most c. Equality allows a single point of tangency. -/
lemma lastStep (hb : 0 < b) (hc : 0 < c) (hω : 0 < ω) (hω' : ω < π / 2)
    (hle : b * Real.tan (ω / 2) ≤ c) (hlt : c < b)
    {X : Point} (hax : dist (F 0 0) X = c) :
    step (K (F 0 (b * Real.cos ω / Real.sin ω)) (F b 0)) (K (F 0 0) X) ∅
      fun B => Solves b c ω (F 0 0) B (F b 0) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hω (by linarith)
  have ht := Real.cos_pos_of_mem_Ioo (x := ω) ⟨by linarith, hω'⟩
  let q := Real.tan (ω / 2)
  have hq : 0 < q := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  let d := b * Real.cos ω / Real.sin ω
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * Real.sin ω = b * Real.cos ω := div_mul_cancel₀ _ hs.ne'
  -- At c = bq the two circles touch at (0, -c). As c increases towards b,
  -- their common chord has height y between -c and zero.
  have htangent : b ^ 2 = (b * q) ^ 2 + (2 * d) * (b * q) := by
    have e : d * (2 * q) = b * (1 - q ^ 2) := by
      have h := hd'
      rw [Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
        Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ω (by linarith)] at h
      change d * (2 * q / (1 + q ^ 2)) = b * ((1 - q ^ 2) / (1 + q ^ 2)) at h
      field_simp at h
      simpa [mul_assoc] using h
    linear_combination -b * e
  let y := (c ^ 2 - b ^ 2) / (2 * d)
  have hy : 2 * d * y = c ^ 2 - b ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hyneg : y < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr ((sq_lt_sq₀ hc.le hb.le).mpr hlt)) (by positivity)
  have hypos : -c ≤ y := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * d by positivity)
    have h1 := (sq_le_sq₀ (mul_pos hb hq).le hc.le).mpr hle
    have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * d by positivity)
    linarith only [hy, htangent, h1, h2]
  have hdisc : 0 ≤ c ^ 2 - y ^ 2 := by nlinarith
  have hoc : F 0 d ≠ F b 0 := fun e => hb.ne (F.inj e).1
  have hax' : F 0 0 ≠ X := dist_pos.mp (hax.symm ▸ hc)
  have circles (u v : ℝ) :
      F u v ∈ K (F 0 d) (F b 0) ∩ K (F 0 0) X ↔
        u ^ 2 + v ^ 2 = c ^ 2 ∧ 2 * d * v = c ^ 2 - b ^ 2 := by
    rw [Set.mem_inter_iff, F.kmem hoc]
    change _ ∧ (_ ∧ _) ↔ _
    rw [and_iff_right hax', dist_comm X, hax, ← sq_eq_sq₀ dist_nonneg hc.le, F.dsq]
    simp only [sub_zero]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  refine ⟨?_, ⟨F (√(c ^ 2 - y ^ 2)) y, (circles _ _).mpr ⟨?_, hy⟩, by simp⟩, ?_⟩
  · intro eq
    have hmem : F b 0 ∈ K (F 0 d) (F b 0) := ⟨hoc, rfl⟩
    rw [eq] at hmem
    have hb' := hmem.2
    rw [dist_comm, F.axis_dist hb, dist_comm, hax] at hb'
    exact hlt.ne hb'.symm
  · rw [Real.sq_sqrt hdisc, sub_add_cancel]
  rintro P ⟨hp, -⟩
  obtain ⟨u, v, rfl⟩ := F.coords P
  obtain ⟨h₁, h₂⟩ := (circles u v).mp hp
  apply F.solution hb hc hω hω' hlt h₁
  linear_combination Real.sin ω * h₂ - 2 * v * hd'

end Frame

snip end

problem imo1961_p5 (b c ω : ℝ) (hb : 0 < b) (hc : 0 < c) (hω : 0 < ω) (hω' : ω < π / 2) :
    let feasible := b * Real.tan (ω / 2) ≤ c ∧ c < b
    ((∃ A B C, Solves b c ω A B C) ↔ feasible) ∧
    (feasible → ∀ A C X W : Point, dist A C = b → dist A X = c → ∠ C A W = ω →
      vertex.Wins (fun B => Solves b c ω A B C) ![A, C, X, W]) ∧
    (∀ A B C, Solves b c ω A B C →
      (b * Real.tan (ω / 2) = c ↔ equalityCase A B C)) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ _ _ sol => (bounds hb hc hω hω' sol).2⟩
  · rintro ⟨A, B, C, sol⟩
    exact (bounds hb hc hω hω' sol).1
  · rintro ⟨hle, hlt⟩
    obtain ⟨-, ⟨B, hB⟩, win⟩ :=
      standard.lastStep hb hc hω hω' hle hlt (standard.axis_dist hc)
    exact ⟨_, B, _, win B hB⟩
  rintro ⟨hle, hlt⟩ A C X W hac hax hang
  obtain ⟨F, r, hr, rfl, rfl, rfl⟩ := frameOfAngle A C W hb hω hω' hac hang
  let A := F 0 0
  let C := F b 0
  let W := F (r * Real.cos ω) (r * Real.sin ω)
  change step (L A C) (K A C) {C} fun D =>
    step (K C D) (K D C) ∅ fun U =>
    step (K C D) (K D C) {U} fun V =>
    step (K A C) (K W C) {C} fun P =>
    step (L U V) (L C P) ∅ fun O =>
    step (K O C) (K A X) ∅ fun B => Solves b c ω A B C
  apply F.opposite hb
  refine F.bisector hb
    (fun S => step (K A C) (K W C) {C} fun P =>
      step S (L C P) ∅ fun O =>
      step (K O C) (K A X) ∅ fun B => Solves b c ω A B C) ?_
  intro S hS
  have ht := Real.cos_pos_of_mem_Ioo (x := ω) ⟨by linarith, hω'⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hω (by linarith)
  exact F.center hb hr ht hs (Real.sin_sq_add_cos_sq ω) S hS _
    (F.lastStep hb hc hω hω' hle hlt hax)

end Imo1961P5
