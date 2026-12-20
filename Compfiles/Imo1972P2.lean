/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1972, Problem 2

Prove that if n ≥ 4, every quadrilateral that can be inscribed in a circle can
be dissected into n quadrilaterals each of which is inscribable in a circle.
-/

namespace Imo1972P2

open EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def IsCyclicQuad (Q : Set E) : Prop :=
  ∃ S : Set E, S.ncard = 4 ∧ Concyclic S ∧ Q = convexHull ℝ S

snip begin

/- The construction is inspired by John Scholes' trapezoid argument
https://prase.cz/kalva/imo/isoln/isoln722.html

Use two adjacent sides as coordinate axes. In these coordinates the vertices
in order are O = (0,0), A = (1,0), B = (b,d), C = (0,1). The map back to
the original plane need not preserve angles, so we keep track of the metric.

Choose a point P near O. From P draw a horizontal segment to AB and a
vertical segment to BC. Two more segments to OA and OC make the pieces at A
and C isosceles trapezoids. The formula in `construct` ensures the pieces at
O and B are cyclic too. Subdivide the trapezoid at A into n - 3 strips.

The first part of the proof verifies a general test for a dissection.
`Tiling.finish` turns an identity of signed crossing counts in coordinates
into coverage and disjoint relative interiors in the ambient space. -/

section

open scoped RealInnerProductSpace
open Set

abbrev Pt := ℝ × ℝ

def turn (a b z : Pt) : ℝ :=
  (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1)

lemma rotate (a b c : Pt) : turn a b c = turn b c a := by unfold turn; ring

lemma reverse (a b z : Pt) : turn b a z = -turn a b z := by unfold turn; ring

/- To certify a dissection we count signed crossings of a horizontal ray.
Internal edges cancel. The half-open convention counts a vertex only once. -/
noncomputable def cross (a b z : Pt) : ℤ :=
  if a.2 ≤ z.2 ∧ z.2 < b.2 ∧ 0 < turn a b z then 1
  else if b.2 ≤ z.2 ∧ z.2 < a.2 ∧ turn a b z < 0 then -1 else 0

lemma cancel (a b z : Pt) : cross a b z + cross b a z = 0 := by
  unfold cross
  rw [reverse a b]
  split_ifs <;> grind

lemma in_triangle {a b c z : Pt} (h : 0 < turn a b c)
    (ha : 0 ≤ turn b c z) (hb : 0 ≤ turn c a z) (hc : 0 ≤ turn a b z)
    {s : Set Pt} (hs : Convex ℝ s) (h₁ : a ∈ s) (h₂ : b ∈ s) (h₃ : c ∈ s) : z ∈ s := by
  let w : Fin 3 → ℝ := ![turn b c z / turn a b c, turn c a z / turn a b c,
    turn a b z / turn a b c]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w] <;> positivity
  have hw' : ∑ i, w i = 1 := by
    simp [Fin.sum_univ_three, w]
    field_simp
    unfold turn
    ring
  have hp : ∀ i ∈ Finset.univ, ![a,b,c] i ∈ s := by
    intro i _
    fin_cases i <;> simp [h₁, h₂, h₃]
  have he : ∑ i, w i • ![a,b,c] i = z := by
    ext <;> simp [Fin.sum_univ_three, w] <;> field_simp <;> unfold turn <;> ring
  rw [← he]
  exact hs.sum_mem hw hw' hp

lemma triangle_cross_aux {a b c z : Pt} (h : 0 < turn a b c)
    (hy : (a.2 ≤ z.2 ∧ z.2 < b.2 ∧ c.2 ≤ z.2) ∨
      (z.2 < a.2 ∧ b.2 ≤ z.2 ∧ z.2 < c.2))
    {s : Set Pt} (hs : Convex ℝ s) (h₁ : a ∈ s) (h₂ : b ∈ s) (h₃ : c ∈ s) :
    0 ≤ cross a b z + cross b c z + cross c a z ∧
    (0 < cross a b z + cross b c z + cross c a z → z ∈ s) := by
  have id : turn a b z * (c.2 - z.2) + turn b c z * (a.2 - z.2) +
      turn c a z * (b.2 - z.2) = 0 := by unfold turn; ring
  have ht : turn a b z + turn b c z + turn c a z = turn a b c := by unfold turn; ring
  rcases hy with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · simp only [cross, ha, hb, hc, not_lt.mpr ha, not_lt.mpr hc, not_le.mpr hb,
      true_and, false_and, ite_false, add_zero]
    constructor
    · by_contra! hh
      have e : turn a b z ≤ 0 ∧ turn b c z < 0 := by split_ifs at hh <;> grind
      nlinarith [mul_pos (show 0 < turn c a z by linarith) (sub_pos.mpr hb)]
    · intro hh
      have e : 0 < turn a b z ∧ 0 ≤ turn b c z := by split_ifs at hh <;> grind
      apply in_triangle h e.2 _ e.1.le hs h₁ h₂ h₃
      by_contra! hn
      nlinarith [mul_neg_of_neg_of_pos hn (sub_pos.mpr hb)]
  · simp only [cross, ha, hb, hc, not_le.mpr ha, not_le.mpr hc, not_lt.mpr hb,
      true_and, false_and, ite_false, add_zero]
    constructor
    · by_contra! hh
      have e : turn a b z < 0 ∧ turn b c z ≤ 0 := by split_ifs at hh <;> grind
      nlinarith [mul_neg_of_neg_of_pos e.1 (sub_pos.mpr hc)]
    · intro hh
      have e : 0 ≤ turn a b z ∧ 0 < turn b c z := by split_ifs at hh <;> grind
      apply in_triangle h e.2.le _ e.1 hs h₁ h₂ h₃
      by_contra! hn
      nlinarith [mul_pos e.2 (sub_pos.mpr ha)]

lemma triangle_cross {a b c z : Pt} (h : 0 < turn a b c)
    {s : Set Pt} (hs : Convex ℝ s) (h₁ : a ∈ s) (h₂ : b ∈ s) (h₃ : c ∈ s) :
    0 ≤ cross a b z + cross b c z + cross c a z ∧
    (0 < cross a b z + cross b c z + cross c a z → z ∈ s) := by
  by_cases h₄ : (a.2 ≤ z.2 ∧ z.2 < b.2 ∧ c.2 ≤ z.2) ∨
      (z.2 < a.2 ∧ b.2 ≤ z.2 ∧ z.2 < c.2)
  · exact triangle_cross_aux h h₄ hs h₁ h₂ h₃
  rw [rotate] at h
  by_cases h₅ : (b.2 ≤ z.2 ∧ z.2 < c.2 ∧ a.2 ≤ z.2) ∨
      (z.2 < b.2 ∧ c.2 ≤ z.2 ∧ z.2 < a.2)
  · rw [show cross a b z + cross b c z + cross c a z =
        cross b c z + cross c a z + cross a b z by abel]
    exact triangle_cross_aux h h₅ hs h₂ h₃ h₁
  rw [rotate] at h
  by_cases h₆ : (c.2 ≤ z.2 ∧ z.2 < a.2 ∧ b.2 ≤ z.2) ∨
      (z.2 < c.2 ∧ a.2 ≤ z.2 ∧ z.2 < b.2)
  · rw [show cross a b z + cross b c z + cross c a z =
        cross c a z + cross a b z + cross b c z by abel]
    exact triangle_cross_aux h h₆ hs h₃ h₁ h₂
  have h₇ : (a.2 ≤ z.2 ∧ b.2 ≤ z.2 ∧ c.2 ≤ z.2) ∨
      (z.2 < a.2 ∧ z.2 < b.2 ∧ z.2 < c.2) := by grind
  rcases h₇ with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · simp [cross, not_lt.mpr ha, not_lt.mpr hb, not_lt.mpr hc]
  · simp [cross, not_le.mpr ha, not_le.mpr hb, not_le.mpr hc]

lemma neg_product {x y : ℝ} (h : 0 < x) : x * y < 0 ↔ y < 0 := by
  simpa using (mul_lt_mul_iff_right₀ h : x * y < x * 0 ↔ y < 0)

lemma split_cross {a b p : Pt} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hp : p = (1 - t) • a + t • b) (z : Pt) :
    cross a p z + cross p b z = cross a b z := by
  have e : p.2 = (1 - t) * a.2 + t * b.2 := by simp [hp]
  have h₁ : turn a p z = t * turn a b z := by simp [turn, hp]; ring
  have h₂ : turn p b z = (1 - t) * turn a b z := by simp [turn, hp]; ring
  have lo : a.2 ≤ z.2 → b.2 ≤ z.2 → p.2 ≤ z.2 := by
    intro ha hb
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'.le)]
  have hi : z.2 < a.2 → z.2 < b.2 → z.2 < p.2 := by
    intro ha hb
    nlinarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr ht')]
  simp only [cross, h₁, h₂, mul_pos_iff_of_pos_left ht, neg_product ht,
    mul_pos_iff_of_pos_left (sub_pos.mpr ht'), neg_product (sub_pos.mpr ht')]
  grind

structure Quad where
  a : Pt
  b : Pt
  c : Pt
  d : Pt

namespace Quad

variable (q : Quad)

/-- All four turns are strictly counterclockwise. -/
def good : Prop :=
  0 < turn q.a q.b q.c ∧ 0 < turn q.b q.c q.d ∧
  0 < turn q.c q.d q.a ∧ 0 < turn q.d q.a q.b

def corners : Set Pt := {q.a, q.b, q.c, q.d}

noncomputable def count (z : Pt) : ℤ :=
  cross q.a q.b z + cross q.b q.c z + cross q.c q.d z + cross q.d q.a z

/-- Split along a diagonal to see that the count is nonnegative everywhere
and vanishes outside the quadrilateral. -/
lemma bound (h : q.good) (z : Pt) :
    0 ≤ q.count z ∧ (0 < q.count z → z ∈ convexHull ℝ q.corners) := by
  have m : ∀ x ∈ q.corners, x ∈ convexHull ℝ q.corners := fun _ hx => subset_convexHull _ _ hx
  have ha := m q.a (by simp [corners])
  have hb := m q.b (by simp [corners])
  have hc := m q.c (by simp [corners])
  have hd := m q.d (by simp [corners])
  have h₁ := triangle_cross (z := z) h.1 (convex_convexHull ℝ _) ha hb hc
  have h₂ := triangle_cross (z := z) h.2.2.1 (convex_convexHull ℝ _) hc hd ha
  unfold count
  have := cancel q.a q.c z
  grind

open Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An affine function minimized at a relative interior point is constant. -/
lemma support (F : Pt →ᵃ[ℝ] G) (inj : Function.Injective F) {z : Pt}
    (hz : F z ∈ intrinsicInterior ℝ (F '' convexHull ℝ q.corners))
    (f : Pt → ℝ) (hf : ∀ x y : Pt, ∀ t : ℝ,
      f ((1-t) • x + t • y) = (1-t) * f x + t * f y)
    (hn : ∀ p ∈ q.corners, 0 ≤ f p) :
    0 < f z ∨ ∀ p ∈ q.corners, f p = 0 := by
  have h : convexHull ℝ q.corners ⊆ {p | 0 ≤ f p} := by
    apply convexHull_min (fun p hp => hn p hp)
    intro x hx y hy a b ha hb hab
    change 0 ≤ f (a • x + b • y)
    rw [show a = 1-b by linarith, hf]
    exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg hb hy)
  let s := F '' convexHull ℝ q.corners
  obtain ⟨w, hw, ew⟩ := mem_intrinsicInterior.mp hz
  by_cases hp : 0 < f z
  · exact Or.inl hp
  right
  intro p hp'
  have hm : F p ∈ s := mem_image_of_mem F (subset_convexHull _ _ hp')
  let g : ℝ → affineSpan ℝ s := fun t =>
    ⟨AffineMap.lineMap (F z) (F p) t, AffineMap.lineMap_mem t
      (mem_affineSpan _ (intrinsicInterior_subset hz)) (mem_affineSpan _ hm)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    change Continuous (fun t : ℝ => AffineMap.lineMap (F z) (F p) t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hg0 : g 0 = w := Subtype.ext (by simp [g, ew])
  have lim : Tendsto g (𝓝[<] 0) (𝓝 w) := hg0 ▸ (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), (g t : G) ∈ s := lim.eventually (mem_interior_iff_mem_nhds.mp hw)
  obtain ⟨t, ht, u, hu, hu'⟩ := (eventually_mem_nhdsWithin.and ev).exists
  change t < 0 at ht
  change F u = AffineMap.lineMap (F z) (F p) t at hu'
  rw [← F.apply_lineMap, inj.eq_iff, AffineMap.lineMap_apply_module] at hu'
  have hu₀ : 0 ≤ f u := h hu
  rw [hu', hf] at hu₀
  nlinarith [hn p hp', mul_nonpos_of_nonpos_of_nonneg ht.le (hn p hp')]

/-- A relative interior point is strictly to the left of each directed edge.
At least one edge crosses its height upwards, and none contributes negatively. -/
lemma full (F : Pt →ᵃ[ℝ] G) (inj : Function.Injective F) (h : q.good) {z : Pt}
    (hz : F z ∈ intrinsicInterior ℝ (F '' convexHull ℝ q.corners)) : 0 < q.count z := by
  have side (a b c d : Pt) (he : q.corners = {a,b,c,d}) (hc : 0 < turn a b c)
      (hd : 0 < turn d a b) : 0 < turn a b z := by
    rw [rotate] at hd
    apply (q.support F inj hz (turn a b) (by intros; simp [turn]; ring) ?_).resolve_right
    · intro hx
      exact hc.ne' (hx c (by simp [he]))
    · simp [he, hc.le, hd.le, show turn a b a = 0 by simp [turn],
        show turn a b b = 0 by unfold turn; ring]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have e₁ := side _ _ _ _ rfl h₁ h₄
  have e₂ := side _ _ _ _ (by unfold corners; ext; simp; tauto) h₂ h₁
  have e₃ := side _ _ _ _ (by unfold corners; ext; simp; tauto) h₃ h₂
  have e₄ := side _ _ _ _ (by unfold corners; ext; simp; tauto) h₄ h₃
  have hi : ¬ (q.a.2 ≤ z.2 ∧ q.b.2 ≤ z.2 ∧ q.c.2 ≤ z.2 ∧ q.d.2 ≤ z.2) := by
    intro hh
    have hh' := q.support F inj hz (fun p => z.2 - p.2) (by intros; simp; ring)
      (by simp [corners]; grind)
    simp [corners, sub_eq_zero] at hh'
    unfold turn at h₁
    simp [← hh'.1, ← hh'.2.1, ← hh'.2.2.1] at h₁
  have lo : ¬ (z.2 < q.a.2 ∧ z.2 < q.b.2 ∧ z.2 < q.c.2 ∧ z.2 < q.d.2) := by
    intro hh
    have hh' := q.support F inj hz (fun p => p.2 - z.2) (by intros; simp; ring)
      (by simp [corners]; grind)
    simp [corners] at hh'
    grind
  simp only [count, cross, e₁, e₂, e₃, e₄, not_lt.mpr e₁.le, not_lt.mpr e₂.le,
    not_lt.mpr e₃.le, not_lt.mpr e₄.le, and_true, and_false, ite_false]
  grind

end Quad

/-- To cover a convex polygon by a closed set it suffices to cover its interior. -/
lemma cover (q : Quad) (h : q.good) {s : Set Pt} (hs : IsClosed s)
    (hc : ∀ z, 0 < q.count z → z ∈ s) : convexHull ℝ q.corners ⊆ s := by
  have cv := convex_convexHull ℝ q.corners
  have ne : (convexHull ℝ q.corners).Nonempty :=
    ⟨q.a, subset_convexHull _ _ (by simp [Quad.corners])⟩
  obtain ⟨x, hx⟩ := ne.intrinsicInterior cv
  intro y hy
  have sub : openSegment ℝ x y ⊆ s := by
    intro z hz
    apply hc
    apply q.full (AffineMap.id ℝ Pt) Function.injective_id h
    simpa using cv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx (subset_intrinsicClosure hy) hz
  apply closure_minimal sub hs
  rw [closure_openSegment]
  exact right_mem_segment ..

def Tiling (F : Pt →ᵃ[ℝ] E) (q : Quad) (n : ℕ) : Prop :=
  ∃ p : Fin n → Quad, (∀ i, (p i).good ∧ IsCyclicQuad (F '' convexHull ℝ (p i).corners)) ∧
    ∀ z, ∑ i, (p i).count z = q.count z

variable {F : Pt →ᵃ[ℝ] E} {q : Quad} {n : ℕ}

lemma Tiling.finish (ht : Tiling F q n) (inj : Function.Injective F) (hq : q.good)
    (hu : ∀ z, q.count z ≤ 1) :
    ∃ P : Fin n → Set E, (∀ i, IsCyclicQuad (P i)) ∧
      (⋃ i, P i) = F '' convexHull ℝ q.corners ∧
      Pairwise fun i j =>
        Disjoint (intrinsicInterior ℝ (P i)) (intrinsicInterior ℝ (P j)) := by
  obtain ⟨p,hp,hs⟩ := ht
  have nn (z : Pt) (i : Fin n) := ((p i).bound (hp i).1 z).1
  have cl (r : Quad) : IsClosed (convexHull ℝ r.corners) :=
    Set.Finite.isClosed_convexHull ℝ (by unfold Quad.corners; toFinite_tac)
  refine ⟨fun i => F '' convexHull ℝ (p i).corners, fun i => (hp i).2, ?_, ?_⟩
  · rw [← image_iUnion]
    congr 1
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply cover _ (hp i).1 (cl q)
      intro z hz
      apply (q.bound hq z).2
      rw [← hs]
      exact hz.trans_le (Finset.single_le_sum (fun j _ => nn z j) (Finset.mem_univ i))
    · apply cover q hq (isClosed_iUnion_of_finite fun i => cl (p i))
      intro z hz
      rw [← hs] at hz
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
      exact mem_iUnion.mpr ⟨i, ((p i).bound (hp i).1 z).2 ((nn z i).lt_of_ne hi.symm)⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨z, -, rfl⟩ := intrinsicInterior_subset hi
    have h₁ := (p i).full F inj (hp i).1 hi
    have h₂ := (p j).full F inj (hp j).1 hj
    have h₃ : ∑ k ∈ ({i,j} : Finset (Fin n)), (p k).count z ≤ ∑ k, (p k).count z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => nn z k)
    rw [Finset.sum_pair hij, hs] at h₃
    exact absurd (hu z) (by omega)


/-- In oblique coordinates, the squared norm is a binary quadratic form. -/
structure Chart (F : Pt →ᵃ[ℝ] E) (U V W : ℝ) : Prop where
  inj : Function.Injective F
  metric : ∀ p : Pt, ‖F.linear p‖ ^ 2 = U * p.1^2 + V * p.2^2 + W * p.1 * p.2

variable {U V W : ℝ}

/-- Any linear term in the equation of a circle can be represented by an
inner product with a vector in the plane. -/
lemma linear_term (inj : Function.Injective F) (l m : ℝ) :
    ∃ v : E, ∀ p : Pt, 2 * ⟪v, F.linear p⟫ = l * p.1 + m * p.2 := by
  let e := LinearEquiv.ofInjective F.linear (F.linear_injective_iff.mpr inj)
  let f : Pt →ₗ[ℝ] ℝ := (l / 2) • LinearMap.fst ℝ ℝ ℝ + (m / 2) • LinearMap.snd ℝ ℝ ℝ
  let g := (f.comp e.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℝ F.linear.range).surjective g
  refine ⟨v, fun p => ?_⟩
  change 2 * ⟪v, e p⟫ = _
  rw [← InnerProductSpace.toDual_apply_apply, hv]
  change 2 * f (e.symm (e p)) = _
  simp [f]
  ring

def circle (U V W : ℝ) (q : Quad) : Prop :=
  ∃ l m k : ℝ, ∀ p ∈ q.corners,
    U * p.1^2 + V * p.2^2 + W * p.1 * p.2 = l * p.1 + m * p.2 + k

lemma Chart.cyclic (h : Chart F U V W) (hg : q.good) (he : circle U V W q) :
    IsCyclicQuad (F '' convexHull ℝ q.corners) := by
  refine ⟨F '' q.corners, ?_, ⟨?_, ?_⟩, F.image_convexHull _⟩
  · rw [ncard_image_of_injective _ h.inj, ncard_eq_four]
    have ne {a b c : Pt} (ht : 0 < turn a b c) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [turn, mul_comm] at ht
    have h₁ := ne hg.1
    have h₂ := ne hg.2.1
    have h₃ := ne hg.2.2.1
    exact ⟨q.a,q.b,q.c,q.d,h₁.1,h₁.2.1,h₃.2.2.symm,h₁.2.2,h₂.2.1,h₂.2.2,rfl⟩
  · obtain ⟨l,m,k,hk⟩ := he
    obtain ⟨v,hv⟩ := linear_term h.inj l m
    refine ⟨F 0 + v, √(k + ‖v‖^2), ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [dist_eq_norm, ← sub_sub]
    have ep : F p - F 0 = F.linear p := by simpa using (F.linear_apply_vsub p 0).symm
    rw [ep, ← Real.sqrt_sq (norm_nonneg (F.linear p - v)), norm_sub_sq_real,
      h.metric, hk p hp, real_inner_comm, hv]
    congr 1
    ring
  · have hs : vectorSpan ℝ (F '' q.corners) ≤ F.linear.range := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ
        (mem_image_of_mem F (show q.a ∈ q.corners by simp [Quad.corners]))]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
      exact ⟨_, F.linear_apply_vsub p q.a⟩
    have := finite_vectorSpan_of_finite ℝ
      (show (F '' q.corners).Finite from (show q.corners.Finite by
        unfold Quad.corners; toFinite_tac).image F)
    apply coplanar_iff_finrank_le_two.mpr
    exact (Submodule.finrank_mono hs).trans (F.linear.finrank_range_le.trans
      (by simp [Module.finrank_prod]))


lemma Tiling.add {r s : Quad} (ht : Tiling F q n) (hr : r.good)
    (hc : IsCyclicQuad (F '' convexHull ℝ r.corners))
    (hs : ∀ z, r.count z + q.count z = s.count z) : Tiling F s (n+1) := by
  obtain ⟨p,hp,he⟩ := ht
  refine ⟨Fin.cons r p, ?_, fun z => ?_⟩
  · intro i
    cases i using Fin.cases
    · exact ⟨hr, hc⟩
    · simpa using hp _
  · simp [Fin.sum_univ_succ, he, hs]

/-- A trapezoid with horizontal bases. -/
def strip (a b c d y z : ℝ) : Quad := ⟨(a,y), (b,y), (c,z), (d,z)⟩

lemma strip_good {a b c d y z : ℝ} (h : a < b) (h' : d < c) (hy : y < z) :
    (strip a b c d y z).good := by
  simp only [Quad.good, strip, turn]
  constructor
  · nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hy)]
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hy),
      mul_pos (sub_pos.mpr h') (sub_pos.mpr hy)]

/-- The given equality says that the midpoints of the bases have the same
projection onto the horizontal axis in the original metric. -/
lemma strip_circle {a b c d y z : ℝ} (hy : y < z)
    (hs : U * (a+b) + W*y = U * (d+c) + W*z) :
    circle U V W (strip a b c d y z) := by
  obtain ⟨m,k,hm,hk⟩ : ∃ m k : ℝ, m*y+k = V*y^2 - U*a*b ∧ m*z+k = V*z^2 - U*d*c := by
    let m := (V*z^2 - U*d*c - (V*y^2 - U*a*b)) / (z-y)
    refine ⟨m, V*y^2 - U*a*b - m*y, by ring, ?_⟩
    have he : m * (z-y) = _ := div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')
    linarith
  refine ⟨U * (a+b) + W*y, m, k, ?_⟩
  simp only [Quad.corners, strip, Set.forall_mem_insert, Set.forall_mem_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hs]; linarith
  · rw [hs]; linarith

/-- Parallel cuts preserve the symmetry condition on the two bases. -/
lemma tile_strip (hF : Chart F U V W) {a b c d y z : ℝ}
    (h : a < b) (h' : d < c) (hy : y < z)
    (hs : U * (a+b) + W*y = U * (d+c) + W*z) (m : ℕ) :
    Tiling F (strip a b c d y z) (m+1) := by
  induction m generalizing c d z with
  | zero =>
    have hg := strip_good h h' hy
    exact ⟨fun _ => _, fun _ => ⟨hg, hF.cyclic hg (strip_circle hy hs)⟩, by simp⟩
  | succ m ih =>
    let x := (y+z)/2
    let l := (a+d)/2
    let r := (b+c)/2
    have hl : l < r := by unfold l r; linarith
    have hx : y < x := by unfold x; linarith
    have hx' : x < z := by unfold x; linarith
    have he : U * (a+b) + W*y = U * (l+r) + W*x := by unfold l r x; linarith
    have hg := strip_good hl h' hx'
    apply (ih hl hx he).add hg (hF.cyclic hg (strip_circle hx' (he.symm.trans hs)))
    intro p
    have e₁ := split_cross (a := (b,y)) (b := (c,z)) (p := (r,x)) (t := 1/2)
      (by norm_num) (by norm_num) (by ext <;> simp [r,x] <;> ring) p
    have e₂ := split_cross (a := (d,z)) (b := (a,y)) (p := (l,x)) (t := 1/2)
      (by norm_num) (by norm_num) (by ext <;> simp [l,x] <;> ring) p
    simp only [Quad.count, strip]
    linarith [cancel (l,x) (r,x) p]


lemma Tiling.four {r s t outer : Quad} (ht : Tiling F q n)
    (hr : r.good) (hr' : IsCyclicQuad (F '' convexHull ℝ r.corners))
    (hs : s.good) (hs' : IsCyclicQuad (F '' convexHull ℝ s.corners))
    (hu : t.good) (hu' : IsCyclicQuad (F '' convexHull ℝ t.corners))
    (he : ∀ z, r.count z + (s.count z + (t.count z + q.count z)) = outer.count z) :
    Tiling F outer (n+3) := by
  obtain ⟨p,hp,hp'⟩ := ht
  refine ⟨Fin.cons r (Fin.cons s (Fin.cons t p)), ?_, fun z => ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hr,hr'⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨hs,hs'⟩
      | succ i =>
        cases i using Fin.cases with
        | zero => exact ⟨hu,hu'⟩
        | succ i => simpa using hp i
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hp', he]

def outerQuad (b d : ℝ) : Quad := ⟨(0,0), (1,0), (b,d), (0,1)⟩

lemma outer_good {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hs : 1 < b+d) :
    (outerQuad b d).good := by
  simp only [outerQuad, Quad.good, turn]
  constructor
  · linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma outer_bound {b d : ℝ} (hd : 0 < d) (z : Pt) :
    (outerQuad b d).count z ≤ 1 := by
  simp only [outerQuad, Quad.count, cross]
  grind

/-- Choose a small positive parameter so all the cuts are internal. -/
lemma small_parameter (U V b d : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t*b*d*V < 1 ∧ t*b*d*U < 1 ∧
      t*b^2*U < 1 ∧ t*d^2*V < 1 ∧
      d*(t*b*d*V) < 1 + (b-1)*(t*b^2*U) ∧ b*(t*b*d*U) < 1 + (d-1)*(t*d^2*V) := by
  have ev : ∀ᶠ t : ℝ in nhds 0, t*b*d*V < 1 ∧ t*b*d*U < 1 ∧
      t*b^2*U < 1 ∧ t*d^2*V < 1 ∧
      d*(t*b*d*V) < 1 + (b-1)*(t*b^2*U) ∧ b*(t*b*d*U) < 1 + (d-1)*(t*d^2*V) := by
    simp only [Filter.eventually_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ContinuousAt.eventually_lt <;>
      first | fun_prop | norm_num
  exact (eventually_mem_nhdsWithin.and (ev.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), _).exists

/-- The four pieces have common vertex (x,y). The other new vertices
are (s,0), (k,y), (x,l) and (0,r) on the four sides in order. -/
lemma count_four {b d s r k l x y α β : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (hr' : r < 1)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) (hb' : β < 1)
    (hk : k = 1+(b-1)*α) (hl : l = 1+(d-1)*β) (hy : y = d*α) (hx : x = b*β)
    (z : Pt) :
    (Quad.mk (0,0) (s,0) (x,y) (0,r)).count z +
    ((Quad.mk (x,y) (k,y) (b,d) (x,l)).count z +
    ((Quad.mk (0,r) (x,y) (x,l) (0,1)).count z + (strip s 1 k x 0 y).count z)) =
    (outerQuad b d).count z := by
  have e₁ := split_cross (a := (0,0)) (b := (1,0)) (p := (s,0)) hs hs'
    (by ext <;> simp) z
  have e₂ := split_cross (a := (1,0)) (b := (b,d)) (p := (k,y)) ha ha'
    (by ext <;> simp [hk,hy] <;> ring) z
  have e₃ := split_cross (a := (0,1)) (b := (b,d)) (p := (x,l)) hb hb'
    (by ext <;> simp [hl,hx] <;> ring) z
  have e₄ := split_cross (a := (0,0)) (b := (0,1)) (p := (0,r)) hr hr'
    (by ext <;> simp) z
  simp only [Quad.count, strip, outerQuad]
  linarith only [e₁,e₂,e₃,e₄,cancel (s,0) (x,y) z, cancel (k,y) (x,y) z,
    cancel (x,l) (x,y) z, cancel (0,r) (x,y) z, cancel (0,1) (b,d) z,
    cancel (0,1) (x,l) z, cancel (x,l) (b,d) z, cancel (0,0) (0,1) z,
    cancel (0,0) (0,r) z, cancel (0,r) (0,1) z]


lemma corner_good {x y k l b d : ℝ} (hk : x < k) (hl : y < l)
    (hb : x < b) (hd : y < d)
    (ht : 0 < turn (k,y) (b,d) (x,l)) :
    (Quad.mk (x,y) (k,y) (b,d) (x,l)).good := by
  refine ⟨?_, ht, ?_, ?_⟩ <;> simp only [turn] <;>
    nlinarith only [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hd),
      mul_pos (sub_pos.mpr hb) (sub_pos.mpr hl), mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl)]

lemma corner_circle {x y k l b d : ℝ}
    (he : U*(b-x)*(b-k) + V*(d-y)*(d-l) + W*(b-x)*(d-y) = 0) :
    circle U V W ⟨(x,y), (k,y), (b,d), (x,l)⟩ := by
  refine ⟨U*(k+x)+W*y, V*(l+y)+W*x, -U*x*k - V*y*l - W*x*y, ?_⟩
  simp only [Quad.corners, Set.forall_mem_insert, Set.forall_mem_singleton]
  refine ⟨by ring, by ring, by linarith only [he], by ring⟩

lemma vertical_good {x y r l : ℝ} (hx : 0 < x) (hr : r < 1) (hl : y < l) :
    (Quad.mk (0,r) (x,y) (x,l) (0,1)).good := by
  simp only [Quad.good, turn]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith only [mul_pos hx (sub_pos.mpr hr), mul_pos hx (sub_pos.mpr hl)]

lemma vertical_circle {x y r l : ℝ} (hx : 0 < x)
    (he : V*(r+1) = V*(y+l)+W*x) :
    circle U V W ⟨(0,r), (x,y), (x,l), (0,1)⟩ := by
  obtain ⟨m,k,j,h⟩ := strip_circle (V := U) (U := V) (W := W) (a := r) (b := 1)
    (d := y) (c := l) hx (by simpa using he)
  simp only [Quad.corners, strip, Set.forall_mem_insert, Set.forall_mem_singleton] at h
  refine ⟨k,m,j,?_⟩
  simp only [Quad.corners, Set.forall_mem_insert, Set.forall_mem_singleton]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/- The coordinate axes follow the two sides at the origin. If the opposite
vertex is (b,d), the circle equation is U b (b-1) + V d (d-1) + W b d = 0.
Choose (x,y) = t (b d² V, b² d U). This makes the two trapezoids symmetric
in the original metric and also puts the remaining corners on circles. -/
lemma construct (hF : Chart F U V W) (hU : 0 < U) (hV : 0 < V)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hbd : 1 < b+d)
    (he : U*b*(b-1) + V*d*(d-1) + W*b*d = 0) (m : ℕ) :
    Tiling F (outerQuad b d) (m+4) := by
  obtain ⟨t,ht,hs',hr',ha',hf',hk,hl⟩ := small_parameter U V b d
  let s := t*b*d*V
  let r := t*b*d*U
  let α := t*b^2*U
  let β := t*d^2*V
  let x := d*s
  let y := b*r
  let k := 1 + (b-1)*α
  let l := 1 + (d-1)*β
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < α := by unfold α; positivity
  have hf : 0 < β := by unfold β; positivity
  have hx : 0 < x := mul_pos hd hs
  have hy : 0 < y := mul_pos hb hr
  have ex : x = b*β := by unfold x s β; ring
  have ey : y = d*α := by unfold y r α; ring
  change x < k at hk
  change y < l at hl
  have et : U*(s+1) + W*0 = U*(x+k) + W*y := by
    unfold x y k s r α
    linear_combination -t*b*U*he
  have ev : V*(r+1) = V*(y+l)+W*x := by
    unfold x y l s r β
    linear_combination -t*d*V*he
  have g₁ : (Quad.mk (0,0) (s,0) (x,y) (0,r)).good := by
    apply corner_good hs hr hx hy
    convert mul_pos (mul_pos hs hr) (sub_pos.mpr hbd) using 1
    simp [turn, x, y]
    ring
  have g₂ : (Quad.mk (x,y) (k,y) (b,d) (x,l)).good := by
    apply corner_good hk hl
    · rw [ex]; exact mul_lt_of_lt_one_right hb hf'
    · rw [ey]; exact mul_lt_of_lt_one_right hd ha'
    convert mul_pos (mul_pos (sub_pos.mpr ha') (sub_pos.mpr hf')) (sub_pos.mpr hbd) using 1
    rw [ex, ey]
    simp only [turn, k, l, α, β]
    ring
  have g₃ := vertical_good hx hr' hl
  apply (tile_strip hF hs' hk hy et m).four g₁ (hF.cyclic g₁ ?_)
    g₂ (hF.cyclic g₂ ?_) g₃ (hF.cyclic g₃ (vertical_circle hx ev))
  · exact count_four hs hs' hr hr' ha ha' hf hf' rfl rfl ey ex
  · apply corner_circle
    unfold x y s r
    linear_combination t^2*b^2*d^2*U*V*he
  · apply corner_circle
    rw [ex,ey]
    unfold k l
    linear_combination (1-α)*(1-β)*he


/- It remains to choose the coordinates. Three distinct points on a circle
are affinely independent. With one as origin, the fourth point is a linear
combination of the two others. We permute them to make both coefficients
positive. -/
lemma rays {S : Set E} (h : Cospherical S) {O A C : E}
    (ho : O ∈ S) (ha : A ∈ S) (hc : C ∈ S) (hoa : O ≠ A) (hoc : O ≠ C) (hac : A ≠ C) :
    LinearIndependent ℝ ![A-O,C-O] := by
  have hi := h.affineIndependent_of_mem_of_ne ho ha hc hoa hoc hac
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))] at hi
  convert hi using 1
  funext i
  fin_cases i <;> rfl

lemma coordinates {S : Set E} (h : Concyclic S) (hf : S.Finite) {O A B C : E}
    (ho : O ∈ S) (ha : A ∈ S) (hb : B ∈ S) (hc : C ∈ S)
    (hi : LinearIndependent ℝ ![A-O,C-O]) :
    ∃ b d : ℝ, b • (A-O) + d • (C-O) = B-O := by
  have := finite_vectorSpan_of_finite ℝ hf
  have hr : Set.range ![A-O,C-O] = {A-O,C-O} := by
    ext; simp [or_comm]
  have hd := finrank_span_eq_card hi
  rw [hr, Fintype.card_fin] at hd
  have le : Submodule.span ℝ {A-O,C-O} ≤ vectorSpan ℝ S := by
    apply Submodule.span_le.mpr
    rintro _ (rfl | h')
    · exact vsub_mem_vectorSpan ℝ ha ho
    · rw [Set.mem_singleton_iff] at h'
      subst_vars
      exact vsub_mem_vectorSpan ℝ hc ho
  apply Submodule.mem_span_pair.mp
  rw [Submodule.eq_of_le_of_finrank_le le (hd.symm ▸ h.Coplanar.finrank_le_two)]
  exact vsub_mem_vectorSpan ℝ hb ho

lemma positive_rays {u v w : E}
    (hj : LinearIndependent ℝ ![w,v]) (hk : LinearIndependent ℝ ![w,u])
    {b d : ℝ} (h : b • u + d • v = w) (hp : 0 < b ∨ 0 < d) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x • u + y • v = w) ∨
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x • w + y • v = u) ∨
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x • u + y • w = v) := by
  have hb : b ≠ 0 := by
    intro he
    exact (linearIndependent_fin2.mp hj).2 d (by simpa [he] using h)
  have hd : d ≠ 0 := by
    intro he
    exact (linearIndependent_fin2.mp hk).2 b (by simpa [he] using h)
  rcases lt_or_gt_of_ne hb with hb | hb
  · have hd' := hp.resolve_left (not_lt.mpr hb.le)
    refine Or.inr (Or.inr ⟨-b/d, 1/d, div_pos (neg_pos.mpr hb) hd', by positivity, ?_⟩)
    rw [← h, smul_add, smul_smul, smul_smul, one_div_mul_cancel hd, one_smul,
      ← add_assoc, ← add_smul, show -b/d + 1/d*b = 0 by field_simp; ring, zero_smul, zero_add]
  rcases lt_or_gt_of_ne hd with hd | hd
  · refine Or.inr (Or.inl ⟨1/b, -d/b, by positivity, div_pos (neg_pos.mpr hd) hb, ?_⟩)
    rw [← h, smul_add, smul_smul, smul_smul, one_div_mul_cancel hb.ne', one_smul,
      add_assoc, ← add_smul, show 1/b*d + -d/b = 0 by field_simp; ring, zero_smul, add_zero]
  exact Or.inl ⟨b,d,hb,hd,h⟩

lemma power_identity {S : Set E} (hs : Cospherical S) {O : E} (ho : O ∈ S) :
    ∃ p : E, ∀ x ∈ S, ‖x-O‖^2 = 2 * ⟪x-O,p⟫ := by
  obtain ⟨c,r,hr⟩ := hs
  refine ⟨c-O, fun x hx => ?_⟩
  have he := norm_sub_sq_real (x-O) (c-O)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm c O,
    dist_comm c O, hr x hx, hr O ho] at he
  linarith


lemma arrange {S : Set E} (hn : S.ncard = 4) (hs : Concyclic S) :
    ∃ (O A B C : E) (b d : ℝ), S = {O,A,B,C} ∧ LinearIndependent ℝ ![A-O,C-O] ∧
      0 < b ∧ 0 < d ∧ b • (A-O) + d • (C-O) = B-O := by
  obtain ⟨O,A,B,C,hoa,hob,hoc,hab,hac,hbc,rfl⟩ := Set.ncard_eq_four.mp hn
  have ho : O ∈ ({O,A,B,C} : Set E) := by simp
  have ha : A ∈ ({O,A,B,C} : Set E) := by simp
  have hb : B ∈ ({O,A,B,C} : Set E) := by simp
  have hc : C ∈ ({O,A,B,C} : Set E) := by simp
  have hi := rays hs.Cospherical ho ha hc hoa hoc hac
  have hj := rays hs.Cospherical ho hb hc hob hoc hbc
  have hk := rays hs.Cospherical ho hb ha hob hoa hab.symm
  obtain ⟨b,d,e⟩ := coordinates hs (by toFinite_tac) ho ha hb hc hi
  have hp : 0 < b ∨ 0 < d := by
    obtain ⟨p,hp⟩ := power_identity hs.Cospherical ho
    have e' := hp B hb
    rw [← e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at e'
    have hw : 0 < ‖b • (A-O) + d • (C-O)‖^2 := by
      rw [e]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hob.symm))
    by_contra! hh
    nlinarith only [hw,e',mul_nonpos_of_nonpos_of_nonneg hh.1
        (show 0 ≤ ⟪A-O,p⟫ by nlinarith [hp A ha, sq_nonneg ‖A-O‖]),
      mul_nonpos_of_nonpos_of_nonneg hh.2
        (show 0 ≤ ⟪C-O,p⟫ by nlinarith [hp C hc, sq_nonneg ‖C-O‖])]
  rcases positive_rays hj hk e hp with ⟨x,y,hx,hy,he⟩ | ⟨x,y,hx,hy,he⟩ | ⟨x,y,hx,hy,he⟩
  · exact ⟨O,A,B,C,x,y,rfl,hi,hx,hy,he⟩
  · exact ⟨O,B,A,C,x,y,by ext; simp; tauto,hj,hx,hy,he⟩
  · exact ⟨O,A,C,B,x,y,by ext; simp; tauto,rays hs.Cospherical ho ha hb hoa hob hab,hx,hy,he⟩

noncomputable def frame (O u v : E) : Pt →ᵃ[ℝ] E where
  toFun p := p.1 • u + p.2 • v + O
  linear := {
    toFun p := p.1 • u + p.2 • v
    map_add' := by intros; simp [add_smul]; abel
    map_smul' := by intros; simp [smul_add, mul_smul] }
  map_vadd' := by intros; simp [add_smul]; abel

lemma frame_chart (O : E) {u v : E} (hi : LinearIndependent ℝ ![u,v]) :
    Chart (frame O u v) (‖u‖^2) (‖v‖^2) (2 * ⟪u,v⟫) := by
  constructor
  · intro p q h
    change p.1 • u + p.2 • v + O = q.1 • u + q.2 • v + O at h
    have h' := LinearIndependent.pair_iff.mp hi (p.1-q.1) (p.2-q.2) (by
      rw [sub_smul, sub_smul]
      linear_combination (norm := abel) h)
    exact Prod.ext (sub_eq_zero.mp h'.1) (sub_eq_zero.mp h'.2)
  · intro p
    change ‖p.1 • u + p.2 • v‖^2 = _
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring

lemma normalize {S : Set E} (hn : S.ncard = 4) (hs : Concyclic S) :
    ∃ (F : Pt →ᵃ[ℝ] E) (U V W b d : ℝ), Chart F U V W ∧
      0 < U ∧ 0 < V ∧ 0 < b ∧ 0 < d ∧ 1 < b+d ∧
      U*b*(b-1) + V*d*(d-1) + W*b*d = 0 ∧ F '' (outerQuad b d).corners = S := by
  obtain ⟨O,A,B,C,b,d,rfl,hi,hb,hd,e⟩ := arrange hn hs
  let u := A-O
  let v := C-O
  have hf := frame_chart O hi
  have hU : 0 < ‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hi.ne_zero 0))
  have hV : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (hi.ne_zero 1))
  have huv : 0 < ‖u-v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (hi.injective.ne (show (0 : Fin 2) ≠ 1 by decide))))
  obtain ⟨p,hp⟩ := power_identity hs.Cospherical (show O ∈ ({O,A,B,C} : Set E) by simp)
  have h := hp B (by simp)
  rw [← e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
  have hm := hf.metric (b,d)
  change ‖b • u + d • v‖^2 = ‖u‖^2*b^2 + ‖v‖^2*d^2 + 2*⟪u,v⟫*b*d at hm
  have hc : ‖u‖^2*b*(b-1) + ‖v‖^2*d*(d-1) + 2*⟪u,v⟫*b*d = 0 := by
    unfold u v at *
    linear_combination h - hm - b * hp A (by simp) - d * hp C (by simp)
  have hbd : 1 < b+d := by
    have eq : (b+d-1) * (b*‖u‖^2 + d*‖v‖^2) = b*d*‖u-v‖^2 := by
      rw [norm_sub_sq_real u v]
      linear_combination hc
    by_contra! hh
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh)
      (add_pos (mul_pos hb hU) (mul_pos hd hV)).le
    linarith only [this, eq, mul_pos (mul_pos hb hd) huv]
  refine ⟨_,_,_,_,b,d,hf,hU,hV,hb,hd,hbd,hc,?_⟩
  simp [outerQuad, Quad.corners, frame, e]

end

snip end

problem imo1972_p2 (n : ℕ) (hn : 4 ≤ n) (Q : Set E) (hQ : IsCyclicQuad Q) :
    ∃ P : Fin n → Set E, (∀ i, IsCyclicQuad (P i)) ∧
      (⋃ i, P i) = Q ∧
      Pairwise fun i j =>
        Disjoint (intrinsicInterior ℝ (P i)) (intrinsicInterior ℝ (P j)) := by
  obtain ⟨S, hS, hs, rfl⟩ := hQ
  obtain ⟨F,U,V,W,b,d,hF,hU,hV,hb,hd,hbd,he,rfl⟩ := normalize hS hs
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← F.image_convexHull]
  exact (construct hF hU hV hb hd hbd he m).finish hF.inj
    (outer_good hb hd hbd) (outer_bound hd)

end Imo1972P2
