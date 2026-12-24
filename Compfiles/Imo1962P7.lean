/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1962, Problem 7

Prove that a tetrahedron is regular if and only if there exist five
distinct spheres each tangent to the six lines containing its edges.
-/

namespace Imo1962P7

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open AffineSubspace

abbrev I := Fin 4

/-- All contacts are allowed on the extensions as well as the edges. -/
def FiveSpheres (T : AffineBasis I ℝ Pt) : Prop :=
  ∃ S : Fin 5 → Sphere Pt, Function.Injective S ∧
    ∀ a, 0 < (S a).radius ∧ ∀ i j, i ≠ j → (S a).IsTangent line[ℝ, T i, T j]

snip begin

-- Classification by the longest tangent segment, following
-- https://eulersolve.org/imo/1962/7/.
variable (T : AffineBasis I ℝ Pt)

private lemma strict {i j k : I} (hi : j ≠ i) (hk : j ≠ k) :
    dist (T i) (T k) < dist (T i) (T j) + dist (T j) (T k) := by
  rw [dist_lt_dist_add_dist_iff]
  intro h
  obtain ⟨t,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.mem_affineSpan
  have p := congrArg (T.coord j) e
  rw [AffineMap.apply_lineMap, T.coord_apply_ne hi, T.coord_apply_ne hk,
    AffineMap.lineMap_same_apply, T.coord_apply_eq] at p
  exact zero_ne_one p

private noncomputable def tang (s : Sphere Pt) (i : I) :=
  √(dist (T i) s.center ^ 2 - s.radius ^ 2)

private lemma lengths (s : Sphere Pt) {i j : I} (h : s.IsTangent line[ℝ, T i, T j]) :
    dist (T i) (T j) = tang T s i + tang T s j ∨
    dist (T i) (T j) = tang T s i - tang T s j ∨
    dist (T i) (T j) = tang T s j - tang T s i := by
  obtain ⟨p,hp⟩ := h
  have a := hp.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ (T i) (T j))
  have b := hp.dist_sq_eq_of_mem (right_mem_affineSpan_pair ℝ (T i) (T j))
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp.mem_space
  rw [tang, tang, a, b, add_sub_cancel_left, add_sub_cancel_left, Real.sqrt_sq dist_nonneg,
    Real.sqrt_sq dist_nonneg, dist_left_lineMap, dist_right_lineMap, Real.norm_eq_abs,
    Real.norm_eq_abs]
  rcases le_total t 0 with ht|ht
  · right; right; rw [abs_of_nonpos ht, abs_of_nonneg (by linarith)]; ring
  rw [abs_of_nonneg ht]
  rcases le_total t 1 with h'|h'
  · left; rw [abs_of_nonneg (by linarith)]; ring
  · right; left; rw [abs_of_nonpos (by linarith)]; ring

/-- With no exceptional vertex all contacts are internal. Otherwise just
the edges through that vertex have external contacts. -/
private def Pattern (t : I → ℝ) (v : Option I) : Prop :=
  ∀ i j, i ≠ j → dist (T i) (T j) =
    if v = some i then t i - t j else if v = some j then t j - t i else t i + t j

private lemma classify (t : I → ℝ) (pos : ∀ i, 0 ≤ t i)
    (edges : ∀ i j, i ≠ j → dist (T i) (T j) = t i + t j ∨
      dist (T i) (T j) = t i - t j ∨ dist (T i) (T j) = t j - t i) :
    ∃ v, Pattern T t v := by
  obtain ⟨a,_,ma⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have inc (i : I) (hi : i ≠ a) : dist (T a) (T i) = t a + t i ∨
      dist (T a) (T i) = t a - t i := by
    rcases edges a i hi.symm with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · linarith [ma i (Finset.mem_univ _), dist_pos.mpr (T.ind.injective.ne hi.symm)]
  have same (i j : I) (hi : i ≠ a) (hj : j ≠ a) (p : dist (T a) (T i) = t a - t i)
      (q : dist (T a) (T j) = t a + t j) : t i = 0 := by
    by_cases ne : i = j
    · subst j; linarith
    have r := strict T hi ne
    rcases edges i j ne with e|e|e <;> linarith [pos i, pos j]
  have face (i j : I) (hi : i ≠ a) (hj : j ≠ a) (ne : i ≠ j) :
      dist (T i) (T j) = t i + t j := by
    have r := strict T hi ne
    have s := strict T hj ne.symm
    rw [dist_comm (T j) (T i)] at s
    rcases inc i hi with p|p <;> rcases inc j hj with q|q <;>
      rcases edges i j ne with e|e|e <;> linarith [pos i,pos j]
  by_cases h : ∀ i, i ≠ a → dist (T a) (T i) = t a + t i
  · refine ⟨none, fun i j ne ↦ ?_⟩
    simp only [reduceCtorEq, ↓reduceIte]
    by_cases hi : i = a
    · subst i; exact h j ne.symm
    by_cases hj : j = a
    · subst j; rw [dist_comm, h i hi, add_comm]
    exact face i j hi hj ne
  · push Not at h
    obtain ⟨i,hi,p⟩ := h
    have all (j : I) (hj : j ≠ a) : dist (T a) (T j) = t a - t j := by
      rcases inc j hj with q|q
      · have r := (inc i hi).resolve_left p
        exact (p (by linarith [same i j hi hj r q])).elim
      · exact q
    refine ⟨some a, fun j k ne ↦ ?_⟩
    by_cases hj : j = a
    · subst j; simp [all k ne.symm]
    by_cases hk : k = a
    · subst k; rw [dist_comm]; simp [ne.symm, all j ne]
    simp [Ne.symm hj,Ne.symm hk,face j k hj hk ne]

private def signed (v : Option I) (i : I) (a : ℝ) := if v = some i then -a else a

private lemma signed_eq {t : I → ℝ} {v : Option I} (h : Pattern T t v)
    {i j : I} (ne : i ≠ j) : signed v i (t i) + signed v j (t j) =
      signed v i (signed v j (dist (T i) (T j))) := by
  rw [h i j ne]
  unfold signed
  split_ifs <;> first | ring1 | grind

private lemma uniqueLengths {t u : I → ℝ} {v : Option I} (h : Pattern T t v)
    (h' : Pattern T u v) : t = u := by
  have eq {i j : I} (ne : i ≠ j) :=
    (signed_eq T h ne).trans (signed_eq T h' ne).symm
  funext i
  obtain ⟨j,k,a,b,c⟩ := (show ∀ i : I, ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i
  have e : signed v i (t i) = signed v i (u i) := by linarith [eq a, eq b, eq c]
  unfold signed at e; split at e <;> linarith

private lemma uniqueSphere {s r : Sphere Pt}
    (hs : 0 < s.radius) (hr : 0 < r.radius)
    (hs' : ∀ i j, i ≠ j → s.IsTangent line[ℝ, T i, T j])
    (hr' : ∀ i j, i ≠ j → r.IsTangent line[ℝ, T i, T j])
    (he : tang T s = tang T r) : s = r := by
  have power (i : I) : dist (T i) s.center ^ 2 - s.radius ^ 2 =
      dist (T i) r.center ^ 2 - r.radius ^ 2 := by
    obtain ⟨j,hj⟩ := exists_ne i
    have a := (hs' i j hj.symm).radius_le_dist_center (left_mem_affineSpan_pair ..)
    have b := (hr' i j hj.symm).radius_le_dist_center (left_mem_affineSpan_pair ..)
    have e := congrArg (fun t : I → ℝ ↦ (t i)^2) he
    dsimp [tang] at e
    rwa [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at e
  have all (P : Pt) : dist P s.center ^ 2 - dist P r.center ^ 2 =
      s.radius ^ 2 - r.radius ^ 2 := by
    have sum := T.sum_coord_apply_eq_one P
    conv_lhs => rw [← T.affineCombination_coord_eq_self P,
      dist_affineCombination_const_sq _ _ sum, dist_affineCombination_const_sq _ _ sum,
      sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    conv_rhs => rw [← one_mul (s.radius ^ 2 - _), ← sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub]
    congr 1
    linarith [power i]
  have a := all s.center
  have b := all r.center
  rw [dist_self] at a
  rw [dist_self, dist_comm] at b
  exact Sphere.ext (dist_eq_zero.mp (by nlinarith)) (by nlinarith)

/-- Opposite sums in the signed edge lengths agree for each pattern. -/
private lemma opposite {t : I → ℝ} {v : Option I} (h : Pattern T t v) :
    let d := fun i j ↦ signed v i (signed v j (dist (T i) (T j)))
    d 0 1 + d 2 3 = d 0 2 + d 1 3 ∧ d 0 1 + d 2 3 = d 0 3 + d 1 2 := by
  dsimp only
  rw [← signed_eq T h (show (0 : I) ≠ 1 by decide),
    ← signed_eq T h (show (2 : I) ≠ 3 by decide),
    ← signed_eq T h (show (0 : I) ≠ 2 by decide),
    ← signed_eq T h (show (1 : I) ≠ 3 by decide),
    ← signed_eq T h (show (0 : I) ≠ 3 by decide),
    ← signed_eq T h (show (1 : I) ≠ 2 by decide)]
  constructor <;> ring

private lemma regular (h : FiveSpheres T) :
    ∃ d, ∀ i j, i ≠ j → dist (T i) (T j) = d := by
  obtain ⟨S,inj,hS⟩ := h
  choose f hf using fun a ↦ classify T (tang T (S a)) (fun _ ↦ Real.sqrt_nonneg _)
    (fun i j ne ↦ lengths T _ ((hS a).2 i j ne))
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j e ↦ inj (uniqueSphere T (hS i).1 (hS j).1 (hS i).2 (hS j).2
      (uniqueLengths T (hf i) (e.symm ▸ hf j))), by simp [I]⟩
  have get (v : Option I) : ∃ t, Pattern T t v := by
    obtain ⟨i,rfl⟩ := bij.surjective v
    exact ⟨_,hf i⟩
  choose t ht using get
  have a := opposite T (ht none)
  have b := opposite T (ht (some 0))
  have c := opposite T (ht (some 1))
  have d := opposite T (ht (some 2))
  norm_num [signed, I] at a b c d
  refine ⟨dist (T 0) (T 1), fun i j ne ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | linarith! | rw [dist_comm]; linarith!

private lemma tangent (s : Sphere Pt) (A B : Pt) (t : ℝ) (hr : 0 < s.radius)
    (ha : dist A s.center ^ 2 = s.radius^2 + (t * dist A B)^2)
    (hb : dist B s.center ^ 2 = s.radius^2 + ((1-t) * dist A B)^2) :
    s.IsTangent line[ℝ, A, B] := by
  let v := B -ᵥ A
  let w := A -ᵥ s.center
  let X := AffineMap.lineMap A B t
  rw [dist_comm A B, dist_eq_norm_vsub V, dist_eq_norm_vsub V] at ha hb
  have e : ⟪v,w⟫ = -t*‖v‖^2 := by
    have eq : ‖v+w‖^2 = s.radius^2 + ((1-t)*‖v‖)^2 := by
      unfold v w; rwa [vsub_add_vsub_cancel]
    rw [norm_add_sq_real] at eq
    change ‖w‖^2 = s.radius^2 + (t*‖v‖)^2 at ha
    linarith
  have ex : X -ᵥ s.center = t • v + w := vadd_vsub_assoc _ _ _
  have orth : ⟪v, X -ᵥ s.center⟫ = 0 := by
    rw [ex, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, e]
    ring
  refine ⟨X, ?_, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,rfl⟩,
    affineSpan_pair_le_of_mem_of_mem ?_ ?_⟩
  · change dist X s.center = s.radius
    have h : dist X s.center ^ 2 = s.radius ^ 2 := by
      rw [dist_eq_norm_vsub V, ex, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, real_inner_smul_left, e]
      change ‖w‖^2 = s.radius^2 + (t*‖v‖)^2 at ha
      linarith
    nlinarith [dist_nonneg (x := X) (y := s.center)]
  · rw [Sphere.mem_orthRadius_iff_inner_left,
      show A -ᵥ X = -(t • v) by rw [← neg_vsub_eq_vsub_rev, show X -ᵥ A = t • v by
        unfold X; rw [AffineMap.lineMap_apply, vadd_vsub]]]
    rw [inner_neg_left, real_inner_smul_left, orth, mul_zero, neg_zero]
  · rw [Sphere.mem_orthRadius_iff_inner_left, ← vsub_add_vsub_cancel B A X,
      inner_add_left, show A -ᵥ X = -(t • v) by
        rw [← neg_vsub_eq_vsub_rev, show X -ᵥ A = t • v by
          unfold X; rw [AffineMap.lineMap_apply, vadd_vsub]]]
    rw [inner_neg_left, real_inner_smul_left, orth, mul_zero, neg_zero, add_zero]

-- One center is the centroid. The other four are its images by
-- homotheties of ratio three about the vertices.
private lemma centers {d : ℝ} (hd : ∀ i j, i ≠ j → dist (T i) (T j) = d) :
    ∃ G : Pt, ∀ i, dist G (T i) ^ 2 = 3/8 * d^2 := by
  let w : I → ℝ := fun _ ↦ 1/4
  have sum : ∑ i, w i = 1 := by norm_num [w,I]
  have e (i j : I) : dist (T i) (T j) = if i = j then 0 else d := by
    split
    · subst j; simp
    · apply hd; assumption
  refine ⟨Finset.univ.affineCombination ℝ T w, fun i ↦ ?_⟩
  rw [dist_affineCombination_const_sq _ _ sum]
  fin_cases i <;> norm_num [I, Fin.sum_univ_four, e, w] <;> ring

private lemma outer {d : ℝ} (hd : ∀ i j, i ≠ j → dist (T i) (T j) = d)
    (G : Pt) (h : ∀ i, dist G (T i) ^ 2 = 3/8 * d^2) (a i : I) :
    dist (AffineMap.lineMap (T a) G (3 : ℝ)) (T i) ^ 2 =
      if a = i then 27/8*d^2 else 11/8*d^2 := by
  have e := h a
  have u := h i
  rw [dist_eq_norm_vsub V] at e u
  rw [AffineMap.lineMap_apply, dist_eq_norm_vsub V, vadd_vsub_assoc, norm_add_sq_real,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  split
  next eq => subst i; simp; linarith
  next ne =>
    have l := hd a i ne
    rw [dist_eq_norm_vsub V] at l
    rw [← vsub_add_vsub_cancel G (T a) (T i), norm_add_sq_real, l] at u
    rw [l]
    linarith

snip end

problem imo1962_p7 (T : AffineBasis (Fin 4) ℝ Pt) :
    FiveSpheres T ↔ ∃ d, ∀ i j, i ≠ j → dist (T i) (T j) = d := by
  refine ⟨regular T, ?_⟩
  rintro ⟨d,hd⟩
  have h : 0 < d := by
    rw [← hd 0 1 (by decide)]
    exact dist_pos.mpr (T.ind.injective.ne (by decide))
  obtain ⟨G,hG⟩ := centers T hd
  let r := √(d^2/8)
  have hr : 0 < r := by unfold r; positivity
  have sq : r^2 = d^2/8 := Real.sq_sqrt (by positivity)
  let S : Option I → Sphere Pt
    | none => ⟨G,r⟩
    | some a => ⟨AffineMap.lineMap (T a) G (3 : ℝ),3*r⟩
  have inj : Function.Injective S := by
    rintro (_|a) (_|b) eq
    · rfl
    · have : r = 3*r := congrArg Sphere.radius eq
      linarith
    · have : 3*r = r := congrArg Sphere.radius eq
      linarith
    · by_contra ne
      have ab : b ≠ a := by rintro rfl; contradiction
      have e := congrArg (fun s : Sphere Pt ↦ dist s.center (T a) ^ 2) eq
      simp only [S, outer T hd G hG, ab, ↓reduceIte] at e
      nlinarith
  let e : Fin 5 ≃ Option I := (Fintype.equivFinOfCardEq (by simp [I])).symm
  refine ⟨S ∘ e, inj.comp e.injective, fun a ↦ ?_⟩
  rw [Function.comp_apply]
  cases e a with
  | none =>
    refine ⟨hr, fun i j ne ↦ tangent _ _ _ (1/2) hr ?_ ?_⟩
    · change dist (T i) G ^ 2 = r^2 + _
      rw [dist_comm, hG, hd i j ne, sq]; ring
    · change dist (T j) G ^ 2 = r^2 + _
      rw [dist_comm, hG, hd i j ne, sq]; ring
  | some b =>
    have p : 0 < (S (some b)).radius := show 0 < 3*r by positivity
    refine ⟨p, fun i j ne ↦ ?_⟩
    refine tangent _ _ _ (if b = i then 3/2 else if b = j then -1/2 else 1/2) p ?_ ?_ <;>
      dsimp only [S] <;>
      rw [dist_comm, outer T hd G hG, hd i j ne, mul_pow, sq] <;>
      split_ifs <;> first | ring1 | grind

end Imo1962P7
