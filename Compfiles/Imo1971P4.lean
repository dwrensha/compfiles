/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1971, Problem 4

All four faces of tetrahedron ABCD are acute. Consider closed paths
XYZTX with X,Y,Z,T interior to AB,BC,CD,DA respectively.
If ∠DAB + ∠BCD ≠ ∠CDA + ∠ABC prove that no shortest path exists.
In the equality case prove there are infinitely many, all of length
2 AC sin(α/2), where α = ∠BAC + ∠CAD + ∠DAB.
-/

namespace Imo1971P4

open Affine EuclideanGeometry Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open Set
open scoped Topology

abbrev Circuit (P : Type*) := P × P × P × P

def Admissible (A B C D : Pt) (p : Circuit Pt) : Prop :=
  Sbtw ℝ A p.1 B ∧ Sbtw ℝ B p.2.1 C ∧ Sbtw ℝ C p.2.2.1 D ∧ Sbtw ℝ D p.2.2.2 A

noncomputable def perimeter (p : Circuit Pt) : ℝ :=
  dist p.1 p.2.1 + dist p.2.1 p.2.2.1 + dist p.2.2.1 p.2.2.2 + dist p.2.2.2 p.1

def shortest (A B C D : Pt) : Set (Circuit Pt) :=
  {p | Admissible A B C D p ∧ ∀ q, Admissible A B C D q → perimeter p ≤ perimeter q}

snip begin

-- Following the unfolding in https://eulersolve.org/imo/1971/4/.
-- First vary just one vertex of the path.
open Real

private lemma cosine (A B C : Pt) :
    dist A C ^ 2 = dist A B ^ 2 + dist C B ^ 2 - 2 * dist A B * dist C B * cos (∠ A B C) := by
  simpa only [sq] using dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A B C

private lemma rate {A B Y : Pt} {t : ℝ} (ne : A ≠ B) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : AffineMap.lineMap A B t ≠ Y) :
    HasDerivAt (fun s ↦ dist (AffineMap.lineMap A B s) Y)
      (dist A B * cos (∠ A (AffineMap.lineMap A B t) Y)) t := by
  let X := AffineMap.lineMap A B t
  let a := dist A B
  let b := dist Y A
  let c := cos (∠ B A Y)
  let f := fun s : ℝ ↦ (s*a)^2 + b^2 - 2 * (s*a) * b * c
  have form (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : dist (AffineMap.lineMap A B s) Y ^ 2 = f s := by
    rw [cosine _ A, (sbtw_lineMap_iff.mpr ⟨ne,hs⟩).angle_eq_left,
      dist_lineMap_left, Real.norm_eq_abs, abs_of_pos hs.1]
  have dx : 0 < dist X Y := dist_pos.mpr hy
  have ft : f t = dist X Y ^ 2 := (form _ ht).symm
  have df : HasDerivAt f (2 * (t*a)*a - 2*a*b*c) t := by
    have e := (hasDerivAt_id' t).mul_const a
    convert ((e.pow 2).add_const (b^2)).sub (((e.const_mul 2).mul_const b).mul_const c)
      using 1
    ring
  have ed : (2 * (t*a)*a - 2*a*b*c) / (2 * √(f t)) = a * cos (∠ A X Y) := by
    rw [ft, Real.sqrt_sq dx.le, div_eq_iff (by positivity)]
    have g := cosine A X Y
    have ax : dist A X = t*a := by rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [ax, dist_comm A Y, dist_comm Y X] at g
    change b^2 = _ at g
    unfold f at ft
    have e : t * (2 * (t*a)*a - 2*a*b*c - a * cos (∠ A X Y) * (2 * dist X Y)) = 0 := by
      linear_combination ft - g
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ht.1.ne')
  have h := df.sqrt (show f t ≠ 0 by rw [ft]; positivity)
  rw [ed] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [← form s hs, Real.sqrt_sq dist_nonneg]

private lemma balance {A B X Y Z : Pt} (h : Sbtw ℝ A X B) (hy : X ≠ Y) (hz : X ≠ Z)
    (m : ∀ x, Sbtw ℝ A x B → dist x Y + dist x Z ≥ dist X Y + dist X Z) :
    ∠ A X Y = ∠ B X Z := by
  obtain ⟨⟨t,ht,rfl⟩,ne⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  have k : IsLocalMin (fun s : ℝ ↦ dist (AffineMap.lineMap A B s) Y +
      dist (AffineMap.lineMap A B s) Z) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact m _ (sbtw_lineMap_iff.mpr ⟨ne,hs⟩)
  have d := rate (Y := Z) ne.symm (t := 1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    (by rwa [AffineMap.lineMap_apply_one_sub])
  have e := d.comp t ((hasDerivAt_id' t).const_sub 1)
  simp only [Function.comp_def, AffineMap.lineMap_apply_one_sub, dist_comm B A] at e
  have z := k.hasDerivAt_eq_zero ((rate ne ht hy).add e)
  apply Real.injOn_cos ⟨angle_nonneg ..,angle_le_pi ..⟩ ⟨angle_nonneg ..,angle_le_pi ..⟩
  apply mul_left_cancel₀ (dist_pos.mpr ne).ne'
  linarith

private lemma corner {A B C X Y : Pt} (x : Sbtw ℝ B X A) (y : Sbtw ℝ B Y C)
    (h : 0 < ∠ A B C) : X ≠ Y ∧ ∠ A B C + ∠ B Y X + ∠ B X Y = π := by
  have e : ∠ X B Y = ∠ A B C := by rw [x.angle_eq_left, y.angle_eq_right]
  constructor
  · rintro rfl; rw [← e, angle_self_of_ne x.ne_left] at h; exact lt_irrefl _ h
  · rw [← e, angle_comm B X Y]
    exact angle_add_angle_add_angle_eq_pi Y x.ne_left.symm

private lemma necessary {A B C D : Pt} {p : Circuit Pt}
    (ha : 0 < ∠ D A B) (hb : 0 < ∠ A B C) (hc : 0 < ∠ B C D) (hd : 0 < ∠ C D A)
    (h : p ∈ shortest A B C D) : ∠ D A B + ∠ B C D = ∠ C D A + ∠ A B C := by
  obtain ⟨X,Y,Z,W⟩ := p
  obtain ⟨⟨x,y,z,w⟩,m⟩ := h
  dsimp only at x y z w
  obtain ⟨e₁,h₁⟩ := corner x.symm y hb
  obtain ⟨e₂,h₂⟩ := corner y.symm z hc
  obtain ⟨e₃,h₃⟩ := corner z.symm w hd
  obtain ⟨e₄,h₄⟩ := corner w.symm x ha
  have a := balance x e₄.symm e₁ (by
    intro U hu
    have r := m (U,Y,Z,W) ⟨hu,y,z,w⟩
    simp only [perimeter] at r
    rw [dist_comm W X, dist_comm W U] at r
    linarith)
  have b := balance y e₁.symm e₂ (by
    intro U hu
    have r := m (X,U,Z,W) ⟨x,hu,z,w⟩
    simp only [perimeter] at r
    rw [dist_comm X Y, dist_comm X U] at r
    linarith)
  have c := balance z e₂.symm e₃ (by
    intro U hu
    have r := m (X,Y,U,W) ⟨x,y,hu,w⟩
    simp only [perimeter] at r
    rw [dist_comm Y Z, dist_comm Y U] at r
    linarith)
  have d := balance w e₃.symm e₄ (by
    intro U hu
    have r := m (X,Y,Z,U) ⟨x,y,z,hu⟩
    simp only [perimeter] at r
    rw [dist_comm Z W, dist_comm Z U] at r
    linarith)
  linarith

-- In the developed net, a ray at angle u precedes one at angle v.
-- Project the joining segment on the horizontal axis. Equal heights
-- give equality, since 0 < u < v < π fixes its direction.
private lemma project {O A B X Y : Pt} (x : Sbtw ℝ O X A) (y : Sbtw ℝ O Y B)
    {u v : ℝ} (hu : 0 < u) (hv : v < π) (lt : u < v) (h : ∠ A O B = v-u) :
    dist X O * cos u - dist Y O * cos v ≤ dist X Y ∧
    (dist X O * sin u = dist Y O * sin v →
      dist X Y = dist X O * cos u - dist Y O * cos v) := by
  have e := cosine X O Y
  rw [x.angle_eq_left, y.angle_eq_right, h, Real.cos_sub] at e
  have f : dist X Y ^ 2 = (dist X O * cos u - dist Y O * cos v)^2 +
      (dist X O * sin u - dist Y O * sin v)^2 := by
    linear_combination e - dist X O ^ 2 * Real.sin_sq_add_cos_sq u -
      dist Y O ^ 2 * Real.sin_sq_add_cos_sq v
  have n : 0 ≤ dist X Y := dist_nonneg
  constructor
  · nlinarith [sq_nonneg (dist X O * sin u - dist Y O * sin v)]
  intro k
  have p := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt) (show v-u < π by linarith)
  have s := Real.sin_pos_of_pos_of_lt_pi (hu.trans lt) hv
  have z : 0 < dist X O * cos u - dist Y O * cos v := by
    apply pos_of_mul_pos_left _ s.le
    rw [Real.sin_sub] at p
    have r := mul_pos (dist_pos.mpr x.ne_left) p
    linear_combination r - cos v * k
  rw [k, sub_self] at f
  nlinarith

-- Projections of the two sides forming a triangle, with its base
-- inclined at angle u.
private lemma components {A B C : Pt} (ne : A ≠ C) (u : ℝ) :
    let p := ∠ B A C
    let q := ∠ A C B
    dist A B * cos (u+p) - dist C B * cos (u+π-q) = dist A C * cos u ∧
    dist A B * sin (u+p) - dist C B * sin (u+π-q) = dist A C * sin u := by
  have eq : dist A B * cos (∠ B A C) + dist C B * cos (∠ A C B) = dist A C := by
    have a := cosine B A C
    have c := cosine A C B
    rw [dist_comm B C, dist_comm B A, dist_comm C A] at a
    rw [dist_comm B C] at c
    apply mul_left_cancel₀ (dist_pos.mpr ne).ne'
    linarith
  have e := sin_angle_mul_dist_eq_sin_angle_mul_dist A C B
  rw [dist_comm B A] at e
  dsimp only
  rw [cos_sub, sin_sub, cos_add_pi, sin_add_pi, cos_add, sin_add]
  constructor
  · linear_combination cos u * eq + sin u * e
  · linear_combination sin u * eq - cos u * e

/-- The inclinations of AB, CB, CD and AD to the direction of translation
in the unfolded surface. The last two equations give the translation. -/
private structure Net (A B C D : Pt) (L : ℝ) where
  u : ℝ
  v : ℝ
  w : ℝ
  r : ℝ
  hu : 0 < u
  hv : v < π
  hw : 0 < w
  hr : r < π
  a : ∠ D A B = r - u
  b : ∠ A B C = v - u
  c : ∠ B C D = v - w
  d : ∠ C D A = r - w
  huR : u < r
  huV : u < v
  hwV : w < v
  hwR : w < r
  horizontal : dist A B*cos u - dist C B*cos v + dist C D*cos w - dist A D*cos r = L
  vertical : dist A B*sin u - dist C B*sin v + dist C D*sin w - dist A D*sin r = 0

private lemma develop {A B C D : Pt} (ne : A ≠ C)
    (ha : ∠ D A B ∈ Ioo 0 (π/2)) (hb : ∠ A B C ∈ Ioo 0 (π/2))
    (hc : ∠ B C D ∈ Ioo 0 (π/2)) (hd : ∠ C D A ∈ Ioo 0 (π/2))
    (hp : ∠ B A C ∈ Ioo 0 (π/2)) (hq : ∠ A C B ∈ Ioo 0 (π/2))
    (hs : ∠ C A D ∈ Ioo 0 (π/2)) (ht : ∠ D C A ∈ Ioo 0 (π/2))
    (eq : ∠ D A B + ∠ B C D = ∠ C D A + ∠ A B C) :
    Nonempty (Net A B C D (2*dist A C * sin ((∠ B A C + ∠ C A D + ∠ D A B)/2))) := by
  let θ := (π-(∠ B A C + ∠ C A D + ∠ D A B))/2
  have e := angle_add_angle_add_angle_eq_pi B ne.symm
  have f := angle_add_angle_add_angle_eq_pi D ne
  rw [angle_comm C B A] at e
  rw [angle_comm A D C] at f
  obtain ⟨l,m⟩ := components (B := B) ne θ
  obtain ⟨j,k⟩ := components (B := D) ne.symm (-θ)
  rw [cos_neg,dist_comm C A] at j
  rw [sin_neg,dist_comm C A] at k
  have trig : cos θ = sin ((∠ B A C + ∠ C A D + ∠ D A B)/2) := by
    rw [show θ = π/2 - (∠ B A C + ∠ C A D + ∠ D A B)/2 by unfold θ; ring, cos_pi_div_two_sub]
  refine ⟨⟨θ + ∠ B A C, θ + π - ∠ A C B, -θ + ∠ D C A, -θ + π - ∠ C A D,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals try (rw [← trig]; linarith)
  all_goals try linarith only [m,k]
  all_goals unfold θ; linarith [ha.1,ha.2,hb.1,hc.1,hc.2,hd.1,hp.1,hp.2,
    hq.1,hq.2,hs.1,hs.2,ht.1,ht.2]

variable {A B C D : Pt} {L : ℝ}

private lemma splitDist {X : Pt} (h : Sbtw ℝ A X B) :
    dist X A + dist X B = dist A B := by
  rw [dist_comm X A]; exact h.wbtw.dist_add_dist

private def Horizontal (N : Net A B C D L) (p : Circuit Pt) : Prop :=
  let (X,Y,Z,T) := p
  dist X B * sin N.u = dist Y B * sin N.v ∧
  dist Z C * sin N.w = dist Y C * sin N.v ∧
  dist Z D * sin N.w = dist T D * sin N.r ∧
  dist X A * sin N.u = dist T A * sin N.r

private lemma estimate (N : Net A B C D L) {p : Circuit Pt} (h : Admissible A B C D p) :
    L ≤ perimeter p ∧ (Horizontal N p → perimeter p = L) := by
  obtain ⟨X,Y,Z,T⟩ := p
  obtain ⟨x,y,z,t⟩ := h
  dsimp only at x y z t
  obtain ⟨a,a'⟩ := project x.symm y N.hu N.hv N.huV N.b
  obtain ⟨b,b'⟩ := project z y.symm N.hw N.hv N.hwV ((angle_comm ..).trans N.c)
  obtain ⟨c,c'⟩ := project z.symm t N.hw N.hr N.hwR N.d
  obtain ⟨d,d'⟩ := project x t.symm N.hu N.hr N.huR ((angle_comm ..).trans N.a)
  have base := N.horizontal
  rw [← splitDist x, ← splitDist y.symm, ← splitDist z, ← splitDist t.symm] at base
  dsimp only [perimeter]
  rw [dist_comm Y Z, dist_comm T X]
  constructor
  · linarith
  · rintro ⟨u,v,w,r⟩
    rw [a' u,b' v,c' w,d' r]
    linarith

private lemma atHeight (ne : A ≠ B) {u h : ℝ} (pos : 0 < sin u)
    (lo : 0 < h) (hi : h < dist A B * sin u) :
    ∃ X, Sbtw ℝ A X B ∧ dist X A * sin u = h := by
  have p := mul_pos (dist_pos.mpr ne) pos
  let t := h/(dist A B * sin u)
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos lo p,(div_lt_one p).mpr hi⟩
  refine ⟨_,sbtw_lineMap_iff.mpr ⟨ne,ht⟩,?_⟩
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht.1, mul_assoc]
  exact div_mul_cancel₀ _ p.ne'

-- Every horizontal level in an open interval meets all four edges.
private lemma many (N : Net A B C D L) (ab : A ≠ B) (cb : C ≠ B)
    (cd : C ≠ D) (ad : A ≠ D) :
    (shortest A B C D).Infinite ∧ ∀ p ∈ shortest A B C D, perimeter p = L := by
  have su := sin_pos_of_pos_of_lt_pi N.hu (N.huV.trans N.hv)
  have sv := sin_pos_of_pos_of_lt_pi (N.hu.trans N.huV) N.hv
  have sw := sin_pos_of_pos_of_lt_pi N.hw (N.hwR.trans N.hr)
  have sr := sin_pos_of_pos_of_lt_pi (N.hu.trans N.huR) N.hr
  let a := dist A B * sin N.u
  let b := dist C B * sin N.v
  let c := dist C D * sin N.w
  let d := dist A D * sin N.r
  have ha : 0 < a := mul_pos (dist_pos.mpr ab) su
  have hb : 0 < b := mul_pos (dist_pos.mpr cb) sv
  have hc : 0 < c := mul_pos (dist_pos.mpr cd) sw
  have hd : 0 < d := mul_pos (dist_pos.mpr ad) sr
  have net : a - b + c - d = 0 := N.vertical
  have gap : max 0 (a-b) < min a d := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]; exact ⟨⟨ha,hd⟩,by constructor <;> linarith⟩
  have good (h : ℝ) (hh : h ∈ Ioo (max 0 (a-b)) (min a d)) :
      ∃ p, Admissible A B C D p ∧ perimeter p = L ∧ dist p.1 A * sin N.u = h := by
    obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := show (0 < h ∧ a-b < h) ∧ h < a ∧ h < d from
      ⟨max_lt_iff.mp hh.1,lt_min_iff.mp hh.2⟩
    have l : 0 < h-(a-b) := by linarith
    have m : h-(a-b) < b := by linarith
    have n : h-(a-b) < c := by linarith
    obtain ⟨X,x,XA⟩ := atHeight ab su h₀ h₂
    obtain ⟨Y,y,YC⟩ := atHeight cb sv l m
    obtain ⟨Z,z,ZC⟩ := atHeight cd sw l n
    obtain ⟨T,t,TA⟩ := atHeight ad sr h₀ h₃
    have ok : Admissible A B C D (X,Y,Z,T) := ⟨x,y.symm,z,t.symm⟩
    refine ⟨_,ok,(estimate N ok).2 ?_,XA⟩
    have u := congrArg (· * sin N.u) (splitDist x)
    have v := congrArg (· * sin N.v) (splitDist y)
    have w := congrArg (· * sin N.w) (splitDist z)
    have r := congrArg (· * sin N.r) (splitDist t)
    dsimp only [a,b,c,d] at net YC ZC
    refine ⟨?_,ZC.trans YC.symm,?_,XA.trans TA.symm⟩ <;> linarith
  constructor
  · apply Set.Infinite.of_image (fun p : Circuit Pt ↦ dist p.1 A * sin N.u)
    refine (Set.Ioo_infinite gap).mono ?_
    intro h hh
    obtain ⟨p,hp,e,r⟩ := good h hh
    exact ⟨p,⟨hp,fun q hq ↦ e.le.trans (estimate N hq).1⟩,r⟩
  · intro p hp
    obtain ⟨h,hh⟩ := exists_between gap
    obtain ⟨q,hq,e,_⟩ := good h hh
    exact le_antisymm ((hp.2 q hq).trans e.le) (estimate N hp.1).1

snip end

problem imo1971_p4 (P : AffineBasis (Fin 4) ℝ Pt)
    (acute : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∠ (P i) (P j) (P k) ∈ Ioo 0 (π/2)) :
    let A := P 0
    let B := P 1
    let C := P 2
    let D := P 3
    let α := ∠ B A C + ∠ C A D + ∠ D A B
    (∠ D A B + ∠ B C D ≠ ∠ C D A + ∠ A B C → shortest A B C D = ∅) ∧
    (∠ D A B + ∠ B C D = ∠ C D A + ∠ A B C →
      (shortest A B C D).Infinite ∧
      ∀ p ∈ shortest A B C D, perimeter p = 2 * dist A C * Real.sin (α/2)) := by
  dsimp only
  have a := acute 3 0 1 (by decide) (by decide) (by decide)
  have b := acute 0 1 2 (by decide) (by decide) (by decide)
  have c := acute 1 2 3 (by decide) (by decide) (by decide)
  have d := acute 2 3 0 (by decide) (by decide) (by decide)
  constructor
  · exact fun ne ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦
      ne (necessary a.1 b.1 c.1 d.1 h)
  · intro eq
    obtain ⟨N⟩ := develop (P.ind.injective.ne (by decide : (0 : Fin 4) ≠ 2)) a b c d
      (acute 1 0 2 (by decide) (by decide) (by decide))
      (acute 0 2 1 (by decide) (by decide) (by decide))
      (acute 2 0 3 (by decide) (by decide) (by decide))
      (acute 3 2 0 (by decide) (by decide) (by decide)) eq
    apply many N <;> apply P.ind.injective.ne <;> decide

end Imo1971P4
