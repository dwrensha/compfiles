/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1964, Problem 5

Five points are placed so that no two lines joining them coincide, are
parallel, or are perpendicular. Through each point draw the perpendiculars
to the six lines determined by the other four points. What is the largest
possible number of distinct intersection points of the perpendiculars?
-/

namespace Imo1964P5

abbrev Index := Fin 5
abbrev Edge := Index × Index
abbrev Label := Index × Edge

/-- The unordered pairs of indices, listed in increasing order. -/
def edges := ((List.finRange 5).product (List.finRange 5)).filter fun e ↦ e.1 < e.2

/-- A label (a,b,c) denotes the perpendicular through a to the line bc. -/
def lines := ((List.finRange 5).product edges).filter fun l ↦
  l.1 != l.2.1 && l.1 != l.2.2

def dot (x y : ℝ × ℝ) := x.1*y.1 + x.2*y.2

def det (x y : ℝ × ℝ) := x.1*y.2 - x.2*y.1

abbrev Config := Index → ℝ × ℝ

def vec (P : Config) (s : Edge) := P s.1 - P s.2

def General (P : Config) : Prop :=
  Function.Injective P ∧ ∀ s ∈ edges, ∀ t ∈ edges, s ≠ t →
    det (vec P s) (vec P t) ≠ 0 ∧ dot (vec P s) (vec P t) ≠ 0

def OnLine (P : Config) (X : ℝ × ℝ) (l : Label) : Prop :=
  dot (X - P l.1) (vec P l.2) = 0

def intersections (P : Config) : Set (ℝ × ℝ) :=
  {X | ∃ l ∈ lines, ∃ r ∈ lines, l ≠ r ∧ OnLine P X l ∧ OnLine P X r}

determine answer : ℕ := 315

snip begin

-- The counting argument follows https://eulersolve.org/imo/1964/5/.
-- We keep one pair at each original point, and at each orthocenter we
-- keep only the two altitudes from the two smallest vertex indices.
abbrev Pair := Label × Label

private def atVertex (i : Index) : Pair :=
  let (a,b,c) := if i = 0 then (1,2,3) else if i = 1 then (0,2,3)
    else if i = 2 then (0,1,3) else ((0,1,2) : Label)
  ((i,a,b), (i,a,c))

private def redundant (l r : Label) : Bool :=
  l.2.2 == r.1 && ((r.2 == (l.1,l.2.1)) || (r.2 == (l.2.1,l.1)))

private def replacePair (l r : Label) : Pair :=
  let u : Label := (l.2.1, l.1, r.1)
  if l.1 < l.2.1 then (l,u) else (u,l)

private def good (p : Pair) : Bool :=
  let (l,r) := p
  l.2 != r.2 && (if l.1 == r.1 then p == atVertex l.1
    else decide (l.1 < r.1) && !redundant l r)

private def pairs : List Pair := (lines.product lines).filter good

private theorem size : pairs.length = 315 := by decide +kernel

private def sample (i : Index) : ℤ × ℤ :=
  if i = 0 then (14,13) else if i = 1 then (8,14) else if i = 2 then (3,6)
  else if i = 3 then (5,19) else (12,9)

private def normal (e : Edge) := sample e.1 - sample e.2

private def coeff (l : Label) :=
  let u := normal l.2
  let a := sample l.1
  u.1*a.1 + u.2*a.2

private def project (p : Pair) : ℤ × ℤ :=
  let u := normal p.1.2
  let v := normal p.2.2
  let a := coeff p.1
  let b := coeff p.2
  ((a*v.2-b*u.2)+100*(b*u.1-a*v.1), u.1*v.2-u.2*v.1)

set_option maxHeartbeats 4000000 in
private lemma unique : (pairs.map project).Pairwise (fun a b ↦ a.1*b.2 ≠ b.1*a.2) := by
  decide +kernel

private def c (P : Config) (l : Label) := dot (P l.1) (vec P l.2)

private noncomputable def cross (P : Config) (p : Pair) : ℝ × ℝ :=
  let u := vec P p.1.2
  let v := vec P p.2.2
  let a := c P p.1
  let b := c P p.2
  ((a*v.2-b*u.2)/det u v, (b*u.1-a*v.1)/det u v)

private lemma eqn (P : Config) (X : ℝ × ℝ) (l : Label) :
    OnLine P X l ↔ dot X (vec P l.2) = c P l := by
  unfold OnLine c dot
  simp only [Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro e <;> linarith

private lemma nonsing {P : Config} (h : General P) {l r : Label}
    (hl : l ∈ lines) (hr : r ∈ lines) (he : l.2 ≠ r.2) :
    det (vec P l.2) (vec P r.2) ≠ 0 := by
  apply (h.2 _ _ _ _ he).1
  · exact (List.mem_product.mp (List.mem_filter.mp hl).1).2
  · exact (List.mem_product.mp (List.mem_filter.mp hr).1).2

private lemma solve {P : Config} (h : General P) {X : ℝ × ℝ} {l r : Label}
    (hl : l ∈ lines) (hr : r ∈ lines) (he : l.2 ≠ r.2)
    (a : OnLine P X l) (b : OnLine P X r) : cross P (l,r) = X := by
  rw [eqn] at a b
  have e := nonsing h hl hr he
  apply Prod.ext <;> simp only [cross] <;> apply (div_eq_iff e).mpr
  · rw [← a, ← b]; unfold dot det; ring
  · rw [← a, ← b]; unfold dot det; ring

private lemma hits {P : Config} (h : General P) {p : Pair} (hp : p ∈ pairs) :
    cross P p ∈ intersections P := by
  obtain ⟨l,r⟩ := p
  obtain ⟨u,v⟩ := List.mem_filter.mp hp
  obtain ⟨hl,hr⟩ := List.mem_product.mp u
  have he : l.2 ≠ r.2 := by
    intro e; simp [good, e] at v
  have e := nonsing h hl hr he
  refine ⟨l,hl,r,hr,fun eq ↦ he (congrArg Prod.snd eq),?_,?_⟩ <;>
    rw [eqn] <;> simp only [dot, cross] <;> field_simp <;> unfold det <;> ring

private lemma parallel {P : Config} (h : General P) {X : ℝ × ℝ} {l r : Label}
    (hl : l ∈ lines) (hr : r ∈ lines) (hn : l ≠ r)
    (a : OnLine P X l) (b : OnLine P X r) : l.2 ≠ r.2 := by
  intro e
  have ha : l.1 ≠ r.1 := fun he ↦ hn (Prod.ext he e)
  have mem : r.2 ∈ edges := (List.mem_product.mp (List.mem_filter.mp hr).1).2
  have lr := (List.mem_filter.mp hl).2
  have rr := (List.mem_filter.mp hr).2
  simp only [Bool.and_eq_true, bne_iff_ne, e] at lr rr
  rw [eqn] at a b
  unfold c at a b
  rw [e] at a
  rcases lt_or_gt_of_ne ha with s|s
  · have ht : (l.1,r.1) ∈ edges := by simp [edges,s]
    have q := (h.2 _ ht _ mem (fun eq ↦ lr.1 (congrArg Prod.fst eq))).2
    apply q
    simp only [vec, dot, Prod.fst_sub, Prod.snd_sub] at *
    linarith
  · have ht : (r.1,l.1) ∈ edges := by simp [edges,s]
    have q := (h.2 _ ht _ mem (fun eq ↦ rr.1 (congrArg Prod.fst eq))).2
    apply q
    simp only [vec, dot, Prod.fst_sub, Prod.snd_sub] at *
    linarith

private lemma vertex (i : Index) :
    atVertex i ∈ pairs ∧ (atVertex i).1.1 = i ∧ (atVertex i).2.1 = i := by
  exact (show ∀ i : Index, atVertex i ∈ pairs ∧ (atVertex i).1.1 = i ∧
    (atVertex i).2.1 = i by decide +kernel) i

set_option synthInstance.maxSize 4096 in
private lemma replacement : ∀ l ∈ lines, ∀ r ∈ lines, l.1 < r.1 → redundant l r = true →
    (l.2.1,l.1,r.1) ∈ lines ∧ l.2 ≠ (l.1,r.1) ∧ replacePair l r ∈ pairs := by
  decide +kernel

private lemma third {P : Config} {X : ℝ × ℝ} {l r : Label}
    (a : OnLine P X l) (b : OnLine P X r) (e : redundant l r = true) :
    OnLine P X (l.2.1,l.1,r.1) := by
  simp only [redundant, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  simp only [OnLine, vec, dot, Prod.fst_sub, Prod.snd_sub, e.1] at a b ⊢
  rcases e.2 with q|q
  · rw [q] at b; dsimp only at b; linarith
  · rw [q] at b; dsimp only at b; linarith

private lemma cover {P : Config} (h : General P) {X : ℝ × ℝ} {l r : Label}
    (hl : l ∈ lines) (hr : r ∈ lines) (he : l.2 ≠ r.2)
    (a : OnLine P X l) (b : OnLine P X r) (order : l.1 ≤ r.1) :
    X ∈ pairs.map (cross P) := by
  apply List.mem_map.mpr
  rcases order.eq_or_lt with eq|lt
  · obtain ⟨hv,_,_⟩ := vertex l.1
    have q := solve h (X := P l.1) hl hr he (by simp [OnLine, dot])
      (by simp [OnLine, dot, eq])
    have hx : P l.1 = X := q.symm.trans (solve h hl hr he a b)
    obtain ⟨u,v⟩ := List.mem_filter.mp hv
    obtain ⟨hl',hr'⟩ := List.mem_product.mp u
    refine ⟨_,hv,?_⟩
    rw [← hx]
    have nv : ∀ i, (atVertex i).1.2 ≠ (atVertex i).2.2 := by decide +kernel
    exact solve h hl' hr' (nv _) (by simp [OnLine, dot]) (by simp [OnLine, dot])
  by_cases red : redundant l r = true
  · obtain ⟨hu,hd,hp⟩ := replacement l hl r hr lt red
    have z := third a b red
    refine ⟨_, hp, ?_⟩
    unfold replacePair
    split
    · exact solve h hl hu hd a z
    · exact solve h hu hl hd.symm z a
  · exact ⟨(l,r), List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hl,hr⟩,
      by simp [good, he, lt.ne, lt, red]⟩, solve h hl hr he a b⟩

private lemma enumeration {P : Config} (h : General P) :
    intersections P = ↑(pairs.map (cross P)).toFinset := by
  ext X
  simp only [Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨l,hl,r,hr,hn,a,b⟩
    have e := parallel h hl hr hn a b
    rcases le_total l.1 r.1 with le|le
    · exact cover h hl hr e a b le
    · exact cover h hr hl e.symm b a le
  · intro e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
    exact hits h hp

private noncomputable def examplePoints (i : Index) : ℝ × ℝ :=
  ((sample i).1, (sample i).2)

private lemma general : General examplePoints := by
  have inj : ∀ i j : Index, sample i = sample j → i = j := by decide +kernel
  have e : ∀ s ∈ edges, ∀ t ∈ edges, s ≠ t →
      (normal s).1 * (normal t).2 - (normal s).2 * (normal t).1 ≠ 0 ∧
      (normal s).1 * (normal t).1 + (normal s).2 * (normal t).2 ≠ 0 := by
    decide +kernel
  constructor
  · intro i j eq
    apply inj
    simpa [examplePoints, Prod.ext_iff] using eq
  · intro s hs t ht ne
    have r := e s hs t ht ne
    simp only [det, dot, vec, examplePoints, Prod.fst_sub, Prod.snd_sub]
    unfold normal at r
    simp only [Prod.fst_sub, Prod.snd_sub] at r
    exact_mod_cast r

-- The projection x + 100y separates all intersections in the example.
-- Cross multiplication lets the finite certificate use only integers.
private lemma proj_eq (p : Pair) :
    (cross examplePoints p).1 + 100 * (cross examplePoints p).2 =
    ((project p).1 : ℝ) / (project p).2 := by
  simp only [cross, c, dot, det, vec, examplePoints, project, coeff, normal,
    Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem distinct : (pairs.map (cross examplePoints)).Nodup := by
  have nz : ∀ p ∈ pairs, (project p).2 ≠ 0 := by decide +kernel
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  have e := unique
  rw [List.pairwise_map] at e
  refine e.imp_of_mem ?_
  intro p q hp hq ne eq
  have same := proj_eq p
  rw [eq, proj_eq] at same
  have a : ((project q).2 : ℝ) ≠ 0 := by exact_mod_cast nz _ hq
  have b : ((project p).2 : ℝ) ≠ 0 := by exact_mod_cast nz _ hp
  apply ne
  exact_mod_cast (div_eq_div_iff b a).mp same.symm

snip end

problem imo1964_p5 :
    IsGreatest {n : ℕ | ∃ P : Config, General P ∧ (intersections P).ncard = n} answer := by
  constructor
  · refine ⟨examplePoints, general, ?_⟩
    rw [enumeration general, Set.ncard_coe_finset, List.toFinset_card_of_nodup distinct,
      List.length_map, size, answer]
  · rintro n ⟨P,h,rfl⟩
    rw [enumeration h, Set.ncard_coe_finset, answer, ← size, ← List.length_map (cross P)]
    exact List.toFinset_card_le _

end Imo1964P5
