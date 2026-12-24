/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 2011, Problem 2

A finite set in the plane has at least two points and no three collinear.
A windmill starts with a line through just one point, the pivot. The line
rotates clockwise about it until first meeting another point, which then
takes over as pivot. Show that the start can be chosen so that every
point serves as pivot infinitely often.
-/

namespace Imo2011P2

open Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open Filter Topology Finset

variable [Fact (finrank ℝ V = 2)]

/-- The coordinate normal to the rotating line, with arbitrary origin O
and nonzero reference normal v. As t increases the normal turns clockwise
through t radians. The line through P consists of points at P's height. -/
noncomputable def height (o : Orientation ℝ V (Fin 2)) (O : Pt) (v : V) (t : ℝ) (P : Pt) : ℝ :=
  Real.cos t * ⟪v, P -ᵥ O⟫ - Real.sin t * o.areaForm v (P -ᵥ O)

/-- Time is the accumulated angle. At each hit the pivot function takes
its new value. The open interval excludes both the previous hit (if any)
and the next hit, so a line containing the old pivot can rotate away. -/
def Windmill {ι : Type*} (H : ℝ → ι → ℝ) (a : ℝ) (P : ℝ → ι) : Prop :=
  (∀ q, q ≠ P a → H a q ≠ H a (P a)) ∧
  ∀ t ≥ a, ∃ s > t, P s ≠ P t ∧ H s (P s) = H s (P t) ∧
    ∀ r ∈ Set.Ioo t s, P r = P t ∧ ∀ q, q ≠ P t → H r q ≠ H r (P t)

snip begin

/- Following the median projection strategy of https://eulersolve.org/imo/2011/2/.
We choose the median immediately to the right of each angle, then prove that
its changes are precisely the first encounters of the moving line. -/

variable {ι : Type*}

/-- Basic properties of the projections. At a tie two points exchange
order, and no third point has the same projection. -/
structure Sweep (H : ℝ → ι → ℝ) : Prop where
  cont : ∀ i, Continuous (fun t ↦ H t i)
  flip : ∀ t i, H (t+π) i = -H t i
  cross : ∀ t i j, i ≠ j → H t i = H t j →
    ∃ d : ℝ, d ≠ 0 ∧ ∀ s, H s i - H s j = Real.sin (s-t)*d
  triple : ∀ t i j k, i ≠ j → H t i = H t j → H t k = H t i → k = i ∨ k = j

lemma geometric (o : Orientation ℝ V (Fin 2)) (O : Pt) (v : V) (hv : v ≠ 0)
    (S : Finset Pt) (hg : ∀ i j k : S, i ≠ j → k ≠ i → k ≠ j →
      o.areaForm ((j:Pt) -ᵥ (i:Pt)) ((k:Pt) -ᵥ (i:Pt)) ≠ 0) :
    Sweep (fun t (i : S) ↦ height o O v t (i:Pt)) := by
  let x (i j : S) := ⟪v,(i:Pt) -ᵥ (j:Pt)⟫
  let y (i j : S) := o.areaForm v ((i:Pt) -ᵥ (j:Pt))
  have eq (i j : S) (t : ℝ) : height o O v t i - height o O v t j =
      Real.cos t * x i j - Real.sin t * y i j := by
    unfold height x y
    rw [← vsub_sub_vsub_cancel_right (i:Pt) (j:Pt) O, inner_sub_right, map_sub]
    ring
  have h0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  constructor
  · intro i; unfold height; fun_prop
  · intro t i
    rw [height,height,Real.sin_add_pi,Real.cos_add_pi]
    ring
  · intro t i j hij he
    have he' := (eq i j t).symm.trans (sub_eq_zero.mpr he)
    refine ⟨-Real.sin t*x i j-Real.cos t*y i j,?_,fun s ↦ ?_⟩
    · intro h
      have hx : x i j = 0 := by
        linear_combination Real.cos t * he' - Real.sin t * h - x i j * Real.sin_sq_add_cos_sq t
      have hy : y i j = 0 := by
        linear_combination -Real.sin t * he' - Real.cos t * h - y i j * Real.sin_sq_add_cos_sq t
      have hq := o.inner_sq_add_areaForm_sq v ((i:Pt) -ᵥ (j:Pt))
      rw [show ⟪v,(i:Pt) -ᵥ (j:Pt)⟫ = 0 from hx, show o.areaForm v _ = 0 from hy] at hq
      exact mul_ne_zero h0 (pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (vsub_ne_zero.mpr (Subtype.val_injective.ne hij)))) (by simpa using hq.symm)
    · rw [eq, Real.sin_sub]
      linear_combination (Real.cos s * Real.cos t + Real.sin s * Real.sin t) * he' -
        (Real.cos s*x i j - Real.sin s*y i j) * Real.sin_sq_add_cos_sq t
  · intro t i j k hij he hf
    by_contra! h
    have a := (eq j i t).symm.trans (sub_eq_zero.mpr he.symm)
    have b := (eq k i t).symm.trans (sub_eq_zero.mpr hf)
    have e : x j i * y k i - y j i * x k i = 0 := by
      linear_combination (Real.cos t*y k i + Real.sin t*x k i)*a -
        (Real.cos t*y j i + Real.sin t*x j i)*b -
        (x j i*y k i - y j i*x k i) * Real.sin_sq_add_cos_sq t
    unfold x y at e
    rw [o.inner_mul_areaForm_sub] at e
    exact mul_ne_zero h0 (hg i j k hij h.1 h.2) e

variable [Fintype ι]

noncomputable def below (f : ι → ℝ) (p : ι) : Finset ι := univ.filter (fun q ↦ f q < f p)

@[simp] lemma mem_below {f : ι → ℝ} {p q : ι} : q ∈ below f p ↔ f q < f p := by simp [below]

lemma count_lt {f : ι → ℝ} {p q : ι} (h : f p < f q) : #(below f p) < #(below f q) := by
  apply card_lt_card
  have hs : below f p ⊆ below f q := fun _ hr ↦ mem_below.mpr ((mem_below.mp hr).trans h)
  exact (ssubset_iff_of_subset hs).mpr ⟨p,mem_below.mpr h,by simp⟩

lemma rank_exists {f : ι → ℝ} (hf : Function.Injective f) (m : ℕ)
    (hm : m < Fintype.card ι) : ∃ i, #(below f i) = m := by
  let r (i : ι) : Fin (Fintype.card ι) :=
    ⟨#(below f i),by
      rw [← card_univ]
      exact card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr ⟨i,mem_univ _,by simp⟩)⟩
  have hr : Function.Injective r := by
    intro i j he
    have e : #(below f i) = #(below f j) := congrArg Fin.val he
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · exact ((count_lt h).ne e).elim
    · exact hf h
    · exact ((count_lt h).ne e.symm).elim
  have hb := (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr,by simp⟩
  obtain ⟨i,hi⟩ := hb.2 ⟨m,hm⟩
  exact ⟨i,congrArg Fin.val hi⟩

variable {H : ℝ → ι → ℝ} {m : ℕ} {P : ℝ → ι}

def Preserves (f g : ι → ℝ) := ∀ i j, f i < f j → g i < g j

lemma Sweep.stable (h : Sweep H) (t : ℝ) : ∀ᶠ s in 𝓝 t, Preserves (H t) (H s) := by
  unfold Preserves
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases he : H t i < H t j
  · exact ((h.cont i).continuousAt.tendsto.eventually_lt
      (h.cont j).continuousAt.tendsto he).mono (fun _ hs _ ↦ hs)
  exact Eventually.of_forall (fun _ hs ↦ (he hs).elim)

/-- Just after any angle, all projections are distinct and in a fixed order. -/
lemma Sweep.regular (h : Sweep H) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, Function.Injective (H s) ∧
      ∀ᶠ r in 𝓝[>] t, Preserves (H s) (H r) := by
  classical
  have he : ∀ᶠ s in 𝓝[>] t, ∀ i j, i ≠ j → H s i ≠ H s j ∧
      ∀ᶠ r in 𝓝[>] t, H s i < H s j → H r i < H r j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ e ↦ (e hij).elim
    by_cases ht : H t i = H t j
    · obtain ⟨d,hd,hf⟩ := h.cross t i j hij ht
      have hp : ∀ᶠ s in 𝓝[>] t, 0 < Real.sin (s-t) :=
        (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_add_of_pos_right t Real.pi_pos))).mono
          fun s hs ↦ Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.1) (by linarith [hs.2])
      filter_upwards [hp] with s hs _
      refine ⟨sub_ne_zero.mp ((hf s).symm ▸ mul_ne_zero hs.ne' hd),?_⟩
      filter_upwards [hp] with r hr
      rw [← sub_neg,← sub_neg (a := H r i), hf,hf]
      simp [mul_neg_iff, hs, hr, hs.not_gt, hr.not_gt]
    filter_upwards [(h.stable t).filter_mono nhdsWithin_le_nhds] with s hs _
    rcases lt_or_gt_of_ne ht with he|he
    · exact ⟨(hs i j he).ne, ((h.stable t).filter_mono nhdsWithin_le_nhds).mono
        (fun _ hr _ ↦ hr i j he)⟩
    exact ⟨(hs j i he).ne', Eventually.of_forall (fun _ e ↦ ((hs j i he).not_gt e).elim)⟩
  filter_upwards [he] with s hs
  refine ⟨fun i j e ↦ by_contra fun h ↦ (hs i j h).1 e, ?_⟩
  unfold Preserves
  exact eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
    if h : i = j then Eventually.of_forall (fun _ e ↦ by simp [h] at e) else (hs i j h).2

def Tracks (H : ℝ → ι → ℝ) (m : ℕ) (P : ℝ → ι) :=
  ∀ t, ∀ᶠ s in 𝓝[>] t, #(below (H s) (P t)) = m

lemma Preserves.eq {f g : ι → ℝ} (h : Preserves f g) (hf : Function.Injective f) (p : ι) :
    below g p = below f p := by
  ext i
  rw [mem_below,mem_below]
  refine ⟨fun he ↦ ?_, h i p⟩
  rcases lt_trichotomy (f i) (f p) with hi|hi|hi
  · exact hi
  · exact (he.ne (congrArg g (hf hi))).elim
  exact (he.not_gt (h p i hi)).elim

lemma select (h : Sweep H) (hm : m < Fintype.card ι) : ∃ P, Tracks H m P := by
  unfold Tracks
  apply Classical.axiomOfChoice (r := fun t i ↦ ∀ᶠ s in 𝓝[>] t, #(below (H s) i) = m)
  intro t
  obtain ⟨s,hs,he⟩ := (h.regular t).exists
  obtain ⟨i,hi⟩ := rank_exists hs m hm
  exact ⟨i,he.mono fun r hr ↦ by rw [hr.eq hs i, hi]⟩

lemma Tracks.rank (hp : Tracks H m P) (h : Sweep H) {t : ℝ} (ht : Function.Injective (H t)) :
    #(below (H t) (P t)) = m := by
  obtain ⟨s,hs,he⟩ := ((hp t).and ((h.stable t).filter_mono nhdsWithin_le_nhds)).exists
  rwa [he.eq ht] at hs

lemma Tracks.right (hp : Tracks H m P) (h : Sweep H) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] t, P s = P t := by
  filter_upwards [hp t,h.regular t] with s hs he
  have hr := hp.rank h he.1
  apply he.1
  rcases lt_trichotomy (H s (P s)) (H s (P t)) with hi|hi|hi
  · exact ((count_lt hi).ne (hr.trans hs.symm)).elim
  · exact hi
  exact ((count_lt hi).ne (hs.trans hr.symm)).elim

lemma compare {f g k : ι → ℝ} (hg : Preserves f g) (hk : Preserves f k) {i j : ι}
    (h : f i < f j) : #(below g i) < #(below k j) := by
  have hs : below g i ⊆ below k j := by
    intro x hx
    have he : f x ≤ f i := le_of_not_gt fun e ↦ (mem_below.mp hx).not_gt (hg i x e)
    exact mem_below.mpr (hk x j (he.trans_lt h))
  exact card_lt_card ((ssubset_iff_of_subset hs).mpr ⟨i,mem_below.mpr (hk i j h),by simp⟩)

/-- Nearby pivots have the same height at the switching angle. -/
lemma Tracks.near (hp : Tracks H m P) (h : Sweep H) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, H t (P s) = H t (P t) := by
  obtain ⟨u,hu,he⟩ := ((hp t).and ((h.stable t).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [(h.stable t).eventually_nhds] with s hs
  obtain ⟨r,hr,hk⟩ := ((hp s).and (hs.filter_mono nhdsWithin_le_nhds)).exists
  rcases lt_trichotomy (H t (P s)) (H t (P t)) with hi|hi|hi
  · exact ((compare hk he hi).ne (hr.trans hu.symm)).elim
  · exact hi
  exact ((compare he hk hi).ne (hu.trans hr.symm)).elim

/-- At a tie involving the pivot, it must change. Otherwise precisely one
point would have changed sides, contrary to the fixed rank. -/
lemma Tracks.switch (hp : Tracks H m P) (h : Sweep H) {t : ℝ} {q : ι} (hne : q ≠ P t)
    (he : H t q = H t (P t)) : ¬ ∀ᶠ s in 𝓝[<] t, P s = P t := by
  intro hs
  obtain ⟨d,hd,hf⟩ := h.cross t q (P t) hne he
  obtain ⟨a,ha,h₁,h₂⟩ := (hs.and (((h.stable t).eventually_nhds.filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio t))).and (eventually_mem_set.mpr
      (Ioo_mem_nhdsLT (sub_lt_self t Real.pi_pos))))).exists
  obtain ⟨b,hb,h₃,h₄⟩ := ((hp a).and ((h₁.filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_set.mpr (Ioo_mem_nhds h₂.1 h₂.2)).filter_mono nhdsWithin_le_nhds))).exists
  rw [ha] at hb
  obtain ⟨c,hc,h₅,h₆⟩ := ((hp t).and (((h.stable t).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_add_of_pos_right t Real.pi_pos))))).exists
  have eq (i : ι) (hi : i ≠ q) : i ∈ below (H b) (P t) ↔ i ∈ below (H c) (P t) := by
    rw [mem_below,mem_below]
    rcases lt_trichotomy (H t i) (H t (P t)) with hl|hl|hl
    · exact iff_of_true (h₃ _ _ hl) (h₅ _ _ hl)
    · have e := (h.triple t q (P t) i hne he (hl.trans he.symm)).resolve_left hi
      simp [e]
    exact iff_of_false (h₃ _ _ hl).not_gt (h₅ _ _ hl).not_gt
  have eq' : q ∈ below (H b) (P t) ↔ q ∈ below (H c) (P t) := by
    constructor
    · intro hq
      have sub : below (H c) (P t) ⊆ below (H b) (P t) := by
        intro i hi; by_cases e : i = q
        · rwa [e]
        exact (eq i e).mpr hi
      rwa [eq_of_subset_of_card_le sub (by omega)]
    · intro hq
      have sub : below (H b) (P t) ⊆ below (H c) (P t) := by
        intro i hi; by_cases e : i = q
        · rwa [e]
        exact (eq i e).mp hi
      rwa [eq_of_subset_of_card_le sub (by omega)]
  have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr h₄.2) (by linarith [h₄.1])
  have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₆.1) (by linarith [h₆.2])
  rw [mem_below,mem_below,← sub_neg,← sub_neg (a := H c q),hf,hf] at eq'
  rcases lt_or_gt_of_ne hd with h|h <;>
    simp [mul_neg_iff,hneg,hpos,hneg.not_gt,hpos.not_gt,h,h.not_gt] at eq'

lemma Tracks.meeting (hp : Tracks H m P) (h : Sweep H) {t : ℝ} {q : ι}
    (he : H t q = H t (P t)) {a : ℝ} (ha : a < t) :
    ∃ s > a, P s = q := by
  by_cases hq : q = P t
  · exact ⟨t,ha,hq.symm⟩
  by_contra! hbad
  apply hp.switch h hq he
  filter_upwards [(hp.near h t).filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds] with s hs hgt
  exact (h.triple t q (P t) (P s) hq he (hs.trans he.symm)).resolve_left (hbad s hgt)

/-- The first encounter exists: all potential hits form a closed set,
and on some interval just to the right there are no hits. -/
lemma Sweep.first (h : Sweep H) (hn : 2 ≤ Fintype.card ι) (t : ℝ) (p : ι) :
    ∃ s > t, (∃ q, q ≠ p ∧ H s q = H s p) ∧
      ∀ r ∈ Set.Ioo t s, ∀ q, q ≠ p → H r q ≠ H r p := by
  have hn' : 1 < Fintype.card ι := hn
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn'
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.regular t)
  change t < a at ha
  have reg (r) (hr : r ∈ Set.Ioo t a) : Function.Injective (H r) := (he hr).1
  let C := Set.Ici a ∩ ⋃ j : {j // j ≠ p}, {s | H s j.val = H s p}
  have hC : IsClosed C := isClosed_Ici.inter (isClosed_iUnion_of_finite
    (fun j ↦ isClosed_eq (h.cont j.val) (h.cont p)))
  have hB : BddBelow C := ⟨a,fun _ he ↦ he.1⟩
  have hne : C.Nonempty := by
    let f r := H r q - H r p
    have hc : Continuous f := (h.cont q).sub (h.cont p)
    have hap : a ≤ a+π := le_add_of_nonneg_right Real.pi_pos.le
    have hf : f (a+π) = -f a := by unfold f;rw [h.flip,h.flip]; ring
    have hz : (0:ℝ) ∈ f '' Set.Icc a (a+π) := by
      rcases le_total 0 (f a) with h|h
      · exact intermediate_value_Icc' hap hc.continuousOn ⟨by linarith,h⟩
      exact intermediate_value_Icc hap hc.continuousOn ⟨h,by linarith⟩
    obtain ⟨s,hs,eq⟩ := hz
    exact ⟨s,hs.1,Set.mem_iUnion.mpr ⟨⟨q,hq⟩,sub_eq_zero.mp eq⟩⟩
  have hm := hC.csInf_mem hne hB
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm.2
  refine ⟨sInf C,ha.trans_le hm.1,⟨j.val,j.property,hj⟩,?_⟩
  intro r hr q hq eq
  rcases lt_or_ge r a with hl|hl
  · exact hq (reg r ⟨hr.1,hl⟩ eq)
  exact hr.2.not_ge (csInf_le hB ⟨hl,Set.mem_iUnion.mpr ⟨⟨q,hq⟩,eq⟩⟩)

lemma Tracks.process (hp : Tracks H m P) (h : Sweep H) (hn : 2 ≤ Fintype.card ι)
    {a : ℝ} (ha : Function.Injective (H a)) : Windmill H a P := by
  refine ⟨fun q hq ↦ ha.ne hq, fun t _ ↦ ?_⟩
  obtain ⟨s,hs,⟨q,hq,he⟩,hfree⟩ := h.first hn t (P t)
  have hi : ∀ r ∈ Set.Ioo t s, P r = P t := by
    obtain ⟨w,hw,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs)).and (hp.right h t)).exists
    have loc (r) (hr : r ∈ Set.Ioo t s) :
        ∀ᶠ u in 𝓝[Set.Ioo t s] r, P r = P t ↔ P u = P t := by
      filter_upwards [(hp.near h r).filter_mono nhdsWithin_le_nhds] with u hu
      constructor
      · intro hrt
        exact by_contra fun hne ↦ hfree r hr _ hne (hu.trans (congrArg (H r) hrt))
      intro hut
      exact by_contra fun hne ↦ hfree r hr _ hne (hu.symm.trans (congrArg (H r) hut))
    intro r hr
    exact (isPreconnected_Ioo.induction₂ (fun x y ↦ P x = P t ↔ P y = P t) loc
      (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) hw hr).mp he
  have hleft : ∀ᶠ r in 𝓝[<] s, P r = P t :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hs)).mono hi
  obtain ⟨r,hr,hr'⟩ := (hleft.and ((hp.near h s).filter_mono nhdsWithin_le_nhds)).exists
  rw [hr] at hr'
  refine ⟨s,hs,?_,hr'.symm,fun r h ↦ ⟨hi r h,hfree r h⟩⟩
  intro heq
  apply hp.switch h (show q ≠ P s by rwa [heq]) (he.trans hr')
  rwa [heq]

/-- Under a half-turn the two projection ranks sum to n-1. -/
lemma opposite (h : Sweep H) {t : ℝ} (ht : Function.Injective (H t)) (i : ι) :
    #(below (H t) i) + #(below (H (t+π)) i) = Fintype.card ι - 1 := by
  classical
  have e : below (H t) i ∪ below (H (t+π)) i = univ.erase i := by
    ext j
    simp only [mem_union,mem_below,h.flip,neg_lt_neg_iff,mem_erase,mem_univ,and_true]
    rw [← ne_iff_lt_or_gt, ht.ne_iff]
  have hd : Disjoint (below (H t) i) (below (H (t+π)) i) := by
    apply disjoint_left.mpr
    intro j hj hj'
    rw [mem_below,h.flip,h.flip,neg_lt_neg_iff] at hj'
    exact hj'.not_gt (mem_below.mp hj)
  rw [← card_union_of_disjoint hd,e,card_erase_of_mem (mem_univ _),card_univ]

lemma frequent (h : Sweep H) (hp : Tracks H ((Fintype.card ι - 1)/2) P) (q : ι) (a : ℝ) :
    ∃ t > a, P t = q := by
  by_contra! hbad
  have hn (t) (ht : a < t) : H t q ≠ H t (P t) := by
    intro he
    obtain ⟨s,hs,hs'⟩ := hp.meeting h he ht
    exact hbad s hs hs'
  have loc (t) (ht : t ∈ Set.Ioi a) :
      ∀ᶠ s in 𝓝[Set.Ioi a] t, H t q < H t (P t) ↔ H s q < H s (P s) := by
    filter_upwards [(hp.near h t).filter_mono nhdsWithin_le_nhds,
      (h.stable t).filter_mono nhdsWithin_le_nhds] with s hs he
    rcases lt_or_gt_of_ne (hn t ht) with hl|hl
    · exact iff_of_true hl (he q (P s) (by rwa [hs]))
    exact iff_of_false hl.not_gt (he (P s) q (by rwa [hs])).not_gt
  obtain ⟨t,ht,hreg⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (a := a) (s := Set.Ioi a))).and (h.regular a)).exists
  have ht' : t+π ∈ Set.Ioi a := lt_trans ht (lt_add_of_pos_right _ Real.pi_pos)
  have hreg' : Function.Injective (H (t+π)) := by
    intro i j e
    rw [h.flip,h.flip,neg_inj] at e
    exact hreg.1 e
  have hs := isPreconnected_Ioi.induction₂ (fun x y ↦ H x q < H x (P x) ↔ H y q < H y (P y))
    loc (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) ht ht'
  have := hp.rank h hreg.1
  have := hp.rank h hreg'
  have := opposite h hreg.1 q
  rcases lt_or_gt_of_ne (hn t ht) with hl|hl
  · have := count_lt hl
    have := count_lt (hs.mp hl)
    omega
  have := count_lt hl
  have := count_lt (lt_of_le_of_ne (le_of_not_gt (mt hs.mpr hl.not_gt)) (hn _ ht').symm)
  omega

snip end

problem imo2011_p2 (S : Finset Pt) (hn : 2 ≤ #S) (o : Orientation ℝ V (Fin 2))
    (hg : ∀ i j k : S, i ≠ j → k ≠ i → k ≠ j →
      o.areaForm ((j:Pt) -ᵥ (i:Pt)) ((k:Pt) -ᵥ (i:Pt)) ≠ 0)
    (O : Pt) (v : V) (hv : v ≠ 0) :
    ∃ (a : ℝ) (P : ℝ → S),
      Windmill (fun t (i : S) ↦ height o O v t (i:Pt)) a P ∧
      ∀ q : S, ∀ b : ℝ, ∃ t > b, P t = q := by
  have h := geometric o O v hv S hg
  have hn' : 2 ≤ Fintype.card S := by rwa [Fintype.card_coe]
  obtain ⟨P,hp⟩ := select h (show (Fintype.card S - 1)/2 < Fintype.card S by omega)
  obtain ⟨a,ha,_⟩ := (h.regular 0).exists
  exact ⟨a,P,hp.process h hn' ha, frequent h hp⟩

end Imo2011P2
