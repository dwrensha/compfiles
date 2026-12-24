/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 2016, Problem 6

There are n ≥ 2 segments in the plane. Every pair crosses, and no three
meet. On each segment a frog starts at a chosen endpoint. At each of
n−1 claps every frog jumps to the next crossing along its segment without
ever turning. Show that the starts can be chosen so that no two frogs
ever land at the same place simultaneously if and only if n is odd.
-/

namespace Imo2016P6

open Affine Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

open AffineMap Finset
open scoped Classical

variable [Fact (finrank ℝ V = 2)] {n : ℕ}

/-- t i j is the parameter of the intersection with j going from A i to B i.
The directions are pairwise nonparallel, the intersections internal, and
all parameters along each segment distinct. -/
def Crossings (o : Orientation ℝ V (Fin 2)) (A B : Fin n → Pt) (t : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j →
    o.areaForm (B i -ᵥ A i) (B j -ᵥ A j) ≠ 0 ∧
    t i j ∈ Set.Ioo 0 1 ∧ lineMap (A i) (B i) (t i j) = lineMap (A j) (B j) (t j i) ∧
    ∀ k, k ≠ i → k ≠ j → t i k ≠ t i j

/-- F i means that frog i starts from A i. The arrival clap is one
plus the number of other crossings encountered earlier. -/
noncomputable def arrival (t : Fin n → Fin n → ℝ) (F : Fin n → Prop) (i j : Fin n) : ℕ :=
  1 + #((univ \ {i,j}).filter (fun k ↦ t i k < t i j ↔ F i))

snip begin

/- We follow the slope ordering argument of https://eulersolve.org/imo/2016/6/,
using an arbitrary reference direction avoiding all segment directions. -/

variable (o : Orientation ℝ V (Fin 2))

lemma transverse (hn : 2 ≤ n) (u : Fin n → V)
    (h : ∀ i j, i ≠ j → o.areaForm (u i) (u j) ≠ 0) :
    ∃ v : V, ∀ i, o.areaForm v (u i) ≠ 0 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let f i := -o.areaForm (u a) (u i) / o.areaForm (u b) (u i)
  obtain ⟨s,hs⟩ := (Set.finite_range f).exists_notMem
  refine ⟨u a + s • u b, fun i hi ↦ ?_⟩
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hi
  by_cases hb : b = i
  · subst i
    rw [o.areaForm_apply_self, mul_zero, add_zero] at hi
    exact h a b (by simp [a,b]) hi
  exact hs ⟨i, (div_eq_iff (h b i hb)).mpr (by linarith)⟩

lemma sort_slopes (m : Fin n → ℝ) (hm : Function.Injective m) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i j, ρ i < ρ j ↔ m i < m j := by
  let s := univ.image m
  have hs : #s = n := by rw [show s = univ.image m by rfl, card_image_of_injective _ hm,
    card_univ, Fintype.card_fin]
  let f : Fin n → s := fun i ↦ ⟨m i, mem_image_of_mem _ (mem_univ _)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h ↦ hm (congrArg Subtype.val h), fun r ↦ ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp r.property
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨(Equiv.ofBijective f hf).trans (s.orderIsoOfFin hs).symm.toEquiv, fun i j ↦ ?_⟩
  exact (s.orderIsoOfFin hs).symm.lt_iff_lt

lemma sides {A B : Fin n → Pt} {t : Fin n → Fin n → ℝ}
    (h : Crossings o A B t) {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    (t i k - t i j) * o.areaForm (B i -ᵥ A i) (B k -ᵥ A k) =
    (t j k - t j i) * o.areaForm (B j -ᵥ A j) (B k -ᵥ A k) := by
  let X a b := lineMap (A a) (B a) (t a b)
  have eq (a b c) : X a b -ᵥ X a c = (t a b - t a c) • (B a -ᵥ A a) := by
    unfold X
    rw [← vsub_sub_vsub_cancel_right _ _ (A a), lineMap_vsub_left, lineMap_vsub_left, sub_smul]
  have he (a b) (hab : a ≠ b) : X a b = X b a := (h a b hab).2.2.1
  have e : (X i k -ᵥ X i j) - (X j k -ᵥ X j i) = X k i -ᵥ X k j := by
    rw [he i j hij, he i k hki.symm, he j k hkj.symm, vsub_sub_vsub_cancel_right]
  rw [eq, eq, eq] at e
  have ed := congrArg (fun z ↦ o.areaForm z (B k -ᵥ A k)) e
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    o.areaForm_apply_self, smul_eq_mul, mul_zero] at ed
  exact sub_eq_zero.mp ed

lemma neg_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a*b < 0 ↔ (a < 0 ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with k|k <;>
    simp [mul_neg_iff,h,k,not_lt.mpr h.le,not_lt.mpr k.le]

/-- For i before j in slope order, the intersections with line k are
on opposite sides of the crossing exactly for intermediate slopes. -/
def OrderRule (t : Fin n → Fin n → ℝ) (ρ : Equiv.Perm (Fin n)) (R : Fin n → Prop) :=
  ∀ i j k, ρ i < ρ j → k ≠ i → k ≠ j →
    (((t i k < t i j ↔ R i) ↔ (t j k < t j i ↔ R j)) ↔ ρ k ∉ Ioo (ρ i) (ρ j))

lemma order_rule (hn : 2 ≤ n) (A B : Fin n → Pt) (t : Fin n → Fin n → ℝ)
    (h : Crossings o A B t) : ∃ ρ R, OrderRule t ρ R := by
  let u i := B i -ᵥ A i
  obtain ⟨v,hv⟩ := transverse o hn u (fun i j hij ↦ (h i j hij).1)
  have hne : v ≠ 0 := by
    intro e
    simpa [e] using hv ⟨0,by omega⟩
  let x i := o.areaForm v (u i)
  let m i := ⟪v,u i⟫ / x i
  have eq (i j) : (m i - m j) * x i * x j = ‖v‖^2 * o.areaForm (u i) (u j) := by
    have hi : x i ≠ 0 := hv i
    have hj : x j ≠ 0 := hv j
    unfold m
    rw [← o.inner_mul_areaForm_sub]
    change _ = ⟪v,u i⟫ * x j - x i * ⟪v,u j⟫
    field_simp
  have hm : Function.Injective m := by
    intro i j e
    by_contra hij
    have he := eq i j
    rw [e, sub_self, zero_mul, zero_mul] at he
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) (h i j hij).1 he.symm
  obtain ⟨ρ,hρ⟩ := sort_slopes m hm
  refine ⟨ρ,fun i ↦ 0 < x i, ?_⟩
  intro i j k hij hki hkj
  have hne' := ne_of_apply_ne ρ hij.ne
  have hi := sub_ne_zero.mpr ((h i j hne').2.2.2 k hki hkj)
  have hj := sub_ne_zero.mpr ((h j i hne'.symm).2.2.2 k hkj hki)
  have e : (t i k - t i j) * x i * (m i - m k) = (t j k - t j i) * x j * (m j - m k) := by
    apply mul_right_cancel₀ (show x k ≠ 0 from hv k)
    linear_combination (t i k - t i j) * eq i k - (t j k - t j i) * eq j k +
      ‖v‖^2 * sides o h hne' hki hkj
  have he := congrArg (· < 0) e
  have hx : ∀ i, x i ≠ 0 := hv
  rw [neg_iff (mul_ne_zero hi (hx i)) (sub_ne_zero.mpr (hm.ne hki.symm)),
    neg_iff (mul_ne_zero hj (hx j)) (sub_ne_zero.mpr (hm.ne hkj.symm)),
    neg_iff hi (hx i), neg_iff hj (hx j), sub_neg, sub_neg, sub_pos, sub_pos, ← hρ, ← hρ, eq_iff_iff] at he
  have hk₁ := ρ.injective.ne hki
  have hk₂ := ρ.injective.ne hkj
  rw [mem_Ioo]
  rcases lt_or_gt_of_ne hk₁ with h₁|h₁
  · simp [h₁, h₁.trans hij, not_lt.mpr h₁.le] at he ⊢
    exact he
  rcases lt_or_gt_of_ne hk₂ with h₂|h₂
  · simp [h₁,h₂, not_lt.mpr h₁.le] at he ⊢
    clear * - he
    tauto
  · simp [not_lt.mpr h₁.le, not_lt.mpr h₂.le] at he
    simpa [not_lt.mpr h₂.le] using (not_iff_not.mp he)

lemma parity {s : Finset (Fin n)} (p q r : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ k ∈ s, ((p k ↔ q k) ↔ ¬ r k)) :
    #(s.filter p) + #(s.filter q) ≡ #(s.filter r) [MOD 2] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    specialize ih (fun k hk ↦ h k (mem_insert_of_mem hk))
    have he := h a (mem_insert_self a s)
    have eq (f : Fin n → Prop) [DecidablePred f] :
        #((insert a s).filter f) = #(s.filter f) + if f a then 1 else 0 := by
      rw [filter_insert]
      split <;> simp [ha]
    rw [eq,eq,eq]
    unfold Nat.ModEq at *
    split_ifs <;> first | omega | tauto

variable {t : Fin n → Fin n → ℝ} {R : Fin n → Prop} {ρ : Equiv.Perm (Fin n)}

lemma rank_sum (h : OrderRule t ρ R) {i j : Fin n} (hij : ρ i < ρ j) :
    arrival t R i j + arrival t R j i ≡ (ρ j).val - (ρ i).val - 1 [MOD 2] := by
  let s := (univ \ {i,j} : Finset (Fin n))
  let r k := ρ k ∈ Ioo (ρ i) (ρ j)
  have eq : #(s.filter r) = (ρ j).val - (ρ i).val - 1 := by
    rw [← Fin.card_Ioo]
    refine card_bij (fun k _ ↦ ρ k) (fun k hk ↦ (mem_filter.mp hk).2)
      (fun _ _ _ _ e ↦ ρ.injective e) ?_
    intro a ha
    obtain ⟨k,rfl⟩ := ρ.surjective a
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp ha
    have hki := ne_of_apply_ne ρ h₁.ne'
    have hkj := ne_of_apply_ne ρ h₂.ne
    exact ⟨k, mem_filter.mpr ⟨by simp [s,hki,hkj],ha⟩, rfl⟩
  have hp := parity (s := s) (fun k ↦ t i k < t i j ↔ R i) (fun k ↦ t j k < t j i ↔ R j)
    r (fun k hk ↦ by
      simp only [s, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hk
      exact h i j k hij hk.1 hk.2)
  rw [eq] at hp
  unfold arrival
  rw [pair_comm j i]
  unfold Nat.ModEq at *
  unfold s at hp
  omega

lemma reversed (R G : Fin n → Prop) {i j : Fin n} (hij : i ≠ j) :
    arrival t (fun k ↦ R k ↔ G k) i j =
      if G i then arrival t R i j else n - arrival t R i j := by
  unfold arrival
  split
  · rename_i h
    simp [h]
  rename_i h
  let s := (univ \ {i,j} : Finset (Fin n))
  let p k := t i k < t i j ↔ R i
  have hcard : #s = n - 2 := by
    unfold s
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
  have hn : 2 ≤ n := by
    have := card_le_univ ({i,j} : Finset (Fin n))
    rwa [card_pair hij, Fintype.card_fin] at this
  trans 1 + #(s.filter (fun k ↦ ¬p k))
  · apply congrArg (1+·)
    apply congrArg card
    ext k
    simp only [mem_filter,s,p]
    tauto
  have hsum := card_filter_add_card_filter_not (s := s) p
  change 1 + #(s.filter (fun k ↦ ¬p k)) = n - (1 + #(s.filter p))
  omega

lemma safe (h : OrderRule t ρ R) (hn : Odd n) :
    ∃ F, ∀ i j, i ≠ j → arrival t F i j ≠ arrival t F j i := by
  let G i := (ρ i).val % 2 = 0
  let F i := R i ↔ G i
  have pair (i j) (hij : ρ i < ρ j) : arrival t F i j ≠ arrival t F j i := by
    have hne := ne_of_apply_ne ρ hij.ne
    have hs := rank_sum h hij
    unfold Nat.ModEq at hs
    rw [Nat.odd_iff] at hn
    change (ρ i).val < (ρ j).val at hij
    have le (a b : Fin n) (hab : a ≠ b) : arrival t R a b ≤ n := by
      have hh := card_filter_le (univ \ {a,b} : Finset (Fin n))
        (fun k ↦ t a k < t a b ↔ R a)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab] at hh
      unfold arrival
      omega
    have := le i j hne
    have := le j i hne.symm
    unfold F
    rw [reversed R G hne, reversed R G hne.symm]
    unfold G
    split_ifs <;> omega
  refine ⟨F, fun i j hij ↦ ?_⟩
  exact (lt_or_gt_of_ne (ρ.injective.ne hij)).elim (pair i j) (fun h ↦ (pair j i h).symm)

lemma same_side {a b c d e f g : Prop} (h : ((a ↔ b) ↔ (c ↔ d)) ↔ ¬g)
    (h' : ((e ↔ b) ↔ (f ↔ d)) ↔ ¬g) : (a ↔ e) ↔ (c ↔ f) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [not_iff_not] <;> tauto

lemma collision (h : OrderRule t ρ R) (F : Fin n → Prop) {i j : Fin n} (hij : ρ i < ρ j)
    (hd : ∀ k, k ≠ i → k ≠ j →
      (((F i ↔ R i) ↔ (F j ↔ R j)) ↔ ρ k ∉ Ioo (ρ i) (ρ j))) :
    arrival t F i j = arrival t F j i := by
  unfold arrival
  rw [pair_comm j i]
  congr 2
  apply filter_congr
  intro k hk
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hk
  exact same_side (h i j k hij hk.1 hk.2) (hd k hk.1 hk.2)

lemma necessary (h : OrderRule t ρ R) (hn : 2 ≤ n)
    (F : Fin n → Prop) (hf : ∀ i j, i ≠ j → arrival t F i j ≠ arrival t F j i) : Odd n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let d (i : Fin (n+1)) := F (ρ.symm i) ↔ R (ρ.symm i)
  have alt (i : Fin n) : ¬(d i.castSucc ↔ d i.succ) := by
    intro he
    have hi : ρ (ρ.symm i.castSucc) < ρ (ρ.symm i.succ) := by simp
    apply hf _ _ (ne_of_apply_ne ρ hi.ne)
    apply collision h F hi
    intro k _ _
    refine iff_of_true he ?_
    rw [ρ.apply_symm_apply, ρ.apply_symm_apply]
    simp only [mem_Ioo, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    omega
  have hd (i : Fin (n+1)) : (d 0 ↔ d i) ↔ i.val%2 = 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hp : i.succ.val%2 = 0 ↔ ¬ i.castSucc.val%2 = 0 := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      rw [hp, ← ih]
      have := alt i
      clear * - this
      tauto
  by_contra bad
  rw [Nat.odd_iff] at bad
  have hdiff : ¬(d 0 ↔ d (Fin.last n)) := by rw [hd,Fin.val_last]; omega
  have hl : ρ (ρ.symm 0) < ρ (ρ.symm (Fin.last n)) := by
    rw [ρ.apply_symm_apply, ρ.apply_symm_apply, Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
  apply hf _ _ (ne_of_apply_ne ρ hl.ne)
  apply collision h F hl
  intro k hk hk'
  refine iff_of_false hdiff (not_not.mpr ?_)
  rw [ρ.apply_symm_apply, ρ.apply_symm_apply, mem_Ioo]
  rw [Ne, ρ.eq_symm_apply] at hk hk'
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last, Fin.lt_def] at hk hk' ⊢
  omega

snip end

problem imo2016_p6 (hn : 2 ≤ n) (o : Orientation ℝ V (Fin 2)) (A B : Fin n → Pt)
    (t : Fin n → Fin n → ℝ) (h : Crossings o A B t) :
    (∃ F, ∀ i j, i ≠ j → arrival t F i j ≠ arrival t F j i) ↔ Odd n := by
  obtain ⟨ρ,R,hr⟩ := order_rule o hn A B t h
  exact ⟨fun ⟨F,hF⟩ ↦ necessary hr hn F hF, safe hr⟩

end Imo2016P6
