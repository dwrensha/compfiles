/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1982, Problem 6

Let S be a square with sides of length 100, and let L be a path within S which
does not meet itself and which is composed of line segments A₀A₁, A₁A₂, ..., Aₙ₋₁Aₙ
with A₀ ≠ Aₙ. Suppose that for every point P of the boundary of S there is a point
of L at a distance from P not greater than 1/2. Prove that there are two points
X and Y in L such that the distance between X and Y is not greater than 1, and
the length of that part of L which lies between X and Y is not smaller than 198.
-/

namespace Imo1982P6

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The square `[0, 100] × [0, 100]`. -/
def InSquare (p : Pt) : Prop := ∀ i, p i ∈ Set.Icc (0 : ℝ) 100

/-- The boundary of the square. -/
def OnBoundary (p : Pt) : Prop := InSquare p ∧ ∃ i, p i = 0 ∨ p i = 100

/-- The polygonal path through the points `A 0`, `A 1`, `A 2`, ..., parametrized so
that `path A k = A k` and `path A` is affine on each interval `[k, k + 1]`. -/
noncomputable def path (A : ℕ → Pt) (t : ℝ) : Pt :=
  AffineMap.lineMap (A ⌊t⌋₊) (A (⌊t⌋₊ + 1)) (t - ⌊t⌋₊)

snip begin

/-
# Solution

Let `γ = path A`. Choose times `t_A`, `t_B`, `t_C`, `t_D` at which `γ` is within `1/2` of
the four corners `A`, `B`, `C`, `D` of the square. Among these we can find two adjacent
corners `U`, `V` and a third corner `W` with `t_U ≤ t_W ≤ t_V`. Write `m = t_W`.

The side `UV` is connected and is covered by the two closed sets of points within `1/2`
of `γ([0, m])` and of `γ([m, n])`. The first contains `U` and the second contains `V`,
so they have a common point `P` on `UV`: there are `s ≤ m ≤ t` with `γ(s)` and `γ(t)`
within `1/2` of `P`. Then `γ(s)` and `γ(t)` are at most `1` apart. Both are within `1/2`
of the line `UV`, and `γ(m)` is within `1/2` of `W`, which is at distance `100` from that
line. So the path from `γ(s)` to `γ(t)` has length at least `99 + 99`.
-/

lemma path_eq (A : ℕ → Pt) (k : ℕ) {t : ℝ} (h1 : k ≤ t) (h2 : t ≤ k + 1) :
    path A t = AffineMap.lineMap (A k) (A (k + 1)) (t - k) := by
  have h0 : (0 : ℝ) ≤ t := (Nat.cast_nonneg k).trans h1
  rcases h2.lt_or_eq with h | rfl
  · rw [path, (Nat.floor_eq_iff h0).2 ⟨h1, h⟩]
  · rw [path, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast,
      sub_self, AffineMap.lineMap_apply_zero]
    push_cast
    rw [add_sub_cancel_left, AffineMap.lineMap_apply_one]

lemma continuousOn_path (A : ℕ → Pt) (n : ℕ) : ContinuousOn (path A) (Set.Icc 0 n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Set.Icc_union_Icc_eq_Icc (b := (n : ℝ)) (Nat.cast_nonneg n) (by push_cast; linarith)]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have hc : Continuous fun t : ℝ ↦ AffineMap.lineMap (A n) (A (n + 1)) (t - n) := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      fun_prop
    refine hc.continuousOn.congr fun t ht ↦ path_eq A n ht.1 ?_
    have := ht.2
    push_cast at this
    exact this

lemma key {A : ℕ → Pt} {n : ℕ}
    (hL : ∀ P, OnBoundary P → ∃ t ∈ Set.Icc (0 : ℝ) n, dist P (path A t) ≤ 1 / 2)
    (i : Fin 2) {U V W : Pt} (hU : InSquare U) (hV : InSquare V)
    (hc : U i = 0 ∨ U i = 100) (hUV : V i = U i) (hW : |W i - U i| = 100)
    {tU m tV : ℝ} (h0 : 0 ≤ tU) (h1 : tU ≤ m) (h2 : m ≤ tV) (h3 : tV ≤ n)
    (dU : dist U (path A tU) ≤ 1 / 2) (dW : dist W (path A m) ≤ 1 / 2)
    (dV : dist V (path A tV) ≤ 1 / 2) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ n ∧ dist (path A s) (path A t) ≤ 1 ∧
      198 ≤ eVariationOn (path A) (Set.Icc s t) := by
  have hF : ∀ a b : ℝ, 0 ≤ a → b ≤ n →
      IsClosed {P | ∃ t ∈ Set.Icc a b, dist P (path A t) ≤ 1 / 2} := by
    intro a b ha hb
    have hK : IsCompact (path A '' Set.Icc a b) :=
      isCompact_Icc.image_of_continuousOn
        ((continuousOn_path A n).mono (Set.Icc_subset_Icc ha hb))
    have : {P | ∃ t ∈ Set.Icc a b, dist P (path A t) ≤ 1 / 2} =
        Metric.cthickening (1 / 2) (path A '' Set.Icc a b) := by
      rw [Metric.cthickening_eq_biUnion_closedBall _ (by norm_num), hK.isClosed.closure_eq]
      ext P
      simp [Metric.mem_closedBall]
    rw [this]
    exact Metric.isClosed_cthickening
  have hseg : ∀ P ∈ segment ℝ U V, OnBoundary P ∧ P i = U i := by
    rintro P ⟨a, b, ha, hb, hab, rfl⟩
    have hi : ∀ j, (a • U + b • V) j = a * U j + b * V j := fun j ↦ by simp
    have hPi : (a • U + b • V) i = U i := by
      rw [hi, hUV]
      linear_combination U i * hab
    refine ⟨⟨fun j ↦ ?_, i, by rwa [hPi]⟩, hPi⟩
    rw [hi]
    have := mul_le_mul_of_nonneg_left (hU j).2 ha
    have := mul_le_mul_of_nonneg_left (hV j).2 hb
    exact ⟨add_nonneg (mul_nonneg ha (hU j).1) (mul_nonneg hb (hV j).1), by linarith⟩
  obtain ⟨P, hP, ⟨s, hs, hPs⟩, ⟨t, ht, hPt⟩⟩ :=
    isPreconnected_closed_iff.1 (convex_segment U V).isPreconnected
      {P | ∃ t ∈ Set.Icc 0 m, dist P (path A t) ≤ 1 / 2}
      {P | ∃ t ∈ Set.Icc m (n : ℝ), dist P (path A t) ≤ 1 / 2}
      (hF 0 m le_rfl (h2.trans h3)) (hF m n (h0.trans h1) le_rfl)
      (fun P hP ↦ by
        obtain ⟨t, ht, hd⟩ := hL P (hseg P hP).1
        rcases le_total t m with h | h
        · exact Or.inl ⟨t, ⟨ht.1, h⟩, hd⟩
        · exact Or.inr ⟨t, ⟨h, ht.2⟩, hd⟩)
      ⟨U, left_mem_segment _ _ _, tU, ⟨h0, h1⟩, dU⟩
      ⟨V, right_mem_segment _ _ _, tV, ⟨h2, h3⟩, dV⟩
  have hcoord : ∀ X Y : Pt, |X i - Y i| ≤ dist X Y := fun X Y ↦ by
    have := PiLp.norm_apply_le (X - Y) i
    rwa [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at this
  have hPi := (hseg P hP).2
  have e1 := abs_le.1 ((hcoord P (path A s)).trans hPs)
  have e2 := abs_le.1 ((hcoord P (path A t)).trans hPt)
  have e3 := abs_le.1 ((hcoord W (path A m)).trans dW)
  have d1 : 99 ≤ dist (path A s) (path A m) := by
    refine le_trans ?_ (hcoord _ _)
    rcases (abs_eq (by norm_num)).1 hW with h | h
    · linarith [neg_abs_le (path A s i - path A m i)]
    · linarith [le_abs_self (path A s i - path A m i)]
  have d2 : 99 ≤ dist (path A m) (path A t) := by
    refine le_trans ?_ (hcoord _ _)
    rcases (abs_eq (by norm_num)).1 hW with h | h
    · linarith [le_abs_self (path A m i - path A t i)]
    · linarith [neg_abs_le (path A m i - path A t i)]
  refine ⟨s, t, hs.1, hs.2.trans ht.1, ht.2, ?_, ?_⟩
  · linarith [dist_triangle (path A s) P (path A t), dist_comm P (path A s)]
  · calc (198 : ENNReal) = ENNReal.ofReal 99 + ENNReal.ofReal 99 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
      _ ≤ edist (path A s) (path A m) + edist (path A m) (path A t) := by
          rw [edist_dist, edist_dist]
          exact add_le_add (ENNReal.ofReal_le_ofReal d1) (ENNReal.ofReal_le_ofReal d2)
      _ ≤ eVariationOn (path A) (Set.Icc s m) + eVariationOn (path A) (Set.Icc m t) :=
          add_le_add
            (eVariationOn.edist_le _ (Set.left_mem_Icc.2 hs.2) (Set.right_mem_Icc.2 hs.2))
            (eVariationOn.edist_le _ (Set.left_mem_Icc.2 ht.1) (Set.right_mem_Icc.2 ht.1))
      _ ≤ eVariationOn (path A) (Set.Icc s m ∪ Set.Icc m t) :=
          eVariationOn.add_le_union _ fun x hx y hy ↦ hx.2.trans hy.1
      _ = eVariationOn (path A) (Set.Icc s t) := by rw [Set.Icc_union_Icc_eq_Icc hs.2 ht.1]

/-- A corner of the square. -/
noncomputable def corner (a b : ℝ) : Pt := !₂[a, b]

snip end

problem imo1982_p6 (n : ℕ) (A : ℕ → Pt)
    (_hS : ∀ i ≤ n, InSquare (A i))
    (_hinj : Set.InjOn (path A) (Set.Icc 0 n))
    (_hne : A 0 ≠ A n)
    (hL : ∀ P, OnBoundary P → ∃ t ∈ Set.Icc (0 : ℝ) n, dist P (path A t) ≤ 1 / 2) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ n ∧ dist (path A s) (path A t) ≤ 1 ∧
      198 ≤ eVariationOn (path A) (Set.Icc s t) := by
  have hc : ∀ a b : ℝ, (a = 0 ∨ a = 100) → (b = 0 ∨ b = 100) →
      InSquare (corner a b) ∧ ∃ t ∈ Set.Icc (0 : ℝ) n, dist (corner a b) (path A t) ≤ 1 / 2 := by
    intro a b ha hb
    have h : InSquare (corner a b) := by
      intro j
      fin_cases j
      · rcases ha with rfl | rfl <;> norm_num [corner]
      · rcases hb with rfl | rfl <;> norm_num [corner]
    exact ⟨h, hL _ ⟨h, 0, by simpa [corner] using ha⟩⟩
  obtain ⟨sA, tA, hA, dA⟩ := hc 0 0 (.inl rfl) (.inl rfl)
  obtain ⟨sB, tB, hB, dB⟩ := hc 100 0 (.inr rfl) (.inl rfl)
  obtain ⟨sC, tC, hC, dC⟩ := hc 100 100 (.inr rfl) (.inr rfl)
  obtain ⟨sD, tD, hD, dD⟩ := hc 0 100 (.inl rfl) (.inr rfl)
  rcases le_total tA tB with h1 | h1 <;> rcases le_total tB tC with h2 | h2
  · rcases le_total tB tD with h3 | h3
    · exact key hL 0 sA sD (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hA.1 h1 h3 hD.2 dA dB dD
    · exact key hL 1 sD sC (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hD.1 h3 h2 hC.2 dD dB dC
  · rcases le_total tA tC with h3 | h3
    · exact key hL 1 sA sB (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hA.1 h3 h2 hB.2 dA dC dB
    · exact key hL 0 sC sB (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hC.1 h3 h1 hB.2 dC dA dB
  · rcases le_total tA tC with h3 | h3
    · exact key hL 0 sB sC (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hB.1 h1 h3 hC.2 dB dA dC
    · exact key hL 1 sB sA (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hB.1 h2 h3 hA.2 dB dC dA
  · rcases le_total tB tD with h3 | h3
    · exact key hL 1 sC sD (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hC.1 h2 h3 hD.2 dC dB dD
    · exact key hL 0 sD sA (by norm_num [corner]) (by norm_num [corner])
        (by norm_num [corner]) hD.1 h3 h1 hA.2 dD dB dA

end Imo1982P6
