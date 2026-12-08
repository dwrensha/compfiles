/-
Copyright (c) 2026 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics, .Geometry] }

/-!
# International Mathematical Olympiad 2013, Problem 2

A configuration of 4027 points of the plane is called Colombian if it
consists of 2013 red points and 2014 blue points, and no three of the
points of the configuration are collinear. By drawing some lines, the
plane is divided into several regions. An arrangement of lines is good
for a Colombian configuration if the following two conditions are
satisfied:

 * no line passes through any point of the configuration;
 * no region contains points of both colours.

Find the least value of k such that for any Colombian configuration of
4027 points, there is a good arrangement of k lines.
-/

namespace Imo2013P2

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- A configuration of 2013 red points and 2014 blue points in the plane,
all distinct, such that no three points of the configuration are collinear. -/
structure ColombianConfiguration where
  red : Finset Pt
  blue : Finset Pt
  red_card : red.card = 2013
  blue_card : blue.card = 2014
  red_blue_disjoint : Disjoint red blue
  not_collinear : ∀ p₁ ∈ red ∪ blue, ∀ p₂ ∈ red ∪ blue, ∀ p₃ ∈ red ∪ blue,
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear ℝ {p₁, p₂, p₃}

/--
An arrangement of lines (one-dimensional affine subspaces of the plane)
is *good* for a configuration if no line passes through a point of the
configuration and every red point is strictly separated from every blue
point by at least one of the lines.

(The regions determined by an arrangement of lines are convex, and two
points lying on none of the lines belong to the same region if and only
if they are strictly on the same side of every line. Therefore, requiring
each red-blue pair to be strictly separated by some line is equivalent to
requiring that no region contains points of both colours.)
-/
def GoodArrangement (cfg : ColombianConfiguration) {k : ℕ}
    (lines : Fin k → AffineSubspace ℝ Pt) : Prop :=
  (∀ i, Module.finrank ℝ (lines i).direction = 1) ∧
  (∀ i, ∀ p ∈ cfg.red ∪ cfg.blue, p ∉ lines i) ∧
  (∀ p ∈ cfg.red, ∀ q ∈ cfg.blue, ∃ i, (lines i).SOppSide p q)

snip begin

open scoped RealInnerProductSpace

/-! ### Plane geometry and lines as level sets of linear functionals -/

lemma Pt.ext {x y : Pt} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  apply WithLp.ofLp_injective (p := 2)
  funext i; fin_cases i <;> assumption

lemma inner_pt (n x : Pt) : ⟪n, x⟫ = n 0 * x 0 + n 1 * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  simp only [conj_trivial]; ring

/-- Rotation by 90 degrees. -/
def rot90 (v : Pt) : Pt := !₂[-(v 1), v 0]

@[simp] lemma rot90_apply0 (v : Pt) : rot90 v 0 = -(v 1) := rfl
@[simp] lemma rot90_apply1 (v : Pt) : rot90 v 1 = v 0 := rfl

lemma inner_rot90_self (v : Pt) : ⟪rot90 v, v⟫ = 0 := by
  rw [inner_pt, rot90_apply0, rot90_apply1]; ring

lemma rot90_rot90 (v : Pt) : rot90 (rot90 v) = -v :=
  Pt.ext (by simp) (by simp)

lemma rot90_ne_zero {v : Pt} (hv : v ≠ 0) : rot90 v ≠ 0 := fun h ↦
  hv <| Pt.ext (by simpa using congrArg (· 1) h) (by simpa using congrArg (· 0) h)

lemma inner_rot90_eq_zero_iff {v y : Pt} (hv : v ≠ 0) :
    ⟪rot90 v, y⟫ = 0 ↔ ∃ t : ℝ, y = t • v := by
  refine ⟨fun h ↦ ?_, by rintro ⟨t, rfl⟩; rw [real_inner_smul_right, inner_rot90_self, mul_zero]⟩
  rw [inner_pt, rot90_apply0, rot90_apply1] at h
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hc; push Not at hc
    exact hv (Pt.ext (by simpa using hc.1) (by simpa using hc.2))
  rcases hv' with h0 | h1
  · refine ⟨y 0 / v 0, Pt.ext ?_ ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · field_simp
    · field_simp; linarith
  · refine ⟨y 1 / v 1, Pt.ext ?_ ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · field_simp; linarith
    · field_simp

lemma collinear_of_inner_rot90_eq_zero {z w x : Pt} (hwz : w ≠ z)
    (h : ⟪rot90 (w - z), x - z⟫ = 0) : Collinear ℝ {z, w, x} := by
  obtain ⟨t, ht⟩ := (inner_rot90_eq_zero_iff (sub_ne_zero.mpr hwz)).mp h
  rw [collinear_iff_of_mem (Set.mem_insert z {w, x})]
  refine ⟨w - z, fun p hp ↦ ?_⟩
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, by rw [← ht]; simp⟩

/-- The line `{x | ⟪n, x⟫ = c}` (when `n ≠ 0`). -/
noncomputable def perp (n : Pt) (c : ℝ) : AffineSubspace ℝ Pt :=
  AffineSubspace.mk' ((c / ⟪n, n⟫) • n) (ℝ ∙ rot90 n)

lemma finrank_direction_perp {n : Pt} (hn : n ≠ 0) (c : ℝ) :
    Module.finrank ℝ (perp n c).direction = 1 := by
  rw [perp, AffineSubspace.direction_mk', finrank_span_singleton (rot90_ne_zero hn)]

lemma mem_perp {n : Pt} (hn : n ≠ 0) {c : ℝ} {x : Pt} : x ∈ perp n c ↔ ⟪n, x⟫ = c := by
  have hnn : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.mpr hn
  rw [perp, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  have hiff := (inner_rot90_eq_zero_iff (y := x -ᵥ (c / ⟪n, n⟫) • n) (rot90_ne_zero hn)).symm
  rw [rot90_rot90, inner_neg_left, neg_eq_zero] at hiff
  rw [show (∃ a : ℝ, a • rot90 n = x -ᵥ (c / ⟪n, n⟫) • n) ↔
      ∃ a : ℝ, x -ᵥ (c / ⟪n, n⟫) • n = a • rot90 n by simp [eq_comm], hiff]
  rw [vsub_eq_sub, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hnn, sub_eq_zero]

/-- Every line in the plane is the level set `{z | ⟪n, z⟫ = c}` for some `n ≠ 0`. -/
lemma exists_normal {ℓ : AffineSubspace ℝ Pt} (hl : Module.finrank ℝ ℓ.direction = 1) :
    ∃ (n : Pt) (c : ℝ), n ≠ 0 ∧ ∀ z : Pt, z ∈ ℓ ↔ ⟪n, z⟫ = c := by
  have hbot : ℓ ≠ ⊥ := fun h ↦ by rw [h, AffineSubspace.direction_bot] at hl; simp at hl
  obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot ℓ).mpr hbot
  have hdbot : ℓ.direction ≠ ⊥ := fun h ↦ by rw [h] at hl; simp at hl
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdbot
  have hspan : (ℝ ∙ v) = ℓ.direction := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem v ℓ.direction).mpr hv)
    (by rw [hl, finrank_span_singleton hv0])
  refine ⟨rot90 v, ⟪rot90 v, p₀⟫, rot90_ne_zero hv0, fun z ↦ ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ z, ← hspan,
    Submodule.mem_span_singleton,
    show (∃ a : ℝ, a • v = z -ᵥ p₀) ↔ ∃ a : ℝ, z -ᵥ p₀ = a • v by simp [eq_comm],
    ← inner_rot90_eq_zero_iff hv0, vsub_eq_sub, inner_sub_right, sub_eq_zero]

/-- `x` and `y` lie strictly on opposite sides of `{z | ⟪n, z⟫ = c}` iff `⟪n, x⟫` and `⟪n, y⟫`
strictly bracket `c`. -/
lemma sOppSide_iff {ℓ : AffineSubspace ℝ Pt} {n : Pt} {c : ℝ}
    (hmem : ∀ z : Pt, z ∈ ℓ ↔ ⟪n, z⟫ = c) (x y : Pt) :
    ℓ.SOppSide x y ↔ (⟪n, x⟫ < c ∧ c < ⟪n, y⟫) ∨ (⟪n, y⟫ < c ∧ c < ⟪n, x⟫) := by
  have key : ∀ a b : Pt, ⟪n, a⟫ < c → c < ⟪n, b⟫ → ℓ.SOppSide a b := by
    intro a b ha hb
    have hab : (0 : ℝ) < ⟪n, b⟫ - ⟪n, a⟫ := by linarith
    set t : ℝ := (c - ⟪n, a⟫) / (⟪n, b⟫ - ⟪n, a⟫)
    have ht0 : 0 < t := div_pos (by linarith) hab
    have ht1 : t < 1 := (div_lt_one hab).mpr (by linarith)
    set p : Pt := a + t • (b - a)
    have hpl : p ∈ ℓ := by
      rw [hmem, inner_add_right, real_inner_smul_right, inner_sub_right]
      dsimp only [t]; field_simp; ring
    refine ⟨⟨p, hpl, p, hpl, ?_⟩, by rw [hmem]; linarith, by rw [hmem]; linarith⟩
    rw [show a -ᵥ p = t • (a - b) by rw [vsub_eq_sub]; dsimp only [p]; module,
        show p -ᵥ b = (1 - t) • (a - b) by rw [vsub_eq_sub]; dsimp only [p]; module]
    exact ((SameRay.refl _).nonneg_smul_left ht0.le).nonneg_smul_right (by linarith)
  refine ⟨?_, fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ key x y hx hy) (fun ⟨hy, hx⟩ ↦ (key y x hy hx).symm)⟩
  rintro ⟨⟨p₁, hp₁, p₂, hp₂, hray⟩, hx, hy⟩
  have hxp₁ : x -ᵥ p₁ ≠ 0 := vsub_ne_zero.mpr fun h ↦ hx (h ▸ hp₁)
  have hyp₂ : p₂ -ᵥ y ≠ 0 := vsub_ne_zero.mpr fun h ↦ hy (h ▸ hp₂)
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hray.exists_pos hxp₁ hyp₂
  have hinner : r₁ * (⟪n, x⟫ - c) = r₂ * (c - ⟪n, y⟫) := by
    have := congrArg (⟪n, ·⟫) hr
    simp only [real_inner_smul_right, vsub_eq_sub, inner_sub_right,
      (hmem p₁).mp hp₁, (hmem p₂).mp hp₂] at this
    linarith
  have hxc : ⟪n, x⟫ ≠ c := fun h ↦ hx ((hmem x).mpr h)
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · have hneg : r₂ * (c - ⟪n, y⟫) < 0 := hinner ▸ mul_neg_of_pos_of_neg hr₁ (by linarith)
    exact Or.inl ⟨hlt, by linarith [neg_of_mul_neg_right hneg hr₂.le]⟩
  · have hpos : 0 < r₂ * (c - ⟪n, y⟫) := hinner ▸ mul_pos hr₁ (by linarith)
    exact Or.inr ⟨by linarith [pos_of_mul_pos_right hpos hr₂.le], hgt⟩

/-! ### Upper bound: 2013 lines always suffice

Given any Colombian configuration `S = red ∪ blue` (2013 red, 2014 blue, no 3 collinear):
1. Pick a generic direction `u` so all points of `S` have distinct projections `⟪u, ·⟫`, and let
   `z ∈ S` minimize `⟪u, ·⟫`.
2. Cut off either a single red point or a pair of blue points with one line `ℓ₀`:
   - If `z` is red, cut `{z}` off perpendicular to `u`.
   - If `z` is blue, let `{z, w}` be a supporting convex-hull edge at `z` (found by minimizing
     slope relative to `u`):
     - If `w` is blue, cut `{z, w}` off parallel to `zw`.
     - If `w` is red, tilt the supporting line slightly by `-u` to isolate `{w}` alone.
3. The remaining points of that colour class have size `2012 = 2 · 1006`; isolate them in pairs,
   each pair inside a narrow strip between two parallel lines, using `2012` additional lines.
-/

def No3Col (S : Finset Pt) : Prop :=
  ∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ p₃ ∈ S,
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → ¬ Collinear ℝ {p₁, p₂, p₃}

/-- Cut a nonempty subset `Z` of `S` off from `S \ Z` with a single line, given a linear
functional whose values on `Z` lie strictly below its values on `S \ Z`. -/
lemma exists_cut {S Z : Finset Pt} (hZne : Z.Nonempty) (hne : (S \ Z).Nonempty)
    {n : Pt} {t : ℝ} (hZ : ∀ p ∈ Z, ⟪n, p⟫ ≤ t) (hX : ∀ x ∈ S \ Z, t < ⟪n, x⟫) :
    ∃ ℓ : AffineSubspace ℝ Pt, Module.finrank ℝ ℓ.direction = 1 ∧
      (∀ p ∈ S, p ∉ ℓ) ∧ ∀ p ∈ Z, ∀ x ∈ S \ Z, ℓ.SOppSide p x := by
  obtain ⟨m, hmmem, hmle⟩ := (S \ Z).exists_min_image (⟪n, ·⟫) hne
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := hZne
    have h1 := hZ p hp; have h2 := hX m hmmem; simp at h1 h2; linarith
  set c := (t + ⟪n, m⟫) / 2 with hc
  have htm : t < ⟪n, m⟫ := hX m hmmem
  refine ⟨perp n c, finrank_direction_perp hn c, fun p hp ↦ ?_, fun p hpZ x hx ↦ ?_⟩
  · rw [mem_perp hn]
    by_cases hpZ : p ∈ Z
    · linarith [hZ p hpZ, hc]
    · linarith [hmle p (Finset.mem_sdiff.mpr ⟨hp, hpZ⟩), hc]
  · rw [sOppSide_iff (fun _ ↦ mem_perp hn)]
    exact Or.inl ⟨by linarith [hZ p hpZ, hc], by linarith [hmle x hx, hc]⟩

/-- Cut a pair `{A, B} ⊆ S` off from `S \ {A, B}` with two parallel lines forming a narrow strip. -/
lemma exists_strip {S : Finset Pt} (h3 : No3Col S) {A B : Pt}
    (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B) (hne : (S \ ({A, B} : Finset Pt)).Nonempty) :
    ∃ ℓ₁ ℓ₂ : AffineSubspace ℝ Pt,
      Module.finrank ℝ ℓ₁.direction = 1 ∧ Module.finrank ℝ ℓ₂.direction = 1 ∧
      (∀ p ∈ S, p ∉ ℓ₁ ∧ p ∉ ℓ₂) ∧
      ∀ p ∈ ({A, B} : Finset Pt), ∀ x ∈ S \ ({A, B} : Finset Pt),
        ℓ₁.SOppSide p x ∨ ℓ₂.SOppSide p x := by
  set n := rot90 (B - A)
  have hn : n ≠ 0 := rot90_ne_zero (sub_ne_zero.mpr hAB.symm)
  set c₀ := ⟪n, A⟫
  have hcB : ⟪n, B⟫ = c₀ := by
    have h := inner_rot90_self (B - A)
    rw [inner_sub_right] at h; linarith
  have hvals : ∀ p ∈ ({A, B} : Finset Pt), ⟪n, p⟫ = c₀ := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [rfl; exact hcB]
  have hoff : ∀ x ∈ S \ ({A, B} : Finset Pt), ⟪n, x⟫ ≠ c₀ := by
    intro x hx h
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hzero : ⟪rot90 (B - A), x - A⟫ = 0 := by rw [inner_sub_right]; linarith
    exact h3 A hA B hB x hx.1 hAB (Ne.symm hx.2.1) (Ne.symm hx.2.2)
      (collinear_of_inner_rot90_eq_zero hAB.symm hzero)
  obtain ⟨x₀, hx₀, hminx⟩ := (S \ ({A, B} : Finset Pt)).exists_min_image (|⟪n, ·⟫ - c₀|) hne
  set ε := |⟪n, x₀⟫ - c₀|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr (hoff _ hx₀))
  refine ⟨perp n (c₀ + ε / 2), perp n (c₀ - ε / 2),
    finrank_direction_perp hn _, finrank_direction_perp hn _, fun p hp ↦ ?_, fun p hp x hx ↦ ?_⟩
  · by_cases hp2 : p ∈ ({A, B} : Finset Pt)
    · rw [mem_perp hn, mem_perp hn, hvals p hp2]; exact ⟨by linarith, by linarith⟩
    · have h := hminx p (Finset.mem_sdiff.mpr ⟨hp, hp2⟩)
      rw [mem_perp hn, mem_perp hn]
      exact ⟨fun heq ↦ by rw [heq, show c₀ + ε / 2 - c₀ = ε / 2 by ring,
               abs_of_pos (by linarith)] at h; linarith,
             fun heq ↦ by rw [heq, show c₀ - ε / 2 - c₀ = -(ε / 2) by ring, abs_neg,
               abs_of_pos (by linarith)] at h; linarith⟩
  · have hv := hvals p hp
    have h := hminx x hx
    rw [sOppSide_iff (fun _ ↦ mem_perp hn), sOppSide_iff (fun _ ↦ mem_perp hn)]
    rcases le_or_gt c₀ ⟪n, x⟫ with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at h
      exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · rw [abs_of_neg (by linarith)] at h
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Isolate a `2 * m`-element subset `C ⊆ S` from `S \ C` using `2 * m` lines (two per pair). -/
lemma pair_strips {S : Finset Pt} (h3 : No3Col S) (hcard : 4 ≤ S.card) :
    ∀ (m : ℕ) (C : Finset Pt), C ⊆ S → C.card = 2 * m →
    ∃ L : List (AffineSubspace ℝ Pt), L.length = 2 * m ∧
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ ∈ L, ∀ p ∈ S, p ∉ ℓ) ∧
      (∀ p ∈ C, ∀ x ∈ S \ C, ∃ ℓ ∈ L, ℓ.SOppSide p x) := by
  intro m
  induction m with
  | zero =>
    intro C _ hC
    exact ⟨[], rfl, by simp, by simp, fun p hp ↦ by simp [Finset.card_eq_zero.mp hC] at hp⟩
  | succ m ih =>
    intro C hCS hC
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hA]; omega : 0 < (C.erase A).card)
    have hBA : B ≠ A := Finset.ne_of_mem_erase hB
    have hBC : B ∈ C := Finset.mem_of_mem_erase hB
    have hne : (S \ ({A, B} : Finset Pt)).Nonempty := Finset.card_pos.mp <| by
      have := Finset.le_card_sdiff ({A, B} : Finset Pt) S
      have : ({A, B} : Finset Pt).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    obtain ⟨ℓ₁, ℓ₂, hr₁, hr₂, havoid, hsep⟩ := exists_strip h3 (hCS hA) (hCS hBC) hBA.symm hne
    set C' := (C.erase A).erase B
    have hC'sub : C' ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hC'card : C'.card = 2 * m := by
      rw [Finset.card_erase_of_mem hB, Finset.card_erase_of_mem hA, hC]; omega
    obtain ⟨L', hlen, hline, havoid', hsep'⟩ := ih C' (hC'sub.trans hCS) hC'card
    refine ⟨ℓ₁ :: ℓ₂ :: L', by simp [hlen]; ring, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun p hp x hx ↦ ?_⟩
    · rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact hr₁
      · rcases List.mem_cons.mp hℓ with rfl | hℓ
        · exact hr₂
        · exact hline ℓ hℓ
    · rcases List.mem_cons.mp hℓ with rfl | hℓ
      · exact fun p hp ↦ (havoid p hp).1
      · rcases List.mem_cons.mp hℓ with rfl | hℓ
        · exact fun p hp ↦ (havoid p hp).2
        · exact havoid' ℓ hℓ
    · obtain ⟨hxS, hxC⟩ := Finset.mem_sdiff.mp hx
      by_cases hpAB : p ∈ ({A, B} : Finset Pt)
      · have hxAB : x ∈ S \ ({A, B} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hxS, fun h ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> exact hxC (by assumption)⟩
        rcases hsep p hpAB x hxAB with h | h
        · exact ⟨ℓ₁, List.mem_cons_self .., h⟩
        · exact ⟨ℓ₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpAB
        have hpC' : p ∈ C' := Finset.mem_erase.mpr ⟨hpAB.2, Finset.mem_erase.mpr ⟨hpAB.1, hp⟩⟩
        have hxC' : x ∈ S \ C' := Finset.mem_sdiff.mpr ⟨hxS, fun hc ↦ hxC (hC'sub hc)⟩
        obtain ⟨ℓ, hℓL, hℓ⟩ := hsep' p hpC' x hxC'
        exact ⟨ℓ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hℓL), hℓ⟩

/-- For any finite set `S`, there is a direction `u` assigning distinct projections to all
points of `S`. -/
lemma exists_generic_dir (S : Finset Pt) :
    ∃ u : Pt, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⟪u, p⟫ ≠ ⟪u, q⟫ := by
  let bad : Finset ℝ := (S ×ˢ S).image fun pq ↦ -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨!₂[1, t], fun p hp q hq hpq h ↦ ?_⟩
  rw [inner_pt, inner_pt] at h
  change 1 * p 0 + t * p 1 = 1 * q 0 + t * q 1 at h
  by_cases h1 : p 1 = q 1
  · exact hpq (Pt.ext (by rw [h1] at h; linarith) h1)
  · apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    field_simp; linarith

/-- Given a unique minimizer `z ∈ S` of `⟪u, ·⟫`, minimizing the slope `⟪rot90 u, x - z⟫ / ⟪u, x - z⟫`
over `S \ {z}` produces a supporting convex-hull edge `{z, w}` with all other points strictly on
the positive side of `n₀ = rot90 (w - z)`. -/
lemma exists_hull_edge {S : Finset Pt} (h3 : No3Col S) {z u : Pt} (hz : z ∈ S)
    (hmin : ∀ x ∈ S, x ≠ z → ⟪u, z⟫ < ⟪u, x⟫) (hne : (S.erase z).Nonempty) :
    ∃ w ∈ S, w ≠ z ∧ ⟪rot90 (w - z), w - z⟫ = 0 ∧
      ∀ x ∈ S, x ≠ z → x ≠ w → 0 < ⟪rot90 (w - z), x - z⟫ := by
  obtain ⟨w, hw, hwmin⟩ :=
    (S.erase z).exists_min_image (fun x ↦ ⟪rot90 u, x - z⟫ / ⟪u, x - z⟫) hne
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hwz : w ≠ z := Finset.ne_of_mem_erase hw
  have ha : 0 < ⟪u, w - z⟫ := by rw [inner_sub_right]; linarith [hmin w hwS hwz]
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr fun hu0 ↦ by simp [hu0] at ha
  refine ⟨w, hwS, hwz, inner_rot90_self _, fun x hx hxz hxw ↦ ?_⟩
  have hb : 0 < ⟪u, x - z⟫ := by rw [inner_sub_right]; linarith [hmin x hx hxz]
  have hdet : ⟪u, u⟫ * ⟪rot90 (w - z), x - z⟫ =
      ⟪u, w - z⟫ * ⟪rot90 u, x - z⟫ - ⟪rot90 u, w - z⟫ * ⟪u, x - z⟫ := by
    simp only [inner_pt, rot90_apply0, rot90_apply1, PiLp.sub_apply]; ring
  have hle : ⟪rot90 u, w - z⟫ / ⟪u, w - z⟫ ≤ ⟪rot90 u, x - z⟫ / ⟪u, x - z⟫ :=
    hwmin x (Finset.mem_erase.mpr ⟨hxz, hx⟩)
  have hnonneg : 0 ≤ ⟪u, w - z⟫ * ⟪rot90 u, x - z⟫ - ⟪rot90 u, w - z⟫ * ⟪u, x - z⟫ := by
    have := (div_le_div_iff₀ ha hb).mp hle; linarith
  have hne0 : ⟪rot90 (w - z), x - z⟫ ≠ 0 := fun h0 ↦
    h3 z hz w hwS x hx hwz.symm hxz.symm hxw.symm (collinear_of_inner_rot90_eq_zero hwz h0)
  have hpos : 0 < ⟪u, u⟫ * ⟪rot90 (w - z), x - z⟫ :=
    lt_of_le_of_ne (hdet ▸ hnonneg) (mul_ne_zero (ne_of_gt huu) hne0).symm
  exact pos_of_mul_pos_right hpos huu.le

/-- Tilting a supporting line through `z` and `w` by `-u` (where `⟪u, z⟫ < ⟪u, w⟫`) makes `w`
the strict unique minimizer over `S`. -/
lemma tilt_min {S : Finset Pt} {z w n₀ u : Pt} (horth : ⟪n₀, w - z⟫ = 0)
    (huzw : ⟪u, z⟫ < ⟪u, w⟫) (hpos : ∀ x ∈ S, x ≠ z → x ≠ w → 0 < ⟪n₀, x - z⟫)
    (hne : (S \ ({z, w} : Finset Pt)).Nonempty) :
    ∃ n : Pt, ∀ x ∈ S, x ≠ w → ⟪n, w⟫ < ⟪n, x⟫ := by
  obtain ⟨xβ, hxβ, hβmin⟩ := (S \ ({z, w} : Finset Pt)).exists_min_image (fun x ↦ ⟪n₀, x - z⟫) hne
  obtain ⟨xγ, -, hγmax⟩ := (S \ ({z, w} : Finset Pt)).exists_max_image (fun x ↦ ⟪u, x - w⟫) hne
  set β := ⟪n₀, xβ - z⟫
  set γ := ⟪u, xγ - w⟫
  have hβpos : 0 < β := by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hxβ
    exact hpos xβ hxβ.1 hxβ.2.1 hxβ.2.2
  set M := (|γ| + 1) / β
  have hMpos : 0 < M := div_pos (by positivity) hβpos
  have hMβ : M * β = |γ| + 1 := div_mul_cancel₀ _ (ne_of_gt hβpos)
  refine ⟨M • n₀ - u, fun x hx hxw ↦ ?_⟩
  have hexpand : ⟪M • n₀ - u, x⟫ - ⟪M • n₀ - u, w⟫ = M * ⟪n₀, x - z⟫ - ⟪u, x - w⟫ := by
    have hxwz : x - w = (x - z) - (w - z) := by abel
    rw [← inner_sub_right, inner_sub_left, real_inner_smul_left, hxwz, inner_sub_right, horth,
      sub_zero, ← hxwz]
  by_cases hxz : x = z
  · subst hxz
    rw [sub_self, inner_zero_right, mul_zero, inner_sub_right] at hexpand
    linarith
  · have hxmem : x ∈ S \ ({z, w} : Finset Pt) := by
      simp [Finset.mem_sdiff, hx, hxz, hxw]
    have h1 : M * β ≤ M * ⟪n₀, x - z⟫ := mul_le_mul_of_nonneg_left (hβmin x hxmem) hMpos.le
    have h2 : ⟪u, x - w⟫ ≤ γ := hγmax x hxmem
    have h3 : γ ≤ |γ| := le_abs_self γ
    linarith

/-- 2013 lines always suffice for any Colombian configuration. -/
theorem upper_bound (cfg : ColombianConfiguration) :
    ∃ lines : Fin 2013 → AffineSubspace ℝ Pt, GoodArrangement cfg lines := by
  set S := cfg.red ∪ cfg.blue
  have hScard : S.card = 4027 := by
    rw [Finset.card_union_of_disjoint cfg.red_blue_disjoint, cfg.red_card, cfg.blue_card]
  obtain ⟨u, hu⟩ := exists_generic_dir S
  obtain ⟨z, hzS, hzmin⟩ := S.exists_min_image (⟪u, ·⟫) (Finset.card_pos.mp (by omega))
  have hzlt : ∀ x ∈ S, x ≠ z → ⟪u, z⟫ < ⟪u, x⟫ := fun x hx hxz ↦
    lt_of_le_of_ne (hzmin x hx) (hu z hzS x hx hxz.symm)
  -- Find a single line cutting off a subset `Z` of one colour class `C` leaving 2012 points in `C \ Z`.
  have hfirst : ∃ (C Z : Finset Pt) (ℓ₀ : AffineSubspace ℝ Pt),
      (C = cfg.red ∨ C = cfg.blue) ∧ Z ⊆ C ∧ (C \ Z).card = 2012 ∧
      Module.finrank ℝ ℓ₀.direction = 1 ∧ (∀ p ∈ S, p ∉ ℓ₀) ∧
      (∀ p ∈ Z, ∀ x ∈ S \ Z, ℓ₀.SOppSide p x) := by
    have hcut_single : ∀ r ∈ cfg.red, (∃ n : Pt, ∀ x ∈ S, x ≠ r → ⟪n, r⟫ < ⟪n, x⟫) →
        ∃ ℓ₀ : AffineSubspace ℝ Pt, Module.finrank ℝ ℓ₀.direction = 1 ∧ (∀ p ∈ S, p ∉ ℓ₀) ∧
          (∀ p ∈ ({r} : Finset Pt), ∀ x ∈ S \ ({r} : Finset Pt), ℓ₀.SOppSide p x) := by
      intro r _ ⟨n, hmin⟩
      have hne : (S \ ({r} : Finset Pt)).Nonempty := Finset.card_pos.mp <| by
        have := Finset.le_card_sdiff ({r} : Finset Pt) S; simp at this; omega
      exact exists_cut (Finset.singleton_nonempty r) hne (t := ⟪n, r⟫)
        (fun p hp ↦ by rw [Finset.mem_singleton.mp hp])
        (fun x hx ↦ by simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx; exact hmin x hx.1 hx.2)
    rcases Finset.mem_union.mp hzS with hzred | hzblue
    · obtain ⟨ℓ₀, h1, h2, h3⟩ := hcut_single z hzred ⟨u, hzlt⟩
      refine ⟨cfg.red, {z}, ℓ₀, Or.inl rfl, Finset.singleton_subset_iff.mpr hzred, ?_, h1, h2, h3⟩
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hzred),
        Finset.card_singleton, cfg.red_card]
    · have hne_e : (S.erase z).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hzS]; omega)
      obtain ⟨w, hwS, hwz, horth, hpos⟩ := exists_hull_edge cfg.not_collinear hzS hzlt hne_e
      have hne2 : (S \ ({z, w} : Finset Pt)).Nonempty := Finset.card_pos.mp <| by
        have := Finset.le_card_sdiff ({z, w} : Finset Pt) S
        have : ({z, w} : Finset Pt).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      rcases Finset.mem_union.mp hwS with hwred | hwblue
      · obtain ⟨ℓ₀, h1, h2, h3⟩ := hcut_single w hwred (tilt_min horth (hzlt w hwS hwz) hpos hne2)
        refine ⟨cfg.red, {w}, ℓ₀, Or.inl rfl, Finset.singleton_subset_iff.mpr hwred, ?_, h1, h2, h3⟩
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hwred),
          Finset.card_singleton, cfg.red_card]
      · have hZb : ({z, w} : Finset Pt) ⊆ cfg.blue := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> assumption
        obtain ⟨ℓ₀, h1, h2, h3⟩ := exists_cut (Finset.insert_nonempty z {w}) hne2
          (n := rot90 (w - z)) (t := ⟪rot90 (w - z), z⟫)
          (fun p hp ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact le_rfl
            · rw [inner_sub_right] at horth; linarith)
          (fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            have := hpos x hx.1 hx.2.1 hx.2.2; rw [inner_sub_right] at this; linarith)
        refine ⟨cfg.blue, {z, w}, ℓ₀, Or.inr rfl, hZb, ?_, h1, h2, h3⟩
        rw [Finset.card_sdiff_of_subset hZb, cfg.blue_card,
          Finset.card_insert_of_notMem (by simp [hwz.symm]), Finset.card_singleton]
  -- Complete with 1006 parallel-line strips (2012 lines) isolating `C \ Z`.
  obtain ⟨C, Z, ℓ₀, hC, hZC, hcards, hr₀, havoid₀, hsep₀⟩ := hfirst
  have hCS : C ⊆ S := hC.elim (fun h ↦ h ▸ Finset.subset_union_left)
    (fun h ↦ h ▸ Finset.subset_union_right)
  obtain ⟨L', hlen, hline, havoid', hsep'⟩ :=
    pair_strips (S := S) cfg.not_collinear (by omega) 1006 (C \ Z) (Finset.sdiff_subset.trans hCS) hcards
  let L : List (AffineSubspace ℝ Pt) := ℓ₀ :: L'
  have hLlen : L.length = 2013 := by simp [L, hlen]
  have hLline : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦
    (List.mem_cons.mp hℓ).elim (· ▸ hr₀) (hline ℓ)
  have hLavoid : ∀ ℓ ∈ L, ∀ p ∈ S, p ∉ ℓ := fun ℓ hℓ ↦
    (List.mem_cons.mp hℓ).elim (· ▸ havoid₀) (havoid' ℓ)
  refine ⟨fun i ↦ L[i.val]'(by rw [hLlen]; exact i.isLt),
    fun i ↦ hLline _ (List.getElem_mem _),
    fun i p hp ↦ hLavoid _ (List.getElem_mem _) p hp,
    fun p hp q hq ↦ ?_⟩
  have hsepC : ∀ a ∈ C, ∀ b ∈ S \ C, ∃ ℓ ∈ L, ℓ.SOppSide a b := by
    intro a ha b hb
    obtain ⟨hbS, hbC⟩ := Finset.mem_sdiff.mp hb
    by_cases haZ : a ∈ Z
    · exact ⟨ℓ₀, List.mem_cons_self ..,
        hsep₀ a haZ b (Finset.mem_sdiff.mpr ⟨hbS, fun h ↦ hbC (hZC h)⟩)⟩
    · exact List.exists_mem_cons_of_exists <| hsep' a (Finset.mem_sdiff.mpr ⟨ha, haZ⟩)
        b (Finset.mem_sdiff.mpr ⟨hbS, fun h ↦ hbC (Finset.mem_sdiff.mp h).1⟩)
  have hex : ∃ ℓ ∈ L, ℓ.SOppSide p q := by
    rcases hC with rfl | rfl
    · exact hsepC p hp q (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ hq, Finset.disjoint_right.mp cfg.red_blue_disjoint hq⟩)
    · obtain ⟨ℓ, hℓ, hsep⟩ := hsepC q hq p (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ hp, Finset.disjoint_left.mp cfg.red_blue_disjoint hp⟩)
      exact ⟨ℓ, hℓ, hsep.symm⟩
  obtain ⟨ℓ, hℓ, hsep⟩ := hex
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hℓ
  exact ⟨⟨j, hLlen ▸ hj⟩, hsep⟩

/-! ### Lower bound: 2013 lines are necessary

Place 4027 points along the parabola `pt j = (j, j²)` for `j = 0, ..., 4026`, coloured blue at
even `j` and red at odd `j`.
* No three points on a parabola are collinear (the Vandermonde determinant is nonzero).
* Each of the 4026 consecutive pairs `(pt j, pt (j + 1))` has opposite colours and must be
  strictly separated by some line.
* Evaluating any linear functional `⟪n, ·⟫ - c` on `(t, t²)` yields a quadratic polynomial
  `n 0 * t + n 1 * t² - c`, which cannot alternate sign four times; hence each line separates at
  most 2 consecutive pairs, so `2 * k ≥ 4026`, i.e. `k ≥ 2013`.
-/

/-- The `j`-th point on the parabola `y = x²`. -/
def pt (j : ℕ) : Pt := !₂[(j : ℝ), (j : ℝ) ^ 2]

@[simp] lemma pt_apply0 (j : ℕ) : pt j 0 = (j : ℝ) := rfl
@[simp] lemma pt_apply1 (j : ℕ) : pt j 1 = (j : ℝ) ^ 2 := rfl

lemma pt_inj : Function.Injective pt := fun i j h ↦ by
  have h0 : (i : ℝ) = (j : ℝ) := congrArg (· 0) h
  exact Nat.cast_injective h0

/-- No three distinct points on the parabola `y = x²` are collinear. -/
lemma pt_not_collinear {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({pt i, pt j, pt k} : Set Pt) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert (pt i) _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t₁, ht₁⟩ := hv (pt j) (by simp)
  obtain ⟨t₂, ht₂⟩ := hv (pt k) (by simp)
  have e₁0 : (j : ℝ) - (i : ℝ) = t₁ * v 0 := by
    have := congrArg (· 0) ht₁; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, pt_apply0] at this; linarith
  have e₁1 : (j : ℝ) ^ 2 - (i : ℝ) ^ 2 = t₁ * v 1 := by
    have := congrArg (· 1) ht₁; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, pt_apply1] at this; linarith
  have e₂0 : (k : ℝ) - (i : ℝ) = t₂ * v 0 := by
    have := congrArg (· 0) ht₂; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, pt_apply0] at this; linarith
  have e₂1 : (k : ℝ) ^ 2 - (i : ℝ) ^ 2 = t₂ * v 1 := by
    have := congrArg (· 1) ht₂; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, pt_apply1] at this; linarith
  have hvand : ((j : ℝ) - (i : ℝ)) * ((k : ℝ) - (i : ℝ)) * ((k : ℝ) - (j : ℝ)) = 0 := by
    have hdet : ((j : ℝ) - (i : ℝ)) * ((k : ℝ) ^ 2 - (i : ℝ) ^ 2) -
        ((k : ℝ) - (i : ℝ)) * ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) = 0 := by
      rw [e₁0, e₁1, e₂0, e₂1]; ring
    linarith
  have h1 : (j : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij.symm)
  have h2 : (k : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hik.symm)
  have h3 : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hjk.symm)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hvand

/-- Red points: odd indices on the parabola. -/
noncomputable def redPts : Finset Pt := (Finset.range 2013).image fun i ↦ pt (2 * i + 1)

/-- Blue points: even indices on the parabola. -/
noncomputable def bluePts : Finset Pt := (Finset.range 2014).image fun i ↦ pt (2 * i)

/-- The parabolic Colombian configuration witnessing the lower bound `k ≥ 2013`. -/
noncomputable def lowerCfg : ColombianConfiguration where
  red := redPts
  blue := bluePts
  red_card := by
    rw [redPts, Finset.card_image_of_injective _ (fun _ _ h ↦ by have := pt_inj h; omega),
      Finset.card_range]
  blue_card := by
    rw [bluePts, Finset.card_image_of_injective _ (fun _ _ h ↦ by have := pt_inj h; omega),
      Finset.card_range]
  red_blue_disjoint := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, -, hba⟩ := Finset.mem_image.mp hq
    have := pt_inj hba; omega
  not_collinear := by
    have hmem : ∀ p ∈ redPts ∪ bluePts, ∃ j, p = pt j := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with h | h <;>
        (obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h; exact ⟨_, rfl⟩)
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h₁₂ h₁₃ h₂₃
    obtain ⟨i, rfl⟩ := hmem p₁ hp₁
    obtain ⟨j, rfl⟩ := hmem p₂ hp₂
    obtain ⟨k, rfl⟩ := hmem p₃ hp₃
    exact pt_not_collinear (fun h ↦ h₁₂ (h ▸ rfl)) (fun h ↦ h₁₃ (h ▸ rfl)) (fun h ↦ h₂₃ (h ▸ rfl))

/-- A single line strictly separates at most two consecutive pairs `(pt j, pt (j + 1))`.
WLOG the quadratic `f(t) = n 0 * t + n 1 * t² - c` has `n 1 ≥ 0`, so `{t | f(t) < 0}` is convex;
three separated pairs `a < b < d` give `x₁ ≤ y₂ ≤ x₃` with `f(x₁) < 0`, `f(y₂) > 0`, `f(x₃) < 0`,
contradiction. -/
lemma seps_card_le_two {n : Pt} {c : ℝ} {s : Finset ℕ}
    (hsep : ∀ j ∈ s, ⟪n, pt j⟫ < c ∧ c < ⟪n, pt (j + 1)⟫ ∨
                     ⟪n, pt (j + 1)⟫ < c ∧ c < ⟪n, pt j⟫) :
    s.card ≤ 2 := by
  have hmain : ∀ (a₀ b₀ c₀ : ℝ), 0 ≤ b₀ →
      (∀ j ∈ s, (a₀ * j + b₀ * (j : ℝ) ^ 2 < c₀ ∧ c₀ < a₀ * (j + 1 : ℕ) + b₀ * ((j + 1 : ℕ) : ℝ) ^ 2) ∨
                (a₀ * (j + 1 : ℕ) + b₀ * ((j + 1 : ℕ) : ℝ) ^ 2 < c₀ ∧ c₀ < a₀ * j + b₀ * (j : ℝ) ^ 2)) →
      s.card ≤ 2 := by
    intro a₀ b₀ c₀ hb₀ hsign
    by_contra hcard
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    set a := s.min' hsne
    set d := s.max' hsne
    have ha : a ∈ s := Finset.min'_mem s hsne
    have hd : d ∈ s := Finset.max'_mem s hsne
    have hmid_ne : ((s.erase a).erase d).Nonempty := Finset.card_pos.mp <| by
      have h1 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
      have h2 : ((s.erase a).erase d).card ≥ (s.erase a).card - 1 := Finset.pred_card_le_card_erase
      omega
    obtain ⟨b, hb_er⟩ := hmid_ne
    have hbd_ne : b ≠ d := Finset.ne_of_mem_erase hb_er
    have hba_ne : b ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb_er)
    have hb : b ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
    have hab : a < b := lt_of_le_of_ne (Finset.min'_le s b hb) hba_ne.symm
    have hbd : b < d := lt_of_le_of_ne (Finset.le_max' s b hb) hbd_ne
    let f : ℝ → ℝ := fun t ↦ a₀ * t + b₀ * t ^ 2 - c₀
    have hex_neg : ∀ j ∈ s, ∃ x : ℕ, (x = j ∨ x = j + 1) ∧ f x < 0 := fun j hj ↦ by
      rcases hsign j hj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨j, Or.inl rfl, by dsimp [f]; linarith⟩
      · exact ⟨j + 1, Or.inr rfl, by dsimp [f]; linarith⟩
    have hex_pos : ∀ j ∈ s, ∃ y : ℕ, (y = j ∨ y = j + 1) ∧ 0 < f y := fun j hj ↦ by
      rcases hsign j hj with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact ⟨j + 1, Or.inr rfl, by dsimp [f]; linarith⟩
      · exact ⟨j, Or.inl rfl, by dsimp [f]; linarith⟩
    obtain ⟨x₁, hx₁, hfx₁⟩ := hex_neg a ha
    obtain ⟨y₂, hy₂, hfy₂⟩ := hex_pos b hb
    obtain ⟨x₃, hx₃, hfx₃⟩ := hex_neg d hd
    have h12 : x₁ ≤ y₂ := by omega
    have h23 : y₂ ≤ x₃ := by omega
    have h12' : (x₁ : ℝ) < (y₂ : ℝ) := Nat.cast_lt.mpr <| lt_of_le_of_ne h12 fun h ↦ by subst h; linarith
    have h23' : (y₂ : ℝ) < (x₃ : ℝ) := Nat.cast_lt.mpr <| lt_of_le_of_ne h23 fun h ↦ by subst h; linarith
    have hid : ((x₃ : ℝ) - x₁) * f y₂ = ((x₃ : ℝ) - y₂) * f x₁ + ((y₂ : ℝ) - x₁) * f x₃ -
        b₀ * ((y₂ : ℝ) - x₁) * ((x₃ : ℝ) - y₂) * ((x₃ : ℝ) - x₁) := by dsimp [f]; ring
    have hlhs : 0 < ((x₃ : ℝ) - x₁) * f y₂ := mul_pos (by linarith) hfy₂
    have ht1 : ((x₃ : ℝ) - y₂) * f x₁ < 0 := mul_neg_of_pos_of_neg (by linarith) hfx₁
    have ht2 : ((y₂ : ℝ) - x₁) * f x₃ < 0 := mul_neg_of_pos_of_neg (by linarith) hfx₃
    have ht3 : 0 ≤ b₀ * ((y₂ : ℝ) - x₁) * ((x₃ : ℝ) - y₂) * ((x₃ : ℝ) - x₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg hb₀ (by linarith)) (by linarith)) (by linarith)
    linarith
  rcases le_total 0 (n 1) with hn1 | hn1
  · refine hmain (n 0) (n 1) c hn1 fun j hj ↦ ?_
    simpa only [inner_pt, pt_apply0, pt_apply1] using hsep j hj
  · refine hmain (-(n 0)) (-(n 1)) (-c) (by linarith) fun j hj ↦ ?_
    have h := hsep j hj
    simp only [inner_pt, pt_apply0, pt_apply1] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- No good arrangement for `lowerCfg` has fewer than 2013 lines. -/
theorem lower_bound {k : ℕ} (lines : Fin k → AffineSubspace ℝ Pt)
    (h : GoodArrangement lowerCfg lines) : 2013 ≤ k := by
  obtain ⟨hdim, -, hsep⟩ := h
  have hsep' : ∀ j < 4026, ∃ i : Fin k, (lines i).SOppSide (pt j) (pt (j + 1)) := by
    intro j hj
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hred : pt (j + 1) ∈ lowerCfg.red := by
        show pt (j + 1) ∈ redPts
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
      have hblue : pt j ∈ lowerCfg.blue := by
        show pt j ∈ bluePts
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
      obtain ⟨i, hi⟩ := hsep _ hred _ hblue
      exact ⟨i, hi.symm⟩
    · have hred : pt j ∈ lowerCfg.red := by
        show pt j ∈ redPts
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
      have hblue : pt (j + 1) ∈ lowerCfg.blue := by
        show pt (j + 1) ∈ bluePts
        exact Finset.mem_image.mpr ⟨m + 1, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
      exact hsep _ hred _ hblue
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (hsep' 0 (by norm_num)).choose.elim0
  have hchoice : ∀ j : ℕ, ∃ i : Fin k, j < 4026 → (lines i).SOppSide (pt j) (pt (j + 1)) :=
    fun j ↦ if hj : j < 4026 then let ⟨i, hi⟩ := hsep' j hj; ⟨i, fun _ ↦ hi⟩
            else ⟨⟨0, hk⟩, fun h' ↦ absurd h' hj⟩
  choose F hF using hchoice
  have hcard : (Finset.range 4026).card =
      ∑ i : Fin k, ((Finset.range 4026).filter fun j ↦ F j = i).card :=
    Finset.card_eq_sum_card_fiberwise fun j _ ↦ Finset.mem_univ (F j)
  rw [Finset.card_range] at hcard
  have hbound : ∀ i : Fin k, ((Finset.range 4026).filter fun j ↦ F j = i).card ≤ 2 := by
    intro i
    obtain ⟨n, c, -, hmem⟩ := exists_normal (hdim i)
    refine seps_card_le_two (n := n) (c := c) fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    rw [← sOppSide_iff hmem, ← hj2]
    exact hF j (Finset.mem_range.mp hj1)
  have hsum : 4026 ≤ ∑ _i : Fin k, 2 := by
    rw [hcard]
    exact Finset.sum_le_sum fun i _ ↦ hbound i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

snip end

determine solution_value : ℕ := 2013

problem imo2013_p2 :
    IsLeast {k | ∀ cfg : ColombianConfiguration,
                 ∃ lines : Fin k → AffineSubspace ℝ Pt, GoodArrangement cfg lines}
            solution_value := by
  constructor
  · intro cfg
    exact upper_bound cfg
  · intro k hk
    obtain ⟨lines, hlines⟩ := hk lowerCfg
    exact lower_bound lines hlines

end Imo2013P2
