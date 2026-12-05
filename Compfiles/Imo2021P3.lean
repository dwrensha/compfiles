/-
Copyright (c) 2025 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Geometry]
  problemImportedFrom :=
    "https://github.com/jsm28/IMOLean/blob/main/IMO/IMO2021P3.lean"
}

/-!
# International Mathematical Olympiad 2021, Problem 3

Let D be an interior point of the acute triangle $ABC$ with
AB > AC so that ∠DAB = ∠CAD. The point E on the
segment AC satisfies ∠ADE = ∠BCD, the point F on
the segment AB satisfies ∠FDA = ∠DBC, and the point
X on the line AC satisfies CX = BX. Let O₁ and O₂ be
the circumcenters of the triangles ADC and EXD, respectively.
Prove that the lines BC, EF, and O₁O₂ are concurrent.
-/

open scoped EuclideanGeometry
open Affine Module

namespace Imo2021P3

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

snip begin

/-
# Solution

We use coordinates in the basis `u = B - A`, `v = C - A`, and write `p = ‖u‖`, `q = ‖v‖`
and `g = ⟪u, v⟫`.

An equality of unoriented angles `∠ (a, b) = ∠ (c, e)` between pairs of vectors that
are oriented the same way is equivalent to `⟪a, b⟫ det(c, e) = ⟪c, e⟫ det(a, b)`
(equality of cotangents), where `det` is the determinant of the coordinates.
This turns each angle hypothesis into a polynomial equation:

  * `D = A + δ (q u + p v)` for some `δ > 0`, since `D` is on the bisector of `∠BAC`;
  * `E = A + (c p / q) v` and `F = A + (c q / p) u`, where
    `c = 2δ (pq + g) (1 - δ (p + q)) / (p + q - 2δ (pq + g))`.
    (So `AE · AC = AF · AB`, as in the usual solution via the isogonal conjugate of `D`.)

Also `X = A + m v` with `m = (q² - p²) / (2 (q² - g))`. The lines `BC` and `EF` meet at
`T = A + ((1 - τ) u + τ v)` with `τ = p (c q - p) / (q² - p²)`, and one checks that
`O₁ + m (T - O₁)` is equidistant from `E`, `X` and `D`. So it equals `O₂`, and hence
`T` lies on the line `O₁O₂`.
-/

/-- The inner product of `a₁ u + a₂ v` and `b₁ u + b₂ v`, where `‖u‖ = p`, `‖v‖ = q` and
`⟪u, v⟫ = g`. -/
def ip (p q g a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  a₁ * b₁ * p ^ 2 + (a₁ * b₂ + a₂ * b₁) * g + a₂ * b₂ * q ^ 2

lemma aux_ne {p q g wB wC m α β : ℝ} (hq : 0 < q) (hqp : q < p) (hgq : g < q ^ 2)
    (hX : ip p q g 0 (m - 1) 0 (m - 1) = ip p q g (-1) m (-1) m)
    (h1 : ip p q g α β α β = ip p q g α (β - 1) α (β - 1))
    (h2 : ip p q g α β α β = ip p q g (α - wB) (β - wC) (α - wB) (β - wC))
    (h4 : ip p q g α (β - m) α (β - m) = ip p q g (α - wB) (β - wC) (α - wB) (β - wC)) :
    False := by
  simp only [ip] at *
  have hm : m * (2 * (q ^ 2 - g)) = q ^ 2 - p ^ 2 := by linear_combination -hX
  have hm0 : m < 0 := by
    by_contra h
    have h1 := mul_nonneg (not_lt.1 h) (sub_pos.2 hgq).le
    have h2 := mul_pos (sub_pos.2 hqp) (add_pos (hq.trans hqp) hq)
    linarith
  have h : m * (m - 1) * q ^ 2 = 0 := by linear_combination h4 - h2 + m * h1
  have : 0 < m * (m - 1) * q ^ 2 := by
    have := mul_pos_of_neg_of_neg hm0 (by linarith : m - 1 < 0)
    positivity
  linarith

lemma aux {p q g wB wC s r m α₁ β₁ α₂ β₂ : ℝ}
    (hq : 0 < q) (hqp : q < p) (hg : g ^ 2 < p ^ 2 * q ^ 2) (hgq : g < q ^ 2)
    (hwB : 0 < wB) (hwC : 0 < wC) (hw : wB + wC < 1)
    (hbis : wB ^ 2 * p ^ 2 = wC ^ 2 * q ^ 2)
    (hE : ip p q g (-wB) (-wC) (-wB) (s - wC) * (wB + wC - 1) =
      ip p q g 1 (-1) wB (wC - 1) * (-(wB * s)))
    (hF : ip p q g (r - wB) (-wC) (-wB) (-wC) * (wB + wC - 1) =
      ip p q g (wB - 1) wC (-1) 1 * (-(wC * r)))
    (hX : ip p q g 0 (m - 1) 0 (m - 1) = ip p q g (-1) m (-1) m)
    (h1 : ip p q g α₁ β₁ α₁ β₁ = ip p q g α₁ (β₁ - 1) α₁ (β₁ - 1))
    (h2 : ip p q g α₁ β₁ α₁ β₁ = ip p q g (α₁ - wB) (β₁ - wC) (α₁ - wB) (β₁ - wC))
    (h3 : ip p q g α₂ (β₂ - s) α₂ (β₂ - s) = ip p q g α₂ (β₂ - m) α₂ (β₂ - m))
    (h4 : ip p q g α₂ (β₂ - m) α₂ (β₂ - m) =
      ip p q g (α₂ - wB) (β₂ - wC) (α₂ - wB) (β₂ - wC)) :
    0 < ip p q g (-r) s (-r) s ∧
    ∃ τ σ ν, 1 - τ = σ * r ∧ τ = (1 - σ) * s ∧
      1 - τ = (1 - ν) * α₁ + ν * α₂ ∧ τ = (1 - ν) * β₁ + ν * β₂ := by
  simp only [ip] at *
  have hp : 0 < p := hq.trans hqp
  have hpq : 0 < p * q := mul_pos hp hq
  obtain ⟨hgl, hgu⟩ := abs_lt_of_sq_lt_sq' (a := g) (b := p * q) (by rw [mul_pow]; exact hg) hpq.le
  have hb : wB * p = wC * q := by
    have h : (wB * p - wC * q) * (wB * p + wC * q) = 0 := by linear_combination hbis
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith [mul_pos hwB hp, mul_pos hwC hq]
  obtain ⟨δ, rfl, rfl⟩ : ∃ δ, wB = δ * q ∧ wC = δ * p :=
    ⟨wB / q, by field_simp, by field_simp; linarith⟩
  have hδ : 0 < δ := (pos_iff_pos_of_mul_pos hwB).2 hq
  have hK : 0 < p * q + g := by linarith
  have hw' : 0 < 1 - δ * (p + q) := by linarith
  have hW : 0 < p + q - 2 * δ * (p * q + g) := by
    have a1 : 2 * δ * (p * q + g) < 4 * δ * p * q := by
      linarith [mul_pos hδ (sub_pos.2 hgu)]
    have a2 : 4 * δ * p * q ≤ δ * (p + q) ^ 2 := by
      linarith [mul_nonneg hδ.le (sq_nonneg (p - q))]
    have a3 : δ * (p + q) ^ 2 < p + q := by
      linarith [mul_pos hw' (add_pos hp hq)]
    linarith
  -- Solve for all the unknowns.
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧
      c = 2 * δ * (p * q + g) * (1 - δ * (p + q)) / (p + q - 2 * δ * (p * q + g)) :=
    ⟨_, by positivity, rfl⟩
  have hs : s = c * p / q := by
    have h : δ * q * (s * (q * (p + q - 2 * δ * (p * q + g))) -
        2 * δ * p * (p * q + g) * (1 - δ * (p + q))) = 0 := by linear_combination hE
    have h' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hwB.ne')
    rw [hc]
    field_simp
    linear_combination h'
  have hr : r = c * q / p := by
    have h : δ * p * (r * (p * (p + q - 2 * δ * (p * q + g))) -
        2 * δ * q * (p * q + g) * (1 - δ * (p + q))) = 0 := by linear_combination hF
    have h' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hwC.ne')
    rw [hc]
    field_simp
    linear_combination h'
  have hgq' : q ^ 2 - g ≠ 0 := (sub_pos.2 hgq).ne'
  have hW' := hW.ne'
  have hp' := hp.ne'
  have hq' := hq.ne'
  have hgu' : p * q - g ≠ 0 := (sub_pos.2 hgu).ne'
  have hgu'' : q * p - g ≠ 0 := fun h ↦ hgu' (by linear_combination h)
  have hW'' : p + q - 2 * δ * (q * p + g) ≠ 0 := fun h ↦ hW' (by linear_combination h)
  have hm : m = (q ^ 2 - p ^ 2) / (2 * (q ^ 2 - g)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hgq')]
    linear_combination -hX
  have L1 : 2 * (α₁ * g + β₁ * q ^ 2) = q ^ 2 := by linear_combination h1
  have L2 : α₁ * p + β₁ * q = δ * p * q := by
    have h : δ * (p * q + g) * (α₁ * p + β₁ * q - δ * p * q) = 0 := by
      linear_combination (1 / 2) * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (mul_pos hδ hK).ne')
  have hα : α₁ = q ^ 2 * (2 * δ * p - 1) / (2 * (p * q - g)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hgu')]
    linear_combination 2 * q * L2 - L1
  have hβ : β₁ = p * (q - 2 * g * δ) / (2 * (p * q - g)) := by
    have h : q * (β₁ * (2 * (p * q - g)) - p * (q - 2 * g * δ)) = 0 := by
      linear_combination p * L1 - 2 * g * L2
    have h' := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hq.ne')
    rw [eq_div_iff (mul_ne_zero two_ne_zero hgu')]
    linear_combination h'
  have hs0 : 0 < s := by rw [hs]; positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hm0 : m < 0 := by
    rw [hm]
    exact div_neg_of_neg_of_pos (by linarith [mul_pos (sub_pos.2 hqp) (add_pos hp hq)])
      (by linarith)
  have hpq' : q ^ 2 - p ^ 2 ≠ 0 := by linarith [mul_pos (sub_pos.2 hqp) (add_pos hp hq)]
  have hEF := mul_pos (mul_pos hr0 hs0) (sub_pos.2 hgu)
  refine ⟨by linarith [sq_nonneg (r * p - s * q)], ?_⟩
  -- The point where the lines `BC` and `EF` meet.
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = p * (c * q - p) / (q ^ 2 - p ^ 2) := ⟨_, rfl⟩
  have hτ1 : 1 - τ = (1 - τ) / r * r := by field_simp
  have hτ2 : τ = (1 - (1 - τ) / r) * s := by
    rw [hτ, hr, hs]
    field_simp
    ring
  -- The circumcenter of `EXD`.
  have L3 : 2 * (α₂ * g + β₂ * q ^ 2) = (m + s) * q ^ 2 := by
    have h : (m - s) * (2 * (α₂ * g + β₂ * q ^ 2) - (m + s) * q ^ 2) = 0 := by
      linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by linarith))
  have L4 : 2 * α₂ * (δ * q * p ^ 2 + (δ * p - m) * g) +
      2 * β₂ * (δ * q * g + (δ * p - m) * q ^ 2) =
      2 * δ ^ 2 * p * q * (p * q + g) - m ^ 2 * q ^ 2 := by linear_combination h4
  obtain ⟨α', hα'⟩ : ∃ α', α' = α₁ + m * (1 - τ - α₁) := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β', β' = β₁ + m * (τ - β₁) := ⟨_, rfl⟩
  have L3' : 2 * (α' * g + β' * q ^ 2) = (m + s) * q ^ 2 := by
    rw [hα', hβ', hτ, hs, hα, hβ, hm]
    field_simp
    ring
  have L4' : 2 * α' * (δ * q * p ^ 2 + (δ * p - m) * g) +
      2 * β' * (δ * q * g + (δ * p - m) * q ^ 2) =
      2 * δ ^ 2 * p * q * (p * q + g) - m ^ 2 * q ^ 2 := by
    rw [hα', hβ', hτ, hα, hβ, hm, hc]
    field_simp
    ring
  have hΔ : p ^ 2 * q ^ 2 - g ^ 2 ≠ 0 := by linarith
  have e1 : α₂ = α' := by
    have h : δ * q * (p ^ 2 * q ^ 2 - g ^ 2) * (α₂ - α') = 0 := by
      linear_combination (q ^ 2 / 2) * (L4 - L4') -
        ((q ^ 2 * (δ * p - m) + g * δ * q) / 2) * (L3 - L3')
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (mul_ne_zero hwB.ne' hΔ))
  have e2 : β₂ = β' := by
    have h : q ^ 2 * (β₂ - β') = 0 := by linear_combination (1 / 2) * (L3 - L3') - g * e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by positivity))
  have hm0' : m ≠ 0 := hm0.ne
  refine ⟨τ, (1 - τ) / r, 1 / m, hτ1, hτ2, ?_, ?_⟩
  · rw [e1, hα']
    field_simp
    ring
  · rw [e2, hβ']
    field_simp
    ring

/-- Equality of cosines, given the "sines" up to a common positive factor and with the
same sign, gives equality of cotangents. -/
lemma cot_aux {i₁ i₂ c₁ c₂ N₁ N₂ Δ : ℝ} (hΔ : 0 < Δ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (h₁ : N₁ ^ 2 = i₁ ^ 2 + Δ * c₁ ^ 2) (h₂ : N₂ ^ 2 = i₂ ^ 2 + Δ * c₂ ^ 2)
    (hc : 0 ≤ c₁ * c₂) (h : i₁ / N₁ = i₂ / N₂) : i₁ * c₂ = i₂ * c₁ := by
  have key : ∀ {i c : ℝ}, 0 = i ^ 2 + Δ * c ^ 2 → i = 0 ∧ c = 0 := by
    intro i c h
    have h1 := sq_nonneg i
    have h2 := mul_nonneg hΔ.le (sq_nonneg c)
    have hi : i ^ 2 = 0 := by linarith
    have hc : Δ * c ^ 2 = 0 := by linarith
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 hi,
      pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hc).resolve_left hΔ.ne')⟩
  rcases hN₁.eq_or_lt with rfl | hN₁
  · obtain ⟨rfl, rfl⟩ := key (by simpa using h₁)
    ring
  rcases hN₂.eq_or_lt with rfl | hN₂
  · obtain ⟨rfl, rfl⟩ := key (by simpa using h₂)
    ring
  rw [div_eq_div_iff hN₁.ne' hN₂.ne'] at h
  have hsq : (i₁ * c₂ - i₂ * c₁) * (i₁ * c₂ + i₂ * c₁) = 0 := by
    have : Δ * ((i₁ * c₂ - i₂ * c₁) * (i₁ * c₂ + i₂ * c₁)) = 0 := by
      linear_combination (i₁ * N₂ + i₂ * N₁) * h - i₁ ^ 2 * h₂ + i₂ ^ 2 * h₁
    exact (mul_eq_zero.1 this).resolve_left hΔ.ne'
  rcases mul_eq_zero.1 hsq with h' | h'
  · linarith
  · have hii : 0 ≤ i₁ * i₂ := by
      have : i₁ * i₂ * (N₁ * N₂) = (i₁ * N₂) ^ 2 := by linear_combination -(i₁ * N₂) * h
      exact nonneg_of_mul_nonneg_left (this ▸ sq_nonneg _) (mul_pos hN₁ hN₂)
    have h0 : (i₂ * c₁) ^ 2 = 0 := by
      have := mul_nonneg hii hc
      refine le_antisymm ?_ (sq_nonneg _)
      linear_combination this + (i₂ * c₁) * h'
    have := pow_eq_zero_iff two_ne_zero |>.1 h0
    linarith

lemma inner_comb (u v : V) (a₁ a₂ b₁ b₂ : ℝ) :
    inner ℝ (a₁ • u + a₂ • v) (b₁ • u + b₂ • v) = ip ‖u‖ ‖v‖ (inner ℝ u v) a₁ a₂ b₁ b₂ := by
  simp only [ip, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

lemma norm_sq_comb (u v : V) (a₁ a₂ : ℝ) :
    ‖a₁ • u + a₂ • v‖ ^ 2 = ip ‖u‖ ‖v‖ (inner ℝ u v) a₁ a₂ a₁ a₂ := by
  rw [← real_inner_self_eq_norm_sq, inner_comb]

/-- An equality of angles as an equality of cotangents, in coordinates. -/
lemma angle_eq_comb {u v : V} (hΔ : inner ℝ u v ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2)
    {a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : ℝ}
    (h : InnerProductGeometry.angle (a₁ • u + a₂ • v) (b₁ • u + b₂ • v) =
      InnerProductGeometry.angle (c₁ • u + c₂ • v) (e₁ • u + e₂ • v))
    (hs : 0 ≤ (a₁ * b₂ - a₂ * b₁) * (c₁ * e₂ - c₂ * e₁)) :
    ip ‖u‖ ‖v‖ (inner ℝ u v) a₁ a₂ b₁ b₂ * (c₁ * e₂ - c₂ * e₁) =
      ip ‖u‖ ‖v‖ (inner ℝ u v) c₁ c₂ e₁ e₂ * (a₁ * b₂ - a₂ * b₁) := by
  have h' := congrArg Real.cos h
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, inner_comb, inner_comb]
    at h'
  refine cot_aux (sub_pos.2 hΔ) (by positivity) (by positivity) ?_ ?_ hs h'
  · rw [mul_pow, norm_sq_comb, norm_sq_comb]
    simp only [ip]
    ring
  · rw [mul_pow, norm_sq_comb, norm_sq_comb]
    simp only [ip]
    ring

section coords

variable {A X Y Z : P} {u v : V} {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}

lemma vsub_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v) :
    X -ᵥ Y = (x₁ - y₁) • u + (x₂ - y₂) • v := by
  rw [← vsub_sub_vsub_cancel_right X Y A, hX, hY]
  module

lemma dist_sq_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v) :
    dist X Y ^ 2 = ip ‖u‖ ‖v‖ (inner ℝ u v) (x₁ - y₁) (x₂ - y₂) (x₁ - y₁) (x₂ - y₂) := by
  rw [dist_eq_norm_vsub V, vsub_comb hX hY, norm_sq_comb]

lemma angle_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v)
    (hZ : Z -ᵥ A = z₁ • u + z₂ • v) :
    ∠ X Y Z = InnerProductGeometry.angle ((x₁ - y₁) • u + (x₂ - y₂) • v)
      ((z₁ - y₁) • u + (z₂ - y₂) • v) := by
  rw [← vsub_comb hX hY, ← vsub_comb hZ hY]
  rfl

lemma lineMap_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v) (t : ℝ) :
    AffineMap.lineMap X Y t -ᵥ A =
      ((1 - t) * x₁ + t * y₁) • u + ((1 - t) * x₂ + t * y₂) • v := by
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_comb hY hX, hX]
  module

lemma affineSpan_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v)
    (hZ : Z -ᵥ A = z₁ • u + z₂ • v) {O : P} (hO : O ∈ affineSpan ℝ (Set.range ![X, Y, Z])) :
    ∃ a b : ℝ, O -ᵥ A = a • u + b • v := by
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hO
  refine ⟨w 0 * x₁ + w 1 * y₁ + w 2 * z₁, w 0 * x₂ + w 1 * y₂ + w 2 * z₂, ?_⟩
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw A, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  change w 0 • (X -ᵥ A) + w 1 • (Y -ᵥ A) + w 2 • (Z -ᵥ A) = _
  rw [hX, hY, hZ]
  module

end coords

snip end

problem imo2021_p3 {A B C D E F X O₁ O₂ : P}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).AcuteAngled)
    (AC_lt_AB : dist A C < dist A B)
    (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (angle_DAB_eq_angle_CAD : ∠ D A B = ∠ C A D) (wbtw_A_E_C : Wbtw ℝ A E C)
    (angle_ADE_eq_angle_BCD : ∠ A D E = ∠ B C D) (wbtw_A_F_B : Wbtw ℝ A F B)
    (angle_FDA_eq_angle_DBC : ∠ F D A = ∠ D B C) (X_mem_AC : X ∈ line[ℝ, A, C])
    (CX_eq_BX : dist C X = dist B X)
    (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C])
    (O₁_eq_circumcenter_ADC :
      O₁ = (⟨_, affineIndependent_ADC⟩ : Triangle ℝ P).circumcenter)
    (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D])
    (O₂_eq_circumcenter_EXD :
      O₂ = (⟨_, affineIndependent_EXD⟩ : Triangle ℝ P).circumcenter) :
    E ≠ F ∧ O₁ ≠ O₂ ∧
    (line[ℝ, B, C] ∩ line[ℝ, E, F] ∩ line[ℝ, O₁, O₂] : Set P).Nonempty := by
  have hcol : ¬ Collinear ℝ {A, B, C} :=
    affineIndependent_iff_not_collinear_set.1 affineIndependent_ABC
  -- Coordinates of the vertices.
  obtain ⟨u, hu⟩ : ∃ u : V, B -ᵥ A = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : V, C -ᵥ A = v := ⟨_, rfl⟩
  have hA : A -ᵥ A = (0 : ℝ) • u + (0 : ℝ) • v := by simp
  have hB : B -ᵥ A = (1 : ℝ) • u + (0 : ℝ) • v := by simp [hu]
  have hC : C -ᵥ A = (0 : ℝ) • u + (1 : ℝ) • v := by simp [hv]
  have hq : 0 < ‖v‖ := by
    rw [← hv]
    exact norm_pos_iff.2 (vsub_ne_zero.2 (ne₁₃_of_not_collinear hcol).symm)
  have hqp : ‖v‖ < ‖u‖ := by
    rwa [dist_comm A C, dist_comm A B, dist_eq_norm_vsub V C A, dist_eq_norm_vsub V B A,
      hu, hv] at AC_lt_AB
  have hg : inner ℝ u v ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hsin : 0 < Real.sin (∠ B A C) :=
      EuclideanGeometry.sin_pos_of_not_collinear (by rwa [Set.insert_comm])
    have h1 := Real.sin_sq_add_cos_sq (∠ B A C)
    have h2 : Real.cos (∠ B A C) ^ 2 < 1 := by nlinarith
    rw [EuclideanGeometry.angle, hu, hv, InnerProductGeometry.cos_angle, div_pow,
      div_lt_one (pow_pos (mul_pos (hq.trans hqp) hq) 2), mul_pow] at h2
    exact h2
  have hgq : inner ℝ u v < ‖v‖ ^ 2 := by
    have h := (Affine.Triangle.acuteAngled_iff_angle_lt.1 acuteAngled_ABC).2.1
    change ∠ B C A < Real.pi / 2 at h
    have h1 : 0 < Real.cos (∠ B C A) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [EuclideanGeometry.angle_nonneg B C A,
        Real.pi_pos], h⟩
    rw [angle_comb hB hC hA, InnerProductGeometry.cos_angle, inner_comb] at h1
    have h2 : 0 < ip ‖u‖ ‖v‖ (inner ℝ u v) (1 - 0) (0 - 1) (0 - 0) (0 - 1) := by
      by_contra h3
      exact h1.not_ge (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h3) (by positivity))
    simp only [ip] at h2
    linarith
  -- Coordinates of `D`.
  obtain ⟨w, hw1, hw01, hDw⟩ := D_mem_interior_ABC
  have hD : D -ᵥ A = w 1 • u + w 2 • v := by
    rw [← hDw, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw1 A,
      vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change w 0 • (A -ᵥ A) + w 1 • (B -ᵥ A) + w 2 • (C -ᵥ A) = _
    rw [vsub_self, smul_zero, zero_add, hu, hv]
  have hwB : 0 < w 1 := (hw01 1).1
  have hwC : 0 < w 2 := (hw01 2).1
  have hw : w 1 + w 2 < 1 := by
    rw [Fin.sum_univ_three] at hw1
    linarith [(hw01 0).1]
  -- Coordinates of `E`, `F` and `X`.
  obtain ⟨s, ⟨hs0, -⟩, hEs⟩ := wbtw_A_E_C
  have hE : E -ᵥ A = (0 : ℝ) • u + s • v := by
    rw [← hEs, AffineMap.lineMap_vsub_left, hv, zero_smul, zero_add]
  obtain ⟨r, ⟨hr0, -⟩, hFr⟩ := wbtw_A_F_B
  have hF : F -ᵥ A = r • u + (0 : ℝ) • v := by
    rw [← hFr, AffineMap.lineMap_vsub_left, hu, zero_smul, add_zero]
  obtain ⟨m, hXm⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 X_mem_AC
  have hX : X -ᵥ A = (0 : ℝ) • u + m • v := by
    rw [← hXm, AffineMap.lineMap_vsub_left, hv, zero_smul, zero_add]
  -- Coordinates of the circumcenters.
  obtain ⟨α₁, β₁, hO₁⟩ : ∃ a b : ℝ, O₁ -ᵥ A = a • u + b • v := by
    refine affineSpan_comb hA hD hC ?_
    rw [O₁_eq_circumcenter_ADC]
    exact (⟨_, affineIndependent_ADC⟩ : Triangle ℝ P).circumcenter_mem_affineSpan
  obtain ⟨α₂, β₂, hO₂⟩ : ∃ a b : ℝ, O₂ -ᵥ A = a • u + b • v := by
    refine affineSpan_comb hE hX hD ?_
    rw [O₂_eq_circumcenter_EXD]
    exact (⟨_, affineIndependent_EXD⟩ : Triangle ℝ P).circumcenter_mem_affineSpan
  have dO₁ : dist O₁ A = dist O₁ C ∧ dist O₁ A = dist O₁ D := by
    rw [O₁_eq_circumcenter_ADC]
    exact ⟨(Affine.Simplex.dist_circumcenter_eq_circumradius' _ 0).trans
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 2).symm,
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 0).trans
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 1).symm⟩
  have dO₂ : dist O₂ E = dist O₂ X ∧ dist O₂ X = dist O₂ D := by
    rw [O₂_eq_circumcenter_EXD]
    exact ⟨(Affine.Simplex.dist_circumcenter_eq_circumradius' _ 0).trans
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 1).symm,
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 1).trans
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 2).symm⟩
  -- The hypotheses, in coordinates.
  have e_bis := angle_DAB_eq_angle_CAD
  rw [angle_comb hD hA hB, angle_comb hC hA hD] at e_bis
  replace e_bis := angle_eq_comb hg e_bis (by linarith [mul_pos hwB hwC])
  have e_E := angle_ADE_eq_angle_BCD
  rw [angle_comb hA hD hE, angle_comb hB hC hD] at e_E
  replace e_E := angle_eq_comb hg e_E
    (by linarith [mul_nonneg (mul_nonneg hwB.le hs0) (sub_pos.2 hw).le])
  have e_F := angle_FDA_eq_angle_DBC
  rw [angle_comb hF hD hA, angle_comb hD hB hC] at e_F
  replace e_F := angle_eq_comb hg e_F
    (by linarith [mul_nonneg (mul_nonneg hwC.le hr0) (sub_pos.2 hw).le])
  have e_X := congrArg (· ^ 2) CX_eq_BX
  simp only [dist_sq_comb hC hX, dist_sq_comb hB hX] at e_X
  have e_1 := congrArg (· ^ 2) dO₁.1
  have e_2 := congrArg (· ^ 2) dO₁.2
  have e_3 := congrArg (· ^ 2) dO₂.1
  have e_4 := congrArg (· ^ 2) dO₂.2
  simp only [dist_sq_comb hO₁ hA, dist_sq_comb hO₁ hC, dist_sq_comb hO₁ hD] at e_1 e_2
  have e_X' : ip ‖u‖ ‖v‖ (inner ℝ u v) 0 (m - 1) 0 (m - 1) =
      ip ‖u‖ ‖v‖ (inner ℝ u v) (-1) m (-1) m := by
    simp only [ip] at e_X ⊢
    linear_combination e_X
  have e_1' : ip ‖u‖ ‖v‖ (inner ℝ u v) α₁ β₁ α₁ β₁ =
      ip ‖u‖ ‖v‖ (inner ℝ u v) α₁ (β₁ - 1) α₁ (β₁ - 1) := by
    simp only [ip] at e_1 ⊢
    linear_combination e_1
  have e_2' : ip ‖u‖ ‖v‖ (inner ℝ u v) α₁ β₁ α₁ β₁ =
      ip ‖u‖ ‖v‖ (inner ℝ u v) (α₁ - w 1) (β₁ - w 2) (α₁ - w 1) (β₁ - w 2) := by
    simp only [ip] at e_2 ⊢
    linear_combination e_2
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · -- If `O₁ = O₂` then `X` is on the circle `ADC`, so `X` is `A` or `C`.
    rintro rfl
    simp only [dist_sq_comb hO₁ hX, dist_sq_comb hO₁ hD] at e_4
    exact aux_ne hq hqp hgq e_X' e_1' e_2' (by
      simp only [ip] at e_4 ⊢
      linear_combination e_4)
  all_goals
    simp only [dist_sq_comb hO₂ hE, dist_sq_comb hO₂ hX, dist_sq_comb hO₂ hD] at e_3 e_4
    obtain ⟨hEF, τ, σ, ν, t1, t2, t3, t4⟩ := aux (s := s) (r := r) (α₂ := α₂) (β₂ := β₂)
      hq hqp hg hgq hwB hwC hw
      (by simp only [ip] at e_bis ⊢; linear_combination -e_bis)
      (by simp only [ip] at e_E ⊢; linear_combination e_E)
      (by simp only [ip] at e_F ⊢; linear_combination e_F)
      e_X' e_1' e_2'
      (by simp only [ip] at e_3 ⊢; linear_combination e_3)
      (by simp only [ip] at e_4 ⊢; linear_combination e_4)
  · -- The lines `BC`, `EF` and `O₁O₂` meet at `T = B + τ (C - B)`.
    refine ⟨AffineMap.lineMap B C τ, ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩, ?_⟩
    · have h : AffineMap.lineMap B C τ = AffineMap.lineMap E F σ := by
        refine vsub_left_cancel (p := A) ?_
        rw [lineMap_comb hB hC, lineMap_comb hE hF]
        match_scalars <;> linarith
      rw [h]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    · have h : AffineMap.lineMap B C τ = AffineMap.lineMap O₁ O₂ ν := by
        refine vsub_left_cancel (p := A) ?_
        rw [lineMap_comb hB hC, lineMap_comb hO₁ hO₂]
        match_scalars <;> linarith
      rw [h]
      exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · -- `E ≠ F`
    rintro rfl
    have h := dist_sq_comb hE hF
    rw [dist_self] at h
    simp only [ip] at h hEF
    linarith

end Imo2021P3
