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
    "https://github.com/jsm28/IMOLean/blob/main/IMO/IMO2023P6.lean"
}

/-!
# International Mathematical Olympiad 2023, Problem 6

Let ABC be an equilateral triangle. Let A₁,B₁,C₁ be interior points of
ABC such that BA₁=A₁C, CB₁ = B₁A, AC₁=C₁B, and

      ∠BA₁C + ∠CB₁A + ∠AC₁B = 480°.

Let BC₁ and CB₁ meet at A₂, let CA₁ and AC₁ meet at B₂, and let AB₁ and
BA₁ meet at C₂.

Prove that if triangle A₁B₁C₁ is scalene, then the three circumcircles
of triangles AA₁A₂, BB₁B₂ and CC₁C₂ all pass through two common points.
-/

open scoped Cardinal EuclideanGeometry Real
open Affine Module

namespace Imo2023P6

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

snip begin

/-
# Solution

We use barycentric coordinates with respect to `ABC`. The conditions `BA₁ = A₁C` etc. say
that `A₁ = (a, (1 - a) / 2, (1 - a) / 2)`, `B₁ = ((1 - b) / 2, b, (1 - b) / 2)` and
`C₁ = ((1 - c) / 2, (1 - c) / 2, c)` with `0 < a, b, c < 1`. Then
`cos ∠BA₁C = (3a² - 1) / (3a² + 1)` and `sin ∠BA₁C = 2√3 a / (3a² + 1)`, and expanding the
cosine and sine of the sum of the three angles shows that the angle condition is equivalent to

  `9abc - 3(ab + bc + ca) - 3(a + b + c) + 1 = 0`.   (⋆)

The triangle `A₁B₁C₁` is scalene exactly when `a`, `b`, `c` are distinct, and then `A`, `A₁`,
`A₂` are not collinear (similarly for the other two triples).

Consider the points

  `X = 3/8 ((1 + a)(1 - b)(1 - c), (1 - a)(1 + b)(1 - c), (1 - a)(1 - b)(1 + c))`,
  `Y = (3a + 1, 3b + 1, 3c + 1) / (3 (a + b + c + 1))`.

(`X` is the common point of the lines `A₁A₂`, `B₁B₂`, `C₁C₂`.)
Using (⋆), a computation shows that the power of `X` with respect to the circle `AA₁A₂` is a
symmetric expression in `a`, `b`, `c`, and likewise for `Y`. Since the configuration is
cyclically symmetric, `X` has the same power with respect to all three circles, and so
does `Y`. Moreover the power of `X` is negative and `X ≠ Y`. So the line `XY` is the radical
axis of each pair of circles, and since `X` is inside the circles, this line meets all three
of them in the same two points.
-/

/-- The squared distance (in units of the side length) between two points of the plane of
an equilateral triangle whose barycentric coordinates differ by `(d₁, d₂, d₃)`. -/
def Q (d₁ d₂ d₃ : ℝ) : ℝ := -(d₁ * d₂ + d₂ * d₃ + d₃ * d₁)

/-- The power of the point `T = V + μ₁ (W - V) + μ₂ (Z - V)` with respect to a circle with
centre `O` through `V`, `W` and `Z`. -/
lemma pow_formula {o₁ o₂ o₃ v₁ v₂ v₃ w₁ w₂ w₃ z₁ z₂ z₃ t₁ t₂ t₃ ρ : ℝ}
    (hW : Q (v₁ - o₁) (v₂ - o₂) (v₃ - o₃) = Q (w₁ - o₁) (w₂ - o₂) (w₃ - o₃))
    (hZ : Q (v₁ - o₁) (v₂ - o₂) (v₃ - o₃) = Q (z₁ - o₁) (z₂ - o₂) (z₃ - o₃))
    (μ₁ μ₂ : ℝ) (hT₁ : t₁ = v₁ + μ₁ * (w₁ - v₁) + μ₂ * (z₁ - v₁))
    (hT₂ : t₂ = v₂ + μ₁ * (w₂ - v₂) + μ₂ * (z₂ - v₂))
    (hT₃ : t₃ = v₃ + μ₁ * (w₃ - v₃) + μ₂ * (z₃ - v₃))
    (hρ : Q (t₁ - v₁) (t₂ - v₂) (t₃ - v₃) - μ₁ * Q (w₁ - v₁) (w₂ - v₂) (w₃ - v₃) -
      μ₂ * Q (z₁ - v₁) (z₂ - v₂) (z₃ - v₃) = ρ) :
    Q (t₁ - o₁) (t₂ - o₂) (t₃ - o₃) - Q (v₁ - o₁) (v₂ - o₂) (v₃ - o₃) = ρ := by
  rw [hT₁, hT₂, hT₃] at hρ ⊢
  simp only [Q] at *
  linear_combination (-μ₁) * hW + (-μ₂) * hZ + hρ

lemma key {a b c τ o₁ o₂ o₃ z₁ z₂ z₃ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hc0 : 0 < c)
    (hF : 9 * a * b * c - 3 * (a * b + b * c + c * a) - 3 * (a + b + c) + 1 = 0)
    (hτ : τ * (3 * (a + b + c + 1)) = 1)
    (h1 : 2 * b * z₁ = (1 - b) * z₂) (h2 : 2 * c * z₁ = (1 - c) * z₃) (h3 : z₁ + z₂ + z₃ = 1)
    (hW : Q (1 - o₁) (0 - o₂) (0 - o₃) = Q (a - o₁) ((1 - a) / 2 - o₂) ((1 - a) / 2 - o₃))
    (hZ : Q (1 - o₁) (0 - o₂) (0 - o₃) = Q (z₁ - o₁) (z₂ - o₂) (z₃ - o₃)) :
    Q (3 / 8 * (1 + a) * (1 - b) * (1 - c) - o₁) (3 / 8 * (1 - a) * (1 + b) * (1 - c) - o₂)
        (3 / 8 * (1 - a) * (1 - b) * (1 + c) - o₃) - Q (1 - o₁) (0 - o₂) (0 - o₃) =
      9 / 128 * (1 - a) * (1 - b) * (1 - c) *
        (3 * a * b * c + 3 * (a * b + b * c + c * a) - (a + b + c) - 1) ∧
    Q ((3 * a + 1) * τ - o₁) ((3 * b + 1) * τ - o₂) ((3 * c + 1) * τ - o₃) -
        Q (1 - o₁) (0 - o₂) (0 - o₃) =
      9 / 4 * (3 * a * b * c + 3 * (a * b + b * c + c * a) - (a + b + c) - 1) *
        (a + b + c) * τ ^ 2 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * a * b - a - b - 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 3 * a * b - 3 * a - 3 * b - 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * a * b + 3 * a + 3 * b - 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 3 * D * (a + b + 1) + n := ⟨_, rfl⟩
  have ha' : a - 1 ≠ 0 := by linarith
  have hb2 : 3 * b ^ 2 + 1 ≠ 0 := by positivity
  have hD0 : D ≠ 0 := by
    have : D < 0 := by
      rw [hD]
      linarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1), mul_pos ha0 (sub_pos.2 hb1),
        mul_pos hb0 (sub_pos.2 ha1)]
    exact this.ne
  have hm0 : m ≠ 0 := by
    have : m < 0 := by rw [hm]; linarith [mul_pos ha0 (sub_pos.2 hb1)]
    exact this.ne
  have hS0 : S ≠ 0 := by
    have : S = 3 * D * (a + b + c + 1) := by rw [hS, hn, hD]; linear_combination -hF
    rw [this]
    exact mul_ne_zero (mul_ne_zero three_ne_zero hD0) (by positivity)
  -- Solve for `c`, `τ` and `(z₁, z₂, z₃)` in terms of `a` and `b`.
  have hc : c = n / (3 * D) := by
    rw [eq_div_iff (mul_ne_zero three_ne_zero hD0), hn, hD]; linear_combination hF
  have hτ' : τ = D / S := by
    rw [eq_div_iff hS0, hS, hn, hD]
    linear_combination (3 * a * b - a - b - 1) * hτ - τ * hF
  have h2' : n * z₁ = m * z₃ := by
    rw [hn, hm]
    linear_combination (3 * (3 * a * b - a - b - 1) / 2) * h2 - (z₁ + z₃ / 2) * hF
  have hz₁ : z₁ = -((1 - b) * m) / (2 * (3 * b ^ 2 + 1)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hb2)]
    rw [hn, hm] at h2'
    rw [hm]
    linear_combination (-(3 * a * b - 3 * a - 3 * b - 1)) * h1 + (-(1 - b)) * h2' +
      (-((1 - b) * (3 * a * b - 3 * a - 3 * b - 1))) * h3
  have hz₂ : z₂ = -(b * m) / (3 * b ^ 2 + 1) := by
    rw [eq_div_iff hb2]
    rw [hn, hm] at h2'
    rw [hm]
    linear_combination (3 * a * b - 1) * h1 + (-b) * h2' +
      (-(b * (3 * a * b - 3 * a - 3 * b - 1))) * h3
  have hz₃ : z₃ = -((1 - b) * n) / (2 * (3 * b ^ 2 + 1)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hb2)]
    rw [hn, hm] at h2'
    rw [hn]
    linear_combination (-(3 * a * b + 3 * a + 3 * b - 1)) * h1 + (1 + b) * h2' +
      (-((1 - b) * (3 * a * b + 3 * a + 3 * b - 1))) * h3
  subst hc hτ' hz₁ hz₂ hz₃
  constructor
  · exact pow_formula hW hZ (-(b - 1) * m / (2 * D)) ((a - 1) * (3 * b ^ 2 + 1) / (2 * D))
      (by field_simp; subst_vars; ring) (by field_simp; subst_vars; ring)
      (by field_simp; subst_vars; ring) (by simp only [Q]; field_simp; subst_vars; ring)
  · exact pow_formula hW hZ
      (-2 * (3 * a * b ^ 2 + 6 * a * b - a + 3 * b ^ 2 - 2 * b - 1) / ((a - 1) * S))
      (-2 * (3 * b ^ 2 + 1) / S)
      (by field_simp; subst_vars; ring) (by field_simp; subst_vars; ring)
      (by field_simp; subst_vars; ring) (by simp only [Q]; field_simp; subst_vars; ring)

lemma Q_ne_aux {b c z₁ z₂ z₃ : ℝ} (hbc : b ≠ c) (h1 : 2 * b * z₁ = (1 - b) * z₂)
    (h2 : 2 * c * z₁ = (1 - c) * z₃) (h3 : z₁ + z₂ + z₃ = 1) : z₂ - z₃ ≠ 0 := by
  intro h
  have e : (b - c) * (2 * z₁ + z₂) = 0 := by linear_combination h1 - h2 + (1 - c) * h
  have e' := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hbc)
  have hz₁ : z₁ = -1 / 3 := by linarith
  have hz₂ : z₂ = 2 / 3 := by linarith
  rw [hz₁, hz₂] at h1
  linarith

/-- The angle condition, given the cosines and sines of the three angles. -/
lemma angle_sum_aux {a b c θ₁ θ₂ θ₃ : ℝ}
    (hc₁ : Real.cos θ₁ = (3 * a ^ 2 - 1) / (3 * a ^ 2 + 1))
    (hs₁ : Real.sin θ₁ = √3 * (2 * a / (3 * a ^ 2 + 1)))
    (hc₂ : Real.cos θ₂ = (3 * b ^ 2 - 1) / (3 * b ^ 2 + 1))
    (hs₂ : Real.sin θ₂ = √3 * (2 * b / (3 * b ^ 2 + 1)))
    (hc₃ : Real.cos θ₃ = (3 * c ^ 2 - 1) / (3 * c ^ 2 + 1))
    (hs₃ : Real.sin θ₃ = √3 * (2 * c / (3 * c ^ 2 + 1)))
    (h : θ₁ + θ₂ + θ₃ = 8 / 3 * π) :
    9 * a * b * c - 3 * (a * b + b * c + c * a) - 3 * (a + b + c) + 1 = 0 := by
  have hC : Real.cos (θ₁ + θ₂ + θ₃) = -(1 / 2) := by
    rw [h, show 8 / 3 * π = π - π / 3 + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hS : Real.sin (θ₁ + θ₂ + θ₃) = √3 / 2 := by
    rw [h, show 8 / 3 * π = π - π / 3 + 2 * π by ring, Real.sin_add_two_pi, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : √3 ≠ 0 := by positivity
  generalize √3 = r at *
  generalize hx₁ : (3 * a ^ 2 - 1) / (3 * a ^ 2 + 1) = x₁ at hc₁
  generalize hx₂ : (3 * b ^ 2 - 1) / (3 * b ^ 2 + 1) = x₂ at hc₂
  generalize hx₃ : (3 * c ^ 2 - 1) / (3 * c ^ 2 + 1) = x₃ at hc₃
  generalize hσ₁ : 2 * a / (3 * a ^ 2 + 1) = σ₁ at hs₁
  generalize hσ₂ : 2 * b / (3 * b ^ 2 + 1) = σ₂ at hs₂
  generalize hσ₃ : 2 * c / (3 * c ^ 2 + 1) = σ₃ at hs₃
  rw [Real.cos_add, Real.cos_add, Real.sin_add, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃] at hC
  rw [Real.sin_add, Real.sin_add, Real.cos_add, hc₁, hc₂, hc₃, hs₁, hs₂, hs₃] at hS
  have hC' : x₁ * x₂ * x₃ - 3 * (x₁ * σ₂ * σ₃ + σ₁ * x₂ * σ₃ + σ₁ * σ₂ * x₃) = -(1 / 2) := by
    linear_combination hC + (x₁ * σ₂ * σ₃ + σ₁ * x₂ * σ₃ + σ₁ * σ₂ * x₃) * hr
  have hS' : σ₁ * x₂ * x₃ + x₁ * σ₂ * x₃ + x₁ * x₂ * σ₃ - 3 * σ₁ * σ₂ * σ₃ = 1 / 2 :=
    mul_left_cancel₀ hr0 (by linear_combination hS + r * σ₁ * σ₂ * σ₃ * hr)
  have e : (9 * a * b * c - 3 * (a * b + b * c + c * a) - 3 * (a + b + c) + 1) ^ 2 =
      ((x₁ * x₂ * x₃ - 3 * (x₁ * σ₂ * σ₃ + σ₁ * x₂ * σ₃ + σ₁ * σ₂ * x₃) + 1 / 2) -
        3 * (σ₁ * x₂ * x₃ + x₁ * σ₂ * x₃ + x₁ * x₂ * σ₃ - 3 * σ₁ * σ₂ * σ₃ - 1 / 2)) *
        ((3 * a ^ 2 + 1) * (3 * b ^ 2 + 1) * (3 * c ^ 2 + 1)) := by
    subst hx₁ hx₂ hx₃ hσ₁ hσ₂ hσ₃
    field_simp
    ring
  rw [hC', hS'] at e
  exact (pow_eq_zero_iff two_ne_zero).1 (by rw [e]; ring)

/-- Stewart's theorem. -/
lemma dist_sq_lineMap (X Y O : P) (t : ℝ) :
    dist O (AffineMap.lineMap X Y t) ^ 2 =
      (1 - t) * dist X O ^ 2 + t * dist Y O ^ 2 - t * (1 - t) * dist X Y ^ 2 := by
  rw [dist_comm O, dist_eq_norm_vsub V _ O, dist_eq_norm_vsub V X O, dist_eq_norm_vsub V Y O,
    dist_comm X Y, dist_eq_norm_vsub V Y X, AffineMap.lineMap_apply, vadd_vsub_assoc,
    ← vsub_sub_vsub_cancel_right Y X O]
  generalize X -ᵥ O = u
  generalize Y -ᵥ O = v
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
  ring

include V in
/-- If two distinct points `X` and `Y` each have the same power with respect to three circles,
and the power of `X` is negative, then the three circles have two common points. -/
lemma exists_two_common_points {X Y O₁ O₂ O₃ : P} {r₁ r₂ r₃ ρX ρY : ℝ} (hXY : X ≠ Y)
    (hρ : ρX < 0)
    (hX₁ : dist X O₁ ^ 2 - r₁ ^ 2 = ρX) (hX₂ : dist X O₂ ^ 2 - r₂ ^ 2 = ρX)
    (hX₃ : dist X O₃ ^ 2 - r₃ ^ 2 = ρX)
    (hY₁ : dist Y O₁ ^ 2 - r₁ ^ 2 = ρY) (hY₂ : dist Y O₂ ^ 2 - r₂ ^ 2 = ρY)
    (hY₃ : dist Y O₃ ^ 2 - r₃ ^ 2 = ρY) :
    ∃ p q : P, p ≠ q ∧
      (dist p O₁ ^ 2 = r₁ ^ 2 ∧ dist p O₂ ^ 2 = r₂ ^ 2 ∧ dist p O₃ ^ 2 = r₃ ^ 2) ∧
      (dist q O₁ ^ 2 = r₁ ^ 2 ∧ dist q O₂ ^ 2 = r₂ ^ 2 ∧ dist q O₃ ^ 2 = r₃ ^ 2) := by
  have hL : 0 < dist X Y ^ 2 := pow_pos (dist_pos.2 hXY) 2
  generalize hLdef : dist X Y ^ 2 = L at hL
  -- The power of `X + t (Y - X)` is `L t² + (ρY - ρX - L) t + ρX`, which has two real roots.
  have hΔ : 0 < (ρY - ρX - L) ^ 2 - 4 * L * ρX := by
    nlinarith [sq_nonneg (ρY - ρX - L), mul_pos hL (neg_pos.2 hρ)]
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ d ^ 2 = (ρY - ρX - L) ^ 2 - 4 * L * ρX :=
    ⟨_, Real.sqrt_pos.2 hΔ, Real.sq_sqrt hΔ.le⟩
  have key : ∀ e : ℝ, e ^ 2 = (ρY - ρX - L) ^ 2 - 4 * L * ρX → ∀ (O : P) (r : ℝ),
      dist X O ^ 2 - r ^ 2 = ρX → dist Y O ^ 2 - r ^ 2 = ρY →
      dist (AffineMap.lineMap (V1 := V) X Y ((-(ρY - ρX - L) + e) / (2 * L))) O ^ 2 = r ^ 2 := by
    intro e he O r h1 h2
    have ht : 2 * L * ((-(ρY - ρX - L) + e) / (2 * L)) = -(ρY - ρX - L) + e := by field_simp
    generalize (-(ρY - ρX - L) + e) / (2 * L) = t at ht ⊢
    rw [dist_comm, dist_sq_lineMap, hLdef]
    refine mul_left_cancel₀ (a := 4 * L) (by positivity) ?_
    linear_combination (2 * L * t + (ρY - ρX - L) + e) * ht + he + (4 * L * (1 - t)) * h1 +
      (4 * L * t) * h2
  have hd' : (-d) ^ 2 = (ρY - ρX - L) ^ 2 - 4 * L * ρX := by rw [neg_sq, hd]
  refine ⟨_, _, ?_, ⟨key d hd _ _ hX₁ hY₁, key d hd _ _ hX₂ hY₂, key d hd _ _ hX₃ hY₃⟩,
    ⟨key (-d) hd' _ _ hX₁ hY₁, key (-d) hd' _ _ hX₂ hY₂, key (-d) hd' _ _ hX₃ hY₃⟩⟩
  intro h
  rcases AffineMap.lineMap_eq_lineMap_iff.1 h with h | h
  · exact hXY h
  · rw [div_left_inj₀ (by positivity)] at h
    linarith

/-- The cosine and sine of the angle at the apex of an isosceles triangle with base `s` and
legs `s √(3t² + 1) / 2`. -/
lemma cos_sin_angle {X Y Z : P} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hXY : dist X Y ^ 2 = s ^ 2 * ((3 * t ^ 2 + 1) / 4))
    (hZY : dist Z Y ^ 2 = s ^ 2 * ((3 * t ^ 2 + 1) / 4)) (hXZ : dist X Z ^ 2 = s ^ 2) :
    Real.cos (∠ X Y Z) = (3 * t ^ 2 - 1) / (3 * t ^ 2 + 1) ∧
      Real.sin (∠ X Y Z) = √3 * (2 * t / (3 * t ^ 2 + 1)) := by
  have hd : dist Z Y = dist X Y := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (hZY.trans hXY.symm)
  have L := EuclideanGeometry.law_cos X Y Z
  rw [hd] at L
  have hc : Real.cos (∠ X Y Z) = (3 * t ^ 2 - 1) / (3 * t ^ 2 + 1) := by
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ (a := s ^ 2 / 2) (by positivity) ?_
    linear_combination L - hXZ + (2 - 2 * Real.cos (∠ X Y Z)) * hXY
  refine ⟨hc, (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_le_pi _ _ _)) (by positivity)).1 ?_⟩
  have h := Real.sin_sq_add_cos_sq (∠ X Y Z)
  rw [hc] at h
  rw [mul_pow, Real.sq_sqrt (by norm_num), eq_sub_of_add_eq h]
  field_simp
  ring

/-- `u` and `v` are two sides of an equilateral triangle with side `s`. -/
structure Frame (u v : V) (s : ℝ) : Prop where
  pos : 0 < s
  norm_left : ‖u‖ = s
  norm_right : ‖v‖ = s
  inner : inner ℝ u v = s ^ 2 / 2

/-- The point `X` has barycentric coordinates `(x₁, x₂, x₃)` with respect to the triangle
`A`, `A + u`, `A + v`. -/
structure Bary (A : P) (u v : V) (X : P) (x₁ x₂ x₃ : ℝ) : Prop where
  sum : x₁ + x₂ + x₃ = 1
  vsub : X -ᵥ A = x₂ • u + x₃ • v

section bary

variable {A X Y Z W T O : P} {u v : V}
variable {s x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ w₁ w₂ w₃ t₁ t₂ t₃ : ℝ}

lemma Bary.dist_sq (hf : Frame u v s) (hX : Bary A u v X x₁ x₂ x₃)
    (hY : Bary A u v Y y₁ y₂ y₃) :
    dist X Y ^ 2 = s ^ 2 * Q (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) := by
  have e : x₁ - y₁ = -(x₂ - y₂) - (x₃ - y₃) := by linarith [hX.sum, hY.sum]
  have e' : X -ᵥ Y = (x₂ - y₂) • u + (x₃ - y₃) • v := by
    rw [← vsub_sub_vsub_cancel_right X Y A, hX.vsub, hY.vsub]
    module
  have huu : inner ℝ u u = s ^ 2 := by rw [real_inner_self_eq_norm_sq, hf.norm_left]
  have hvv : inner ℝ v v = s ^ 2 := by rw [real_inner_self_eq_norm_sq, hf.norm_right]
  rw [dist_eq_norm_vsub V, e', e, ← real_inner_self_eq_norm_sq]
  simp only [Q, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v, huu, hvv, hf.inner]
  ring

lemma Bary.dist_eq (hf : Frame u v s) (hX : Bary A u v X x₁ x₂ x₃)
    (hY : Bary A u v Y y₁ y₂ y₃) (hZ : Bary A u v Z z₁ z₂ z₃) (hW : Bary A u v W w₁ w₂ w₃)
    (h : dist X Y = dist Z W) :
    Q (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) = Q (z₁ - w₁) (z₂ - w₂) (z₃ - w₃) := by
  have h' := congrArg (· ^ 2) h
  simp only [Bary.dist_sq hf hX hY, Bary.dist_sq hf hZ hW] at h'
  exact mul_left_cancel₀ (pow_ne_zero 2 hf.pos.ne') h'

lemma Bary.unique (hf : Frame u v s) (hX : Bary A u v X x₁ x₂ x₃)
    (hX' : Bary A u v X y₁ y₂ y₃) : x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  have h := Bary.dist_sq hf hX hX'
  have e : x₁ - y₁ = -(x₂ - y₂) - (x₃ - y₃) := by linarith [hX.sum, hX'.sum]
  rw [dist_self, zero_pow two_ne_zero, e, eq_comm, mul_eq_zero] at h
  replace h := h.resolve_left (pow_ne_zero 2 hf.pos.ne')
  simp only [Q] at h
  have h3 : x₃ - y₃ = 0 := (pow_eq_zero_iff two_ne_zero).1
    (le_antisymm (by nlinarith [sq_nonneg ((x₂ - y₂) + (x₃ - y₃) / 2)]) (sq_nonneg _))
  rw [h3] at h e
  have h2 : x₂ - y₂ = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linear_combination h)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma Bary.lineMap (hX : Bary A u v X x₁ x₂ x₃) (hY : Bary A u v Y y₁ y₂ y₃) (t : ℝ) :
    Bary A u v (AffineMap.lineMap X Y t) ((1 - t) * x₁ + t * y₁) ((1 - t) * x₂ + t * y₂)
      ((1 - t) * x₃ + t * y₃) := by
  refine ⟨by linear_combination (1 - t) * hX.sum + t * hY.sum, ?_⟩
  rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right Y X A, hX.vsub,
    hY.vsub]
  module

lemma Bary.exists_of_mem_line (hX : Bary A u v X x₁ x₂ x₃) (hY : Bary A u v Y y₁ y₂ y₃)
    (h : T ∈ line[ℝ, X, Y]) : ∃ t₁ t₂ t₃ : ℝ, Bary A u v T t₁ t₂ t₃ := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  exact ⟨_, _, _, Bary.lineMap hX hY r⟩

lemma Bary.of_mem_line (hf : Frame u v s) (hX : Bary A u v X x₁ x₂ x₃)
    (hY : Bary A u v Y y₁ y₂ y₃) (hT : Bary A u v T t₁ t₂ t₃) (h : T ∈ line[ℝ, X, Y]) :
    ∃ r : ℝ, t₁ = (1 - r) * x₁ + r * y₁ ∧ t₂ = (1 - r) * x₂ + r * y₂ ∧
      t₃ = (1 - r) * x₃ + r * y₃ := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  exact ⟨r, Bary.unique hf hT (Bary.lineMap hX hY r)⟩

/-- The equation of the line `XY` in barycentric coordinates. -/
lemma Bary.det_eq_zero (hf : Frame u v s) (hX : Bary A u v X x₁ x₂ x₃)
    (hY : Bary A u v Y y₁ y₂ y₃) (hT : Bary A u v T t₁ t₂ t₃) (h : T ∈ line[ℝ, X, Y]) :
    t₁ * (x₂ * y₃ - x₃ * y₂) + t₂ * (x₃ * y₁ - x₁ * y₃) + t₃ * (x₁ * y₂ - x₂ * y₁) = 0 := by
  obtain ⟨r, e1, e2, e3⟩ := Bary.of_mem_line hf hX hY hT h
  rw [e1, e2, e3]
  ring

lemma Bary.affineIndependent (hf : Frame u v s) (hX : Bary A u v X x₁ x₂ x₃)
    (hY : Bary A u v Y y₁ y₂ y₃) (hZ : Bary A u v Z z₁ z₂ z₃)
    (hdet : (y₂ - x₂) * (z₃ - x₃) - (y₃ - x₃) * (z₂ - x₂) ≠ 0) :
    AffineIndependent ℝ ![X, Y, Z] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have hXY : X ≠ Y := by
    rintro rfl
    obtain ⟨-, e2, e3⟩ := Bary.unique hf hX hY
    exact hdet (by rw [e2, e3]; ring)
  obtain ⟨r, -, e2, e3⟩ := Bary.of_mem_line hf hX hY hZ
    (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXY)
  exact hdet (by rw [e2, e3]; ring)

lemma Bary.of_mem_affineSpan (hX : Bary A u v X x₁ x₂ x₃) (hY : Bary A u v Y y₁ y₂ y₃)
    (hZ : Bary A u v Z z₁ z₂ z₃) (hO : O ∈ affineSpan ℝ (Set.range ![X, Y, Z])) :
    ∃ o₁ o₂ o₃ : ℝ, Bary A u v O o₁ o₂ o₃ := by
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hO
  have hw' : w 0 + w 1 + w 2 = 1 := by rw [← hw, Fin.sum_univ_three]
  refine ⟨w 0 * x₁ + w 1 * y₁ + w 2 * z₁, w 0 * x₂ + w 1 * y₂ + w 2 * z₂,
    w 0 * x₃ + w 1 * y₃ + w 2 * z₃, ?_, ?_⟩
  · linear_combination w 0 * hX.sum + w 1 * hY.sum + w 2 * hZ.sum + hw'
  · rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw A, vadd_vsub,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change w 0 • (X -ᵥ A) + w 1 • (Y -ᵥ A) + w 2 • (Z -ᵥ A) = _
    rw [hX.vsub, hY.vsub, hZ.vsub]
    module

end bary

lemma bary_of_mem_interior {A B C D : P} (h : AffineIndependent ℝ ![A, B, C])
    (hD : D ∈ (⟨_, h⟩ : Triangle ℝ P).interior) :
    ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ Bary A (B -ᵥ A) (C -ᵥ A) D w₁ w₂ w₃ := by
  obtain ⟨w, hw1, hw01, rfl⟩ := hD
  refine ⟨w 0, w 1, w 2, (hw01 0).1, (hw01 1).1, (hw01 2).1,
    by rw [← hw1, Fin.sum_univ_three], ?_⟩
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw1 A, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  change w 0 • (A -ᵥ A) + w 1 • (B -ᵥ A) + w 2 • (C -ᵥ A) = _
  rw [vsub_self, smul_zero, zero_add]

snip end

problem imo2023_p6 {A B C A₁ B₁ C₁ A₂ B₂ C₂ : P}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (equilateral_ABC : (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).Equilateral)
    (A₁_mem_interior_ABC : A₁ ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (B₁_mem_interior_ABC : B₁ ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (C₁_mem_interior_ABC : C₁ ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (BA₁_eq_A₁C : dist B A₁ = dist A₁ C) (CB₁_eq_B₁A : dist C B₁ = dist B₁ A)
    (AC₁_eq_C₁B : dist A C₁ = dist C₁ B)
    (angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B :
      ∠ B A₁ C + ∠ C B₁ A + ∠ A C₁ B = 8 / 3 * π)
    (A₂_mem_inf_BC₁_CB₁ : A₂ ∈ line[ℝ, B, C₁] ⊓ line[ℝ, C, B₁])
    (B₂_mem_inf_CA₁_AC₁ : B₂ ∈ line[ℝ, C, A₁] ⊓ line[ℝ, A, C₁])
    (C₂_mem_inf_AB₁_BA₁ : C₂ ∈ line[ℝ, A, B₁] ⊓ line[ℝ, B, A₁])
    (affineIndependent_A₁B₁C₁ : AffineIndependent ℝ ![A₁, B₁, C₁])
    (scalene_A₁B₁C₁ : (⟨_, affineIndependent_A₁B₁C₁⟩ : Triangle ℝ P).Scalene) :
    ∃ affineIndependent_AA₁A₂ : AffineIndependent ℝ ![A, A₁, A₂],
    ∃ affineIndependent_BB₁B₂ : AffineIndependent ℝ ![B, B₁, B₂],
    ∃ affineIndependent_CC₁C₂ : AffineIndependent ℝ ![C, C₁, C₂],
    2 ≤ #((⟨_, affineIndependent_AA₁A₂⟩ : Triangle ℝ P).circumsphere ∩
          (⟨_, affineIndependent_BB₁B₂⟩ : Triangle ℝ P).circumsphere ∩
          (⟨_, affineIndependent_CC₁C₂⟩ : Triangle ℝ P).circumsphere : Set P) := by
  -- Barycentric coordinates with respect to `ABC`.
  obtain ⟨hAB, hBC⟩ : dist A B = dist A C ∧ dist A B = dist B C :=
    Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12.1 equilateral_ABC
  obtain ⟨u, hu⟩ : ∃ u : V, B -ᵥ A = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : V, C -ᵥ A = v := ⟨_, rfl⟩
  have hf : Frame u v (dist A B) := by
    have h1 : ‖u‖ = dist A B := by rw [← hu, ← dist_eq_norm_vsub V, dist_comm]
    have h2 : ‖v‖ = dist A B := by rw [← hv, ← dist_eq_norm_vsub V, dist_comm, hAB]
    have h3 : ‖u - v‖ = dist A B := by
      rw [← hu, ← hv, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, hBC]
    have h4 := norm_sub_sq_real u v
    rw [h1, h2, h3] at h4
    exact ⟨dist_pos.2 (affineIndependent_ABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)),
      h1, h2, by linarith⟩
  generalize dist A B = s at hf
  have hA : Bary A u v A 1 0 0 := ⟨by norm_num, by simp⟩
  have hB : Bary A u v B 0 1 0 := ⟨by norm_num, by simp [hu]⟩
  have hC : Bary A u v C 0 0 1 := ⟨by norm_num, by simp [hv]⟩
  -- The points `A₁`, `B₁`, `C₁`.
  obtain ⟨a, w₂, w₃, ha0, hw₂, hw₃, hA₁⟩ := bary_of_mem_interior _ A₁_mem_interior_ABC
  rw [hu, hv] at hA₁
  have ha1 : a < 1 := by linarith [hA₁.sum]
  have e := Bary.dist_eq hf hB hA₁ hA₁ hC BA₁_eq_A₁C
  simp only [Q] at e
  obtain rfl : w₂ = (1 - a) / 2 := by linear_combination (-1 / 2) * e + (1 / 2) * hA₁.sum
  obtain rfl : w₃ = (1 - a) / 2 := by linear_combination hA₁.sum
  clear e hw₂ hw₃
  obtain ⟨w₁, b, w₃, hw₁, hb0, hw₃, hB₁⟩ := bary_of_mem_interior _ B₁_mem_interior_ABC
  rw [hu, hv] at hB₁
  have hb1 : b < 1 := by linarith [hB₁.sum]
  have e := Bary.dist_eq hf hC hB₁ hB₁ hA CB₁_eq_B₁A
  simp only [Q] at e
  obtain rfl : w₃ = (1 - b) / 2 := by linear_combination (-1 / 2) * e + (1 / 2) * hB₁.sum
  obtain rfl : w₁ = (1 - b) / 2 := by linear_combination hB₁.sum
  clear e hw₁ hw₃
  obtain ⟨w₁, w₂, c, hw₁, hw₂, hc0, hC₁⟩ := bary_of_mem_interior _ C₁_mem_interior_ABC
  rw [hu, hv] at hC₁
  have hc1 : c < 1 := by linarith [hC₁.sum]
  have e := Bary.dist_eq hf hA hC₁ hC₁ hB AC₁_eq_C₁B
  simp only [Q] at e
  obtain rfl : w₁ = (1 - c) / 2 := by linear_combination (-1 / 2) * e + (1 / 2) * hC₁.sum
  obtain rfl : w₂ = (1 - c) / 2 := by linear_combination hC₁.sum
  clear e hw₁ hw₂
  -- The angle condition.
  have hθ₁ := cos_sin_angle (X := B) (Y := A₁) (Z := C) hf.pos ha0
    (by rw [Bary.dist_sq hf hB hA₁]; simp only [Q]; ring)
    (by rw [Bary.dist_sq hf hC hA₁]; simp only [Q]; ring)
    (by rw [Bary.dist_sq hf hB hC]; simp only [Q]; ring)
  have hθ₂ := cos_sin_angle (X := C) (Y := B₁) (Z := A) hf.pos hb0
    (by rw [Bary.dist_sq hf hC hB₁]; simp only [Q]; ring)
    (by rw [Bary.dist_sq hf hA hB₁]; simp only [Q]; ring)
    (by rw [Bary.dist_sq hf hC hA]; simp only [Q]; ring)
  have hθ₃ := cos_sin_angle (X := A) (Y := C₁) (Z := B) hf.pos hc0
    (by rw [Bary.dist_sq hf hA hC₁]; simp only [Q]; ring)
    (by rw [Bary.dist_sq hf hB hC₁]; simp only [Q]; ring)
    (by rw [Bary.dist_sq hf hA hB]; simp only [Q]; ring)
  have hF := angle_sum_aux hθ₁.1 hθ₁.2 hθ₂.1 hθ₂.2 hθ₃.1 hθ₃.2
    angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B
  have hF₂ : 9 * b * c * a - 3 * (b * c + c * a + a * b) - 3 * (b + c + a) + 1 = 0 := by
    linear_combination hF
  have hF₃ : 9 * c * a * b - 3 * (c * a + a * b + b * c) - 3 * (c + a + b) + 1 = 0 := by
    linear_combination hF
  -- `a`, `b`, `c` are distinct.
  obtain ⟨hs1, hs2, hs3⟩ : dist A₁ B₁ ≠ dist A₁ C₁ ∧ dist A₁ B₁ ≠ dist B₁ C₁ ∧
      dist A₁ C₁ ≠ dist B₁ C₁ :=
    Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.1 scalene_A₁B₁C₁
  have hbc : b ≠ c := by
    rintro rfl
    refine hs1 ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_)
    rw [Bary.dist_sq hf hA₁ hB₁, Bary.dist_sq hf hA₁ hC₁]
    simp only [Q]
    ring
  have hca : c ≠ a := by
    rintro rfl
    refine hs2 ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_)
    rw [Bary.dist_sq hf hA₁ hB₁, Bary.dist_sq hf hB₁ hC₁]
    simp only [Q]
    ring
  have hab : a ≠ b := by
    rintro rfl
    refine hs3 ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_)
    rw [Bary.dist_sq hf hA₁ hC₁, Bary.dist_sq hf hB₁ hC₁]
    simp only [Q]
    ring
  -- The points `A₂`, `B₂`, `C₂`.
  obtain ⟨x₁, x₂, x₃, hA₂⟩ := Bary.exists_of_mem_line hB hC₁ A₂_mem_inf_BC₁_CB₁.1
  have hA₂1 : 2 * b * x₁ = (1 - b) * x₂ := by
    linear_combination (-2) * Bary.det_eq_zero hf hC hB₁ hA₂ A₂_mem_inf_BC₁_CB₁.2
  have hA₂2 : 2 * c * x₁ = (1 - c) * x₃ := by
    linear_combination 2 * Bary.det_eq_zero hf hB hC₁ hA₂ A₂_mem_inf_BC₁_CB₁.1
  obtain ⟨y₁, y₂, y₃, hB₂⟩ := Bary.exists_of_mem_line hC hA₁ B₂_mem_inf_CA₁_AC₁.1
  have hB₂1 : 2 * c * y₂ = (1 - c) * y₃ := by
    linear_combination (-2) * Bary.det_eq_zero hf hA hC₁ hB₂ B₂_mem_inf_CA₁_AC₁.2
  have hB₂2 : 2 * a * y₂ = (1 - a) * y₁ := by
    linear_combination 2 * Bary.det_eq_zero hf hC hA₁ hB₂ B₂_mem_inf_CA₁_AC₁.1
  obtain ⟨z₁, z₂, z₃, hC₂⟩ := Bary.exists_of_mem_line hA hB₁ C₂_mem_inf_AB₁_BA₁.1
  have hC₂1 : 2 * a * z₃ = (1 - a) * z₁ := by
    linear_combination (-2) * Bary.det_eq_zero hf hB hA₁ hC₂ C₂_mem_inf_AB₁_BA₁.2
  have hC₂2 : 2 * b * z₃ = (1 - b) * z₂ := by
    linear_combination 2 * Bary.det_eq_zero hf hA hB₁ hC₂ C₂_mem_inf_AB₁_BA₁.1
  -- The three triangles are nondegenerate.
  have hI₁ : AffineIndependent ℝ ![A, A₁, A₂] := Bary.affineIndependent hf hA hA₁ hA₂ (by
    intro h
    exact mul_ne_zero (sub_ne_zero.2 ha1.ne) (Q_ne_aux hbc hA₂1 hA₂2 hA₂.sum)
      (by linear_combination 2 * h))
  have hI₂ : AffineIndependent ℝ ![B, B₁, B₂] := Bary.affineIndependent hf hB hB₁ hB₂ (by
    intro h
    exact mul_ne_zero (sub_ne_zero.2 hb1.ne)
      (Q_ne_aux hca hB₂1 hB₂2 (by linear_combination hB₂.sum))
      (by linear_combination 2 * h - (b - 1) * hB₂.sum))
  have hI₃ : AffineIndependent ℝ ![C, C₁, C₂] := Bary.affineIndependent hf hC hC₁ hC₂ (by
    intro h
    exact mul_ne_zero (sub_ne_zero.2 hc1.ne)
      (Q_ne_aux hab hC₂1 hC₂2 (by linear_combination hC₂.sum))
      (by linear_combination 2 * h + (c - 1) * hC₂.sum))
  refine ⟨hI₁, hI₂, hI₃, ?_⟩
  -- The circumcentres.
  obtain ⟨α₁, α₂, α₃, hOA⟩ := Bary.of_mem_affineSpan hA hA₁ hA₂
    (⟨_, hI₁⟩ : Triangle ℝ P).circumcenter_mem_affineSpan
  obtain ⟨β₁, β₂, β₃, hOB⟩ := Bary.of_mem_affineSpan hB hB₁ hB₂
    (⟨_, hI₂⟩ : Triangle ℝ P).circumcenter_mem_affineSpan
  obtain ⟨γ₁, γ₂, γ₃, hOC⟩ := Bary.of_mem_affineSpan hC hC₁ hC₂
    (⟨_, hI₃⟩ : Triangle ℝ P).circumcenter_mem_affineSpan
  have rA := (⟨_, hI₁⟩ : Triangle ℝ P).dist_circumcenter_eq_circumradius
  have rB := (⟨_, hI₂⟩ : Triangle ℝ P).dist_circumcenter_eq_circumradius
  have rC := (⟨_, hI₃⟩ : Triangle ℝ P).dist_circumcenter_eq_circumradius
  -- The two points on the radical axis, and their powers.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * (3 * (a + b + c + 1)) = 1 :=
    ⟨1 / (3 * (a + b + c + 1)), one_div_mul_cancel (by positivity)⟩
  obtain ⟨X, hX⟩ : ∃ X : P, Bary A u v X (3 / 8 * (1 + a) * (1 - b) * (1 - c))
      (3 / 8 * (1 - a) * (1 + b) * (1 - c)) (3 / 8 * (1 - a) * (1 - b) * (1 + c)) :=
    ⟨_, by linear_combination (1 / 8) * hF, vadd_vsub _ A⟩
  obtain ⟨Y, hY⟩ : ∃ Y : P, Bary A u v Y ((3 * a + 1) * τ) ((3 * b + 1) * τ)
      ((3 * c + 1) * τ) :=
    ⟨_, by linear_combination hτ, vadd_vsub _ A⟩
  have kA := key ha0 ha1 hb0 hb1 hc0 hF hτ hA₂1 hA₂2 hA₂.sum
    (Bary.dist_eq hf hA hOA hA₁ hOA ((rA 0).trans (rA 1).symm))
    (Bary.dist_eq hf hA hOA hA₂ hOA ((rA 0).trans (rA 2).symm))
  have kB := key (τ := τ) (o₁ := β₂) (o₂ := β₃) (o₃ := β₁) hb0 hb1 hc0 hc1 ha0 hF₂
    (by linear_combination hτ) hB₂1 hB₂2 (by linear_combination hB₂.sum)
    (by
      have h := Bary.dist_eq hf hB hOB hB₁ hOB ((rB 0).trans (rB 1).symm)
      simp only [Q] at h ⊢
      linear_combination h)
    (by
      have h := Bary.dist_eq hf hB hOB hB₂ hOB ((rB 0).trans (rB 2).symm)
      simp only [Q] at h ⊢
      linear_combination h)
  have kC := key (τ := τ) (o₁ := γ₃) (o₂ := γ₁) (o₃ := γ₂) hc0 hc1 ha0 ha1 hb0 hF₃
    (by linear_combination hτ) hC₂1 hC₂2 (by linear_combination hC₂.sum)
    (by
      have h := Bary.dist_eq hf hC hOC hC₁ hOC ((rC 0).trans (rC 1).symm)
      simp only [Q] at h ⊢
      linear_combination h)
    (by
      have h := Bary.dist_eq hf hC hOC hC₂ hOC ((rC 0).trans (rC 2).symm)
      simp only [Q] at h ⊢
      linear_combination h)
  obtain ⟨G, hG⟩ : ∃ G, G = 3 * a * b * c + 3 * (a * b + b * c + c * a) - (a + b + c) - 1 :=
    ⟨_, rfl⟩
  have pXA : dist X (⟨_, hI₁⟩ : Triangle ℝ P).circumcenter ^ 2 -
      dist A (⟨_, hI₁⟩ : Triangle ℝ P).circumcenter ^ 2 =
      s ^ 2 * (9 / 128 * (1 - a) * (1 - b) * (1 - c) * G) := by
    rw [Bary.dist_sq hf hX hOA, Bary.dist_sq hf hA hOA, hG]
    linear_combination s ^ 2 * kA.1
  have pYA : dist Y (⟨_, hI₁⟩ : Triangle ℝ P).circumcenter ^ 2 -
      dist A (⟨_, hI₁⟩ : Triangle ℝ P).circumcenter ^ 2 =
      s ^ 2 * (9 / 4 * G * (a + b + c) * τ ^ 2) := by
    rw [Bary.dist_sq hf hY hOA, Bary.dist_sq hf hA hOA, hG]
    linear_combination s ^ 2 * kA.2
  have pXB : dist X (⟨_, hI₂⟩ : Triangle ℝ P).circumcenter ^ 2 -
      dist B (⟨_, hI₂⟩ : Triangle ℝ P).circumcenter ^ 2 =
      s ^ 2 * (9 / 128 * (1 - a) * (1 - b) * (1 - c) * G) := by
    rw [Bary.dist_sq hf hX hOB, Bary.dist_sq hf hB hOB, hG]
    have h := kB.1
    simp only [Q] at h ⊢
    linear_combination s ^ 2 * h
  have pYB : dist Y (⟨_, hI₂⟩ : Triangle ℝ P).circumcenter ^ 2 -
      dist B (⟨_, hI₂⟩ : Triangle ℝ P).circumcenter ^ 2 =
      s ^ 2 * (9 / 4 * G * (a + b + c) * τ ^ 2) := by
    rw [Bary.dist_sq hf hY hOB, Bary.dist_sq hf hB hOB, hG]
    have h := kB.2
    simp only [Q] at h ⊢
    linear_combination s ^ 2 * h
  have pXC : dist X (⟨_, hI₃⟩ : Triangle ℝ P).circumcenter ^ 2 -
      dist C (⟨_, hI₃⟩ : Triangle ℝ P).circumcenter ^ 2 =
      s ^ 2 * (9 / 128 * (1 - a) * (1 - b) * (1 - c) * G) := by
    rw [Bary.dist_sq hf hX hOC, Bary.dist_sq hf hC hOC, hG]
    have h := kC.1
    simp only [Q] at h ⊢
    linear_combination s ^ 2 * h
  have pYC : dist Y (⟨_, hI₃⟩ : Triangle ℝ P).circumcenter ^ 2 -
      dist C (⟨_, hI₃⟩ : Triangle ℝ P).circumcenter ^ 2 =
      s ^ 2 * (9 / 4 * G * (a + b + c) * τ ^ 2) := by
    rw [Bary.dist_sq hf hY hOC, Bary.dist_sq hf hC hOC, hG]
    have h := kC.2
    simp only [Q] at h ⊢
    linear_combination s ^ 2 * h
  -- The power of `X` is negative.
  have hρ : s ^ 2 * (9 / 128 * (1 - a) * (1 - b) * (1 - c) * G) < 0 := by
    have h1 : 0 < 1 - a := sub_pos.2 ha1
    have h2 : 0 < 1 - b := sub_pos.2 hb1
    have h3 : 0 < 1 - c := sub_pos.2 hc1
    have hG' : G = (3 * a * b - a - b - 1) * (3 * c ^ 2 + 1) := by
      rw [hG]
      linear_combination (-c) * hF
    have hD : 3 * a * b - a - b - 1 < 0 := by
      linarith [mul_pos h1 h2, mul_pos ha0 h2, mul_pos hb0 h1]
    have hG0 : G < 0 := by
      rw [hG']
      exact mul_neg_of_neg_of_pos hD (by positivity)
    exact mul_neg_of_pos_of_neg (pow_pos hf.pos 2)
      (mul_neg_of_pos_of_neg (by positivity) hG0)
  -- `X ≠ Y`.
  have hXY : X ≠ Y := by
    rintro rfl
    obtain ⟨e1, e2, e3⟩ := Bary.unique hf hX hY
    have h12 : (a - b) * (3 / 4 * (1 - c) - 3 * τ) = 0 := by linear_combination e1 - e2
    have h23 : (b - c) * (3 / 4 * (1 - a) - 3 * τ) = 0 := by linear_combination e2 - e3
    have h12' := (mul_eq_zero.1 h12).resolve_left (sub_ne_zero.2 hab)
    have h23' := (mul_eq_zero.1 h23).resolve_left (sub_ne_zero.2 hbc)
    exact hca (by linarith)
  obtain ⟨p, q, hpq, ⟨hp1, hp2, hp3⟩, ⟨hq1, hq2, hq3⟩⟩ :=
    exists_two_common_points (V := V) hXY hρ pXA pXB pXC pYA pYB pYC
  have mem : ∀ {p O V : P} {r : ℝ}, dist V O = r → dist p O ^ 2 = dist V O ^ 2 →
      dist p O = r := fun hr h ↦ ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 h).trans hr
  exact Cardinal.two_le_iff.2 ⟨⟨p, ⟨mem (rA 0) hp1, mem (rB 0) hp2⟩, mem (rC 0) hp3⟩,
    ⟨q, ⟨mem (rA 0) hq1, mem (rB 0) hq2⟩, mem (rC 0) hq3⟩,
    fun h ↦ hpq (congrArg Subtype.val h)⟩

end Imo2023P6
