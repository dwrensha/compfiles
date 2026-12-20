/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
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
    "https://github.com/jsm28/IMOLean/blob/main/IMO/IMO2026P2.lean"
}

/-!
# International Mathematical Olympiad 2026, Problem 2

Let ABC be a triangle and let points M and N be the midpoints of sides AB and AC,
respectively. Let points K and L be chosen inside triangles BMC and BNC, respectively,
such that K lies strictly inside triangle LBA, and L lies strictly inside triangle ACK.
Suppose that

  ∠KBA = ∠ACL, ∠LBK = ∠LNC, ∠LCK = ∠BMK.

Let O be the circumcenter of triangle AKL. Prove that OM = ON.
-/

open Affine EuclideanGeometry Module

namespace Imo2026P2

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

snip begin

/-
# Solution

We use coordinates in the basis `u = B - A`, `v = C - A`, and write `p = ‖u‖`, `q = ‖v‖`
and `g = ⟪u, v⟫`. Let `K = A + k₁ u + k₂ v` and `L = A + l₁ u + l₂ v`.

An equality of unoriented angles `∠ (a, b) = ∠ (c, e)` between positively oriented pairs
of vectors is equivalent to `⟪a, b⟫ det(c, e) = ⟪c, e⟫ det(a, b)` (equality of cotangents),
where `det` is the determinant of the coordinates. The conditions on the positions of `K`
and `L` give the positive orientations, so each angle hypothesis becomes a polynomial equation.

Let the lines `BK` and `CL` meet `AC` and `AB` at `X` and `Y`. The three equations say
that `BCXY`, `BNLX` and `CMKY` are cyclic. So `A` has the same power `t = AN · AX = AM · AY`
with respect to the circles `BNLX` and `CMKY`, and the equations of these circles give

  `|K - A|² = (p² / 2 + t) k₁ + (q² / 2 + t) k₂`  and
  `|L - A|² = (p² / 2 + t) l₁ + (q² / 2 + t) l₂`.

Writing `a = ⟪O - A, u⟫` and `b = ⟪O - A, v⟫`, the circumcenter conditions `|O - K|² = |O - A|²`
and `|O - L|² = |O - A|²` become `2 (k₁ a + k₂ b) = |K - A|²` and `2 (l₁ a + l₂ b) = |L - A|²`.
Since `k₁ l₂ - k₂ l₁ ≠ 0`, we deduce `2 a = p² / 2 + t` and `2 b = q² / 2 + t`, whence
`|O - M|² = |O - A|² - a + p² / 4 = |O - A|² - t / 2 = |O - A|² - b + q² / 4 = |O - N|²`.
-/

/-- The inner product of `a₁ u + a₂ v` and `b₁ u + b₂ v`, where `‖u‖ = p`, `‖v‖ = q` and
`⟪u, v⟫ = g`. -/
def ip (p q g a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  a₁ * b₁ * p ^ 2 + (a₁ * b₂ + a₂ * b₁) * g + a₂ * b₂ * q ^ 2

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
    (hc₁ : 0 < a₁ * b₂ - a₂ * b₁) (hc₂ : 0 < c₁ * e₂ - c₂ * e₁) :
    ip ‖u‖ ‖v‖ (inner ℝ u v) a₁ a₂ b₁ b₂ * (c₁ * e₂ - c₂ * e₁) =
      ip ‖u‖ ‖v‖ (inner ℝ u v) c₁ c₂ e₁ e₂ * (a₁ * b₂ - a₂ * b₁) := by
  have hcos := congrArg Real.cos h
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, inner_comb, inner_comb]
    at hcos
  set Δ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2
  have hΔ' : 0 < Δ := sub_pos.2 hΔ
  have hlag : ∀ x₁ x₂ y₁ y₂ : ℝ,
      (‖x₁ • u + x₂ • v‖ * ‖y₁ • u + y₂ • v‖) ^ 2 =
        ip ‖u‖ ‖v‖ (inner ℝ u v) x₁ x₂ y₁ y₂ ^ 2 + Δ * (x₁ * y₂ - x₂ * y₁) ^ 2 := by
    intro x₁ x₂ y₁ y₂
    rw [mul_pow, norm_sq_comb, norm_sq_comb]
    simp only [ip, Δ]
    ring
  set N₁ := ‖a₁ • u + a₂ • v‖ * ‖b₁ • u + b₂ • v‖
  set N₂ := ‖c₁ • u + c₂ • v‖ * ‖e₁ • u + e₂ • v‖
  have hN₁ : 0 < N₁ :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).lt_of_ne' (sq_pos_iff.1 (by rw [hlag]; positivity))
  have hN₂ : 0 < N₂ :=
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).lt_of_ne' (sq_pos_iff.1 (by rw [hlag]; positivity))
  have hsin_sq : ((a₁ * b₂ - a₂ * b₁) / N₁) ^ 2 = ((c₁ * e₂ - c₂ * e₁) / N₂) ^ 2 := by
    refine mul_left_cancel₀ hΔ'.ne' ?_
    have h1 : Δ * ((a₁ * b₂ - a₂ * b₁) / N₁) ^ 2 =
        1 - (ip ‖u‖ ‖v‖ (inner ℝ u v) a₁ a₂ b₁ b₂ / N₁) ^ 2 := by
      field_simp; exact (sub_eq_of_eq_add' (hlag a₁ a₂ b₁ b₂)).symm
    have h2 : Δ * ((c₁ * e₂ - c₂ * e₁) / N₂) ^ 2 =
        1 - (ip ‖u‖ ‖v‖ (inner ℝ u v) c₁ c₂ e₁ e₂ / N₂) ^ 2 := by
      field_simp; exact (sub_eq_of_eq_add' (hlag c₁ c₂ e₁ e₂)).symm
    rw [h1, h2, hcos]
  have hsin : (a₁ * b₂ - a₂ * b₁) / N₁ = (c₁ * e₂ - c₂ * e₁) / N₂ :=
    (sq_eq_sq₀ (div_nonneg hc₁.le hN₁.le) (div_nonneg hc₂.le hN₂.le)).1 hsin_sq
  have hmul : (ip ‖u‖ ‖v‖ (inner ℝ u v) a₁ a₂ b₁ b₂ / N₁) * ((c₁ * e₂ - c₂ * e₁) / N₂) =
      (ip ‖u‖ ‖v‖ (inner ℝ u v) c₁ c₂ e₁ e₂ / N₂) * ((a₁ * b₂ - a₂ * b₁) / N₁) := by
    rw [hcos, hsin]
  field_simp at hmul
  exact hmul

/-- Coordinates in the basis `u`, `v` are unique. -/
lemma comb_inj {u v : V} (hΔ : inner ℝ u v ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2) {a₁ a₂ b₁ b₂ : ℝ}
    (h : a₁ • u + a₂ • v = b₁ • u + b₂ • v) : a₁ = b₁ ∧ a₂ = b₂ := by
  have h0 : ‖(a₁ - b₁) • u + (a₂ - b₂) • v‖ ^ 2 = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_comb] at h0
  simp only [ip] at h0
  have key : ∀ {x y : ℝ}, (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) * x ^ 2 + y ^ 2 = 0 → x = 0 := by
    intro x y hxy
    have hx := (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_pos.2 hΔ).le (sq_nonneg _))
      (sq_nonneg _)).1 hxy |>.1
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hx).resolve_left (sub_pos.2 hΔ).ne')
  exact ⟨sub_eq_zero.1 (key (y := inner ℝ u v * (a₁ - b₁) + ‖v‖ ^ 2 * (a₂ - b₂))
      (by linear_combination ‖v‖ ^ 2 * h0)),
    sub_eq_zero.1 (key (y := ‖u‖ ^ 2 * (a₁ - b₁) + inner ℝ u v * (a₂ - b₂))
      (by linear_combination ‖u‖ ^ 2 * h0))⟩

section coords

variable {A X Y Z : P} {u v : V} {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}

lemma vsub_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v) :
    X -ᵥ Y = (x₁ - y₁) • u + (x₂ - y₂) • v := by
  rw [← vsub_sub_vsub_cancel_right X Y A, hX, hY]
  module

lemma dist_sq_from (hX : X -ᵥ A = x₁ • u + x₂ • v) (O : P) :
    dist O X ^ 2 = dist O A ^ 2 - 2 * (x₁ * inner ℝ (O -ᵥ A) u + x₂ * inner ℝ (O -ᵥ A) v) +
      ip ‖u‖ ‖v‖ (inner ℝ u v) x₁ x₂ x₁ x₂ := by
  rw [dist_eq_norm_vsub V O X, dist_eq_norm_vsub V O A, ← vsub_sub_vsub_cancel_right O X A,
    norm_sub_sq_real, hX, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    norm_sq_comb]

lemma angle_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v)
    (hZ : Z -ᵥ A = z₁ • u + z₂ • v) :
    ∠ X Y Z = InnerProductGeometry.angle ((x₁ - y₁) • u + (x₂ - y₂) • v)
      ((z₁ - y₁) • u + (z₂ - y₂) • v) := by
  rw [← vsub_comb hX hY, ← vsub_comb hZ hY]
  rfl

/-- The coordinates of a point in the interior of a triangle. -/
lemma interior_comb (hX : X -ᵥ A = x₁ • u + x₂ • v) (hY : Y -ᵥ A = y₁ • u + y₂ • v)
    (hZ : Z -ᵥ A = z₁ • u + z₂ • v) {h : AffineIndependent ℝ ![X, Y, Z]} {Q : P}
    (hQ : Q ∈ (⟨_, h⟩ : Triangle ℝ P).interior) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      Q -ᵥ A = (a * x₁ + b * y₁ + c * z₁) • u + (a * x₂ + b * y₂ + c * z₂) • v := by
  obtain ⟨w, hw, hw01, rfl⟩ := hQ
  refine ⟨w 0, w 1, w 2, (hw01 0).1, (hw01 1).1, (hw01 2).1, by rw [← hw, Fin.sum_univ_three],
    ?_⟩
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw A, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  change w 0 • (X -ᵥ A) + w 1 • (Y -ᵥ A) + w 2 • (Z -ᵥ A) = _
  rw [hX, hY, hZ]
  module

end coords

snip end

problem imo2026_p2 {A B C M N K L O : P}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (M_eq_midpoint_AB : M = midpoint ℝ A B) (N_eq_midpoint_AC : N = midpoint ℝ A C)
    (affineIndependent_BMC : AffineIndependent ℝ ![B, M, C])
    (affineIndependent_BNC : AffineIndependent ℝ ![B, N, C])
    (affineIndependent_ABL : AffineIndependent ℝ ![A, B, L])
    (affineIndependent_AKC : AffineIndependent ℝ ![A, K, C])
    (K_mem_interior_BMC : K ∈ (⟨_, affineIndependent_BMC⟩ : Triangle ℝ P).interior)
    (L_mem_interior_BNC : L ∈ (⟨_, affineIndependent_BNC⟩ : Triangle ℝ P).interior)
    (K_mem_interior_ABL : K ∈ (⟨_, affineIndependent_ABL⟩ : Triangle ℝ P).interior)
    (L_mem_interior_AKC : L ∈ (⟨_, affineIndependent_AKC⟩ : Triangle ℝ P).interior)
    (angle_KBA_eq_angle_ACL : ∠ K B A = ∠ A C L)
    (angle_LBK_eq_angle_LNC : ∠ L B K = ∠ L N C)
    (angle_LCK_eq_angle_BMK : ∠ L C K = ∠ B M K)
    (affineIndependent_AKL : AffineIndependent ℝ ![A, K, L])
    (O_eq_circumcenter : O = (⟨_, affineIndependent_AKL⟩ : Triangle ℝ P).circumcenter) :
    dist O M = dist O N := by
  have hcol : ¬ Collinear ℝ {A, B, C} :=
    affineIndependent_iff_not_collinear_set.1 affineIndependent_ABC
  -- Coordinates of the vertices and the midpoints.
  obtain ⟨u, hu⟩ : ∃ u : V, B -ᵥ A = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : V, C -ᵥ A = v := ⟨_, rfl⟩
  have hA : A -ᵥ A = (0 : ℝ) • u + (0 : ℝ) • v := by simp
  have hB : B -ᵥ A = (1 : ℝ) • u + (0 : ℝ) • v := by simp [hu]
  have hC : C -ᵥ A = (0 : ℝ) • u + (1 : ℝ) • v := by simp [hv]
  have hM : M -ᵥ A = (1 / 2 : ℝ) • u + (0 : ℝ) • v := by
    rw [M_eq_midpoint_AB, midpoint_vsub_left, hu, invOf_eq_inv, zero_smul, add_zero, one_div]
  have hN : N -ᵥ A = (0 : ℝ) • u + (1 / 2 : ℝ) • v := by
    rw [N_eq_midpoint_AC, midpoint_vsub_left, hv, invOf_eq_inv, zero_smul, zero_add, one_div]
  have hp : 0 < ‖u‖ := by
    rw [← hu]
    exact norm_pos_iff.2 (vsub_ne_zero.2 (ne₁₂_of_not_collinear hcol).symm)
  have hq : 0 < ‖v‖ := by
    rw [← hv]
    exact norm_pos_iff.2 (vsub_ne_zero.2 (ne₁₃_of_not_collinear hcol).symm)
  have hg : inner ℝ u v ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hsin : 0 < Real.sin (∠ B A C) :=
      EuclideanGeometry.sin_pos_of_not_collinear (by rwa [Set.insert_comm])
    have h2 : Real.cos (∠ B A C) ^ 2 < 1 :=
      sub_pos.1 (by
        rw [← Real.sin_sq_add_cos_sq (∠ B A C), add_sub_cancel_right]
        exact sq_pos_of_pos hsin)
    rw [EuclideanGeometry.angle, hu, hv, InnerProductGeometry.cos_angle, div_pow,
      div_lt_one (pow_pos (mul_pos hp hq) 2), mul_pow] at h2
    exact h2
  -- Coordinates of `K` and `L`.
  obtain ⟨wB, wM, wC, hwB, hwM, hwC, hw, hK⟩ := interior_comb hB hM hC K_mem_interior_BMC
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = wB + wM / 2 := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂, k₂ = wC := ⟨_, rfl⟩
  have hK : K -ᵥ A = k₁ • u + k₂ • v := by rw [hK, hk₁, hk₂]; module
  obtain ⟨wB', wN', wC', hwB', hwN', hwC', hw', hL⟩ :=
    interior_comb hB hN hC L_mem_interior_BNC
  obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ = wB' := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = wN' / 2 + wC' := ⟨_, rfl⟩
  have hL : L -ᵥ A = l₁ • u + l₂ • v := by rw [hL, hl₁, hl₂]; module
  have k₁pos : 0 < k₁ := by rw [hk₁]; positivity
  have k₂pos : 0 < k₂ := hk₂ ▸ hwC
  have h1k : 1 - k₁ ≠ 0 := by
    have : 1 - k₁ = wM / 2 + wC := by linear_combination -hw - hk₁
    rw [this]; positivity
  have l₁pos : 0 < l₁ := hl₁ ▸ hwB'
  have l₂pos : 0 < l₂ := by rw [hl₂]; positivity
  have h1l : 1 - l₂ ≠ 0 := by
    have : 1 - l₂ = wB' + wN' / 2 := by linear_combination -hw' - hl₂
    rw [this]; positivity
  obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, hK'⟩ := interior_comb hA hB hL K_mem_interior_ABL
  obtain ⟨hka, hkb⟩ := comb_inj hg (hK.symm.trans hK')
  obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, hL'⟩ := interior_comb hA hK hC L_mem_interior_AKC
  obtain ⟨hla, hlb⟩ := comb_inj hg (hL.symm.trans hL')
  -- Positive orientations for the three angle hypotheses.
  have f2 : (l₁ - 1) * (k₂ - 0) - (l₂ - 0) * (k₁ - 1) = l₂ * a₀ := by
    rw [hka, hkb]; linear_combination (-l₂) * ha
  have f3 : (l₁ - 0) * (k₂ - 1) - (l₂ - 1) * (k₁ - 0) = k₁ * b₀ := by
    rw [hla, hlb]; linear_combination (-k₁) * hb
  have hdet : k₁ * l₂ - k₂ * l₁ = k₁ * b₂ := by rw [hla, hlb]; ring
  -- The angle hypotheses, in coordinates.
  have e1 := angle_KBA_eq_angle_ACL
  rw [angle_comb hK hB hA, angle_comb hA hC hL] at e1
  replace e1 := angle_eq_comb hg e1 (by simpa using k₂pos) (by simpa using l₁pos)
  have e2 := angle_LBK_eq_angle_LNC
  rw [angle_comb hL hB hK, angle_comb hL hN hC] at e2
  replace e2 := angle_eq_comb hg e2 (f2 ▸ mul_pos l₂pos ha₀) (by norm_num; positivity)
  have e3 := angle_LCK_eq_angle_BMK
  rw [angle_comb hL hC hK, angle_comb hB hM hK] at e3
  replace e3 := angle_eq_comb hg e3 (f3 ▸ mul_pos k₁pos hb₀) (by norm_num; positivity)
  -- Circumcenter conditions in terms of `a = ⟪O - A, u⟫` and `b = ⟪O - A, v⟫`.
  have dO : dist O A = dist O K ∧ dist O A = dist O L := by
    rw [O_eq_circumcenter]
    exact ⟨(Affine.Simplex.dist_circumcenter_eq_circumradius' _ 0).trans
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 1).symm,
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 0).trans
      (Affine.Simplex.dist_circumcenter_eq_circumradius' _ 2).symm⟩
  have eK := congrArg (· ^ 2) dO.1
  have eL := congrArg (· ^ 2) dO.2
  rw [dist_sq_from hK O] at eK
  rw [dist_sq_from hL O] at eL
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_from hM O, dist_sq_from hN O]
  simp only [ip] at e1 e2 e3 eK eL ⊢
  generalize ‖u‖ = p, ‖v‖ = q, inner ℝ u v = g, inner ℝ (O -ᵥ A) u = a, inner ℝ (O -ᵥ A) v = b at *
  -- The common power `t` of `A` with respect to the circles `BNLX` and `CMKY`.
  obtain ⟨t, ht⟩ : ∃ t, 2 * t * (1 - k₁) = q ^ 2 * k₂ :=
    ⟨q ^ 2 * k₂ / (2 * (1 - k₁)), by field_simp⟩
  have ht' : 2 * t * (1 - l₂) = p ^ 2 * l₁ := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left h1k)
    linear_combination (1 - l₂) * ht - e1
  have hL_sq : l₁ ^ 2 * p ^ 2 + 2 * l₁ * l₂ * g + l₂ ^ 2 * q ^ 2 =
      l₁ * (p ^ 2 / 2 + t) + l₂ * (q ^ 2 / 2 + t) := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left h1k)
    linear_combination (-2) * e2 - ((l₁ + 2 * l₂ - 1) / 2) * ht - ((1 - k₁) / 2) * ht'
  have hK_sq : k₁ ^ 2 * p ^ 2 + 2 * k₁ * k₂ * g + k₂ ^ 2 * q ^ 2 =
      k₁ * (p ^ 2 / 2 + t) + k₂ * (q ^ 2 / 2 + t) := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left h1l)
    linear_combination (-2) * e3 - ((k₂ + 2 * k₁ - 1) / 2) * ht' - ((1 - l₂) / 2) * ht
  -- Solve for `a = ⟪O - A, u⟫` and `b = ⟪O - A, v⟫`.
  have hKab : k₁ * (2 * a - (p ^ 2 / 2 + t)) + k₂ * (2 * b - (q ^ 2 / 2 + t)) = 0 := by
    linear_combination eK + hK_sq
  have hLab : l₁ * (2 * a - (p ^ 2 / 2 + t)) + l₂ * (2 * b - (q ^ 2 / 2 + t)) = 0 := by
    linear_combination eL + hL_sq
  have hdet' : k₁ * l₂ - k₂ * l₁ ≠ 0 := by rw [hdet]; positivity
  have ha' : 2 * a - (p ^ 2 / 2 + t) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hdet'
    linear_combination l₂ * hKab - k₂ * hLab
  have hb' : 2 * b - (q ^ 2 / 2 + t) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hdet'
    linear_combination k₁ * hLab - l₁ * hKab
  linear_combination (1 / 2) * hb' - (1 / 2) * ha'

end Imo2026P2
