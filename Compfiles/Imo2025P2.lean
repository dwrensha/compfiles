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
    "https://github.com/jsm28/IMOLean/blob/main/IMO/IMO2025P2.lean"
}

/-!
# International Mathematical Olympiad 2025, Problem 2

Let Ω and Γ be circles with centres M and N, respectively, such that
the radius of Ω is less than the radius of Γ. Suppose Ω and Γ intersect
at two distinct points A and B. Line MN intersects Ω at C and Γ at D,
so that C, M, N, D lie on MN in that order. Let P be the circumcentre
of triangle ACD. Line AP meets Ω again at E ≠ A and meets Γ again at
F ≠ A. Let H be the orthocentre of triangle PMN.

Prove that the line through H parallel to AP is tangent to the circumcircle
of triangle BEF.
-/

open scoped Real
open Affine EuclideanGeometry Module

namespace Imo2025P2

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
variable [NormedAddTorsor V Pt] [Fact (finrank ℝ V = 2)]

snip begin

/-
# Solution

We use coordinates. Let `O` be the foot of the perpendicular from `A` to `MN`, and take
the unit vectors `e₁` along `MN` and `e₂` along `OA` as a basis, so that `A = (0, a)`,
`B = (0, -a)`, `C = (c, 0)` and `D = (d, 0)` with `c < 0 < d`. Then
`M = ((c² - a²) / (2c), 0)`, `N = ((d² - a²) / (2d), 0)`, `P = ((c + d) / 2, (a² + cd) / (2a))`
and `H = ((c + d) / 2, -a (a² + cd) / (2cd))`, and `E` and `F` can be computed too.

The circumcentre of `BEF` is `Q = (-(a² - cd)(c + d) / (4cd), a (c - d)² / (4cd))`, and
the line through `H` parallel to `AP` touches the circle at `T = H - (a² / (cd)) (P - A)`,
which is the point `(-(a² - cd)(c + d) / (2cd), -a)`.
-/

/-- The computation in coordinates. -/
lemma aux {a m n c d p1 p2 s t h1 h2 : ℝ} (ha : 0 < a) (hmn : m < n) (hmn2 : m ^ 2 < n ^ 2)
    (hcm : c < m) (hnd : n < d)
    (hc : (c - m) ^ 2 = m ^ 2 + a ^ 2) (hd : (d - n) ^ 2 = n ^ 2 + a ^ 2)
    (hP1 : p1 ^ 2 + (p2 - a) ^ 2 = (p1 - c) ^ 2 + p2 ^ 2)
    (hP2 : p1 ^ 2 + (p2 - a) ^ 2 = (p1 - d) ^ 2 + p2 ^ 2)
    (hp2 : p2 ≠ 0) (hs : s ≠ 0)
    (hE : (s * p1 - m) ^ 2 + (a + s * (p2 - a)) ^ 2 = m ^ 2 + a ^ 2)
    (ht : t ≠ 0) (hF : (t * p1 - n) ^ 2 + (a + t * (p2 - a)) ^ 2 = n ^ 2 + a ^ 2)
    (hH1 : (h1 - p1) * (m - n) = 0) (hH2 : (h1 - m) * (p1 - n) + h2 * p2 = 0) :
    ∃ q1 q2 τ,
      q1 ^ 2 + (q2 + a) ^ 2 = (q1 - s * p1) ^ 2 + (q2 - (a + s * (p2 - a))) ^ 2 ∧
      q1 ^ 2 + (q2 + a) ^ 2 = (q1 - t * p1) ^ 2 + (q2 - (a + t * (p2 - a))) ^ 2 ∧
      q1 ^ 2 + (q2 + a) ^ 2 = (q1 - (h1 + τ * p1)) ^ 2 + (q2 - (h2 + τ * (p2 - a))) ^ 2 ∧
      p1 * (h1 + τ * p1 - q1) + (p2 - a) * (h2 + τ * (p2 - a) - q2) = 0 ∧
      s * p1 * (a + t * (p2 - a) + a) - (a + s * (p2 - a) + a) * (t * p1) ≠ 0 := by
  have hc0 : c < 0 := by nlinarith [sq_pos_of_pos ha]
  have hd0 : 0 < d := by nlinarith [sq_pos_of_pos ha]
  have hc0' : c ≠ 0 := hc0.ne
  have hd0' : d ≠ 0 := hd0.ne'
  have ha' : a ≠ 0 := ha.ne'
  have hm : m = (c ^ 2 - a ^ 2) / (2 * c) := by field_simp; linear_combination -hc
  have hn : n = (d ^ 2 - a ^ 2) / (2 * d) := by field_simp; linear_combination -hd
  have hh1 : h1 = p1 := by
    have := (mul_eq_zero.1 hH1).resolve_right (sub_ne_zero.2 hmn.ne)
    linarith
  have hcd : c + d ≠ 0 := by
    intro h
    obtain rfl : d = -c := by linarith
    have hnm : n = -m := by rw [hn, hm]; field_simp
    rw [hnm, neg_sq] at hmn2
    exact lt_irrefl _ hmn2
  have hp1 : p1 = (c + d) / 2 := by
    have h : (d - c) * (2 * p1 - c - d) = 0 := by linear_combination hP2 - hP1
    have := (mul_eq_zero.1 h).resolve_left (by intro h; linarith)
    linarith
  have hp2' : p2 = (a ^ 2 + c * d) / (2 * a) := by
    subst hp1; field_simp; linear_combination -hP1
  subst hm hn hp1 hp2' hh1
  have hacd : a ^ 2 + c * d ≠ 0 := by
    intro h; apply hp2; rw [h, zero_div]
  have hs' : s = 2 * a ^ 2 * (c - d) / (c * (a ^ 2 + d ^ 2)) := by
    have key : (s * ((c + d) / 2) - (c ^ 2 - a ^ 2) / (2 * c)) ^ 2 +
        (a + s * ((a ^ 2 + c * d) / (2 * a) - a)) ^ 2 - (((c ^ 2 - a ^ 2) / (2 * c)) ^ 2 + a ^ 2) =
        s * (a ^ 2 + c ^ 2) * (s * (c * (a ^ 2 + d ^ 2)) - 2 * a ^ 2 * (c - d)) /
          (4 * a ^ 2 * c) := by
      field_simp; ring
    have h4 : s * (a ^ 2 + c ^ 2) * (s * (c * (a ^ 2 + d ^ 2)) - 2 * a ^ 2 * (c - d)) /
        (4 * a ^ 2 * c) = 0 := by rw [← key]; linarith
    have h5 := (div_eq_zero_iff.1 h4).resolve_right (by positivity)
    have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hs (by positivity))
    have : a ^ 2 + d ^ 2 ≠ 0 := by positivity
    field_simp; linarith
  have ht' : t = -2 * a ^ 2 * (c - d) / (d * (a ^ 2 + c ^ 2)) := by
    have key : (t * ((c + d) / 2) - (d ^ 2 - a ^ 2) / (2 * d)) ^ 2 +
        (a + t * ((a ^ 2 + c * d) / (2 * a) - a)) ^ 2 - (((d ^ 2 - a ^ 2) / (2 * d)) ^ 2 + a ^ 2) =
        t * (a ^ 2 + d ^ 2) * (t * (d * (a ^ 2 + c ^ 2)) + 2 * a ^ 2 * (c - d)) /
          (4 * a ^ 2 * d) := by
      field_simp; ring
    have h4 : t * (a ^ 2 + d ^ 2) * (t * (d * (a ^ 2 + c ^ 2)) + 2 * a ^ 2 * (c - d)) /
        (4 * a ^ 2 * d) = 0 := by rw [← key]; linarith
    have h5 := (div_eq_zero_iff.1 h4).resolve_right (by positivity)
    have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero ht (by positivity))
    have : a ^ 2 + c ^ 2 ≠ 0 := by positivity
    field_simp; linarith
  have hh2 : h2 = -a * (a ^ 2 + c * d) / (2 * c * d) := by
    have key : ((c + d) / 2 - (c ^ 2 - a ^ 2) / (2 * c)) *
        ((c + d) / 2 - (d ^ 2 - a ^ 2) / (2 * d)) + h2 * ((a ^ 2 + c * d) / (2 * a)) =
        (a ^ 2 + c * d) * (h2 * (2 * c * d) + a * (a ^ 2 + c * d)) / (4 * a * c * d) := by
      field_simp; ring
    have h4 := key.symm.trans hH2
    have h5 := (div_eq_zero_iff.1 h4).resolve_right (by positivity)
    have h6 := (mul_eq_zero.1 h5).resolve_left hacd
    field_simp; linarith
  subst hs' ht' hh2
  have h1 : a ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h2 : a ^ 2 + d ^ 2 ≠ 0 := by positivity
  refine ⟨-(a ^ 2 - c * d) * (c + d) / (4 * c * d), a * (c - d) ^ 2 / (4 * c * d),
    -a ^ 2 / (c * d), ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · have : 2 * a ^ 2 * (c - d) / (c * (a ^ 2 + d ^ 2)) * ((c + d) / 2) *
        (a + -2 * a ^ 2 * (c - d) / (d * (a ^ 2 + c ^ 2)) * ((a ^ 2 + c * d) / (2 * a) - a) + a) -
        (a + 2 * a ^ 2 * (c - d) / (c * (a ^ 2 + d ^ 2)) * ((a ^ 2 + c * d) / (2 * a) - a) + a) *
          (-2 * a ^ 2 * (c - d) / (d * (a ^ 2 + c ^ 2)) * ((c + d) / 2)) =
        2 * a ^ 3 * (c - d) * (c + d) ^ 2 * (a ^ 2 + c * d) /
          (c * d * (a ^ 2 + c ^ 2) * (a ^ 2 + d ^ 2)) := by
      field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity)
      (sub_ne_zero.2 (by linarith : c < d).ne)) (pow_ne_zero 2 hcd)) hacd) (by positivity)

/-- In a plane, the inner product can be computed from the coordinates with respect to two
orthonormal vectors. -/
lemma inner_eq_coords {e₁ e₂ : V} (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (x y : V) :
    inner ℝ x y = inner ℝ x e₁ * inner ℝ y e₁ + inner ℝ x e₂ * inner ℝ y e₂ := by
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using h1
    · simpa using h12
    · simpa [real_inner_comm e₂ e₁] using h12
    · simpa using h2
  have hV : finrank ℝ V = 2 := Fact.out
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hV])).ge
  have h := b.sum_inner_mul_inner x y
  rw [Fin.sum_univ_two, OrthonormalBasis.coe_mk] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h, real_inner_comm y e₁, real_inner_comm y e₂]

/-- A coordinate of the point `X`, with origin `O`. -/
noncomputable def co (O : Pt) (e : V) (X : Pt) : ℝ := inner ℝ (X -ᵥ O) e

omit [Fact (finrank ℝ V = 2)] in
lemma co_sub (O : Pt) (e : V) (X Y : Pt) : co O e X - co O e Y = inner ℝ (X -ᵥ Y) e := by
  rw [co, co, ← inner_sub_left, vsub_sub_vsub_cancel_right]

omit [Fact (finrank ℝ V = 2)] in
lemma co_vadd (O : Pt) (e v : V) (X : Pt) : co O e (v +ᵥ X) = inner ℝ v e + co O e X := by
  rw [co, co, vadd_vsub_assoc, inner_add_left]

omit [Fact (finrank ℝ V = 2)] in
lemma co_lineMap (O : Pt) (e : V) (X Y : Pt) (k : ℝ) :
    co O e (AffineMap.lineMap X Y k) = co O e X + k * (co O e Y - co O e X) := by
  rw [AffineMap.lineMap_apply, co_vadd, real_inner_smul_left, co_sub]
  ring

lemma inner_vsub_coords {O : Pt} {e₁ e₂ : V} (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (X Y Z W : Pt) :
    inner ℝ (X -ᵥ Y) (Z -ᵥ W) = (co O e₁ X - co O e₁ Y) * (co O e₁ Z - co O e₁ W) +
      (co O e₂ X - co O e₂ Y) * (co O e₂ Z - co O e₂ W) := by
  rw [inner_eq_coords h1 h2 h12, co_sub, co_sub, co_sub, co_sub]

lemma dist_sq_coords {O : Pt} {e₁ e₂ : V} (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (X Y : Pt) :
    dist X Y ^ 2 = (co O e₁ X - co O e₁ Y) ^ 2 + (co O e₂ X - co O e₂ Y) ^ 2 := by
  rw [dist_eq_norm_vsub V, ← real_inner_self_eq_norm_sq, inner_vsub_coords (O := O) h1 h2 h12]
  ring

lemma eq_of_coords {O : Pt} {e₁ e₂ : V} (h1 : inner ℝ e₁ e₁ = 1) (h2 : inner ℝ e₂ e₂ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) {X Y : Pt} (hx : co O e₁ X = co O e₁ Y)
    (hy : co O e₂ X = co O e₂ Y) : X = Y := by
  have h := dist_sq_coords (O := O) h1 h2 h12 X Y
  rw [hx, hy, sub_self, sub_self] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

omit [Fact (finrank ℝ V = 2)] in
lemma dist_eq_of_sq {X Y Z W : Pt} (h : dist X Y ^ 2 = dist Z W ^ 2) : dist X Y = dist Z W :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

omit [Fact (finrank ℝ V = 2)] in
/-- A point of an altitude of a triangle, minus the vertex, is orthogonal to the opposite side. -/
lemma inner_of_mem_altitude (t : Affine.Triangle ℝ Pt) {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i)
    {p : Pt} (hp : p ∈ t.altitude i) :
    inner ℝ (p -ᵥ t.points i) (t.points j -ᵥ t.points k) = 0 := by
  rw [Affine.Simplex.altitude_def, AffineSubspace.mem_inf_iff, AffineSubspace.mem_mk'] at hp
  exact Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (Set.mem_image_of_mem _ hj))
      (mem_affineSpan ℝ (Set.mem_image_of_mem _ hk))) hp.1

snip end

problem imo2025_p2 {M N A B C D P E F H : Pt} {Ω Γ : Sphere Pt}
    (Ω_center_eq_M : Ω.center = M) (Γ_center_eq_N : Γ.center = N)
    (Ω_radius_lt_Γ_radius : Ω.radius < Γ.radius)
    (A_mem_inter : A ∈ (Ω ∩ Γ : Set Pt)) (B_mem_inter : B ∈ (Ω ∩ Γ : Set Pt))
    (A_ne_B : A ≠ B) (M_ne_N : M ≠ N)
    (C_mem_inter : C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt))
    (D_mem_inter : D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt))
    (sbtw_C_M_N_D : [C, M, N, D].Sbtw ℝ)
    (affineIndependent_ACD : AffineIndependent ℝ ![A, C, D])
    (P_eq_circumcenter :
      P = (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).circumcenter)
    (E_mem_inter : E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt)) (E_ne_A : E ≠ A)
    (F_mem_inter : F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt)) (F_ne_A : F ≠ A)
    (affineIndependent_PMN : AffineIndependent ℝ ![P, M, N])
    (H_eq_orthocenter :
      H = Triangle.orthocenter (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt)) :
    ∃ affineIndependent_BEF : AffineIndependent ℝ ![B, E, F],
      (⟨_, affineIndependent_BEF⟩ : Triangle ℝ Pt).circumsphere.IsTangent
        (AffineSubspace.mk' H line[ℝ, A, P].direction) := by
  have hV : finrank ℝ V = 2 := Fact.out
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  -- Unpack the hypotheses.
  have hAΩ : dist A M = Ω.radius := by rw [← Ω_center_eq_M]; exact A_mem_inter.1
  have hAΓ : dist A N = Γ.radius := by rw [← Γ_center_eq_N]; exact A_mem_inter.2
  have hBΩ : dist B M = dist A M := by rw [hAΩ, ← Ω_center_eq_M]; exact B_mem_inter.1
  have hBΓ : dist B N = dist A N := by rw [hAΓ, ← Γ_center_eq_N]; exact B_mem_inter.2
  have hCΩ : dist C M = dist A M := by rw [hAΩ, ← Ω_center_eq_M]; exact C_mem_inter.2
  have hDΓ : dist D N = dist A N := by rw [hAΓ, ← Γ_center_eq_N]; exact D_mem_inter.2
  have hEΩ : dist E M = dist A M := by rw [hAΩ, ← Ω_center_eq_M]; exact E_mem_inter.2
  have hFΓ : dist F N = dist A N := by rw [hAΓ, ← Γ_center_eq_N]; exact F_mem_inter.2
  have hrR : dist A M < dist A N := by rw [hAΩ, hAΓ]; exact Ω_radius_lt_Γ_radius
  have hCl : C ∈ line[ℝ, M, N] := C_mem_inter.1
  have hDl : D ∈ line[ℝ, M, N] := D_mem_inter.1
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 E_mem_inter.1
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 F_mem_inter.1
  obtain ⟨hCMN, -, -, hMND⟩ := List.sbtw_four.1 sbtw_C_M_N_D
  -- Set up the coordinate system.
  have hℓ : 0 < ‖N -ᵥ M‖ := norm_pos_iff.2 (vsub_ne_zero.2 M_ne_N.symm)
  set ℓ := ‖N -ᵥ M‖ with hℓdef
  set e₁ : V := (1 / ℓ) • (N -ᵥ M) with he₁
  have h1 : inner ℝ e₁ e₁ = 1 := by
    rw [he₁, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hℓdef]
    field_simp
  set O : Pt := (inner ℝ (A -ᵥ M) e₁ • e₁) +ᵥ M with hO
  have hOl : O ∈ line[ℝ, M, N] := by
    have : O = AffineMap.lineMap M N (inner ℝ (A -ᵥ M) e₁ * (1 / ℓ)) := by
      rw [hO, he₁, AffineMap.lineMap_apply, smul_smul]
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  set w : V := A -ᵥ O with hw
  have hw1 : inner ℝ w e₁ = 0 := by
    rw [hw, hO, vsub_vadd_eq_vsub_sub, inner_sub_left, real_inner_smul_left, h1]
    ring
  have hw0 : w ≠ 0 := by
    intro h
    rw [hw, vsub_eq_zero_iff_eq] at h
    rw [h] at affineIndependent_ACD
    exact affineIndependent_iff_not_collinear_set.1 affineIndependent_ACD
      (collinear_triple_of_mem_affineSpan_pair hOl hCl hDl)
  have ha : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set a := ‖w‖ with hadef
  set e₂ : V := (1 / a) • w with he₂
  have h2 : inner ℝ e₂ e₂ = 1 := by
    rw [he₂, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hadef]
    field_simp
  have h12 : inner ℝ e₁ e₂ = 0 := by
    rw [he₂, real_inner_smul_right, real_inner_comm, hw1, mul_zero]
  have hd2 := dist_sq_coords (O := O) h1 h2 h12
  have hin := inner_vsub_coords (O := O) h1 h2 h12
  -- The coordinates of `A`.
  have xA : co O e₁ A = 0 := hw1
  have yA : co O e₂ A = a := by
    change inner ℝ w e₂ = a
    rw [he₂, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hadef]
    field_simp
  -- Points of the line `MN` have second coordinate `0`.
  have hline : ∀ X ∈ line[ℝ, M, N], co O e₂ X = 0 := by
    intro X hX
    have h := AffineSubspace.vsub_mem_direction hX hOl
    rw [direction_affineSpan, mem_vectorSpan_pair] at h
    obtain ⟨r, hr⟩ := h
    have hMN : M -ᵥ N = (-ℓ) • e₁ := by
      rw [he₁, smul_smul, ← neg_vsub_eq_vsub_rev N M]
      field_simp
      simp
    rw [co, ← hr, hMN, smul_smul, real_inner_smul_left, h12, mul_zero]
  have yM := hline M (left_mem_affineSpan_pair ℝ M N)
  have yN := hline N (right_mem_affineSpan_pair ℝ M N)
  have yC := hline C hCl
  have yD := hline D hDl
  have hmn : co O e₁ M < co O e₁ N := by
    have : co O e₁ N - co O e₁ M = ℓ := by
      rw [co_sub, he₁, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hℓdef]
      field_simp
    linarith
  -- The order of the points on the line `MN`.
  have hcm : co O e₁ C < co O e₁ M := by
    obtain ⟨⟨k, ⟨hk0, hk1⟩, hk⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hCMN
    have h := co_lineMap O e₁ C N k
    rw [hk] at h
    have e : co O e₁ N - co O e₁ M = (1 - k) * (co O e₁ N - co O e₁ C) := by rw [h]; ring
    have h3 : 0 < co O e₁ N - co O e₁ C :=
      (mul_pos_iff_of_pos_left (sub_pos.2 hk1)).1 (e ▸ sub_pos.2 hmn)
    have h4 := mul_pos hk0 h3
    linarith
  have hnd : co O e₁ N < co O e₁ D := by
    obtain ⟨⟨k, ⟨hk0, hk1⟩, hk⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 hMND
    have h := co_lineMap O e₁ M D k
    rw [hk] at h
    have e : co O e₁ N - co O e₁ M = k * (co O e₁ D - co O e₁ M) := by rw [h]; ring
    have h3 : 0 < co O e₁ D - co O e₁ M :=
      (mul_pos_iff_of_pos_left hk0).1 (e ▸ sub_pos.2 hmn)
    have h4 := mul_pos (sub_pos.2 hk1) h3
    have e' : co O e₁ D - co O e₁ N = (1 - k) * (co O e₁ D - co O e₁ M) := by rw [h]; ring
    linarith
  -- The distance conditions.
  have hC := congrArg (· ^ 2) hCΩ
  have hD := congrArg (· ^ 2) hDΓ
  have hB1 := congrArg (· ^ 2) hBΩ
  have hB2 := congrArg (· ^ 2) hBΓ
  have hE := congrArg (· ^ 2) hEΩ
  have hF := congrArg (· ^ 2) hFΓ
  have hR : dist A M ^ 2 < dist A N ^ 2 := pow_lt_pow_left₀ hrR dist_nonneg two_ne_zero
  simp only [hd2, xA, yA, yM, yN, yC, yD] at hC hD hB1 hB2 hE hF hR
  -- The coordinates of `B`.
  have xB : co O e₁ B = 0 := by
    have h : co O e₁ B * (co O e₁ N - co O e₁ M) = 0 := by linear_combination (hB1 - hB2) / 2
    exact (mul_eq_zero.1 h).resolve_right (sub_pos.2 hmn).ne'
  have yB : co O e₂ B = -a := by
    rw [xB] at hB1
    have h : (co O e₂ B - a) * (co O e₂ B + a) = 0 := by linear_combination hB1
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (eq_of_coords h1 h2 h12 (xB.trans xA.symm) (by rw [yA]; linarith)).symm A_ne_B
    · linarith
  -- The coordinates of `P`.
  have hPA := (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).dist_circumcenter_eq_circumradius 0
  have hPC := (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).dist_circumcenter_eq_circumradius 1
  have hPD := (⟨_, affineIndependent_ACD⟩ : Triangle ℝ Pt).dist_circumcenter_eq_circumradius 2
  rw [← P_eq_circumcenter] at hPA hPC hPD
  have hP1 : dist A P ^ 2 = dist C P ^ 2 := congrArg (· ^ 2) (hPA.trans hPC.symm)
  have hP2 : dist A P ^ 2 = dist D P ^ 2 := congrArg (· ^ 2) (hPA.trans hPD.symm)
  simp only [hd2, xA, yA, yC, yD] at hP1 hP2
  have hp2 : co O e₂ P ≠ 0 := by
    intro h
    have hP : P = AffineMap.lineMap M N
        ((co O e₁ P - co O e₁ M) / (co O e₁ N - co O e₁ M)) := by
      refine eq_of_coords (O := O) h1 h2 h12 ?_ ?_
      · rw [co_lineMap, div_mul_cancel₀ _ (sub_pos.2 hmn).ne']
        ring
      · rw [co_lineMap, h, yM, yN]
        ring
    refine affineIndependent_iff_not_collinear_set.1 affineIndependent_PMN
      (collinear_insert_of_mem_affineSpan_pair ?_)
    rw [hP]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  -- The coordinates of `E` and `F`.
  have xE : co O e₁ E = s * co O e₁ P := by rw [← hs, co_lineMap, xA]; ring
  have yE : co O e₂ E = a + s * (co O e₂ P - a) := by rw [← hs, co_lineMap, yA]
  have xF : co O e₁ F = t * co O e₁ P := by rw [← ht, co_lineMap, xA]; ring
  have yF : co O e₂ F = a + t * (co O e₂ P - a) := by rw [← ht, co_lineMap, yA]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact E_ne_A (by rw [← hs, AffineMap.lineMap_apply_zero])
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact F_ne_A (by rw [← ht, AffineMap.lineMap_apply_zero])
  rw [xE, yE] at hE
  rw [xF, yF] at hF
  -- The coordinates of `H`.
  have hH1 : inner ℝ (H -ᵥ P) (M -ᵥ N) = 0 := by
    rw [H_eq_orthocenter]
    exact inner_of_mem_altitude (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt) (i := 0) (j := 1)
      (k := 2) (by decide) (by decide) (Triangle.orthocenter_mem_altitude _)
  have hH2 : inner ℝ (H -ᵥ M) (P -ᵥ N) = 0 := by
    rw [H_eq_orthocenter]
    exact inner_of_mem_altitude (⟨_, affineIndependent_PMN⟩ : Triangle ℝ Pt) (i := 1) (j := 0)
      (k := 2) (by decide) (by decide) (Triangle.orthocenter_mem_altitude _)
  rw [hin] at hH1 hH2
  rw [yM, yN] at hH1 hH2
  -- Apply the computation.
  obtain ⟨q1, q2, τ, e1, e2, e3, e4, e5⟩ := aux (a := a) (m := co O e₁ M) (n := co O e₁ N)
    (c := co O e₁ C) (d := co O e₁ D) (p1 := co O e₁ P) (p2 := co O e₂ P) (s := s) (t := t)
    (h1 := co O e₁ H) (h2 := co O e₂ H) ha hmn (by linarith) hcm hnd (by linarith) (by linarith)
    (by linarith) (by linarith) hp2 hs0 (by linarith) ht0 (by linarith) (by linarith)
    (by linarith)
  set Q : Pt := (q1 • e₁ + q2 • e₂) +ᵥ O with hQ
  have hOO : ∀ e : V, co O e O = 0 := fun e ↦ by rw [co, vsub_self, inner_zero_left]
  have xQ : co O e₁ Q = q1 := by
    rw [hQ, co_vadd, hOO, inner_add_left, real_inner_smul_left e₁ e₁ q1,
      real_inner_smul_left e₂ e₁ q2, h1, real_inner_comm e₁ e₂, h12]
    ring
  have yQ : co O e₂ Q = q2 := by
    rw [hQ, co_vadd, hOO, inner_add_left, real_inner_smul_left e₁ e₂ q1,
      real_inner_smul_left e₂ e₂ q2, h2, h12]
    ring
  set T : Pt := (τ • (P -ᵥ A)) +ᵥ H with hT
  have xT : co O e₁ T = co O e₁ H + τ * co O e₁ P := by
    rw [hT, co_vadd, real_inner_smul_left, ← co_sub, xA]
    ring
  have yT : co O e₂ T = co O e₂ H + τ * (co O e₂ P - a) := by
    rw [hT, co_vadd, real_inner_smul_left, ← co_sub, yA]
    ring
  -- The points `B`, `E`, `F` are not collinear.
  have hBEF : AffineIndependent ℝ ![B, E, F] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    rw [collinear_iff_of_mem (p₀ := B) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rE, hrE⟩ := hv E (by simp)
    obtain ⟨rF, hrF⟩ := hv F (by simp)
    have hxE := xE
    have hyE := yE
    have hxF := xF
    have hyF := yF
    rw [hrE, co_vadd, real_inner_smul_left] at hxE hyE
    rw [hrF, co_vadd, real_inner_smul_left] at hxF hyF
    rw [xB] at hxE hxF
    rw [yB] at hyE hyF
    apply e5
    linear_combination (-(a + t * (co O e₂ P - a) + a)) * hxE - (rE * inner ℝ v e₁) * hyF +
      (t * co O e₁ P) * hyE + (rE * inner ℝ v e₂) * hxF
  -- `Q` is the circumcentre of `BEF`.
  have hQE : dist E Q = dist B Q := by
    apply dist_eq_of_sq
    rw [hd2, hd2, xE, yE, xB, yB, xQ, yQ]
    linear_combination -e1
  have hQF : dist F Q = dist B Q := by
    apply dist_eq_of_sq
    rw [hd2, hd2, xF, yF, xB, yB, xQ, yQ]
    linear_combination -e2
  have hQT : dist T Q = dist B Q := by
    apply dist_eq_of_sq
    rw [hd2, hd2, xT, yT, xB, yB, xQ, yQ]
    linear_combination -e3
  have hQc : Q = (⟨_, hBEF⟩ : Triangle ℝ Pt).circumcenter := by
    refine Affine.Simplex.eq_circumcenter_of_dist_eq _ ?_ (r := dist B Q) ?_
    · rw [hBEF.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hV])]
      exact AffineSubspace.mem_top ℝ V Q
    · intro i
      fin_cases i
      · rfl
      · exact hQE
      · exact hQF
  have hdir : ∀ X : Pt, X -ᵥ H ∈ line[ℝ, A, P].direction → ∃ r : ℝ, X -ᵥ T = r • (P -ᵥ A) := by
    intro X hX
    rw [direction_affineSpan, mem_vectorSpan_pair] at hX
    obtain ⟨r, hr⟩ := hX
    refine ⟨-r - τ, ?_⟩
    rw [hT, vsub_vadd_eq_vsub_sub, ← hr, ← neg_vsub_eq_vsub_rev P A, sub_smul, neg_smul,
      smul_neg]
  refine ⟨hBEF, T, ?_, ?_, ?_⟩
  · rw [EuclideanGeometry.mem_sphere, Affine.Simplex.circumsphere_center,
      Affine.Simplex.circumsphere_radius, ← hQc,
      ← (⟨_, hBEF⟩ : Triangle ℝ Pt).dist_circumcenter_eq_circumradius 0, ← hQc]
    exact hQT
  · rw [AffineSubspace.mem_mk', hT, vadd_vsub]
    exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
      (right_mem_affineSpan_pair ℝ A P) (left_mem_affineSpan_pair ℝ A P))
  · intro X hX
    rw [AffineSubspace.mem_mk'] at hX
    obtain ⟨r, hr⟩ := hdir X hX
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left,
      Affine.Simplex.circumsphere_center, ← hQc, hr, real_inner_smul_left, hin, xA, yA, xT, yT,
      xQ, yQ]
    linear_combination r * e4

end Imo2025P2
