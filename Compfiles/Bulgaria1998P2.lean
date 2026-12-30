/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Geometry.Euclidean.Triangle

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# Bulgarian Mathematical Olympiad 1998, Problem 2

A convex quadrilateral ABCD has AD = CD and ∠DAB = ∠ABC < 90°.
The line through D and the midpoint of BC intersects line AB
in point E. Prove that ∠BEC = ∠DAC. (Note: The problem is valid
without the assumption ∠ABC < 90°.)
-/

namespace Bulgaria1998P2

open EuclideanGeometry

snip begin

/-
Proof idea.  Write `u = B - A` and use the direction of `u` as the horizontal
axis.  Up to a common scaling, `A = (0, 0)`, `B = (e, 0)` and `D = (X, Y)`.
Since `∠ DAB = ∠ ABC` and `C`, `D` are on the same side of `AB`, we have
`C = (e - ρ X, ρ Y)`, where `ρ = BC / AD > 0`.  Convexity gives `2 X < e` and
`2 ρ X < e`.  Intersecting `DM` with `AB` gives `E = (L, 0)` with
`(2 - ρ) L = 2 (e - ρ X)`, and `AD = CD` then shows both that `E` lies beyond
`B` and that the angles `∠ BEC` and `∠ DAC` have the same tangent.
-/

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The scalar product in coordinates. -/
def dt (x y : Pt) : ℝ := x 0 * y 0 + x 1 * y 1

/-- The signed area of the parallelogram spanned by two vectors. -/
def cr (x y : Pt) : ℝ := x 0 * y 1 - x 1 * y 0

lemma inner_eq_dt (x y : Pt) : inner ℝ x y = dt x y := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, dt, RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_eq_dt (x : Pt) : ‖x‖ ^ 2 = dt x x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dt]

lemma lagrange (x y : Pt) : dt x x * dt y y = dt x y ^ 2 + cr x y ^ 2 := by
  unfold dt cr; ring

/-- Two acute angles with the same tangent (up to sign) are equal. -/
lemma angle_eq_of_tan {x y x' y' : Pt} (h : 0 < dt x y) (h' : 0 < dt x' y')
    (hc : (cr x y * dt x' y') ^ 2 = (cr x' y' * dt x y) ^ 2) :
    InnerProductGeometry.angle x y = InnerProductGeometry.angle x' y' := by
  have pos : ∀ {a b : Pt}, 0 < dt a b → 0 < ‖a‖ * ‖b‖ := by
    intro a b hab
    rw [← inner_eq_dt] at hab
    exact hab.trans_le (real_inner_le_norm a b)
  have hp := pos h
  have hp' := pos h'
  have n1 : (‖x‖ * ‖y‖) ^ 2 = dt x y ^ 2 + cr x y ^ 2 := by
    rw [mul_pow, norm_sq_eq_dt, norm_sq_eq_dt, lagrange]
  have n2 : (‖x'‖ * ‖y'‖) ^ 2 = dt x' y' ^ 2 + cr x' y' ^ 2 := by
    rw [mul_pow, norm_sq_eq_dt, norm_sq_eq_dt, lagrange]
  unfold InnerProductGeometry.angle
  rw [inner_eq_dt, inner_eq_dt]
  congr 1
  rw [div_eq_div_iff hp.ne' hp'.ne']
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  linear_combination dt x y ^ 2 * n2 - dt x' y' ^ 2 * n1 - hc

lemma cr_eq_zero_of_collinear {P Q R : Pt} (h : Collinear ℝ {P, Q, R}) :
    cr (Q - P) (R - P) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := P) (by simp)).mp h
  obtain ⟨a, ha⟩ := hv Q (by simp)
  obtain ⟨b, hb⟩ := hv R (by simp)
  subst ha hb
  simp [cr]
  ring

lemma collinear_of_cr_eq_zero {P Q R : Pt} (h : cr (Q - P) (R - P) = 0) :
    Collinear ℝ {P, Q, R} := by
  by_cases hPQ : Q = P
  · subst hPQ; simpa using collinear_pair ℝ Q R
  have he : dt (Q - P) (Q - P) ≠ 0 := by
    rw [← norm_sq_eq_dt]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPQ))
  refine (collinear_iff_of_mem (p₀ := P) (by simp)).mpr ⟨Q - P, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨dt (Q - P) (p - P) / dt (Q - P) (Q - P), ?_⟩
    have h0 : p 0 - P 0 = dt (Q - P) (p - P) / dt (Q - P) (Q - P) * (Q 0 - P 0) := by
      rw [div_mul_eq_mul_div, eq_div_iff he]
      simp only [dt, cr, PiLp.sub_apply] at h ⊢
      linear_combination -(Q 1 - P 1) * h
    have h1 : p 1 - P 1 = dt (Q - P) (p - P) / dt (Q - P) (Q - P) * (Q 1 - P 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff he]
      simp only [dt, cr, PiLp.sub_apply] at h ⊢
      linear_combination (Q 0 - P 0) * h
    ext i
    fin_cases i
    · simpa using sub_eq_iff_eq_add.mp h0
    · simpa using sub_eq_iff_eq_add.mp h1

/-- The algebraic heart of the proof, in the coordinates described above. -/
lemma core {e X Y ρ L : ℝ} (hY : Y ≠ 0) (hρ : 0 < ρ)
    (h1 : X ^ 2 + Y ^ 2 = (e - ρ * X - X) ^ 2 + (ρ * Y - Y) ^ 2)
    (c1 : 2 * X < e) (c2 : 2 * ρ * X < e) (he : 0 < e)
    (hL : (2 - ρ) * L = 2 * (e - ρ * X)) :
    0 < X * (e - ρ * X) + Y * (ρ * Y) ∧ 0 < (e - L) * (e - ρ * X - L) ∧
    ρ * (X * (e - ρ * X) + Y * (ρ * Y)) = (e - ρ * X - L) * (2 * ρ * X - e) := by
  have hY2 : 0 < Y ^ 2 := by positivity
  -- the foot of `C` has positive coordinate
  have hC : 0 < e - ρ * X := by nlinarith
  -- `AD = CD` says that `|AC|² = 2 AD ⬝ AC`
  have hS : (e - ρ * X) ^ 2 + (ρ * Y) ^ 2 = 2 * (X * (e - ρ * X) + Y * (ρ * Y)) := by
    linear_combination -h1
  have hdot : 0 < X * (e - ρ * X) + Y * (ρ * Y) := by nlinarith [sq_nonneg (ρ * Y), pow_pos hC 2]
  have key : (2 - ρ) * (X * (e - ρ * X) + Y * (ρ * Y)) = (e - ρ * X) * (e - 2 * ρ * X) := by
    linear_combination -hS
  have h2 : 0 < 2 - ρ := by
    have : 0 < (e - ρ * X) * (e - 2 * ρ * X) := mul_pos hC (by linarith)
    rw [← key] at this
    exact (mul_pos_iff_of_pos_right hdot).mp this
  have hLe : 0 < L - e := by
    have : 0 < (2 - ρ) * (L - e) := by
      have : (2 - ρ) * (L - e) = ρ * (e - 2 * X) := by linear_combination hL
      rw [this]; exact mul_pos hρ (by linarith)
    exact (mul_pos_iff_of_pos_left h2).mp this
  have hLC : 0 < L - (e - ρ * X) := by
    have : 0 < (2 - ρ) * (L - (e - ρ * X)) := by
      have : (2 - ρ) * (L - (e - ρ * X)) = ρ * (e - ρ * X) := by linear_combination hL
      rw [this]; exact mul_pos hρ hC
    exact (mul_pos_iff_of_pos_left h2).mp this
  refine ⟨hdot, by nlinarith [mul_pos hLe hLC], ?_⟩
  apply mul_left_cancel₀ h2.ne'
  linear_combination ρ * key + (2 * ρ * X - e) * hL

snip end

problem bulgaria1998_p2
    (A B C D E M : EuclideanSpace ℝ (Fin 2))
    -- ABCD is a nondegenerate convex quadrilateral: its diagonals AC and BD
    -- cross at a point strictly inside both of them.
    (hABC : ¬ Collinear ℝ {A, B, C})
    (hConvex : ∃ Q, Sbtw ℝ A Q C ∧ Sbtw ℝ B Q D)
    (H1 : dist D A = dist D C)
    (H2 : ∠ D A B = ∠ A B C)
    (H3 : M = midpoint ℝ B C)
    (hEAB : Collinear ℝ {A, B, E})
    (hEDM : Collinear ℝ {D, M, E}) :
    ∠ B E C = ∠ D A C := by
  subst H3
  obtain ⟨Q, ⟨⟨t, ⟨ht0, ht1⟩, htQ⟩, hQA, hQC⟩, ⟨⟨k, ⟨hk0, hk1⟩, hkQ⟩, hQB, hQD⟩⟩ := hConvex
  have hAB : B ≠ A := by
    rintro rfl; exact hABC (by simpa using collinear_pair ℝ B C)
  -- the parameters of the crossing point `Q` are strictly between `0` and `1`
  replace ht0 : 0 < t := lt_of_le_of_ne ht0 (by rintro rfl; exact hQA (by simp [← htQ]))
  replace ht1 : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; exact hQC (by simp [← htQ]))
  replace hk0 : 0 < k := lt_of_le_of_ne hk0 (by rintro rfl; exact hQB (by simp [← hkQ]))
  replace hk1 : k < 1 := lt_of_le_of_ne hk1 (by rintro rfl; exact hQD (by simp [← hkQ]))
  have hQ := htQ.trans hkQ.symm
  have q0 : t * (C 0 - A 0) + A 0 = k * (D 0 - B 0) + B 0 := by
    simpa [AffineMap.lineMap_apply] using congrArg (fun P : Pt => P 0) hQ
  have q1 : t * (C 1 - A 1) + A 1 = k * (D 1 - B 1) + B 1 := by
    simpa [AffineMap.lineMap_apply] using congrArg (fun P : Pt => P 1) hQ
  have hcrC : cr (B - A) (C - B) ≠ 0 := by
    intro h
    refine hABC (collinear_of_cr_eq_zero ?_)
    rw [← h]; simp [cr]; ring
  -- coordinates with respect to the direction of `AB`
  obtain ⟨e, he⟩ : ∃ e, e = dt (B - A) (B - A) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = dt (B - A) (D - A) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cr (B - A) (D - A) := ⟨_, rfl⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = dt (B - A) (C - B) := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = cr (B - A) (C - B) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = dt (B - A) (E - A) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he, ← norm_sq_eq_dt]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB)) 2
  rw [← hY'] at hcrC
  -- the two diagonals cross
  have qy : t * Y' = k * Y := by
    rw [hY, hY']; simp only [cr, PiLp.sub_apply]
    linear_combination (B 0 - A 0) * q1 - (B 1 - A 1) * q0
  have qx : t * (e + X') = e + k * (X - e) := by
    rw [hX, hX', he]; simp only [dt, PiLp.sub_apply]
    linear_combination (B 0 - A 0) * q0 + (B 1 - A 1) * q1
  have hY0 : Y ≠ 0 := by
    rintro h
    rw [h, mul_zero] at qy
    exact hcrC ((mul_eq_zero.mp qy).resolve_left ht0.ne')
  have hDA : D - A ≠ 0 := by
    intro h; apply hY0; rw [hY, h]; simp [cr]
  have hCB : C - B ≠ 0 := by
    intro h; apply hcrC; rw [hY', h]; simp [cr]
  have hd : 0 < ‖D - A‖ := norm_pos_iff.mpr hDA
  have hc : 0 < ‖C - B‖ := norm_pos_iff.mpr hCB
  have hu : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖C - B‖ / ‖D - A‖ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hcd : ‖C - B‖ = ρ * ‖D - A‖ := by rw [hρ]; field_simp
  -- the equality of angles at `A` and `B`
  have hXρ : X' = -(ρ * X) := by
    have h := congrArg Real.cos H2
    simp only [EuclideanGeometry.angle, vsub_eq_sub, InnerProductGeometry.cos_angle,
      inner_eq_dt] at h
    rw [norm_sub_rev A B, hcd, div_eq_div_iff (by positivity) (by positivity)] at h
    have h3 : dt (D - A) (B - A) = X := by rw [hX]; simp only [dt]; ring
    have h4 : dt (A - B) (C - B) = -X' := by
      rw [hX']; simp only [dt, PiLp.sub_apply]; ring
    rw [h3, h4] at h
    have h5 : ‖D - A‖ * ‖B - A‖ ≠ 0 := by positivity
    apply mul_right_cancel₀ h5
    linear_combination h
  have hD2 : e * ‖D - A‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [norm_sq_eq_dt, he, hX, hY, lagrange]
  have hC2 : e * ‖C - B‖ ^ 2 = X' ^ 2 + Y' ^ 2 := by
    rw [norm_sq_eq_dt, he, hX', hY', lagrange]
  have hYρ : Y' = ρ * Y := by
    have hsq : Y' ^ 2 = (ρ * Y) ^ 2 := by
      rw [hcd, hXρ] at hC2
      linear_combination -hC2 + ρ ^ 2 * hD2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      rw [h] at qy
      have : (t * ρ + k) * Y = 0 := by linear_combination -qy
      rcases mul_eq_zero.mp this with h | h
      · have : 0 < t * ρ + k := by positivity
        exact this.ne' h
      · exact hY0 h
  subst hXρ hYρ
  have hk : k = t * ρ := by
    apply mul_right_cancel₀ hY0
    linear_combination -qy
  -- convexity
  have c1 : 2 * X < e := by
    have : k * (2 * X) < k * e := by
      have h : k * (2 * X) = (t + k - 1) * e := by
        linear_combination -qx + X * hk
      rw [h]; exact mul_lt_mul_of_pos_right (by linarith) he0
    exact lt_of_mul_lt_mul_left this hk0.le
  have c2 : 2 * ρ * X < e := by
    have : t * (2 * ρ * X) < t * e := by
      have h : t * (2 * ρ * X) = (t + k - 1) * e := by
        linear_combination -qx - X * hk
      rw [h]; exact mul_lt_mul_of_pos_right (by linarith) he0
    exact lt_of_mul_lt_mul_left this ht0.le
  -- `AD = CD`
  have h1 : X ^ 2 + Y ^ 2 = (e - ρ * X - X) ^ 2 + (ρ * Y - Y) ^ 2 := by
    rw [dist_comm D A, dist_comm D C, dist_eq_norm, dist_eq_norm] at H1
    have h := congrArg (fun z => e * z ^ 2) H1
    simp only [norm_sq_eq_dt] at h
    have a1 : e * dt (A - D) (A - D) = X ^ 2 + Y ^ 2 := by
      rw [he, hX, hY]; simp only [dt, cr, PiLp.sub_apply]; ring
    have a2 : e * dt (C - D) (C - D) = (e + -(ρ * X) - X) ^ 2 + (ρ * Y - Y) ^ 2 := by
      rw [hX', hY', he, hX, hY]; simp only [dt, cr, PiLp.sub_apply]; ring
    rw [a1, a2] at h
    linear_combination h
  -- the point `E`
  have hE0 : cr (B - A) (E - A) = 0 := cr_eq_zero_of_collinear hEAB
  have hL' : (2 - ρ) * L = 2 * (e - ρ * X) := by
    have h := cr_eq_zero_of_collinear hEDM
    have m0 : (midpoint ℝ B C) 0 = (B 0 + C 0) / 2 := by
      simp [midpoint_eq_smul_add]; ring
    have m1 : (midpoint ℝ B C) 1 = (B 1 + C 1) / 2 := by
      simp [midpoint_eq_smul_add]; ring
    have h6 : (e - ρ * X / 2 - X) * (0 - Y) - (ρ * Y / 2 - Y) * (L - X) = 0 := by
      have a3 : e * cr (midpoint ℝ B C - D) (E - D) =
          (e + -(ρ * X) / 2 - X) * (cr (B - A) (E - A) - Y) - (ρ * Y / 2 - Y) * (L - X) := by
        rw [hX', hY', he, hX, hY, hL]; simp only [dt, cr, PiLp.sub_apply, m0, m1]; ring
      rw [h, hE0] at a3
      linear_combination -a3
    apply mul_right_cancel₀ hY0
    linear_combination 2 * h6
  obtain ⟨g1, g2, g3⟩ := core hY0 hρ0 h1 c1 c2 he0 hL'
  -- translate back
  have b1 : e * dt (B - E) (C - E) = (e - L) * (e - ρ * X - L) := by
    have : e * dt (B - E) (C - E) = (e - L) * (e + -(ρ * X) - L)
        - cr (B - A) (E - A) * (ρ * Y - cr (B - A) (E - A)) := by
      rw [hX', hY', he, hL]; simp only [dt, cr, PiLp.sub_apply]; ring
    rw [this, hE0]; ring
  have b2 : e * cr (B - E) (C - E) = (e - L) * (ρ * Y) := by
    have : e * cr (B - E) (C - E) = (e - L) * (ρ * Y - cr (B - A) (E - A))
        + cr (B - A) (E - A) * (e + -(ρ * X) - L) := by
      rw [hX', hY', he, hL]; simp only [dt, cr, PiLp.sub_apply]; ring
    rw [this, hE0]; ring
  have b3 : e * dt (D - A) (C - A) = X * (e - ρ * X) + Y * (ρ * Y) := by
    have : e * dt (D - A) (C - A) = X * (e + -(ρ * X)) + Y * (ρ * Y) := by
      rw [hX', hY', he, hX, hY]; simp only [dt, cr, PiLp.sub_apply]; ring
    rw [this]; ring
  have b4 : e * cr (D - A) (C - A) = Y * (2 * ρ * X - e) := by
    have : e * cr (D - A) (C - A) = X * (ρ * Y) - Y * (e + -(ρ * X)) := by
      rw [hX', hY', he, hX, hY]; simp only [dt, cr, PiLp.sub_apply]; ring
    rw [this]; ring
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  refine angle_eq_of_tan ?_ ?_ ?_
  · exact (mul_pos_iff_of_pos_left he0).mp (b1 ▸ g2)
  · exact (mul_pos_iff_of_pos_left he0).mp (b3 ▸ g1)
  · congr 1
    apply mul_left_cancel₀ (pow_ne_zero 2 he0.ne')
    calc e ^ 2 * (cr (B - E) (C - E) * dt (D - A) (C - A))
        = (e * cr (B - E) (C - E)) * (e * dt (D - A) (C - A)) := by ring
      _ = (e * cr (D - A) (C - A)) * (e * dt (B - E) (C - E)) := by
          rw [b1, b2, b3, b4]
          linear_combination (e - L) * Y * g3
      _ = e ^ 2 * (cr (D - A) (C - A) * dt (B - E) (C - E)) := by ring

end Bulgaria1998P2
