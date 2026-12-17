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
# International Mathematical Olympiad 1993, Problem 4

For three points P, Q, R in the plane, we define m(PQR) as the minimum
length of the three altitudes of triangle PQR. (If the points are collinear,
we set m(PQR) = 0.)

Prove that for points A, B, C, X in the plane,

    m(ABC) ≤ m(ABX) + m(AXC) + m(XBC).
-/

namespace Imo1993P4

open scoped Affine

abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The distance from `P` to the line through `Q` and `R`. -/
noncomputable def altitude (P Q R : Pt) : ℝ :=
  Metric.infDist P (line[ℝ, Q, R] : Set Pt)

/-- The minimum of the three altitudes of triangle `PQR`. Note that this
is zero whenever `P`, `Q`, `R` are collinear, even if they are not distinct. -/
noncomputable def m (P Q R : Pt) : ℝ :=
  min (altitude P Q R) (min (altitude Q R P) (altitude R P Q))

snip begin

/-
# Solution

Let `S P Q R` be twice the area of triangle `PQR`. The altitude from `P` is
`S P Q R / dist Q R`, so `m(PQR) = S P Q R / ℓ`, where `ℓ` is the longest side.

Let `L` be the longest side of `ABC`. We always have
`S A B C ≤ S A B X + S A X C + S X B C`.

If `XA, XB, XC ≤ L`, then every side of the three small triangles is at most `L`, so
`m(ABC) = S A B C / L ≤ S A B X / L + S A X C / L + S X B C / L`
        `≤ m(ABX) + m(AXC) + m(XBC)`.

Otherwise, we may assume that `XA` is the largest of `XA, XB, XC`, and `XA > L`.
Then `XA` is the longest side of both `ABX` and `AXC`, so
`m(ABX) = S A B X / XA` and `m(AXC) = S A X C / XA`. Writing `u = X - A`,
`b = B - A`, `c = C - A`, the identity
`(b × c) |u|² = (b · u) (u × c) + (c · u) (b × u)`
together with `|b · u|, |c · u| ≤ L |u|` gives
`S A B C * XA ≤ L * (S A B X + S A X C)`, so `m(ABC) ≤ m(ABX) + m(AXC)`.
-/

/-- Twice the area of triangle `PQR`. -/
noncomputable def S (P Q R : Pt) : ℝ :=
  |(Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)|

lemma S_cyc (P Q R : Pt) : S P Q R = S Q R P := by
  unfold S; congr 1; ring

lemma S_nonneg (P Q R : Pt) : 0 ≤ S P Q R := abs_nonneg _

lemma dist_sq (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

lemma abs_cross_le (a b c d x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx2 : x ^ 2 = a ^ 2 + b ^ 2) (hy2 : y ^ 2 = c ^ 2 + d ^ 2) :
    |a * d - b * c| ≤ x * y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [mul_pow, hx2, hy2]
  nlinarith [sq_nonneg (a * c + b * d)]

lemma abs_dot_le (a b c d x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx2 : x ^ 2 = a ^ 2 + b ^ 2) (hy2 : y ^ 2 = c ^ 2 + d ^ 2) :
    |a * c + b * d| ≤ x * y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [mul_pow, hx2, hy2]
  nlinarith [sq_nonneg (a * d - b * c)]

lemma altitude_nonneg (P Q R : Pt) : 0 ≤ altitude P Q R := Metric.infDist_nonneg

lemma altitude_mul (P Q R : Pt) (h : Q ≠ R) :
    altitude P Q R * dist Q R = S P Q R := by
  have hd : 0 < dist Q R := dist_pos.mpr h
  have hD : (Q 0 - R 0) ^ 2 + (Q 1 - R 1) ^ 2 ≠ 0 := by
    rw [← dist_sq]; positivity
  apply le_antisymm
  · let t : ℝ := ((P 0 - Q 0) * (R 0 - Q 0) + (P 1 - Q 1) * (R 1 - Q 1)) /
      ((Q 0 - R 0) ^ 2 + (Q 1 - R 1) ^ 2)
    let Y : Pt := AffineMap.lineMap Q R t
    have hY : Y ∈ line[ℝ, Q, R] := AffineMap.lineMap_mem_affineSpan_pair t Q R
    have h1 : altitude P Q R ≤ dist P Y := Metric.infDist_le_dist_of_mem hY
    have h2 : dist P Y * dist Q R = S P Q R := by
      rw [S, ← abs_of_nonneg (mul_nonneg dist_nonneg dist_nonneg),
        ← sq_eq_sq_iff_abs_eq_abs, mul_pow, dist_sq, dist_sq]
      simp only [Y, t, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
    calc _ ≤ dist P Y * dist Q R := by gcongr
      _ = _ := h2
  · rw [← div_le_iff₀ hd]
    apply (Metric.le_infDist ⟨Q, left_mem_affineSpan_pair ℝ Q R⟩).mpr
    intro Y hY
    rw [div_le_iff₀ hd]
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
    have h3 := abs_cross_le
      (AffineMap.lineMap Q R t 0 - P 0) (AffineMap.lineMap Q R t 1 - P 1)
      (R 0 - Q 0) (R 1 - Q 1) (dist P (AffineMap.lineMap Q R t)) (dist Q R)
      dist_nonneg dist_nonneg (by rw [dist_sq]; ring) (by rw [dist_sq]; ring)
    convert h3 using 1
    simp only [S, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    congr 1
    ring

lemma m_cyc (P Q R : Pt) : m P Q R = m Q R P := by
  unfold m; rw [min_comm, min_assoc]

lemma m_nonneg (P Q R : Pt) : 0 ≤ m P Q R :=
  le_min (altitude_nonneg _ _ _) (le_min (altitude_nonneg _ _ _) (altitude_nonneg _ _ _))

lemma m_upper (P Q R : Pt) (h : Q ≠ R) : m P Q R ≤ S P Q R / dist Q R := by
  rw [le_div_iff₀ (dist_pos.mpr h), ← altitude_mul P Q R h]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg

lemma altitude_lower (P Q R : Pt) (L : ℝ) (hL : 0 < L) (h : dist Q R ≤ L) :
    S P Q R / L ≤ altitude P Q R := by
  rw [div_le_iff₀ hL]
  obtain rfl | hQR := eq_or_ne Q R
  · have : S P Q Q = 0 := by unfold S; rw [abs_eq_zero]; ring
    rw [this]
    exact mul_nonneg (altitude_nonneg _ _ _) hL.le
  · rw [← altitude_mul P Q R hQR]
    exact mul_le_mul_of_nonneg_left h (altitude_nonneg _ _ _)

lemma m_lower (P Q R : Pt) (L : ℝ) (hL : 0 < L)
    (h1 : dist Q R ≤ L) (h2 : dist R P ≤ L) (h3 : dist P Q ≤ L) :
    S P Q R / L ≤ m P Q R := by
  refine le_min (altitude_lower P Q R L hL h1) (le_min ?_ ?_)
  · rw [S_cyc]; exact altitude_lower Q R P L hL h2
  · rw [S_cyc, S_cyc]; exact altitude_lower R P Q L hL h3

lemma S_le (A B C X : Pt) : S A B C ≤ S A B X + S A X C + S X B C := by
  unfold S
  have h : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) =
      ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) +
      ((X 0 - A 0) * (C 1 - A 1) - (X 1 - A 1) * (C 0 - A 0)) +
      ((B 0 - X 0) * (C 1 - X 1) - (B 1 - X 1) * (C 0 - X 0)) := by ring
  rw [h]
  exact abs_add_three _ _ _

/-- The case where `X` is far away, and `A` is the vertex furthest from `X`. -/
lemma far (A B C X : Pt) (L : ℝ) (hL : 0 < L)
    (hAB : dist A B ≤ L) (hCA : dist C A ≤ L)
    (hup : m A B C ≤ S A B C / L) (hd : L < dist X A)
    (hB : dist X B ≤ dist X A) (hC : dist X C ≤ dist X A) :
    m A B C ≤ m A B X + m A X C := by
  have hd0 : 0 < dist X A := hL.trans hd
  have h1 : S A B X / dist X A ≤ m A B X :=
    m_lower A B X _ hd0 (by rwa [dist_comm]) le_rfl (hAB.trans hd.le)
  have h2 : S A X C / dist X A ≤ m A X C :=
    m_lower A X C _ hd0 hC (hCA.trans hd.le) (by rw [dist_comm])
  have hb : |(B 0 - A 0) * (X 0 - A 0) + (B 1 - A 1) * (X 1 - A 1)| ≤ L * dist X A :=
    (abs_dot_le _ _ _ _ (dist A B) (dist X A) dist_nonneg dist_nonneg
      (by rw [dist_sq]; ring) (dist_sq X A)).trans (by gcongr)
  have hc : |(C 0 - A 0) * (X 0 - A 0) + (C 1 - A 1) * (X 1 - A 1)| ≤ L * dist X A :=
    (abs_dot_le _ _ _ _ (dist C A) (dist X A) dist_nonneg dist_nonneg
      (dist_sq C A) (dist_sq X A)).trans (by gcongr)
  have h3 : S A B C * dist X A ^ 2 ≤
      L * dist X A * S A X C + L * dist X A * S A B X := by
    unfold S
    rw [← abs_of_nonneg (sq_nonneg (dist X A)), ← abs_mul, dist_sq]
    have h : ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
          ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2) =
        ((B 0 - A 0) * (X 0 - A 0) + (B 1 - A 1) * (X 1 - A 1)) *
          ((X 0 - A 0) * (C 1 - A 1) - (X 1 - A 1) * (C 0 - A 0)) +
        ((C 0 - A 0) * (X 0 - A 0) + (C 1 - A 1) * (X 1 - A 1)) *
          ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  have h4 : S A B C * dist X A ≤ (S A B X + S A X C) * L := by
    have : S A B C * dist X A * dist X A ≤ (S A B X + S A X C) * L * dist X A := by
      linarith
    exact le_of_mul_le_mul_right this hd0
  calc m A B C ≤ S A B C / L := hup
    _ ≤ (S A B X + S A X C) / dist X A := (div_le_div_iff₀ hL hd0).mpr h4
    _ = S A B X / dist X A + S A X C / dist X A := add_div _ _ _
    _ ≤ _ := add_le_add h1 h2

/-- The case where `BC` is the longest side of `ABC`. -/
lemma main (A B C X : Pt) (hAB : dist A B ≤ dist B C) (hCA : dist C A ≤ dist B C) :
    m A B C ≤ m A B X + m A X C + m X B C := by
  obtain rfl | hBC := eq_or_ne B C
  · rw [dist_self] at hAB
    obtain rfl : A = B := dist_le_zero.mp hAB
    have h0 : m A A A ≤ 0 := (min_le_left _ _).trans
      (Metric.infDist_zero_of_mem (left_mem_affineSpan_pair ℝ A A)).le
    linarith [m_nonneg A A X, m_nonneg A X A, m_nonneg X A A]
  have hL : 0 < dist B C := dist_pos.mpr hBC
  have hup := m_upper A B C hBC
  have hup2 : m B C A ≤ S B C A / dist B C := by rwa [← m_cyc A B C, ← S_cyc A B C]
  have hup3 : m C A B ≤ S C A B / dist B C := by rwa [← m_cyc B C A, ← S_cyc B C A]
  by_cases hM : dist X A ≤ dist B C ∧ dist X B ≤ dist B C ∧ dist X C ≤ dist B C
  · obtain ⟨hXA, hXB, hXC⟩ := hM
    have h1 : S A B X / dist B C ≤ m A B X :=
      m_lower A B X _ hL (by rwa [dist_comm]) hXA hAB
    have h2 : S A X C / dist B C ≤ m A X C :=
      m_lower A X C _ hL hXC hCA (by rwa [dist_comm])
    have h3 : S X B C / dist B C ≤ m X B C :=
      m_lower X B C _ hL le_rfl (by rwa [dist_comm]) hXB
    calc m A B C ≤ S A B C / dist B C := hup
      _ ≤ (S A B X + S A X C + S X B C) / dist B C := by gcongr; exact S_le A B C X
      _ = S A B X / dist B C + S A X C / dist B C + S X B C / dist B C := by ring
      _ ≤ _ := by gcongr
  · have big : ∀ d, dist X A ≤ d → dist X B ≤ d → dist X C ≤ d → dist B C < d :=
      fun d ha hb hc => lt_of_not_ge fun hd => hM ⟨ha.trans hd, hb.trans hd, hc.trans hd⟩
    have hA : dist X B ≤ dist X A → dist X C ≤ dist X A →
        m A B C ≤ m A B X + m A X C + m X B C := fun hb hc => by
      have := far A B C X _ hL hAB hCA hup (big _ le_rfl hb hc) hb hc
      linarith [m_nonneg X B C]
    have hB : dist X C ≤ dist X B → dist X A ≤ dist X B →
        m A B C ≤ m A B X + m A X C + m X B C := fun hc ha => by
      have := far B C A X _ hL le_rfl hAB hup2 (big _ ha le_rfl hc) hc ha
      linarith [m_nonneg A X C, m_cyc A B C, m_cyc A B X, m_cyc X B C]
    have hC : dist X A ≤ dist X C → dist X B ≤ dist X C →
        m A B C ≤ m A B X + m A X C + m X B C := fun ha hb => by
      have := far C A B X _ hL hCA le_rfl hup3 (big _ ha hb le_rfl) ha hb
      linarith [m_nonneg A B X, m_cyc A B C, m_cyc B C A, m_cyc A X C, m_cyc X C A,
        m_cyc X B C, m_cyc B C X]
    rcases le_total (dist X A) (dist X B) with h1 | h1
    · rcases le_total (dist X B) (dist X C) with h2 | h2
      · exact hC (h1.trans h2) h2
      · exact hB h2 h1
    · rcases le_total (dist X A) (dist X C) with h2 | h2
      · exact hC h2 (h1.trans h2)
      · exact hA h1 h2

snip end

problem imo1993_p4 (A B C X : Pt) :
    m A B C ≤ m A B X + m A X C + m X B C := by
  rcases le_total (dist A B) (dist B C) with h1 | h1
  · rcases le_total (dist C A) (dist B C) with h2 | h2
    · exact main A B C X h1 h2
    · have := main B C A X h2 (h1.trans h2)
      linarith [m_cyc A B C, m_cyc A B X, m_cyc X B C, m_cyc A X C]
  · rcases le_total (dist C A) (dist A B) with h2 | h2
    · have := main C A B X h2 h1
      linarith [m_cyc A B C, m_cyc B C A, m_cyc A X C, m_cyc X C A, m_cyc X B C,
        m_cyc B C X, m_cyc A B X, m_cyc B X A]
    · have := main B C A X (h1.trans h2) h2
      linarith [m_cyc A B C, m_cyc A B X, m_cyc X B C, m_cyc A X C]

end Imo1993P4
