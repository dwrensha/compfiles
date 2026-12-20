/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.WLOG
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1969, Problem 3

For each k from 1 to 5, determine which positive real numbers a allow a
tetrahedron with k edges of length a and the other 6 − k edges of length 1.
-/

namespace Imo1969P3

abbrev Pt := EuclideanSpace ℝ (Fin 3)

/-- The edge lengths are prescribed up to permutation, allowing a = b. -/
def HasEdges (k : ℕ) (a b : ℝ) : Prop :=
  ∃ A B C D : Pt, AffineIndependent ℝ ![A, B, C, D] ∧
    [dist A B, dist A C, dist B C, dist A D, dist B D, dist C D].Perm
      (List.replicate k a ++ List.replicate (6 - k) b)

determine condition (k : ℕ) (a : ℝ) : Prop :=
  match k with
  | 1 => a ^ 2 < 3
  | 2 => a ^ 2 < 2 + √3
  | 3 => True
  | 4 => 2 - √3 < a ^ 2
  | 5 => 1 < 3 * a ^ 2
  | _ => False

snip begin

/-- Four times the Gram determinant of the three edges from A, in terms of
the lengths AB, AC, BC, AD, BD, CD. -/
def Δ (x y z u v w : ℝ) : ℝ :=
  let p := x ^ 2 + y ^ 2 - z ^ 2
  let q := x ^ 2 + u ^ 2 - v ^ 2
  let r := y ^ 2 + u ^ 2 - w ^ 2
  4 * x ^ 2 * y ^ 2 * u ^ 2 + p * q * r - x ^ 2 * r ^ 2 - y ^ 2 * q ^ 2 - u ^ 2 * p ^ 2

lemma inner_edges (A B C : Pt) :
    inner ℝ (B - A) (C - A) = (dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / 2 := by
  rw [dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h := norm_sub_sq_real (B - A) (C - A)
  rw [sub_sub_sub_cancel_right] at h
  linarith

lemma independent_iff (A B C D : Pt) :
    AffineIndependent ℝ ![A, B, C, D] ↔
      0 < Δ (dist A B) (dist A C) (dist B C) (dist A D) (dist B D) (dist C D) := by
  let e := ![B - A, C - A, D - A]
  have h : AffineIndependent ℝ ![A, B, C, D] ↔ LinearIndependent ℝ e := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl
  have det : Δ (dist A B) (dist A C) (dist B C) (dist A D) (dist B D) (dist C D) =
      4 * (Matrix.gram ℝ e).det := by
    rw [Matrix.det_fin_three]
    simp [e, inner_edges, ← dist_eq_norm, dist_comm B A, dist_comm C A, dist_comm D A,
      dist_comm C B, dist_comm D B, dist_comm D C, Δ]
    ring
  rw [h, det, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)]
  exact ⟨fun hi => (Matrix.posDef_gram_of_linearIndependent hi).det_pos,
    fun hd => Matrix.linearIndependent_of_det_gram_ne_zero hd.ne'⟩

/-- Expose the first length while both kinds of edges are still present. -/
lemma pick {a b x : ℝ} {l : List ℝ} {m n : ℕ}
    (h : (x :: l).Perm (List.replicate (m + 1) a ++ List.replicate (n + 1) b)) :
    (x = a ∧ l.Perm (List.replicate m a ++ List.replicate (n + 1) b)) ∨
    (x = b ∧ l.Perm (List.replicate (m + 1) a ++ List.replicate n b)) := by
  have hx := h.subset (List.mem_cons_self ..)
  simp [List.mem_replicate] at hx
  rcases hx with rfl | rfl
  · left
    rw [List.replicate_succ, List.cons_append] at h
    exact ⟨rfl, h.cons_inv⟩
  · right
    rw [List.replicate_succ (n := n)] at h
    exact ⟨rfl, (h.trans List.perm_middle).cons_inv⟩

lemma one_edge_det {x y z u v w a b : ℝ}
    (h : [x, y, z, u, v, w].Perm (List.replicate 1 a ++ List.replicate 5 b)) :
    Δ x y z u v w = a ^ 2 * b ^ 2 * (3 * b ^ 2 - a ^ 2) := by
  repeat' obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := pick h
  all_goals
    simp only [List.replicate_zero, List.nil_append, List.append_nil, List.perm_replicate] at h
    simp [List.replicate_succ] at h
    simp only [h]
    unfold Δ
    ring

/-- The two distinguished edges can meet at a vertex or be opposite. -/
lemma two_edge_det {x y z u v w a b : ℝ}
    (h : [x, y, z, u, v, w].Perm (List.replicate 2 a ++ List.replicate 4 b)) :
    Δ x y z u v w = b ^ 2 * (3 * b ^ 4 - (a ^ 2 - 2 * b ^ 2) ^ 2) ∨
    Δ x y z u v w = 2 * a ^ 4 * (2 * b ^ 2 - a ^ 2) := by
  repeat' obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := pick h
  all_goals
    simp only [List.replicate_zero, List.nil_append, List.append_nil, List.perm_replicate] at h
    simp [List.replicate_succ] at h
    simp only [h]
    unfold Δ
    first | left; ring1 | right; ring1

lemma dist_coords (x y z u v w : ℝ) :
    dist (!₂[x, y, z] : Pt) !₂[u, v, w] ^ 2 =
      (x - u) ^ 2 + (y - v) ^ 2 + (z - w) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc]

/-- Place B and C symmetrically on the first axis, D in the first two
coordinates and A above their plane. The determinant gives the height of A. -/
lemma construct {k : ℕ} {a b r c d s : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s)
    (ht : c ^ 2 < 4 * s ^ 2) (hΔ : 0 < Δ r r c d s s)
    (hp : [r, r, c, d, s, s].Perm (List.replicate k a ++ List.replicate (6 - k) b)) :
    HasEdges k a b := by
  let x := c / 2
  let t := √(s ^ 2 - x ^ 2)
  let y := (r ^ 2 + s ^ 2 - 2 * x ^ 2 - d ^ 2) / (2 * t)
  let z := √(r ^ 2 - x ^ 2 - y ^ 2)
  have ht' : 0 < s ^ 2 - x ^ 2 := by unfold x; linarith
  have ht2 : t ^ 2 = s ^ 2 - x ^ 2 := Real.sq_sqrt ht'.le
  have hy : 2 * t * y = r ^ 2 + s ^ 2 - 2 * x ^ 2 - d ^ 2 :=
    mul_div_cancel₀ _ (by have : 0 < t := Real.sqrt_pos_of_pos ht'; positivity)
  have hz : z ^ 2 = r ^ 2 - x ^ 2 - y ^ 2 := by
    have he : Δ r r c d s s = 4 * c ^ 2 * t ^ 2 * (r ^ 2 - x ^ 2 - y ^ 2) := by
      rw [show 4 * c ^ 2 * t ^ 2 * (r ^ 2 - x ^ 2 - y ^ 2) =
        c ^ 2 * (4 * t ^ 2 * (r ^ 2 - x ^ 2) - (2 * t * y) ^ 2) by ring, hy, ht2]
      unfold Δ x
      ring
    rw [he] at hΔ
    exact Real.sq_sqrt (pos_of_mul_pos_right hΔ (by positivity)).le
  let A : Pt := !₂[0, y, z]
  let B : Pt := !₂[x, 0, 0]
  let C : Pt := !₂[-x, 0, 0]
  let D : Pt := !₂[0, t, 0]
  have hab : dist A B = r := by
    rw [← sq_eq_sq₀ dist_nonneg hr.le, dist_coords]
    linarith only [hz]
  have hac : dist A C = r := by
    rw [← sq_eq_sq₀ dist_nonneg hr.le, dist_coords]
    linarith only [hz]
  have hbc : dist B C = c := by
    rw [← sq_eq_sq₀ dist_nonneg hc.le, dist_coords]
    unfold x
    ring
  have had : dist A D = d := by
    rw [← sq_eq_sq₀ dist_nonneg hd.le, dist_coords]
    linarith
  have hbd : dist B D = s := by
    rw [← sq_eq_sq₀ dist_nonneg hs.le, dist_coords]
    linarith
  have hcd : dist C D = s := by
    rw [← sq_eq_sq₀ dist_nonneg hs.le, dist_coords]
    linarith
  refine ⟨A, B, C, D, ?_⟩
  rw [independent_iff, hab, hac, hbc, had, hbd, hcd]
  exact ⟨hΔ, hp⟩

lemma swap {k : ℕ} (hk : k ≤ 6) {a b : ℝ} : HasEdges k a b ↔ HasEdges (6 - k) b a := by
  unfold HasEdges
  rw [show 6 - (6 - k) = k by omega]
  exact ⟨fun ⟨A, B, C, D, hi, he⟩ => ⟨A, B, C, D, hi, he.trans List.perm_append_comm⟩,
    fun ⟨A, B, C, D, hi, he⟩ => ⟨A, B, C, D, hi, he.trans List.perm_append_comm⟩⟩

lemma one_edge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasEdges 1 a b ↔ a ^ 2 < 3 * b ^ 2 := by
  constructor
  · rintro ⟨A, B, C, D, hi, he⟩
    rw [independent_iff, one_edge_det he] at hi
    exact sub_pos.mp (pos_of_mul_pos_right hi (by positivity))
  · intro h
    apply construct hb hb ha hb
    · nlinarith
    · rw [show Δ b b b a b b = a ^ 2 * b ^ 2 * (3 * b ^ 2 - a ^ 2) by unfold Δ; ring]
      exact mul_pos (by positivity) (sub_pos.mpr h)
    · exact List.perm_middle (l₁ := [b, b, b]) (l₂ := [b, b])

lemma two_edges {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasEdges 2 a b ↔ a ^ 2 < (2 + √3) * b ^ 2 := by
  have hs : 0 < √3 * b ^ 2 := by positivity
  have hs2 : (√3 * b ^ 2) ^ 2 = 3 * b ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  constructor
  · rintro ⟨A, B, C, D, hi, he⟩
    rw [independent_iff] at hi
    rcases two_edge_det he with h | h <;> rw [h] at hi
    · have hlt := sub_pos.mp (pos_of_mul_pos_right hi (by positivity))
      nlinarith only [hlt, hs, hs2]
    · linarith only [hs, pos_of_mul_pos_right hi (by positivity)]
  · intro h
    by_cases hsmall : a ^ 2 < 2 * b ^ 2
    · -- For small a, take BC and AD opposite.
      apply construct hb ha ha hb
      · nlinarith
      · rw [show Δ b b a a b b = 2 * a ^ 4 * (2 * b ^ 2 - a ^ 2) by unfold Δ; ring]
        exact mul_pos (by positivity) (sub_pos.mpr hsmall)
      · exact (List.perm_append_comm (l₁ := [b, b]) (l₂ := [a, a])).append_right [b, b]
    · -- For larger a, take AB and AC adjacent.
      apply construct ha hb hb hb
      · nlinarith
      · rw [show Δ a a b b b b = b ^ 2 * (3 * b ^ 4 - (a ^ 2 - 2 * b ^ 2) ^ 2) by
            unfold Δ; ring, ← hs2]
        exact mul_pos (by positivity) (sub_pos.mpr
          ((sq_lt_sq₀ (sub_nonneg.mpr (le_of_not_gt hsmall)) hs.le).mpr (by linarith)))
      · exact List.Perm.refl _

/-- Use the shorter length for the three sides of an equilateral face. -/
lemma three_edges {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : HasEdges 3 a b := by
  wlog h : a ≤ b generalizing a b
  · exact (swap (k := 3) (by decide)).mpr (this hb ha (le_of_not_ge h))
  apply construct ha ha hb hb
  · nlinarith
  · rw [show Δ a a a b b b = a ^ 4 * (3 * b ^ 2 - a ^ 2) by unfold Δ; ring]
    exact mul_pos (by positivity) (by nlinarith)
  · exact List.Perm.refl _

snip end

problem imo1969_p3 (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 5) (a : ℝ) (ha : 0 < a) :
    HasEdges k a 1 ↔ condition k a := by
  interval_cases k
  · simpa [condition] using one_edge ha zero_lt_one
  · simpa [condition] using two_edges ha zero_lt_one
  · exact iff_true_intro (three_edges ha zero_lt_one)
  · rw [swap (by decide), two_edges zero_lt_one ha]
    have h : 0 < 2 + √3 := by positivity
    have hinv : (2 + √3) * (2 - √3) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    change 1 ^ 2 < (2 + √3) * a ^ 2 ↔ 2 - √3 < a ^ 2
    rw [one_pow, ← hinv, mul_lt_mul_iff_right₀ h]
  · rw [swap (by decide), one_edge zero_lt_one ha]
    simp [condition]

end Imo1969P3
