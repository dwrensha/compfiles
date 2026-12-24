/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .NumberTheory] }

/-!
# International Mathematical Olympiad 2016, Problem 3

The vertices of a convex polygon are lattice points on one circle. If an
odd positive integer n divides every squared side length, show that n
also divides twice the area of the polygon.

We prove the stronger statement for the absolute shoelace sum without
any convexity or simplicity assumption.
-/

namespace Imo2016P3

variable {k : ℕ} [NeZero k]

/-- Squared Euclidean distance on the integer lattice. -/
def sqDist (A B : ℤ × ℤ) : ℤ := (A.1 - B.1)^2 + (A.2 - B.2)^2

/-- Oriented double area of the triangle with third vertex at the origin. -/
def det (A B : ℤ × ℤ) : ℤ := A.1 * B.2 - A.2 * B.1

/-- Twice the polygon's area by the shoelace formula. -/
def twiceArea (P : Polygon (ℤ × ℤ) k) : ℤ := |∑ i, det (P i) (P (i+1))|

/-- The vertices are on a common circle in the real plane. -/
def IsCyclic (P : Polygon (ℤ × ℤ) k) : Prop :=
  ∃ x y R : ℝ, ∀ i, ((P i).1 - x)^2 + ((P i).2 - y)^2 = R^2

snip begin

/- Following the prime-power argument of https://eulersolve.org/imo/2016/3/,
but using an exceptional diagonal, if one exists, to clear denominators. -/

variable {p e : ℕ} [Fact p.Prime]

lemma of_sq_dvd {a : ℤ} (h : ((p : ℤ)^e)^2 ∣ a^2) : (p : ℤ)^e ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← pow_mul, sq a, padicValInt_dvd_iff, padicValInt.mul ha ha] at h
  rw [padicValInt_dvd_iff]
  exact Or.inr (by have := h.resolve_left (mul_ne_zero ha ha); omega)

lemma cancel_factor {a b : ℤ} (hb : b ≠ 0)
    (h : (p : ℤ)^(e + padicValInt p b) ∣ b * a) : (p : ℤ)^e ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [padicValInt_dvd_iff, padicValInt.mul hb ha] at h
  rw [padicValInt_dvd_iff]
  exact Or.inr (by have := h.resolve_left (mul_ne_zero hb ha); omega)

lemma heron (A B : ℤ × ℤ) :
    (2 * det A B)^2 + (sqDist A 0 + sqDist B 0 - sqDist A B)^2 =
      4 * sqDist A 0 * sqDist B 0 := by
  simp [det, sqDist]
  ring

/-- If the opposite chord fails divisibility, the determinant has small valuation. -/
lemma small_det {A B : ℤ × ℤ} (ha : (p : ℤ)^e ∣ sqDist A 0)
    (hb : (p : ℤ)^e ∣ sqDist B 0) (hc : ¬ (p : ℤ)^e ∣ sqDist A B) :
    2 * det A B ≠ 0 ∧ padicValInt p (2 * det A B) ≤ padicValInt p (sqDist A B) := by
  let r := padicValInt p (sqDist A B)
  have hr : r < e := by rw [padicValInt_dvd_iff] at hc; exact lt_of_not_ge (mt Or.inr hc)
  have hq : ¬ (p : ℤ)^(r+1) ∣ 2 * det A B := by
    intro h
    have ha' := (pow_dvd_pow (p : ℤ) hr).trans ha
    have hb' := (pow_dvd_pow (p : ℤ) hr).trans hb
    have hd : ((p : ℤ)^(r+1))^2 ∣ (sqDist A 0 + sqDist B 0 - sqDist A B)^2 := by
      rw [eq_sub_of_add_eq' (heron A B), sq ((p : ℤ) ^ _)]
      exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right ha' 4) hb')
        (by simpa [sq] using pow_dvd_pow_of_dvd h 2)
    have he := dvd_sub (dvd_add ha' hb') (of_sq_dvd hd)
    rw [sub_sub_cancel, padicValInt_dvd_iff] at he
    exact he.elim (fun h ↦ hc (h ▸ dvd_zero _)) (Nat.not_succ_le_self r)
  rw [padicValInt_dvd_iff, not_or, not_le] at hq
  exact ⟨hq.1, Nat.le_of_lt_succ hq.2⟩

/-- Multiply the circumcenter of 0,A,B by 2 det(A,B). -/
def center (A B : ℤ × ℤ) : ℤ × ℤ :=
  (sqDist A 0 * B.2 - sqDist B 0 * A.2, sqDist B 0 * A.1 - sqDist A 0 * B.1)

lemma radius (A B : ℤ × ℤ) :
    sqDist (center A B) 0 = sqDist A 0 * sqDist B 0 * sqDist A B := by
  simp [center, sqDist]
  ring

def OnCircle (x y : ℝ) (A : ℤ × ℤ) : Prop :=
  (sqDist A 0 : ℝ) = 2 * (x*A.1 + y*A.2)

lemma scaled {x y : ℝ} {A B U : ℤ × ℤ} (ha : OnCircle x y A)
    (hb : OnCircle x y B) (hu : OnCircle x y U) :
    (2 * det A B) * sqDist U 0 = 2 * ((center A B).1 * U.1 + (center A B).2 * U.2) := by
  apply Int.cast_injective (α := ℝ)
  simp only [center, det]
  push_cast
  rw [ha, hb, hu]
  ring

lemma chord (W U V : ℤ × ℤ) (q : ℤ)
    (hu : q * sqDist U 0 = 2 * (W.1*U.1 + W.2*U.2))
    (hv : q * sqDist V 0 = 2 * (W.1*V.1 + W.2*V.2)) :
    (2 * (q * det U V - (det W V - det W U)))^2 =
      (4 * sqDist W 0 - q^2 * sqDist U V) * sqDist U V := by
  simp only [sqDist, det, Prod.fst_zero, Prod.snd_zero, sub_zero] at hu hv ⊢
  linear_combination
    (-q*((U.1 - V.1)^2 + (U.2 - V.2)^2) - (2*(q*U.1-W.1)*(U.1-V.1) + 2*(q*U.2-W.2)*(U.2-V.2))) * (hu-hv) +
      4*q*((U.1 - V.1)^2 + (U.2 - V.2)^2) * hu

lemma translate (P : Polygon (ℤ × ℤ) k) (X : ℤ × ℤ) :
    ∑ i, det (P i - X) (P (i+1) - X) = ∑ i, det (P i) (P (i+1)) := by
  have h (i : Fin k) : det (P i - X) (P (i+1) - X) =
      det (P i) (P (i+1)) - (det X (P (i+1)) - det X (P i)) := by simp [det]; ring
  have eq : ∑ i, det X (P (i+1)) = ∑ i, det X (P i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i ↦ det X (P i))
  simp only [h, Finset.sum_sub_distrib, eq, sub_self, sub_zero]

omit [NeZero k] in
lemma shifted (P : Polygon (ℤ × ℤ) k) (hc : IsCyclic P) (j : Fin k) :
    ∃ x y, ∀ i, OnCircle x y (P i - P j) := by
  obtain ⟨x,y,R,h⟩ := hc
  refine ⟨x - (P j).1, y - (P j).2, fun i ↦ ?_⟩
  simp [OnCircle, sqDist]
  linear_combination h i - h j

lemma exceptional {A B : ℤ × ℤ} (U : Fin k → ℤ × ℤ) {x y : ℝ}
    (hA : OnCircle x y A) (hB : OnCircle x y B) (hU : ∀ i, OnCircle x y (U i))
    (ha : (p : ℤ)^e ∣ sqDist A 0) (hb : (p : ℤ)^e ∣ sqDist B 0)
    (hc : ¬ (p : ℤ)^e ∣ sqDist A B) (hd : ∀ i, (p : ℤ)^e ∣ sqDist (U i) (U (i+1))) :
    (p : ℤ)^e ∣ 2 * ∑ i, det (U i) (U (i+1)) := by
  let q := 2 * det A B
  let W := center A B
  let r := padicValInt p q
  obtain ⟨hq, hr⟩ := small_det ha hb hc
  change r ≤ _ at hr
  have hle : r ≤ e := hr.trans (le_of_not_ge (by rw [padicValInt_dvd_iff] at hc; exact mt Or.inr hc))
  have hw : (p : ℤ)^(r+r+e) ∣ sqDist W 0 := by
    rw [show W = center A B from rfl, radius]
    have h₁ := mul_dvd_mul (mul_dvd_mul ha hb) (padicValInt_dvd (p := p) (sqDist A B))
    rw [← pow_add, ← pow_add] at h₁
    exact (pow_dvd_pow _ (by omega : r+r+e ≤ _)).trans h₁
  have h (i : Fin k) : (p : ℤ)^(e+r) ∣
      2 * (q * det (U i) (U (i+1)) - (det W (U (i+1)) - det W (U i))) := by
    apply of_sq_dvd
    rw [chord W _ _ q (scaled hA hB (hU i)) (scaled hA hB (hU (i+1))),
      ← pow_mul, show (e+r)*2 = (r+r+e)+e by omega, pow_add]
    refine mul_dvd_mul (dvd_sub (dvd_mul_of_dvd_right hw _) ?_) (hd i)
    rw [pow_add, pow_add, sq q]
    exact mul_dvd_mul (mul_dvd_mul (padicValInt_dvd q) (padicValInt_dvd q)) (hd i)
  have eq : ∑ i, det W (U (i+1)) = ∑ i, det W (U i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i ↦ det W (U i))
  have hs := Finset.dvd_sum (s := Finset.univ) (fun i _ ↦ h i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, eq, sub_self,
    sub_zero, ← Finset.mul_sum, mul_left_comm] at hs
  exact cancel_factor hq hs

lemma shift_dist (X Y Z : ℤ × ℤ) : sqDist (X-Z) (Y-Z) = sqDist X Y := by
  simp [sqDist]

lemma sq_sub_comm (a b : ℤ) : (a-b)^2 = (b-a)^2 := by ring

lemma prime_power (P : Polygon (ℤ × ℤ) k) (hc : IsCyclic P)
    (hd : ∀ i, (p : ℤ)^e ∣ sqDist (P i) (P (i+1))) :
    (p : ℤ)^e ∣ 2 * ∑ i, det (P i) (P (i+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  by_contra h
  have diag (i : Fin (k+1)) : (p : ℤ)^e ∣ sqDist (P 0) (P i) := by
    induction i using Fin.induction with
    | zero => simp [sqDist]
    | succ i ih =>
      rw [← Fin.castSucc_pred_add_one_eq (Fin.succ_ne_zero _), Fin.pred_succ]
      by_contra bad
      apply h
      let j := i.castSucc
      obtain ⟨x,y,hU⟩ := shifted P hc j
      rw [← translate P (P j)]
      apply exceptional _ (hU 0) (hU (j+1)) hU
      · simpa [sqDist, j] using ih
      · simpa [sqDist, sq_sub_comm (P j).1 (P (j+1)).1, sq_sub_comm (P j).2 (P (j+1)).2]
          using hd j
      · rwa [shift_dist]
      · simpa only [shift_dist] using hd
  apply h
  rw [← translate P (P 0), Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  let U (j) := P j - P 0
  have hu (j) : (p : ℤ)^e ∣ sqDist (U j) 0 := by
    simpa [U, sqDist, sq_sub_comm (P 0).1 (P j).1, sq_sub_comm (P 0).2 (P j).2] using diag j
  have hv : (p : ℤ)^e ∣ sqDist (U i) (U (i+1)) := by unfold U; rw [shift_dist]; exact hd i
  apply of_sq_dvd
  rw [eq_sub_of_add_eq (heron (U i) (U (i+1)))]
  exact dvd_sub (by rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_right (hu i) _) (hu (i+1)))
    (pow_dvd_pow_of_dvd (dvd_sub (dvd_add (hu i) (hu (i+1))) hv) 2)

snip end

problem imo2016_p3 (P : Polygon (ℤ × ℤ) k) (hc : IsCyclic P)
    (n : ℕ) (hn : Odd n) (hd : ∀ i, (n : ℤ) ∣ sqDist (P i) (P (i+1))) :
    (n : ℤ) ∣ twiceArea P := by
  rw [twiceArea, dvd_abs, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases h : e = 0
  · simp [h]
  have : Fact p.Prime := ⟨hp⟩
  have h₂ : ¬ (p : ℤ) ∣ 2 := by
    norm_cast
    intro h'
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'
    subst p
    exact hn.not_two_dvd_nat ((dvd_pow_self _ h).trans he)
  rw [← Int.natCast_dvd, Nat.cast_pow]
  apply cancel_factor (b := 2) (by decide)
  rw [padicValInt.eq_zero_of_not_dvd h₂, add_zero]
  exact prime_power P hc fun i ↦ dvd_trans (by exact_mod_cast he) (hd i)

end Imo2016P3
