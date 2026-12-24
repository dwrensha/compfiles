/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Algebra.Order.Floor
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1997, Problem 1

On a unit checkerboard consider a lattice right triangle with horizontal
and vertical legs of positive integer lengths m and n. Write f(m,n) for
the absolute difference of the areas in the two colours. Calculate f
when m and n have the same parity, prove f ≤ max(m,n)/2, and show that
there is no uniform upper bound.
-/

namespace Imo1997P1

open intervalIntegral Finset

/-- In an even column, the black length minus white length from height 0 to
height y. Each full pair of rows cancels, leaving a triangular wave. -/
noncomputable def excess (y : ℝ) := 1 - |2 * Int.fract (y/2) - 1|

/-- Take the triangle below y = nx/m. Slice each unit column vertically.
Translating the triangle or reflecting in a grid line can only swap colours. -/
noncomputable def areaDiff (m n : ℕ) : ℝ :=
  |∑ i ∈ range m, (-1 : ℝ)^i * ∫ t in (0 : ℝ)..1, excess (n * (i+t) / m)|

/-- Orient an even leg horizontally whenever one is available. -/
noncomputable def f (m n : ℕ) : ℝ :=
  if Even n then areaDiff n m else areaDiff m n

noncomputable determine answer (m : ℕ) : ℝ := if Even m then 0 else 1/2

snip begin

private lemma cont : Continuous excess := by
  exact ContinuousOn.comp_fract (s := fun x : ℝ ↦ x/2)
    (f := fun (_ : ℝ) y ↦ 1 - |2*y-1|)
    (by unfold Function.uncurry; fun_prop) (by fun_prop) (by intro; norm_num)

private lemma neg (y : ℝ) : excess (-y) = excess y := by
  unfold excess
  rw [neg_div]
  by_cases h : Int.fract (y/2) = 0
  · have e := Int.fract_add_floor (y/2)
    rw [h, zero_add] at e
    rw [← e, ← Int.cast_neg, Int.fract_intCast, Int.fract_intCast]
  · rw [Int.fract_neg h, show 2 * (1 - Int.fract (y/2)) - 1 =
      -(2 * Int.fract (y/2) - 1) by ring, abs_neg]

private lemma shift (y : ℝ) : excess (y+1) = 1 - excess y := by
  unfold excess
  rw [add_div, ← Int.fract_fract_add]
  have p := Int.fract_nonneg (y/2)
  have q := Int.fract_lt_one (y/2)
  by_cases h : Int.fract (y/2) < 1/2
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [show Int.fract (y/2) + 1/2 = Int.fract (y/2) - 1/2 + 1 by ring,
      Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring

private lemma translate (i : ℕ) (x : ℝ) :
    excess (i+x) - 1/2 = (-1 : ℝ)^i * (excess x - 1/2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, add_right_comm, shift, pow_succ]
    linarith

private noncomputable def strip (m n i : ℕ) :=
  (-1 : ℝ)^i * ∫ t in (0 : ℝ)..1, excess (n * (i+t) / m) - 1/2

private lemma decomp (m n : ℕ) :
    areaDiff m n = |(∑ i ∈ range m, strip m n i) + answer m| := by
  have e : (∑ i ∈ range m, (-1 : ℝ)^i * (1/2)) = answer m := by
    induction m with
    | zero => simp [answer]
    | succ m ih =>
      rw [sum_range_succ, ih]
      unfold answer
      rcases Nat.even_or_odd m with he|ho
      · simp [he.neg_one_pow, he, Nat.even_add_one]
      · simp [ho.neg_one_pow, Nat.not_even_iff_odd.mpr ho, ho]
  unfold areaDiff
  rw [← e, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold strip
  rw [integral_sub (f := fun t : ℝ ↦ excess (n * (i+t) / m))
    (Continuous.intervalIntegrable (cont.comp (by fun_prop : Continuous
      (fun t : ℝ ↦ (n : ℝ) * (i+t) / m))) _ _) intervalIntegrable_const,
    integral_const, smul_eq_mul]
  ring

private lemma reflect (g : ℝ → ℝ) : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..1, g (1-t) := by
  rw [integral_comp_sub_left]; simp

private lemma parity (m n : ℕ) (hm : 0 < m) (he : Even m ↔ Even n) :
    areaDiff m n = answer m := by
  have ref (i : ℕ) (hi : i ∈ range m) : strip m n (m-1-i) = -strip m n i := by
    rw [mem_range] at hi
    have sign : (-1 : ℝ)^(m-1-i) * (-1 : ℝ)^n = -(-1 : ℝ)^i := by
      rw [← pow_add]
      have e : Even (m-1-i+n) ↔ ¬ Even i := by
        simp only [Nat.even_iff] at *
        omega
      rcases Nat.even_or_odd i with a|a
      · rw [a.neg_one_pow, (Nat.not_even_iff_odd.mp (mt e.mp (not_not.mpr a))).neg_one_pow]
      · rw [a.neg_one_pow, (e.mpr (Nat.not_even_iff_odd.mpr a)).neg_one_pow]; ring
    unfold strip
    rw [reflect]
    rw [← integral_const_mul, ← integral_const_mul, ← intervalIntegral.integral_neg]
    apply integral_congr
    intro t _
    have id : (n : ℝ) * ((↑(m-1-i : ℕ) : ℝ) + (1-t)) / m =
        n + -(n * (i+t) / m) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hm' : (m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    dsimp only
    rw [id, translate, neg, ← mul_assoc, sign, neg_mul]
  have z := Finset.sum_range_reflect (strip m n) m
  rw [Finset.sum_congr rfl ref, Finset.sum_neg_distrib] at z
  rw [decomp, show (∑ i ∈ range m, strip m n i) = 0 by linarith, zero_add,
    abs_of_nonneg (by unfold answer; split <;> norm_num)]

private lemma bound (m n : ℕ) (he : Even m) : areaDiff m n ≤ (m : ℝ)/2 := by
  rw [decomp, answer, ite_eq_left he, add_zero]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ range m, (1/2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [strip, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      apply (abs_integral_le_integral_abs zero_le_one).trans
      have c : Continuous (fun t : ℝ ↦ |excess (n * (i+t) / m) - 1/2|) :=
        ((cont.comp (by fun_prop : Continuous
          (fun t : ℝ ↦ (n : ℝ) * (i+t) / m))).sub continuous_const).abs
      have ub (y : ℝ) : |excess y - 1/2| ≤ 1/2 := by
        unfold excess
        have l := Int.fract_nonneg (y/2)
        have h := Int.fract_lt_one (y/2)
        rw [abs_le]
        constructor
        · have e : |2*Int.fract (y/2)-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        · linarith [abs_nonneg (2*Int.fract (y/2)-1)]
      simpa using integral_mono (μ := MeasureTheory.volume) (a := 0) (b := 1) zero_le_one
        (c.intervalIntegrable _ _) (intervalIntegrable_const (c := (1/2 : ℝ))) (fun _ ↦ ub _)
    _ = _ := by simp; ring

private lemma wave {y : ℝ} (l : 0 ≤ y) (h : y ≤ 2) : excess y = 1 - |y-1| := by
  rcases h.eq_or_lt with rfl|lt
  · norm_num [excess]
  · unfold excess
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma linear (a b l r : ℝ) :
    (∫ t in l..r, a * t + b) = a * ((r^2-l^2)/2) + (r-l)*b := by
  rw [integral_add ((by fun_prop : Continuous (fun t ↦ a*t)).intervalIntegrable _ _)
    intervalIntegrable_const, integral_const_mul, integral_id, integral_const, smul_eq_mul]

-- When n = m+1, the hypotenuse crosses just one horizontal grid line
-- in each column, at local coordinate (m-i)/(m+1).
private lemma adjacent (m i : ℕ) (hi : i < m) :
    strip m (m+1) i = (2*(i : ℝ)+1)/(2*m) - (i+1 : ℝ)^2/(m*(m+1 : ℝ)) := by
  have h : (i : ℝ) < m := by exact_mod_cast hi
  have hm : (0 : ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) i]
  let s := ((m : ℝ)-i)/(m+1)
  let a := ((m : ℝ)+1)/m
  let b := (i : ℝ)/m
  have ha : 0 < a := by unfold a; positivity
  have h0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  have h1 : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hs : a*s+b = 1 := by unfold a s b; field_simp; ring
  have hb : 0 ≤ b := by unfold b; positivity
  have ht : a+b ≤ 2 := by
    unfold a b
    rw [← add_div, div_le_iff₀ hm]
    have : (i : ℝ)+1 ≤ m := by exact_mod_cast hi
    linarith
  have id : strip m (m+1) i = ∫ t in (0 : ℝ)..1, excess (a*t+b) - 1/2 := by
    rw [strip, ← integral_const_mul]
    apply integral_congr
    intro t _
    dsimp only
    rw [Nat.cast_add, Nat.cast_one, show ((m : ℝ)+1)*(i+t)/m = i+(a*t+b)
      by unfold a b; field_simp; ring, translate]
    rcases neg_one_pow_eq_or ℝ i with e|e <;> simp [e]
  have c : Continuous (fun t ↦ excess (a*t+b) - 1/2) :=
    (cont.comp (by fun_prop : Continuous (fun t ↦ a*t+b))).sub continuous_const
  rw [id, ← integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
    (c.intervalIntegrable s 1)]
  have L : Set.EqOn (fun t ↦ excess (a*t+b) - 1/2) (fun t ↦ a*t+(b-1/2)) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le h0]
    rintro t ⟨l,r⟩
    dsimp only
    have ht' : a*t+b ≤ 1 := by nlinarith
    rw [wave (by positivity) (by linarith), abs_of_nonpos (by linarith)]
    ring
  have R : Set.EqOn (fun t ↦ excess (a*t+b) - 1/2) (fun t ↦ -a*t+(3/2-b)) (Set.uIcc s 1) := by
    rw [Set.uIcc_of_le h1]
    rintro t ⟨l,r⟩
    dsimp only
    have ht' : 1 ≤ a*t+b := by nlinarith
    rw [wave (by linarith) (by nlinarith), abs_of_nonneg (by linarith)]
    ring
  rw [integral_congr L, integral_congr R, linear, linear]
  unfold a b s
  field_simp
  ring

private lemma family (m : ℕ) (hm : 0 < m) (he : Even m) :
    f m (m+1) = ((m : ℝ)-1)/6 := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  have sum (k : ℕ) (hk : k ≤ m) : (∑ i ∈ range k, strip m (m+1) i) =
      (k : ℝ)^2 / (2*m) - k*(k+1 : ℝ)*(2*k+1 : ℝ)/(6*m*(m+1 : ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (by omega), adjacent m k hk, Nat.cast_succ]
      field_simp
      ring
  have e : ¬ Even (m+1) := by simp [Nat.even_add_one, he]
  rw [f, ite_eq_right e, decomp, answer, ite_eq_left he, add_zero, sum m le_rfl]
  have pos : (0 : ℝ) ≤ (m-1 : ℝ)/6 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine (congrArg (fun t : ℝ ↦ |t|) ?_).trans (abs_of_nonneg pos)
  field_simp
  ring

snip end

problem imo1997_p1 :
    (∀ m n : ℕ, 0 < m → 0 < n → (Even m ↔ Even n) → f m n = answer m) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → f m n ≤ (max m n : ℝ)/2) ∧
    ¬ ∃ C : ℝ, ∀ m n : ℕ, 0 < m → 0 < n → f m n < C := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hm hn he
    unfold f
    split
    · simp only [parity n m hn he.symm, answer, he]
    · exact parity m n hm he
  · intro m n hm hn
    unfold f
    split
    next he => exact (bound n m he).trans (by gcongr; exact le_max_right _ _)
    next he =>
      by_cases h : Even m
      · exact (bound m n h).trans (by gcongr; exact le_max_left _ _)
      rw [parity m n hm (iff_of_false h he), answer, ite_eq_right h]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith [le_max_left (m : ℝ) n]
  · rintro ⟨C, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (6*C)
    have e := h (2*(k+1)) (2*(k+1)+1) (by omega) (by omega)
    rw [family _ (by omega) (even_two_mul _)] at e
    push_cast at e
    linarith [Nat.cast_nonneg (α := ℝ) k]

end Imo1997P1
