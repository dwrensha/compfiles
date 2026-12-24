/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2002, Problem 6

There are n ≥ 3 unit circles in the plane. No line intersects three of them.
Prove that the sum over unordered pairs of the reciprocals of the distances
between the centres is at most (n − 1)π/4.
-/

namespace Imo2002P6

open scoped Real

open MeasureTheory intervalIntegral Set Finset

/-- In complex coordinates a line has equation Re(z u) = b with |u| = 1.
It meets the unit circle about O precisely when its distance to O is at most one. -/
def Meets (u : ℂ) (b : ℝ) (O : ℂ) : Prop := |(O*u).re - b| ≤ 1

variable {n : ℕ}

def NoThree (O : Fin n → ℂ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ (b : ℝ) (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
    Meets u b (O i) → Meets u b (O j) → ¬ Meets u b (O k)

snip begin

-- Count tangent directions as in https://eulersolve.org/imo/2002/6/.
-- Open one end of the projection interval so ties for last place are harmless.
private lemma separated (hn : 3 ≤ n) {O : Fin n → ℂ} (h : NoThree O)
    {i j : Fin n} (hij : i ≠ j) : 2 < ‖O j - O i‖ := by
  by_contra! le
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,j} : Finset (Fin n))) (t := univ)
    (by simp [hij]; omega)
  simp at hk
  let M := (O j + O i) / 2
  let z := O k - M
  let u := Complex.I * Complex.exp (-(z.arg * Complex.I))
  have hu : ‖u‖ = 1 := by simp [u, Complex.norm_exp]
  have ez : (z*u).re = 0 := by
    have e : z * u = ‖z‖ * Complex.I := by
      calc
        _ = (‖z‖ * Complex.exp (z.arg * Complex.I)) * u := by
          rw [Complex.norm_mul_exp_arg_mul_I]
        _ = _ := by unfold u; rw [Complex.exp_neg]; field_simp
    rw [e]; simp
  have mid : (M*u).re = ((O j*u).re + (O i*u).re)/2 := by
    rw [show M*u = (O j*u + O i*u)/2 by unfold M; ring]; simp
  have dk : (O k*u).re = (M*u).re := by
    simpa [z, sub_mul, sub_eq_zero] using ez
  have b := Complex.abs_re_le_norm ((O j-O i)*u)
  rw [norm_mul, hu, mul_one, sub_mul, Complex.sub_re] at b
  have bd := abs_le.mp (b.trans le)
  apply h u hu (M*u).re i j k hij (Ne.symm hk.1) (Ne.symm hk.2)
  · unfold Meets; rw [abs_le]; constructor <;> linarith
  · unfold Meets; rw [abs_le]; constructor <;> linarith
  · simp [Meets, dk]

private noncomputable def dir (t : ℝ) := Complex.exp (t * Complex.I)

private noncomputable def hit (z : ℂ) : ℝ → ℝ :=
  {t | (z * dir t).re ∈ Ioc (0 : ℝ) 2}.indicator (fun _ ↦ 1)

private lemma hit_int (z : ℂ) (a b : ℝ) : IntervalIntegrable (hit z) volume a b := by
  apply intervalIntegrable_iff.mpr
  have c : Continuous (fun t ↦ (z * dir t).re) := by unfold dir; fun_prop
  exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator
    (measurableSet_Ioc.preimage c.measurable)

private lemma projection (z : ℂ) (t : ℝ) :
    (z * dir t).re = ‖z‖ * Real.cos (z.arg + t) := by
  have e : z * dir t = ‖z‖ * dir (z.arg + t) := by
    unfold dir
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
  rw [e, Complex.re_ofReal_mul, dir, Complex.exp_ofReal_mul_I_re]

private lemma angular (z : ℂ) (hz : 2 < ‖z‖) :
    4 * ‖z‖⁻¹ ≤ ∫ t in (0 : ℝ)..2*π, hit z t := by
  have hp : Function.Periodic (hit z) (2*π) := by
    intro t
    have e : dir (t + 2*π) = dir t := by
      unfold dir
      rw [Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_periodic]
    simp [hit, indicator, e]
  let s := -(π/2) - z.arg
  let d := 2 / ‖z‖
  have pos : 0 < ‖z‖ := by linarith
  have hd : 0 < d := by unfold d; positivity
  have small : d < π/2 := lt_trans (show d < 1 from (div_lt_one pos).mpr hz)
    (by linarith [Real.pi_gt_three])
  have part (a b c e : ℝ) (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ e)
      (h : ∀ t ∈ Ioo b c, 0 < Real.cos (z.arg + t) ∧ Real.cos (z.arg + t) ≤ d) :
      c-b ≤ ∫ t in a..e, hit z t := by
    have m := integral_mono_on_of_le_Ioo hb (intervalIntegrable_const (c := (1 : ℝ)))
      (hit_int z b c) (by
        intro t ht
        obtain ⟨p,q⟩ := h t ht
        have hh : (z * dir t).re ∈ Ioc (0 : ℝ) 2 := by
          rw [projection]
          exact ⟨mul_pos pos p, by rw [mul_comm]; exact (le_div_iff₀ pos).mp q⟩
        exact le_of_eq (Set.indicator_of_mem
          (show t ∈ {t | (z * dir t).re ∈ Ioc (0 : ℝ) 2} from hh) (fun _ ↦ (1 : ℝ))).symm)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at m
    exact m.trans (integral_mono_interval ha hb hc
      (Filter.Eventually.of_forall fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t)
      (hit_int z a e))
  rw [show 2*π = 0 + 2*π by ring, hp.intervalIntegral_add_eq 0 s,
    ← integral_add_adjacent_intervals (hit_int z s (s + π/2)) (hit_int z _ _)]
  have p := part s s (s+d) (s+π/2) le_rfl (by linarith) (by linarith) (by
    rintro t ⟨h₁,h₂⟩
    dsimp [s] at *
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
    rw [← Real.sin_add_pi_div_two]
    exact (Real.sin_le (by linarith)).trans (by linarith))
  have q := part (s+π/2) (s+π-d) (s+π) (s+2*π) (by linarith) (by linarith)
    (by linarith [Real.pi_pos]) (by
    rintro t ⟨h₁,h₂⟩
    dsimp [s] at *
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
    rw [← Real.sin_pi_div_two_sub]
    exact (Real.sin_le (by linarith)).trans (by linarith))
  unfold d at *
  simp only [div_eq_mul_inv] at *
  linarith

private lemma count (hn : 3 ≤ n) {O : Fin n → ℂ} (h : NoThree O) (t : ℝ) :
    ∑ i, ∑ j, hit (O j - O i) t ≤ (n : ℝ) - 1 := by
  let u := dir t
  let f (i : Fin n) := (O i * u).re
  let J (i : Fin n) := univ.filter (fun j ↦ f j - f i ∈ Ioc (0 : ℝ) 2)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have eq (i : Fin n) : ∑ j, hit (O j - O i) t = ((J i).card : ℝ) := by
    simp only [J, f, u, hit, Set.indicator, mem_ofPred_eq, sub_mul, Complex.sub_re,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have ub (i : Fin n) : (J i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have a : f j - f i ∈ Ioc (0 : ℝ) 2 := (mem_filter.mp hj).2
    have b : f k - f i ∈ Ioc (0 : ℝ) 2 := (mem_filter.mp hk).2
    by_contra ne
    apply h u hu (f i + 1) i j k (by rintro rfl; simp at a) (by rintro rfl; simp at b) ne
    · simp [Meets, f]
    · change |f j - (f i + 1)| ≤ 1
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    · change |f k - (f i + 1)| ≤ 1
      rw [abs_le]; constructor <;> linarith [b.1, b.2]
  obtain ⟨m, hm, max⟩ := Finset.exists_max_image univ f
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have empty : J m = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact (not_lt.mpr (max i (mem_univ i))) (sub_pos.mp (mem_filter.mp hi).2.1)
  simp_rw [eq]
  rw [← Finset.add_sum_erase _ _ hm, empty, Finset.card_empty, Nat.cast_zero, zero_add]
  calc
    _ ≤ ∑ _i ∈ univ.erase m, (1 : ℝ) := Finset.sum_le_sum (fun i _ ↦ by exact_mod_cast ub i)
    _ = _ := by simp [card_erase_of_mem hm, Nat.cast_sub (show 1 ≤ n by omega)]

snip end

-- The diagonal terms vanish and each unordered pair occurs twice.
problem imo2002_p6 (hn : 3 ≤ n) (O : Fin n → ℂ) (h : NoThree O) :
    (∑ i, ∑ j, (dist (O i) (O j))⁻¹) / 2 ≤ ((n : ℝ) - 1) * π / 4 := by
  let g (i j : Fin n) := hit (O j - O i)
  have hi (i j : Fin n) : IntervalIntegrable (g i j) volume 0 (2*π) := hit_int _ _ _
  have hr (i : Fin n) : IntervalIntegrable (fun t ↦ ∑ j, g i j t) volume 0 (2*π) := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ (fun j _ ↦ hi i j)
  have ht : IntervalIntegrable (fun t ↦ ∑ i, ∑ j, g i j t) volume 0 (2*π) := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ (fun i _ ↦ hr i)
  have up := intervalIntegral.integral_mono (by positivity) ht
    (intervalIntegrable_const (c := (n : ℝ) - 1)) (count hn h)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_finsetSum (fun i _ ↦ hr i)] at up
  have lo : 4 * (∑ i, ∑ j, (dist (O i) (O j))⁻¹) ≤ (2 * π) * ((n : ℝ) - 1) := by
    refine le_trans ?_ up
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, intervalIntegral.integral_finsetSum (fun j _ ↦ hi i j)]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j
      simp [g, hit]
    · rw [dist_eq_norm_sub']
      exact angular _ (separated hn h hij)
  linarith

end Imo2002P6
