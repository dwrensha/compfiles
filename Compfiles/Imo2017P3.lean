/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
}

/-!
# International Mathematical Olympiad 2017, Problem 3

A hunter and an invisible rabbit play a game in the Euclidean plane.
The rabbit's starting point, A₀, and the hunter's starting point, B₀,
are the same. After n − 1 rounds of the game, the rabbit is at point
A_{n−1} and the hunter is at point B_{n−1}. In the n-th round of the game,
three things occur in order:

(i) The rabbit moves invisibly to a point Aₙ such that the distance
    between A_{n−1} and Aₙ is exactly 1.
(ii) A tracking device reports a point Pₙ to the hunter. The only
    guarantee provided by the tracking device to the hunter is that the
    distance between Pₙ and Aₙ is at most 1.
(iii) The hunter moves visibly to a point Bₙ such that the distance
    between B_{n−1} and Bₙ is exactly 1.

Is it always possible, no matter how the rabbit moves, and no matter what
points are reported by the tracking device, for the hunter to choose her
moves so that after 10⁹ rounds she can ensure that the distance between
her and the rabbit is at most 100?

-/

namespace Imo2017P3

open InnerProductSpace

/-- Points of the Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The number of rounds in the game. -/
def totalRounds : ℕ := 10 ^ 9

/-- A hunter strategy: given the list of points reported by the tracking
device in rounds `1, ..., n` (in chronological order), choose the hunter's
position `Bₙ`. The hunter's move may depend only on the reported points,
not on the rabbit's actual positions. -/
abbrev Strategy := List Pt → Pt

/-- A strategy is valid if the hunter starts at the common starting point
`0` and moves by exactly `1` in every round, whatever is reported. -/
def ValidStrategy (σ : Strategy) : Prop :=
  σ [] = 0 ∧ ∀ (L : List Pt) (q : Pt), dist (σ L) (σ (L ++ [q])) = 1

/-- The reports made in rounds `1, ..., n`, as a list in chronological order. -/
def reportList (p : ℕ → Pt) : ℕ → List Pt
  | 0 => []
  | (n + 1) => reportList p n ++ [p (n + 1)]

/-- The hunter's position after round `n` when using strategy `σ` against
the reported points `p 1, ..., p n`. -/
def hunterPos (σ : Strategy) (p : ℕ → Pt) (n : ℕ) : Pt := σ (reportList p n)

/-- A rabbit path is valid if it starts at the common starting point `0`
and moves by exactly `1` in every round. -/
def ValidRabbit (A : ℕ → Pt) : Prop :=
  A 0 = 0 ∧ ∀ n, dist (A n) (A (n + 1)) = 1

/-- The reported points are valid for a rabbit path if each report is
within distance `1` of the rabbit's actual position. -/
def ValidReports (A p : ℕ → Pt) : Prop :=
  ∀ n, 1 ≤ n → dist (p n) (A n) ≤ 1

snip begin

/-!
The answer is **no**: for every valid hunter strategy, the rabbit and tracking
device can force the distance after `10⁹` rounds to exceed `100`.
We run `2,000,000` phases of fixed length `L = 500` (so `500 * 2,000,000 = 10⁹`).
In each phase, starting with rabbit at `a` and hunter at `b`:
- If `dist a b ≤ 101`, the rabbit runs in a straight line to one of `a + t • u ± w`
  (where `t = √(500² - 1)` and `{u, w}` is an orthonormal frame with `u` pointing from
  `b` to `a`), while the device reports points along `a + t • u`. Choosing the endpoint
  farther from the hunter's final position increases `dist²` by at least `1/2`.
- If `dist a b > 101`, the rabbit runs straight away from `b` to `a + 500 • u` with
  honest reports; by the triangle inequality the distance stays at least `dist a b > 101`.
-/

noncomputable section

private lemma reportList_congr {p q : ℕ → Pt} {N : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ N → p k = q k) :
    reportList p N = reportList q N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp [reportList, ih (fun k h1 h2 ↦ h k h1 (by omega)), h (N + 1) (by omega) le_rfl]

private lemma dist_hunterPos_add (σ : Strategy) (hσ : ValidStrategy σ) (p : ℕ → Pt) (N L : ℕ) :
    dist (hunterPos σ p N) (hunterPos σ p (N + L)) ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : dist (hunterPos σ p (N + L)) (hunterPos σ p (N + L + 1)) = 1 :=
      hσ.2 (reportList p (N + L)) (p (N + L + 1))
    have h2 := dist_triangle (hunterPos σ p N) (hunterPos σ p (N + L)) (hunterPos σ p (N + L + 1))
    rw [← Nat.add_assoc]
    push_cast
    linarith

/-- An orthonormal frame `{u, w}` in `ℝ²` with `u` pointing from `b` to `a`. -/
private lemma frame_exists (a b : Pt) :
    ∃ u w : Pt, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧
      (∀ v : Pt, v = ⟪v, u⟫_ℝ • u + ⟪v, w⟫_ℝ • w) ∧ b = a - dist a b • u := by
  have inner_coord (x y : Pt) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
  have norm_sq_coord (x : Pt) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have of_unit (u : Pt) (hu : ‖u‖ = 1) :
      ∃ w : Pt, ‖w‖ = 1 ∧ ⟪u, w⟫_ℝ = 0 ∧ ∀ v : Pt, v = ⟪v, u⟫_ℝ • u + ⟪v, w⟫_ℝ • w := by
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := norm_sq_coord u; rw [hu] at this; linarith
    refine ⟨!₂[-u 1, u 0], ?_, ?_, fun v ↦ ?_⟩
    · have hsq : ‖(!₂[-u 1, u 0] : Pt)‖ ^ 2 = 1 ^ 2 := by
        rw [norm_sq_coord]; simp; linarith
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · rw [inner_coord]; simp; ring
    · apply PiLp.ext
      rw [Fin.forall_fin_two]
      constructor
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_coord,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -(v 0) * hu2
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_coord,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -(v 1) * hu2
  by_cases hab : a = b
  · subst hab
    have hu : ‖(!₂[(1 : ℝ), 0] : Pt)‖ = 1 := by
      have hsq : ‖(!₂[(1 : ℝ), 0] : Pt)‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_coord]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    obtain ⟨w, hw, huw, hspan⟩ := of_unit _ hu
    exact ⟨!₂[1, 0], w, hu, hw, huw, hspan, by simp⟩
  · have hdpos : 0 < dist a b := dist_pos.mpr hab
    let u : Pt := (dist a b)⁻¹ • (a - b)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos),
        ← dist_eq_norm, inv_mul_cancel₀ hdpos.ne']
    obtain ⟨w, hw, huw, hspan⟩ := of_unit u hu
    refine ⟨u, w, hu, hw, huw, hspan, ?_⟩
    simp only [u, smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    abel

/-- Analytic core: with `n ≥ 4d` and `s ≥ n - 1/n`, if `(h₁ + d)² + h₂² ≤ n²` then
`d² + 1/2 ≤ (h₁ - s)² + h₂² + 1`. -/
private lemma core_ineq {n d h₁ h₂ s : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ d) (hnd : 4 * d ≤ n)
    (hs : n - 1 / n ≤ s) (hH : (h₁ + d) ^ 2 + h₂ ^ 2 ≤ n ^ 2) :
    d ^ 2 + 1 / 2 ≤ (h₁ - s) ^ 2 + h₂ ^ 2 + 1 := by
  by_cases hd2 : d ^ 2 ≤ 1 / 2
  · nlinarith [sq_nonneg (h₁ - s), sq_nonneg h₂]
  · push Not at hd2
    have hnpos : 0 < n := by linarith
    have hh1 : h₁ + d ≤ n := by nlinarith [sq_nonneg h₂]
    have hnt : n * (1 / n) = 1 := mul_one_div_cancel hnpos.ne'
    have hnd1 : 1 < n * d := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 4 * d by linarith) hd]
    have hdpos : 0 < d - 1 / n := by
      have : 0 < n * (d - 1 / n) := by nlinarith
      exact pos_of_mul_pos_right this hnpos.le
    have hge : d - 1 / n ≤ s - h₁ := by linarith
    have hsq : (d - 1 / n) ^ 2 ≤ (s - h₁) ^ 2 := by nlinarith
    have het : 4 * d * (1 / n) ≤ 1 := by
      have : 0 ≤ (n - 4 * d) * (1 / n) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    nlinarith [sq_nonneg h₂, sq_nonneg (1 / n)]

/-- Geometry of one escape phase: whichever point `H` within distance `n` of `b` the hunter
reaches, its squared distance to at least one of `a + (s • u ± w)` is at least `dist a b ^ 2 + 1/2`. -/
private lemma phase_geom {a b H u w : Pt} {n s : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
    (hspan : ∀ v : Pt, v = ⟪v, u⟫_ℝ • u + ⟪v, w⟫_ℝ • w)
    (hb : b = a - dist a b • u)
    (hn : 1 ≤ n) (hnd : 4 * dist a b ≤ n) (hs : n - 1 / n ≤ s) (hH : dist b H ≤ n) :
    dist a b ^ 2 + 1 / 2 ≤
      max (dist (a + (s • u + w)) H ^ 2) (dist (a + (s • u - w)) H ^ 2) := by
  have pyth (α β : ℝ) : ‖α • u + β • w‖ ^ 2 = α ^ 2 + β ^ 2 := by
    have h1 : ‖α • u‖ ^ 2 = α ^ 2 := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    have h2 : ‖β • w‖ ^ 2 = β ^ 2 := by rw [norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
    have h3 : ⟪α • u, β • w⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, huw]; ring
    rw [norm_add_sq_real, h1, h2, h3]; ring
  set h₁ := ⟪H - a, u⟫_ℝ
  set h₂ := ⟪H - a, w⟫_ℝ
  have hsH : H - a = h₁ • u + h₂ • w := hspan (H - a)
  have dH1 : dist (a + (s • u + w)) H ^ 2 = (h₁ - s) ^ 2 + (h₂ - 1) ^ 2 := by
    rw [dist_comm, dist_eq_norm]
    have : H - (a + (s • u + w)) = (h₁ - s) • u + (h₂ - 1) • w := by
      rw [show H - (a + (s • u + w)) = (H - a) - s • u - w by abel, hsH, sub_smul, sub_smul, one_smul]
      abel
    rw [this, pyth]
  have dH2 : dist (a + (s • u - w)) H ^ 2 = (h₁ - s) ^ 2 + (h₂ + 1) ^ 2 := by
    rw [dist_comm, dist_eq_norm]
    have : H - (a + (s • u - w)) = (h₁ - s) • u + (h₂ + 1) • w := by
      rw [show H - (a + (s • u - w)) = (H - a) - s • u + w by abel, hsH, add_smul, sub_smul, one_smul]
      abel
    rw [this, pyth]
  have dHb : dist b H ^ 2 = (h₁ + dist a b) ^ 2 + h₂ ^ 2 := by
    rw [dist_comm, dist_eq_norm]
    have : H - b = (h₁ + dist a b) • u + h₂ • w := by
      conv_lhs => rw [hb]
      rw [show H - (a - dist a b • u) = (H - a) + dist a b • u by abel, hsH, add_smul]
      abel
    rw [this, pyth]
  have hH2 : (h₁ + dist a b) ^ 2 + h₂ ^ 2 ≤ n ^ 2 := by
    rw [← dHb]; exact pow_le_pow_left₀ dist_nonneg hH 2
  have hcore := core_ineq hn dist_nonneg hnd hs hH2
  have hm1 := le_max_left (dist (a + (s • u + w)) H ^ 2) (dist (a + (s • u - w)) H ^ 2)
  have hm2 := le_max_right (dist (a + (s • u + w)) H ^ 2) (dist (a + (s • u - w)) H ^ 2)
  nlinarith

/-- One straight-line segment `k ↦ a + (k / 500) • v` takes unit steps when `‖v‖ = 500`. -/
private lemma line_step {a v : Pt} (hv : ‖v‖ = 500) (k : ℕ) :
    dist (a + ((k : ℝ) / 500) • v) (a + (((k + 1 : ℕ) : ℝ) / 500) • v) = 1 := by
  have hsub : a + (((k + 1 : ℕ) : ℝ) / 500) • v - (a + ((k : ℝ) / 500) • v) =
      ((1 : ℝ) / 500) • v := by
    push_cast
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; ring
  rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num), hv]
  norm_num

/-- By induction on `m`, the rabbit and device can play `500 * m` rounds so that at round `500 * m`
the squared distance to the hunter is at least `min (101²) (m / 2)`. -/
private lemma phases_exist (σ : Strategy) (hσ : ValidStrategy σ) (m : ℕ) :
    ∃ A p : ℕ → Pt,
      A 0 = 0 ∧
      (∀ k < 500 * m, dist (A k) (A (k + 1)) = 1) ∧
      (∀ k, 1 ≤ k → k ≤ 500 * m → dist (p k) (A k) ≤ 1) ∧
      min (101 ^ 2 : ℝ) ((m : ℝ) / 2) ≤
        dist (A (500 * m)) (hunterPos σ p (500 * m)) ^ 2 := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, rfl, by simp, fun k h1 h2 ↦ by omega, ?_⟩
    simp [hunterPos, reportList, hσ.1]
  | succ m ih =>
    obtain ⟨A, p, hA0, hAstep, hprep, hdist⟩ := ih
    set N := 500 * m
    set a := A N
    set b := hunterPos σ p N
    obtain ⟨u, w, hu, hw, huw, hspan, hb⟩ := frame_exists a b
    -- Helper to extend `(A, p)` over `[N, N + 500]` along straight lines `v` and `v_rep`.
    have mk_ext (v v_rep : Pt) (hv : ‖v‖ = 500) (hdiff : ‖v_rep - v‖ ≤ 1) :
        let A' : ℕ → Pt := fun k ↦ if k ≤ N then A k else a + (((k - N : ℕ) : ℝ) / 500) • v
        let p' : ℕ → Pt := fun k ↦ if k ≤ N then p k else a + (((k - N : ℕ) : ℝ) / 500) • v_rep
        A' 0 = 0 ∧
        (∀ k < 500 * (m + 1), dist (A' k) (A' (k + 1)) = 1) ∧
        (∀ k, 1 ≤ k → k ≤ 500 * (m + 1) → dist (p' k) (A' k) ≤ 1) ∧
        A' (500 * (m + 1)) = a + v ∧
        hunterPos σ p' N = b := by
      intro A' p'
      refine ⟨by simp [A', hA0], ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hkN : k + 1 ≤ N
        · have hkN' : k ≤ N := by omega
          simp only [A', hkN, hkN', ite_true]
          exact hAstep k (by omega)
        · by_cases hkEq : k = N
          · subst hkEq
            simp only [A', le_refl, ite_true, show ¬(N + 1 ≤ N) by omega, ite_false,
              Nat.add_sub_cancel_left]
            simpa [a] using line_step (a := a) hv 0
          · have h1 : ¬(k ≤ N) := by omega
            have h2 : ¬(k + 1 ≤ N) := by omega
            simp only [A', h1, h2, ite_false, show k + 1 - N = (k - N) + 1 by omega]
            exact line_step hv (k - N)
      · intro k h1 hk
        by_cases hkN : k ≤ N
        · simp only [A', p', hkN, ite_true]
          exact hprep k h1 hkN
        · simp only [A', p', hkN, ite_false]
          have hsub : a + (((k - N : ℕ) : ℝ) / 500) • v_rep -
              (a + (((k - N : ℕ) : ℝ) / 500) • v) =
              (((k - N : ℕ) : ℝ) / 500) • (v_rep - v) := by
            rw [add_sub_add_left_eq_sub, smul_sub]
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have hle1 : ((k - N : ℕ) : ℝ) / 500 ≤ 1 := by
            rw [div_le_one (by norm_num)]
            exact_mod_cast (show k - N ≤ 500 by omega)
          nlinarith [norm_nonneg (v_rep - v)]
      · have hN1 : ¬(500 * (m + 1) ≤ N) := by omega
        have hsub : 500 * (m + 1) - N = 500 := by omega
        simp [A', hN1, hsub]
      · simp only [hunterPos, b]
        congr 1
        exact reportList_congr fun k _ hkN ↦ by simp [p', hkN]
    by_cases hle : dist a b ≤ 101
    · -- Escape phase: report along `t • u`, run to `a + (t • u ± w)`.
      set t : ℝ := Real.sqrt (500 ^ 2 - 1)
      have ht2 : t ^ 2 = 500 ^ 2 - 1 := Real.sq_sqrt (by norm_num)
      have hts : 500 - 1 / 500 ≤ t := by
        apply Real.le_sqrt_of_sq_le; norm_num
      have hnorm (s : ℝ) (hs : s ^ 2 = 1) : ‖t • u + s • w‖ = 500 := by
        have h1 : ‖t • u‖ ^ 2 = t ^ 2 := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
        have h2 : ‖s • w‖ ^ 2 = 1 := by rw [norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs, hs]
        have h3 : ⟪t • u, s • w⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, huw]; ring
        have hsq : ‖t • u + s • w‖ ^ 2 = 500 ^ 2 := by rw [norm_add_sq_real, h1, h2, h3, ht2]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      let p' : ℕ → Pt := fun k ↦ if k ≤ N then p k else a + (((k - N : ℕ) : ℝ) / 500) • (t • u)
      set H := hunterPos σ p' (500 * (m + 1))
      have hp'N : hunterPos σ p' N = b := by
        simp only [hunterPos, b]
        exact congrArg σ (reportList_congr fun k _ hkN ↦ by simp [p', hkN])
      have hHreach : dist b H ≤ 500 := by
        rw [← hp'N, show H = hunterPos σ p' (N + 500) from by simp [H, N]; ring_nf]
        exact_mod_cast dist_hunterPos_add σ hσ p' N 500
      have hpg := phase_geom hu hw huw hspan hb (by norm_num : (1 : ℝ) ≤ 500)
        (by linarith) hts hHreach
      have hgrow : min (101 ^ 2 : ℝ) (((m + 1 : ℕ) : ℝ) / 2) ≤ dist a b ^ 2 + 1 / 2 := by
        push_cast
        have : min (101 ^ 2 : ℝ) (((m : ℝ) + 1) / 2) ≤ min (101 ^ 2 : ℝ) ((m : ℝ) / 2) + 1 / 2 := by
          rcases le_total (101 ^ 2 : ℝ) ((m : ℝ) / 2) with h | h
          · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (by linarith)
          · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by linarith)
        linarith
      rcases le_total (dist (a + (t • u + w)) H ^ 2) (dist (a + (t • u - w)) H ^ 2) with hc | hc
      · -- Choose `v = t • u - w`.
        have hv : ‖t • u - w‖ = 500 := by
          simpa [sub_eq_add_neg] using hnorm (-1) (by norm_num)
        have hdiff : ‖t • u - (t • u - w)‖ ≤ 1 := by simp [hw]
        obtain ⟨h0, hstep, hrep, hend, _⟩ := mk_ext (t • u - w) (t • u) hv hdiff
        refine ⟨fun k ↦ if k ≤ N then A k else a + (((k - N : ℕ) : ℝ) / 500) • (t • u - w),
          p', h0, hstep, hrep, ?_⟩
        rw [hend]; rw [max_eq_right hc] at hpg
        linarith
      · -- Choose `v = t • u + w`.
        have hv : ‖t • u + w‖ = 500 := by simpa using hnorm 1 (by norm_num)
        have hdiff : ‖t • u - (t • u + w)‖ ≤ 1 := by simp [hw]
        obtain ⟨h0, hstep, hrep, hend, _⟩ := mk_ext (t • u + w) (t • u) hv hdiff
        refine ⟨fun k ↦ if k ≤ N then A k else a + (((k - N : ℕ) : ℝ) / 500) • (t • u + w),
          p', h0, hstep, hrep, ?_⟩
        rw [hend]; rw [max_eq_left hc] at hpg
        linarith
    · -- Maintenance phase (`dist a b > 101`): run straight away from `b` with honest reports.
      push Not at hle
      have hv : ‖(500 : ℝ) • u‖ = 500 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu, mul_one]
      have hdiff : ‖(500 : ℝ) • u - (500 : ℝ) • u‖ ≤ 1 := by simp
      obtain ⟨h0, hstep, hrep, hend, hp'N⟩ := mk_ext ((500 : ℝ) • u) ((500 : ℝ) • u) hv hdiff
      let q : ℕ → Pt := fun k ↦ if k ≤ N then p k else a + (((k - N : ℕ) : ℝ) / 500) • ((500 : ℝ) • u)
      refine ⟨fun k ↦ if k ≤ N then A k else a + (((k - N : ℕ) : ℝ) / 500) • ((500 : ℝ) • u),
        q, h0, hstep, hrep, ?_⟩
      rw [hend]
      set H := hunterPos σ q (500 * (m + 1))
      have hHreach : dist b H ≤ 500 := by
        change hunterPos σ q N = b at hp'N
        rw [← hp'N, show H = hunterPos σ q (N + 500) from by simp [H, N]; ring_nf]
        exact_mod_cast dist_hunterPos_add σ hσ q N 500
      have hfar : dist (a + (500 : ℝ) • u) b = dist a b + 500 := by
        conv_lhs => rw [hb]
        have : a + (500 : ℝ) • u - (a - dist a b • u) = (dist a b + 500) • u := by
          rw [add_smul]; abel
        rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith), hu, mul_one]
      have htri := dist_triangle (a + (500 : ℝ) • u) H b
      have hge : 101 ≤ dist (a + (500 : ℝ) • u) H := by
        rw [dist_comm H b] at htri; linarith
      exact le_trans (min_le_left _ _) (by nlinarith)

private lemma adversary (σ : Strategy) (hσ : ValidStrategy σ) :
    ∃ A p : ℕ → Pt, ValidRabbit A ∧ ValidReports A p ∧
      100 < dist (A totalRounds) (hunterPos σ p totalRounds) := by
  obtain ⟨A, p, hA0, hAstep, hprep, hdist⟩ := phases_exist σ hσ 2000000
  have htot : 500 * 2000000 = totalRounds := by norm_num [totalRounds]
  rw [htot] at hAstep hprep hdist
  -- Extend `(A, p)` past `totalRounds` by walking horizontally with honest reports.
  let e₀ : Pt := !₂[(1 : ℝ), 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let A' : ℕ → Pt := fun n ↦
    if n ≤ totalRounds then A n else A totalRounds + ((n - totalRounds : ℕ) : ℝ) • e₀
  let p' : ℕ → Pt := fun n ↦ if n ≤ totalRounds then p n else A' n
  refine ⟨A', p', ⟨by simp only [A', Nat.zero_le, ite_true, hA0], fun n ↦ ?_⟩, fun n hn ↦ ?_, ?_⟩
  · by_cases h1 : n + 1 ≤ totalRounds
    · simp only [A', h1, show n ≤ totalRounds by omega, ite_true]
      exact hAstep n (by omega)
    · by_cases h2 : n = totalRounds
      · subst h2
        simp only [A', le_refl, ite_true, show ¬(totalRounds + 1 ≤ totalRounds) by omega,
          ite_false, Nat.add_sub_cancel_left, Nat.cast_one, one_smul]
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, he₀]
      · have h3 : ¬(n ≤ totalRounds) := by omega
        simp only [A', h1, h3, ite_false, show n + 1 - totalRounds = (n - totalRounds) + 1 by omega]
        have hsub : A totalRounds + (((n - totalRounds) + 1 : ℕ) : ℝ) • e₀ -
            (A totalRounds + ((n - totalRounds : ℕ) : ℝ) • e₀) = e₀ := by
          push_cast; rw [add_sub_add_left_eq_sub, add_smul, one_smul]; abel
        rw [dist_comm, dist_eq_norm, hsub, he₀]
  · by_cases h1 : n ≤ totalRounds
    · simp only [A', p', h1, ite_true]; exact hprep n hn h1
    · simp only [p', h1, ite_false, dist_self, zero_le_one]
  · have hpos : hunterPos σ p' totalRounds = hunterPos σ p totalRounds := by
      simp only [hunterPos]
      exact congrArg σ (reportList_congr fun k _ hk ↦ by simp only [p', hk, ite_true])
    have hAeq : A' totalRounds = A totalRounds := by simp only [A', le_refl, ite_true]
    rw [hAeq, hpos]
    have h101 : (101 ^ 2 : ℝ) ≤ dist (A totalRounds) (hunterPos σ p totalRounds) ^ 2 := by
      refine le_trans ?_ hdist
      norm_num
    nlinarith [dist_nonneg (x := A totalRounds) (y := hunterPos σ p totalRounds)]

end

snip end

/-- The answer to the question "can the hunter always ensure that the distance
between her and the rabbit becomes at most 100?" -/
determine does_exist : Bool := false

problem imo2017_p3 :
    if does_exist then
      ∃ σ : Strategy, ValidStrategy σ ∧
        ∀ A p : ℕ → Pt, ValidRabbit A → ValidReports A p →
          dist (A totalRounds) (hunterPos σ p totalRounds) ≤ 100
    else
      ¬ ∃ σ : Strategy, ValidStrategy σ ∧
        ∀ A p : ℕ → Pt, ValidRabbit A → ValidReports A p →
          dist (A totalRounds) (hunterPos σ p totalRounds) ≤ 100 := by
  change ¬ ∃ σ : Strategy, ValidStrategy σ ∧
        ∀ A p : ℕ → Pt, ValidRabbit A → ValidReports A p →
          dist (A totalRounds) (hunterPos σ p totalRounds) ≤ 100
  rintro ⟨σ, hσ, hgua⟩
  obtain ⟨A, p, hA, hp, hdist⟩ := adversary σ hσ
  exact absurd (hgua A p hA hp) (not_le.mpr hdist)

end Imo2017P3
