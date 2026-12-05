/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: spertuzz
-/
module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .NumberTheory] }

/-!
# International Mathematical Olympiad 1987, Problem 5

Let n be an integer greater than or equal to 3. Prove that there is a set of n points in
the plane such that the distance between any two points is irrational and each set of three
points determines a non-degenerate triangle with rational area.
-/

namespace Imo1987P5

abbrev Point := EuclideanSpace ℝ (Fin 2)

snip begin

/-
We take the points `(k, k²)` for `k = 0, 1, ..., n - 1`.

The squared distance between `(a, a²)` and `(b, b²)` is `(a - b)² (1 + (a + b)²)`,
and `1 + (a + b)²` is not a perfect square, so the distance is irrational.

The area of the triangle with vertices `(a, a²)`, `(b, b²)`, `(c, c²)` is
`|(b - a)(c - a)(c - b)| / 2`, which is rational and nonzero.
-/

/-- The point `(k, k²)` on the parabola `y = x²`. -/
noncomputable def pt (k : ℕ) : Point := !₂[(k : ℝ), (k : ℝ) ^ 2]

lemma pt_injective : Function.Injective pt := by
  intro a b h
  have h0 := congrArg (· 0) h
  simpa [pt] using h0

lemma dist_sq (a b : ℕ) :
    dist (pt a) (pt b) ^ 2 = ((a : ℝ) - b) ^ 2 + ((a : ℝ) ^ 2 - b ^ 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [pt, Real.dist_eq, sq_abs]

lemma one_add_sq_not_isSquare (s : ℕ) (hs : 0 < s) : ¬IsSquare (1 + s ^ 2) := by
  rintro ⟨q, hq⟩
  have h1 : s < q := by nlinarith
  have h2 : q < s + 1 := by nlinarith
  lia

lemma dist_irrational {a b : ℕ} (hab : a ≠ b) : Irrational (dist (pt a) (pt b)) := by
  have h : dist (pt a) (pt b) =
      ((|(a : ℤ) - b| : ℤ) : ℝ) * √((1 + (a + b) ^ 2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq]
    push_cast
    rw [← Real.sqrt_sq (abs_nonneg ((a : ℝ) - b)), ← Real.sqrt_mul (sq_nonneg _), sq_abs]
    congr 1
    ring
  rw [h, irrational_intCast_mul_iff, irrational_sqrt_natCast_iff]
  exact ⟨abs_ne_zero.mpr (sub_ne_zero.mpr (mod_cast hab)),
    one_add_sq_not_isSquare _ (by lia)⟩

lemma affineIndependent_pt {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![pt a, pt b, pt c] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro h
  rw [collinear_iff_of_mem (p₀ := pt a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r₁, h₁⟩ := hv (pt b) (by simp)
  obtain ⟨r₂, h₂⟩ := hv (pt c) (by simp)
  have h10 := congrArg (· 0) h₁
  have h11 := congrArg (· 1) h₁
  have h20 := congrArg (· 0) h₂
  have h21 := congrArg (· 1) h₂
  simp only [pt, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21
  have key : ((b : ℝ) - a) * (c - a) * (c - b) = 0 := by
    linear_combination ((c : ℝ) ^ 2 - a ^ 2) * h10 + r₁ * v 0 * h21
      - ((b : ℝ) ^ 2 - a ^ 2) * h20 - r₂ * v 0 * h11
  have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (mod_cast hab.symm)
  have hca : (c : ℝ) - a ≠ 0 := sub_ne_zero.mpr (mod_cast hac.symm)
  have hcb : (c : ℝ) - b ≠ 0 := sub_ne_zero.mpr (mod_cast hbc.symm)
  exact mul_ne_zero (mul_ne_zero hba hca) hcb key

lemma volume_pt {a b c : ℕ} (h : AffineIndependent ℝ ![pt a, pt b, pt c]) :
    (⟨_, h⟩ : Affine.Triangle ℝ Point).volume =
      |((b : ℝ) - a) * (c - a) * (c - b)| / 2 := by
  set t : Affine.Triangle ℝ Point := ⟨_, h⟩
  set x := dist (pt a) (pt b)
  set y := dist (pt a) (pt c)
  set z := dist (pt b) (pt c)
  -- Heron's formula
  have hH : t.volume ^ 2 = (x + y + z) / 2 * ((x + y + z) / 2 - x) *
      ((x + y + z) / 2 - y) * ((x + y + z) / 2 - z) :=
    t.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
  have hx : x ^ 2 = _ := dist_sq a b
  have hy : y ^ 2 = _ := dist_sq a c
  have hz : z ^ 2 = _ := dist_sq b c
  refine (sq_eq_sq₀ t.volume_pos.le (by positivity)).mp ?_
  rw [div_pow, sq_abs, hH,
    show (x + y + z) / 2 * ((x + y + z) / 2 - x) * ((x + y + z) / 2 - y) *
        ((x + y + z) / 2 - z) =
      (2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2
        - (x ^ 2) ^ 2 - (y ^ 2) ^ 2 - (z ^ 2) ^ 2) / 16 by ring,
    hx, hy, hz]
  ring

snip end

problem imo1987_p5 (n : ℕ) (_hn : 3 ≤ n) :
    ∃ S : Finset Point, S.card = n ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Irrational (dist a b)) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ∃ h : AffineIndependent ℝ ![a, b, c],
          ∃ q : ℚ, (⟨![a, b, c], h⟩ : Affine.Triangle ℝ Point).volume = q) := by
  refine ⟨(Finset.range n).map ⟨pt, pt_injective⟩, by simp, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hq
    exact dist_irrational (fun hab ↦ hpq (by rw [hab]))
  · intro p hp q hq r hr hpq hpr hqr
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hr
    have h : AffineIndependent ℝ ![pt a, pt b, pt c] :=
      affineIndependent_pt (fun hab ↦ hpq (by rw [hab])) (fun hac ↦ hpr (by rw [hac]))
        (fun hbc ↦ hqr (by rw [hbc]))
    refine ⟨h, |((b : ℚ) - a) * (c - a) * (c - b)| / 2, ?_⟩
    refine (volume_pt h).trans ?_
    push_cast
    rfl

end Imo1987P5
