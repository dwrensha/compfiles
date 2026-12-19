/-
Copyright (c) 2023 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw, Kimi K3
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.NumberTheory] }

/-!
# International Mathematical Olympiad 2017, Problem 6

A point (x,y) ∈ ℤ × ℤ is called primitive if gcd(x,y) = 1.
Let S be a finite set of primitive points.
Prove that there exists n > 0 and integers a₀,a₁,...,aₙ
such that

  a₀xⁿ + a₁xⁿ⁻¹y + a₂xⁿ⁻²y² + ... + aₙ₋₁xyⁿ⁻¹ + aₙyⁿ = 1

for each (x,y) ∈ S.
-/

namespace Imo2017P6

snip begin

/-- A function `ℤ → ℤ → ℤ` is a homogeneous form of degree `n` if it is given by
`∑ i ∈ range (n + 1), a i * x^i * y^(n - i)` for some integer coefficients `a`. -/
def IsForm (n : ℕ) (f : ℤ → ℤ → ℤ) : Prop :=
  ∃ a : ℕ → ℤ, ∀ x y, f x y = ∑ i ∈ Finset.range (n + 1), a i * x ^ i * y ^ (n - i)

namespace IsForm

lemma const (c : ℤ) : IsForm 0 (fun _ _ => c) :=
  ⟨fun _ => c, fun _ _ => by simp⟩

lemma linear (u v : ℤ) : IsForm 1 (fun x y => u * x + v * y) :=
  ⟨fun i => if i = 0 then v else u, fun x y => by
    simp [Finset.sum_range_succ]; ring⟩

lemma add {n : ℕ} {f g : ℤ → ℤ → ℤ} (hf : IsForm n f) (hg : IsForm n g) :
    IsForm n (fun x y => f x y + g x y) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun i => a i + b i, fun x y => ?_⟩
  dsimp only
  rw [ha, hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma const_mul {n : ℕ} (c : ℤ) {f : ℤ → ℤ → ℤ} (hf : IsForm n f) :
    IsForm n (fun x y => c * f x y) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => c * a i, fun x y => ?_⟩
  dsimp only
  rw [ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum {ι : Type*} (s : Finset ι) {n : ℕ} (F : ι → ℤ → ℤ → ℤ)
    (hF : ∀ i ∈ s, IsForm n (F i)) :
    IsForm n (fun x y => ∑ i ∈ s, F i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun x y => by simp⟩
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

lemma mul_x {n : ℕ} {f : ℤ → ℤ → ℤ} (hf : IsForm n f) :
    IsForm (n + 1) (fun x y => x * f x y) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => if i = 0 then 0 else a (i - 1), fun x y => ?_⟩
  dsimp only
  rw [ha, Finset.mul_sum]
  symm
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_add_right, pow_succ]; ring

lemma mul_y {n : ℕ} {f : ℤ → ℤ → ℤ} (hf : IsForm n f) :
    IsForm (n + 1) (fun x y => y * f x y) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => if i ≤ n then a i else 0, fun x y => ?_⟩
  dsimp only
  rw [ha, Finset.mul_sum]
  symm
  rw [Finset.sum_range_succ, ite_eq_right (Nat.not_succ_le_self n), zero_mul, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ite_eq_left hi', Nat.succ_sub hi', pow_succ]; ring

lemma mul_x_pow_y_pow {n : ℕ} (i j : ℕ) {f : ℤ → ℤ → ℤ} (hf : IsForm n f) :
    IsForm (i + j + n) (fun x y => x ^ i * y ^ j * f x y) := by
  induction i with
  | zero =>
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      convert ih.mul_y using 1
      · omega
      · ext x y; rw [pow_succ]; ring
  | succ i ih =>
    convert ih.mul_x using 1
    · omega
    · ext x y; rw [pow_succ]; ring

lemma mul {m n : ℕ} {f g : ℤ → ℤ → ℤ} (hf : IsForm m f) (hg : IsForm n g) :
    IsForm (m + n) (fun x y => f x y * g x y) := by
  obtain ⟨a, ha⟩ := hf
  have hsum : IsForm (m + n) (fun x y =>
      ∑ i ∈ Finset.range (m + 1), a i * (x ^ i * y ^ (m - i) * g x y)) := by
    refine IsForm.sum _ _ fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h := (hg.mul_x_pow_y_pow i (m - i)).const_mul (a i)
    rwa [Nat.add_sub_cancel' hi'] at h
  convert hsum using 1
  ext x y
  rw [ha, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pow {n : ℕ} (k : ℕ) {f : ℤ → ℤ → ℤ} (hf : IsForm n f) :
    IsForm (k * n) (fun x y => f x y ^ k) := by
  induction k with
  | zero => simpa using IsForm.const 1
  | succ k ih =>
    have h := ih.mul hf
    convert h using 1
    · ring
    · ext x y; rw [pow_succ]

lemma prod {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → ℤ → ℤ → ℤ)
    (hF : ∀ i ∈ s, IsForm (d i) (F i)) :
    IsForm (∑ i ∈ s, d i) (fun x y => ∏ i ∈ s, F i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsForm.const 1
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have h := h1.mul h2
    convert h using 1
    · rw [Finset.sum_insert ha]
    · ext x y; rw [Finset.prod_insert ha]

lemma eval_neg_of_even {n : ℕ} {f : ℤ → ℤ → ℤ} (hf : IsForm n f) (hn : Even n) (x y : ℤ) :
    f (-x) (-y) = f x y := by
  obtain ⟨a, ha⟩ := hf
  rw [ha, ha]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (-1 : ℤ) ^ (i + (n - i)) = 1 := by
    rw [Nat.add_sub_cancel' hi']
    exact hn.neg_one_pow
  calc a i * (-x) ^ i * (-y) ^ (n - i)
      = a i * x ^ i * y ^ (n - i) * ((-1) ^ i * (-1) ^ (n - i)) := by
        rw [neg_pow, neg_pow]; ring
    _ = a i * x ^ i * y ^ (n - i) := by rw [← pow_add, h1]; ring

lemma zmod_scale {n p : ℕ} {f : ℤ → ℤ → ℤ} (hf : IsForm n f)
    {x y x' y' : ℤ} {c : ZMod p}
    (hx : (x' : ZMod p) = c * (x : ZMod p))
    (hy : (y' : ZMod p) = c * (y : ZMod p)) :
    (f x' y' : ZMod p) = c ^ n * (f x y : ZMod p) := by
  obtain ⟨a, ha⟩ := hf
  simp only [ha, Int.cast_sum, Int.cast_mul, Int.cast_pow, hx, hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  calc (a i : ZMod p) * (c ^ i * (x : ZMod p) ^ i) * (c ^ (n - i) * (y : ZMod p) ^ (n - i))
      = c ^ (i + (n - i)) * ((a i : ZMod p) * (x : ZMod p) ^ i * (y : ZMod p) ^ (n - i)) := by
        rw [pow_add]; ring
    _ = c ^ n * ((a i : ZMod p) * (x : ZMod p) ^ i * (y : ZMod p) ^ (n - i)) := by
        rw [Nat.add_sub_cancel' hi']

end IsForm

/-- If two primitive points have determinant zero, they are equal or antipodal. -/
lemma eq_or_neg_of_det_eq_zero {s₁ s₂ : ℤ × ℤ}
    (h₁ : IsCoprime s₁.1 s₁.2) (h₂ : IsCoprime s₂.1 s₂.2)
    (hdet : s₁.2 * s₂.1 - s₁.1 * s₂.2 = 0) : s₁ = s₂ ∨ s₁ = -s₂ := by
  have h : s₁.1 * s₂.2 = s₂.1 * s₁.2 := by linear_combination -hdet
  have hx : s₁.1 = s₂.1 ∨ s₁.1 = -s₂.1 := by
    have d1 : s₁.1 ∣ s₂.1 := h₁.dvd_of_dvd_mul_left ⟨s₂.2, by rw [mul_comm s₁.2 s₂.1]; exact h.symm⟩
    have d2 : s₂.1 ∣ s₁.1 := h₂.dvd_of_dvd_mul_left ⟨s₁.2, by rw [mul_comm s₂.2 s₁.1]; exact h⟩
    exact Int.natAbs_eq_natAbs_iff.mp
      (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr d1) (Int.natAbs_dvd_natAbs.mpr d2))
  have hy : s₁.2 = s₂.2 ∨ s₁.2 = -s₂.2 := by
    have d1 : s₁.2 ∣ s₂.2 := h₁.symm.dvd_of_dvd_mul_left ⟨s₂.1, by rw [mul_comm s₁.2 s₂.1]; exact h⟩
    have d2 : s₂.2 ∣ s₁.2 := h₂.symm.dvd_of_dvd_mul_left ⟨s₁.1, by rw [mul_comm s₂.2 s₁.1]; exact h.symm⟩
    exact Int.natAbs_eq_natAbs_iff.mp
      (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr d1) (Int.natAbs_dvd_natAbs.mpr d2))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (Prod.ext hx hy)
  · have hmul : s₂.1 * s₂.2 = 0 := by
      have : (2 : ℤ) * (s₂.1 * s₂.2) = 0 := by rw [hx, hy] at h; linear_combination h
      omega
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact Or.inr (Prod.ext (by simp [hx, h0]) hy)
    · exact Or.inl (Prod.ext hx (by simp [hy, h0]))
  · have hmul : s₂.1 * s₂.2 = 0 := by
      have : (2 : ℤ) * (s₂.1 * s₂.2) = 0 := by rw [hx, hy] at h; linear_combination -h
      omega
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact Or.inl (Prod.ext (by simp [hx, h0]) hy)
    · exact Or.inr (Prod.ext hx (by simp [hy, h0]))
  · exact Or.inr (Prod.ext hx hy)

/-- A primitive point does not reduce to `(0, 0)` modulo any prime `p`. -/
lemma not_both_zero_zmod {p : ℕ} [Fact p.Prime] {x y : ℤ} (h : IsCoprime x y) :
    (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0 := by
  by_contra h0
  push Not at h0
  have hpx : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0.1
  have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0.2
  obtain ⟨u, v, huv⟩ := h
  have hp1 : (p : ℤ) ∣ 1 := by rw [← huv]; exact hpx.linear_comb hpy u v
  exact (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit (isUnit_of_dvd_one hp1)

/-- If two primitive points have determinant divisible by a prime `p`, they are
nonzero scalar multiples of each other in `ZMod p`. -/
lemma exists_scale_zmod_of_dvd_det {p : ℕ} [Fact p.Prime] {s₁ s₂ : ℤ × ℤ}
    (h₁ : IsCoprime s₁.1 s₁.2) (h₂ : IsCoprime s₂.1 s₂.2)
    (hdvd : (p : ℤ) ∣ s₁.2 * s₂.1 - s₁.1 * s₂.2) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (s₂.1 : ZMod p) = c * (s₁.1 : ZMod p) ∧
      (s₂.2 : ZMod p) = c * (s₁.2 : ZMod p) := by
  have hdet : (s₁.2 : ZMod p) * s₂.1 = (s₁.1 : ZMod p) * s₂.2 := by
    have h0 : ((s₁.2 * s₂.1 - s₁.1 * s₂.2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hne₂ := not_both_zero_zmod (p := p) h₂
  rcases not_both_zero_zmod (p := p) h₁ with hx₁ | hy₁
  · refine ⟨(s₂.1 : ZMod p) / s₁.1, ?_, (div_mul_cancel₀ _ hx₁).symm, ?_⟩
    · intro hc
      have hx₂ : (s₂.1 : ZMod p) = 0 := by simpa [hc] using (div_mul_cancel₀ (s₂.1 : ZMod p) hx₁).symm
      have hy₂ : (s₂.2 : ZMod p) = 0 := by
        rw [hx₂, mul_zero] at hdet
        exact (mul_eq_zero.mp hdet.symm).resolve_left hx₁
      tauto
    · rw [div_mul_eq_mul_div, mul_comm (s₂.1 : ZMod p), hdet, mul_div_cancel_left₀ _ hx₁]
  · refine ⟨(s₂.2 : ZMod p) / s₁.2, ?_, ?_, (div_mul_cancel₀ _ hy₁).symm⟩
    · intro hc
      have hy₂ : (s₂.2 : ZMod p) = 0 := by simpa [hc] using (div_mul_cancel₀ (s₂.2 : ZMod p) hy₁).symm
      have hx₂ : (s₂.1 : ZMod p) = 0 := by
        rw [hy₂, mul_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left hy₁
      tauto
    · rw [div_mul_eq_mul_div, mul_comm (s₂.2 : ZMod p), ← hdet, mul_div_cancel_left₀ _ hy₁]

/-- By induction on `S`, construct a homogeneous form of positive even degree
evaluating to `1` on every point of `S`. -/
lemma exists_even_form (S : Finset (ℤ × ℤ)) (hS : ∀ s ∈ S, IsCoprime s.1 s.2) :
    ∃ d : ℕ, 0 < d ∧ Even d ∧ ∃ f : ℤ → ℤ → ℤ, IsForm d f ∧ ∀ s ∈ S, f s.1 s.2 = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨2, by omega, ⟨1, rfl⟩, fun x y => (1 * x + 0 * y) ^ 2, ?_, by simp⟩
    simpa using (IsForm.linear 1 0).pow 2
  | insert s₀ S hs₀ ih =>
    have hS_sub : ∀ s ∈ S, IsCoprime s.1 s.2 := fun s hs => hS s (Finset.mem_insert_of_mem hs)
    have hs₀_cop : IsCoprime s₀.1 s₀.2 := hS s₀ (Finset.mem_insert_self s₀ S)
    obtain ⟨d, hd_pos, hd_even, P, hP_form, hP_eval⟩ := ih hS_sub
    by_cases hneg : -s₀ ∈ S
    · -- `-s₀` is already in `S`, so `P` already evaluates to `1` at `s₀` by even degree.
      refine ⟨d, hd_pos, hd_even, P, hP_form, fun s hs => ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · have h1 := hP_eval (-s) hneg
        have h2 := hP_form.eval_neg_of_even hd_even s.1 s.2
        simpa using h2.symm.trans h1
      · exact hP_eval s hs'
    · -- `s₀` is not collinear with any point in `S`.
      let L : ℤ → ℤ → ℤ := fun x y => ∏ s ∈ S, (s.2 * x - s.1 * y)
      have hL_form : IsForm S.card L := by
        have h := IsForm.prod S (fun _ => 1) (fun s x y => s.2 * x + (-s.1) * y)
          (fun s _ => IsForm.linear s.2 (-s.1))
        simpa [L, sub_eq_add_neg] using h
      have hL_zero : ∀ s ∈ S, L s.1 s.2 = 0 := fun s hs =>
        Finset.prod_eq_zero hs (by ring)
      have hL_ne : L s₀.1 s₀.2 ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s hs hdet => ?_
        rcases eq_or_neg_of_det_eq_zero (hS_sub s hs) hs₀_cop hdet with rfl | rfl
        · exact hs₀ hs
        · exact hneg hs
      -- Key observation: `P(s₀)` and `L(s₀)` are coprime, because any prime `p ∣ L(s₀)`
      -- makes `s₀` a nonzero scalar multiple of some `s ∈ S` mod `p`, so `P(s₀) ≡ c^d P(s) = c^d ≠ 0`.
      have hcop : Nat.Coprime (P s₀.1 s₀.2).natAbs (L s₀.1 s₀.2).natAbs := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra h1
        obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
        have : Fact p.Prime := ⟨hpp⟩
        have hpP : (p : ℤ) ∣ P s₀.1 s₀.2 :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpdvd (Nat.gcd_dvd_left _ _)))
        have hpL : (p : ℤ) ∣ L s₀.1 s₀.2 :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hpdvd (Nat.gcd_dvd_right _ _)))
        obtain ⟨s, hs, hpdet⟩ := (Nat.prime_iff_prime_int.mp hpp).exists_mem_finset_dvd hpL
        obtain ⟨c, hc0, hx, hy⟩ := exists_scale_zmod_of_dvd_det (p := p) (hS_sub s hs) hs₀_cop hpdet
        have hP0 : (P s₀.1 s₀.2 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpP
        have hPscale := hP_form.zmod_scale hx hy
        rw [hP_eval s hs, Int.cast_one, mul_one, hP0] at hPscale
        exact pow_ne_zero d hc0 hPscale.symm
      -- By Euler's theorem, `L(s₀) ∣ 1 - P(s₀)^k` for `k = (|S| + 1) * φ(|L(s₀)|)`.
      let M : ℕ := (L s₀.1 s₀.2).natAbs
      have htot_pos : 0 < M.totient := Nat.totient_pos.mpr (Int.natAbs_pos.mpr hL_ne)
      let k : ℕ := (S.card + 1) * M.totient
      have hk_pos : 0 < k := Nat.mul_pos (Nat.succ_pos _) htot_pos
      have hcard_le : S.card ≤ k * d := by
        have h1 : S.card + 1 ≤ k := Nat.le_mul_of_pos_right _ htot_pos
        have h2 : k ≤ k * d := Nat.le_mul_of_pos_right _ hd_pos
        omega
      have hdvd_pow : L s₀.1 s₀.2 ∣ 1 - P s₀.1 s₀.2 ^ k := by
        have hu : IsUnit (P s₀.1 s₀.2 : ZMod M) := by
          have hu' : IsUnit ((P s₀.1 s₀.2).natAbs : ZMod M) :=
            (ZMod.isUnit_iff_coprime _ _).mpr hcop
          rcases Int.natAbs_eq (P s₀.1 s₀.2) with habs | habs
          · rw [habs, Int.cast_natCast]; exact hu'
          · rw [habs, Int.cast_neg, Int.cast_natCast]; exact hu'.neg
        obtain ⟨u, hu⟩ := hu
        have hpow : (P s₀.1 s₀.2 : ZMod M) ^ k = 1 := by
          rw [show k = M.totient * (S.card + 1) from mul_comm _ _, pow_mul, ← hu,
            ← Units.val_pow_eq_pow_val, ZMod.pow_totient u, Units.val_one, one_pow]
        have hzero : ((1 - P s₀.1 s₀.2 ^ k : ℤ) : ZMod M) = 0 := by
          push_cast; rw [hpow, sub_self]
        exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero)
      obtain ⟨c, hc⟩ := hdvd_pow
      obtain ⟨u, v, huv⟩ := hs₀_cop
      -- Combine `P^k` with a multiple of `L * (u*x + v*y)^(k*d - |S|)` to adjust the value at `s₀`.
      let Q : ℤ → ℤ → ℤ := fun x y =>
        P x y ^ k + c * (L x y * (u * x + v * y) ^ (k * d - S.card))
      refine ⟨k * d, Nat.mul_pos hk_pos hd_pos, hd_even.mul_left k, Q, ?_, ?_⟩
      · have hB : IsForm (k * d - S.card) (fun x y => (u * x + v * y) ^ (k * d - S.card)) := by
          simpa using (IsForm.linear u v).pow (k * d - S.card)
        have hLB : IsForm (k * d) (fun x y => L x y * (u * x + v * y) ^ (k * d - S.card)) := by
          have h := hL_form.mul hB
          rwa [Nat.add_sub_cancel' hcard_le] at h
        exact (hP_form.pow k).add (hLB.const_mul c)
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp only [Q, huv, one_pow, mul_one]
          linarith
        · simp only [Q, hP_eval s hs', one_pow, hL_zero s hs', zero_mul, mul_zero, add_zero]

snip end

problem imo2017_p6 (S : Finset (ℤ × ℤ)) (hS : ∀ s ∈ S, gcd s.1 s.2 = 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℕ → ℤ,
      ∀ s ∈ S, ∑ i ∈ Finset.range (n + 1), a i * s.1 ^ i * s.2 ^ (n - i) = 1 := by
  have hS' : ∀ s ∈ S, IsCoprime s.1 s.2 := by
    intro s hs
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := hS s hs
    rw [← Int.coe_gcd] at h
    exact_mod_cast h
  obtain ⟨d, hd_pos, _, f, ⟨a, ha⟩, hf⟩ := exists_even_form S hS'
  exact ⟨d, hd_pos, a, fun s hs => by rw [← ha, hf s hs]⟩

end Imo2017P6
