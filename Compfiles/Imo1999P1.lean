/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry, .Combinatorics] }

/-!
# International Mathematical Olympiad 1999, Problem 1

Determine all finite sets S of at least three points in the plane which satisfy
the following condition: for any two distinct points A and B in S, the
perpendicular bisector of the line segment AB is an axis of symmetry for S.
-/

open scoped Real

namespace Imo1999P1

abbrev Pt := EuclideanSpace ℝ (Fin 2)

snip begin

/-
# Solution

The answer is the vertex sets of the regular polygons.

Let `S` have the property and let `G` be its centroid. Each of the reflections permutes `S`,
so it fixes `G`. Hence `G` lies on all the perpendicular bisectors and the points of `S` lie
on a circle with centre `G` and radius `r > 0`.

Identify the plane with `ℂ` and write `Z p` for the complex number of `p - G`. The reflection
in the perpendicular bisector of `AB` (for `A`, `B` on the circle) maps `C` to the point `C'`
with `Z C' * Z C = Z A * Z B`. Fix `A₀ ∈ S` and let `H = {Z p / Z A₀ | p ∈ S}`. Then `1 ∈ H`
and `x y / z ∈ H` whenever `x, y, z ∈ H` and `x ≠ y`. As `H` has at least three elements,
it follows that `H` is closed under multiplication. Multiplication by `x ∈ H` then permutes
`H`, so `x ^ n = 1` where `n = |H|`. So `H` is the set of all `n`th roots of unity and `S` is
the vertex set of a regular `n`-gon.

Conversely the same formula for the reflection shows that the vertex set of a regular polygon
has the property.
-/

/-- The `k`th vertex of the regular `n`-gon with centre `O` and circumradius `r`, where
`θ` is the direction of the vertex numbered `0`. -/
noncomputable def polygon (n : ℕ) (O : Pt) (r θ : ℝ) (k : Fin n) : Pt :=
  O + r • !₂[Real.cos (θ + 2 * π * k / n), Real.sin (θ + 2 * π * k / n)]

/-- A finite set of nonzero complex numbers containing `1`, with at least three elements,
and closed under `(x, y, z) ↦ x y / z` for `x ≠ y`, consists of roots of unity. -/
lemma pow_card_eq_one (H : Finset ℂ) (h1 : 1 ∈ H) (h0 : ∀ x ∈ H, x ≠ 0)
    (hP : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → x * y / z ∈ H) (h3 : 3 ≤ H.card) :
    ∀ x ∈ H, x ^ H.card = 1 := by
  have hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      by_cases hx1 : x = 1
      · rwa [hx1, mul_one]
      obtain ⟨g, hg, hgne⟩ : ∃ g ∈ (H.erase 1).erase x, True := by
        have : 0 < ((H.erase 1).erase x).card := by
          have := Finset.card_erase_of_mem h1
          have := Finset.pred_card_le_card_erase (s := H.erase 1) (a := x)
          lia
        obtain ⟨g, hg⟩ := Finset.card_pos.1 this
        exact ⟨g, hg, trivial⟩
      obtain ⟨hgx, hg⟩ := Finset.mem_erase.1 hg
      obtain ⟨hg1, hg⟩ := Finset.mem_erase.1 hg
      have hx0 := h0 x hx
      have hg0 := h0 g hg
      by_cases hgm : g = -1
      · subst hgm
        have h2 : -1 * x / 1 ∈ H := hP _ hg _ hx _ h1 hgx
        have h4 : x * (-1 * x / 1) / (-1) ∈ H := hP _ hx _ h2 _ hg (by
          intro h
          have : (2 : ℂ) * x = 0 := by linear_combination h
          exact hx0 ((mul_eq_zero.1 this).resolve_left two_ne_zero))
        convert h4 using 1
        field_simp
      · have h2 : x * g / 1 ∈ H := hP _ hx _ hg _ h1 (Ne.symm hgx)
        have h4 : x * 1 / g ∈ H := hP _ hx _ h1 _ hg hx1
        have h5 : x * g / 1 * (x * 1 / g) / 1 ∈ H := hP _ h2 _ h4 _ h1 (by
          intro h
          have h6 : (g - 1) * (g + 1) = 0 := by
            field_simp at h
            linear_combination h
          rcases mul_eq_zero.1 h6 with h7 | h7
          · exact hg1 (sub_eq_zero.1 h7)
          · exact hgm (eq_neg_of_add_eq_zero_left h7))
        convert h5 using 1
        field_simp
    · have := hP x hx y hy 1 h1 hxy
      rwa [div_one] at this
  intro x hx
  have himg : H.image (x * ·) = H := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hmul x hx z hz
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (h0 x hx))]
  have hprod : ∏ y ∈ H, (x * y) = ∏ y ∈ H, y := by
    conv_rhs => rw [← himg]
    rw [Finset.prod_image fun a _ b _ h ↦ mul_right_injective₀ (h0 x hx) h]
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod
  have hne : ∏ y ∈ H, y ≠ 0 := Finset.prod_ne_zero_iff.2 h0
  exact mul_right_cancel₀ hne (by rw [hprod, one_mul])

/-- The algebra behind the formula for the reflection. -/
lemma refl_alg {a0 a1 b0 b1 c0 c1 q : ℝ} (hA : a0 ^ 2 + a1 ^ 2 = c0 ^ 2 + c1 ^ 2)
    (hB : b0 ^ 2 + b1 ^ 2 = c0 ^ 2 + c1 ^ 2) (hN : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 ≠ 0)
    (hq : q = ((b0 - a0) * c0 + (b1 - a1) * c1) / ((b0 - a0) ^ 2 + (b1 - a1) ^ 2)) :
    (c0 - 2 * q * (b0 - a0)) * c0 - (c1 - 2 * q * (b1 - a1)) * c1 = a0 * b0 - a1 * b1 ∧
      (c0 - 2 * q * (b0 - a0)) * c1 + (c1 - 2 * q * (b1 - a1)) * c0 = a0 * b1 + a1 * b0 := by
  subst hq
  constructor
  · field_simp
    linear_combination (-a0 * b0 + a1 * b1 + b0 ^ 2 - b1 ^ 2) * hA +
      (a0 ^ 2 - a0 * b0 - a1 ^ 2 + a1 * b1) * hB
  · field_simp
    linear_combination (-a0 * b1 - a1 * b0 + 2 * b0 * b1) * hA +
      (2 * a0 * a1 - a0 * b1 - a1 * b0) * hB

/-- The complex number of a point. -/
def toC (p : Pt) : ℂ := ⟨p 0, p 1⟩

lemma toC_injective : Function.Injective toC := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma normSq_toC (p : Pt) : Complex.normSq (toC p) = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, toC, Complex.normSq_mk]
  ring

/-- The reflection in the perpendicular bisector of `AB`, for points on a circle with
centre `G`. -/
lemma toC_reflection {G a b c : Pt} (ha : dist a G = dist c G) (hb : dist b G = dist c G)
    (hab : a ≠ b) :
    toC (EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) c - G) * toC (c - G) =
      toC (a - G) * toC (b - G) := by
  have hG : G ∈ AffineSubspace.perpBisector a b := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm, ha, dist_comm G, hb]
  have hN : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hab.symm))
  rw [EuclideanGeometry.reflection_apply_of_mem _ _ hG]
  simp only [AffineSubspace.direction_perpBisector, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
  have ha2 : ‖a - G‖ ^ 2 = ‖c - G‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, ha]
  have hb2 : ‖b - G‖ ^ 2 = ‖c - G‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hb]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at ha2 hb2
  have hin : inner ℝ (b - a) (c - G) = ((b - G) 0 - (a - G) 0) * (c - G) 0 +
      ((b - G) 1 - (a - G) 1) * (c - G) 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hnn : ‖b - a‖ ^ 2 = ((b - G) 0 - (a - G) 0) ^ 2 + ((b - G) 1 - (a - G) 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  obtain ⟨h1, h2⟩ := refl_alg (q := inner ℝ (b - a) (c - G) / ‖b - a‖ ^ 2) ha2 hb2 (hnn ▸ hN)
    (by rw [hin, hnn])
  apply Complex.ext
  · simp only [toC, Complex.mul_re, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, RCLike.ofReal_real_eq_id, id_eq] at h1 ⊢
    linear_combination h1
  · simp only [toC, Complex.mul_im, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, RCLike.ofReal_real_eq_id, id_eq] at h2 ⊢
    linear_combination h2

lemma toC_polygon (n : ℕ) (O : Pt) (r θ : ℝ) (k : Fin n) :
    toC (polygon n O r θ k - O) =
      r * Complex.exp (θ * Complex.I) * Complex.exp (2 * π * Complex.I / n) ^ (k : ℕ) := by
  have e : (r : ℂ) * Complex.exp (θ * Complex.I) * Complex.exp (2 * π * Complex.I / n) ^ (k : ℕ) =
      r * Complex.exp (((θ + 2 * π * k / n : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp [toC, polygon]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp [toC, polygon]

/-- Regular polygons have the property. -/
lemma prop_of_polygon {n : ℕ} (hn : 3 ≤ n) (O : Pt) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (Set.range (polygon n O r θ)).Finite ∧ 3 ≤ (Set.range (polygon n O r θ)).ncard ∧
      ∀ A ∈ Set.range (polygon n O r θ), ∀ B ∈ Set.range (polygon n O r θ), A ≠ B →
        EuclideanGeometry.reflection (AffineSubspace.perpBisector A B) ''
          Set.range (polygon n O r θ) = Set.range (polygon n O r θ) := by
  have hn0 : n ≠ 0 := by lia
  have : NeZero n := ⟨hn0⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  have hw : (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hinj : Function.Injective (polygon n O r θ) := by
    intro j k h
    have h2 := congrArg (fun p ↦ toC (p - O)) h
    simp only [toC_polygon] at h2
    exact Fin.ext (hζ.pow_inj j.2 k.2 (mul_left_cancel₀ hw h2))
  have hdist : ∀ k, dist (polygon n O r θ k) O = r := by
    intro k
    simp [polygon, dist_eq_norm, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      abs_of_pos hr]
  have hrefl : ∀ j k m, polygon n O r θ j ≠ polygon n O r θ k →
      EuclideanGeometry.reflection
        (AffineSubspace.perpBisector (polygon n O r θ j) (polygon n O r θ k))
        (polygon n O r θ m) ∈ Set.range (polygon n O r θ) := by
    intro j k m hjk
    have key := toC_reflection (G := O) (c := polygon n O r θ m)
      ((hdist j).trans (hdist m).symm) ((hdist k).trans (hdist m).symm) hjk
    obtain ⟨i, hi, hie⟩ := hζ.eq_pow_of_pow_eq_one (ξ :=
      Complex.exp (2 * π * Complex.I / n) ^ (j : ℕ) *
        Complex.exp (2 * π * Complex.I / n) ^ (k : ℕ) /
        Complex.exp (2 * π * Complex.I / n) ^ (m : ℕ)) (by
      simp only [div_pow, mul_pow, ← pow_mul]
      simp only [mul_comm _ n, pow_mul, hζ.pow_eq_one, one_pow, mul_one, div_one])
    refine ⟨⟨i, hi⟩, ?_⟩
    apply sub_left_injective (b := O)
    apply toC_injective
    simp only [toC_polygon] at key ⊢
    have hm : Complex.exp (2 * π * Complex.I / n) ^ (m : ℕ) ≠ 0 :=
      pow_ne_zero _ (Complex.exp_ne_zero _)
    rw [hie]
    refine mul_right_cancel₀ (mul_ne_zero hw hm) ?_
    rw [key]
    field_simp
  refine ⟨Set.finite_range _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    exact hn
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hjk
    ext x
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact hrefl j k m hjk
    · rintro ⟨m, rfl⟩
      exact ⟨_, hrefl j k m hjk, EuclideanGeometry.reflection_reflection _ _⟩

/-- Sets with the property are regular polygons. -/
lemma polygon_of_prop {S : Set Pt} (hfin : S.Finite) (h3 : 3 ≤ S.ncard)
    (hS : ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
      EuclideanGeometry.reflection (AffineSubspace.perpBisector A B) '' S = S) :
    ∃ (n : ℕ) (O : Pt) (r θ : ℝ), 3 ≤ n ∧ 0 < r ∧ S = Set.range (polygon n O r θ) := by
  classical
  have hF : ∀ x, x ∈ hfin.toFinset ↔ x ∈ S := fun x ↦ hfin.mem_toFinset
  rw [Set.ncard_eq_toFinset_card S hfin] at h3
  generalize hfin.toFinset = F at hF h3
  obtain ⟨n, hn⟩ : ∃ n, n = F.card := ⟨_, rfl⟩
  rw [← hn] at h3
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by lia
    exact_mod_cast this
  obtain ⟨G, hGdef⟩ : ∃ G : Pt, G = (n : ℝ)⁻¹ • ∑ s ∈ F, s := ⟨_, rfl⟩
  -- The centroid is equidistant from the points of `S`.
  have step1 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → dist G a = dist G b := by
    intro a ha b hb hab
    have himg := hS a ha b hb hab
    have hsum : ∑ s ∈ F, EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) s =
        ∑ s ∈ F, s := by
      have h : F.image (EuclideanGeometry.reflection (AffineSubspace.perpBisector a b)) = F := by
        ext x
        rw [hF, ← himg]
        simp [hF]
      conv_rhs => rw [← h]
      rw [Finset.sum_image fun x _ y _ h ↦
        (EuclideanGeometry.reflection (AffineSubspace.perpBisector a b)).injective h]
    have hw : ∑ _s ∈ F, (n : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hn, mul_inv_cancel₀ hn0]
    have hG : G = F.affineCombination ℝ id fun _ ↦ (n : ℝ)⁻¹ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, hGdef, Finset.smul_sum]
      rfl
    have h := Finset.map_affineCombination F id (fun _ ↦ (n : ℝ)⁻¹) hw
      (EuclideanGeometry.reflection (AffineSubspace.perpBisector a b)).toAffineEquiv.toAffineMap
    rw [← hG, Finset.affineCombination_eq_linear_combination _ _ _ hw] at h
    have hσG : EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) G = G := by
      refine h.trans ?_
      rw [hGdef, ← hsum, Finset.smul_sum]
      rfl
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.1
      ((EuclideanGeometry.reflection_eq_self_iff G).1 hσG)
  -- So `S` lies on a circle with centre `G`.
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∈ F := Finset.card_pos.1 (by lia)
  obtain ⟨a₁, ha₁, ha₁₀⟩ := Finset.exists_mem_ne (by lia : 1 < F.card) a₀
  rw [hF] at ha₀ ha₁
  obtain ⟨r, hr⟩ : ∃ r, r = dist G a₀ := ⟨_, rfl⟩
  have hdist : ∀ s ∈ S, dist s G = r := by
    intro s hs
    rw [dist_comm, hr]
    by_cases h : s = a₀
    · rw [h]
    · exact step1 s hs a₀ ha₀ h
  have hr0 : 0 < r := by
    rw [hr]
    refine dist_pos.2 fun h ↦ ha₁₀ ?_
    have h1 := hdist a₁ ha₁
    rw [hr, ← h, dist_self, dist_eq_zero] at h1
    rw [h1, h]
  have hZsq : ∀ s ∈ S, Complex.normSq (toC (s - G)) = r ^ 2 := fun s hs ↦ by
    rw [normSq_toC, ← dist_eq_norm, hdist s hs]
  have hZ0 : ∀ s ∈ S, toC (s - G) ≠ 0 := fun s hs h ↦ by
    have := hZsq s hs
    rw [h, map_zero] at this
    exact (pow_pos hr0 2).ne this
  -- The set `H`.
  have hZinj : Function.Injective fun s : Pt ↦ toC (s - G) / toC (a₀ - G) := fun s t h ↦
    sub_left_injective (toC_injective ((div_left_inj₀ (hZ0 a₀ ha₀)).1 h))
  obtain ⟨H, hH⟩ : ∃ H : Finset ℂ, H = F.image fun s ↦ toC (s - G) / toC (a₀ - G) := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ H ↔ ∃ s ∈ S, toC (s - G) / toC (a₀ - G) = x := fun x ↦ by
    rw [hH, Finset.mem_image]
    simp only [hF]
  have hHcard : H.card = n := by rw [hH, Finset.card_image_of_injective _ hZinj, hn]
  have hpow : ∀ x ∈ H, x ^ n = 1 := by
    rw [← hHcard]
    refine pow_card_eq_one H ((hmem 1).2 ⟨a₀, ha₀, div_self (hZ0 a₀ ha₀)⟩) ?_ ?_ (hHcard ▸ h3)
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := (hmem x).1 hx
      exact div_ne_zero (hZ0 s hs) (hZ0 a₀ ha₀)
    · intro x hx y hy z hz hxy
      obtain ⟨a, ha, rfl⟩ := (hmem x).1 hx
      obtain ⟨b, hb, rfl⟩ := (hmem y).1 hy
      obtain ⟨c, hc, rfl⟩ := (hmem z).1 hz
      have hab : a ≠ b := by
        rintro rfl
        exact hxy rfl
      have hσc : EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) c ∈ S := by
        rw [← hS a ha b hb hab]
        exact Set.mem_image_of_mem _ hc
      have key := toC_reflection (G := G) ((hdist a ha).trans (hdist c hc).symm)
        ((hdist b hb).trans (hdist c hc).symm) hab
      refine (hmem _).2 ⟨_, hσc, ?_⟩
      rw [eq_div_of_mul_eq (hZ0 c hc) key]
      have := hZ0 a₀ ha₀
      have := hZ0 c hc
      field_simp
  -- `H` is the set of `n`th roots of unity.
  have hn0' : n ≠ 0 := by lia
  have : NeZero n := ⟨hn0'⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn0'
  have hHeq : H = Polynomial.nthRootsFinset n (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · exact (Polynomial.mem_nthRootsFinset (by lia) _).2 (hpow x hx)
    · rw [hζ.card_nthRootsFinset, hHcard]
  have hnorm : ‖toC (a₀ - G)‖ = r := by
    have h := hZsq a₀ ha₀
    rw [← Complex.sq_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hr0.le).1 h
  have hZa₀ := Complex.norm_mul_exp_arg_mul_I (toC (a₀ - G))
  rw [hnorm] at hZa₀
  have hpt : ∀ (s : Pt) (i : Fin n),
      toC (s - G) / toC (a₀ - G) = Complex.exp (2 * π * Complex.I / n) ^ (i : ℕ) →
      s = polygon n G r (Complex.arg (toC (a₀ - G))) i := by
    intro s i h
    apply sub_left_injective (b := G)
    apply toC_injective
    change toC (s - G) = toC (polygon n G r (Complex.arg (toC (a₀ - G))) i - G)
    rw [toC_polygon, hZa₀, ← h, mul_div_cancel₀ _ (hZ0 a₀ ha₀)]
  refine ⟨n, G, r, Complex.arg (toC (a₀ - G)), h3, hr0, Set.Subset.antisymm ?_ ?_⟩
  · intro s hs
    have hsH : toC (s - G) / toC (a₀ - G) ∈ H := (hmem _).2 ⟨s, hs, rfl⟩
    obtain ⟨i, hi, hie⟩ := hζ.eq_pow_of_pow_eq_one (hpow _ hsH)
    exact ⟨⟨i, hi⟩, (hpt s ⟨i, hi⟩ hie.symm).symm⟩
  · rintro _ ⟨k, rfl⟩
    have hk : Complex.exp (2 * π * Complex.I / n) ^ (k : ℕ) ∈ H := by
      rw [hHeq, Polynomial.mem_nthRootsFinset (by lia), ← pow_mul, Nat.mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow]
    obtain ⟨s, hs, hse⟩ := (hmem _).1 hk
    rw [← hpt s k hse]
    exact hs

snip end

determine solution : Set (Set Pt) :=
  {S | ∃ (n : ℕ) (O : Pt) (r θ : ℝ), 3 ≤ n ∧ 0 < r ∧ S = Set.range (polygon n O r θ)}

problem imo1999_p1 (S : Set Pt) :
    S ∈ solution ↔ S.Finite ∧ 3 ≤ S.ncard ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B →
        EuclideanGeometry.reflection (AffineSubspace.perpBisector A B) '' S = S := by
  constructor
  · rintro ⟨n, O, r, θ, hn, hr, rfl⟩
    exact prop_of_polygon hn O hr θ
  · rintro ⟨hfin, h3, hS⟩
    exact polygon_of_prop hfin h3 hS

end Imo1999P1
