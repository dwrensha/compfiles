/-
Copyright (c) 2024 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Benpigchu
-/
module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 2023, Problem 2

Let ABC be an acute-angled triangle with AB < AC.
Let Ω be the circumcircle of ABC.
Let S be the midpoint of the arc CB of Ω containing A.
The perpendicular from A to BC meets BS at D and meets Ω again at E ≠ A.
The line through D parallel to BC meets line BE at L.
Denote the circumcircle of triangle BDL by ω.
Let ω meet Ω again at P ≠ B.
Prove that the line tangent to ω at P meets line BS on the internal angle bisector of ∠BAC.
-/

open Affine Affine.Simplex EuclideanGeometry FiniteDimensional Module

open scoped Affine EuclideanGeometry Real InnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

variable (V : Type*) (Pt : Type*)

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]

variable [NormedAddTorsor V Pt] [hd2 : Fact (finrank ℝ V = 2)]

variable [Module.Oriented ℝ V (Fin 2)]

namespace Imo2023P2

snip begin

/-
Outline of the proof. Let `O` be the centre of `Ω`, let `M` be the point of `Ω` diametrically
opposite `S`, and let `X` be the centre of the homothety taking `S` to `D` and `M` to `A`
(it exists since `AD ∥ MS`). Thus `X` lies on both `BS` and `AM`.

* `∠APD = 90°`, because `∠APB = ∠AEB`, `∠BPD = ∠BLD` and `AE ⟂ DL`. So the midpoint `N` of
  `AD` is equidistant from `A` and `P`. So is `O`. The homothety takes the midpoint `O` of `SM`
  to `N`, so `X` lies on line `ON` and therefore `XA = XP`.
* By power of a point in `Ω`, `XB · XS = XA · XM`. Applying the homothety ratio to both sides
  gives `XB · XD = XA²`. So the power of `X` in `ω` is `XA² = XP²`, i.e. `XP` is tangent to `ω`.
* `AM` is the internal bisector of `∠BAC`, as `M` is the midpoint of the arc `BC` not
  containing `A`.

The facts about the relative positions of the points that these steps need (`D` is inside `Ω`,
`X` lies on the ray `AM`, ...) are obtained by projecting onto the directions of `BC` and `OS`.
-/

variable {V Pt}

/-- In the plane, every vector is a combination of two given nonzero orthogonal vectors
`w` and `n`, and its coefficient along `w` is the expected one. -/
lemma exists_eq_smul_add_smul {w n : V} (hw : w ≠ 0) (hn : n ≠ 0) (hwn : ⟪w, n⟫_ℝ = 0) (v : V) :
    ∃ r : ℝ, v = (⟪w, v⟫_ℝ / ⟪w, w⟫_ℝ) • w + r • n := by
  have h : ⟪w, v - (⟪w, v⟫_ℝ / ⟪w, w⟫_ℝ) • w⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ (real_inner_self_pos.2 hw).ne',
      sub_self]
  rw [o.inner_eq_zero_iff_eq_zero_or_eq_smul_rotation_pi_div_two] at hwn h
  obtain ⟨r₁, rfl⟩ := hwn.resolve_left hw
  obtain ⟨r₂, hr₂⟩ := h.resolve_left hw
  have hr₁ : r₁ ≠ 0 := by rintro rfl; simp at hn
  exact ⟨r₂ / r₁, by rw [smul_smul, div_mul_cancel₀ _ hr₁, hr₂]; abel⟩

omit hd2 [Oriented ℝ V (Fin 2)] in
/-- Signed power of a point: if `p` lies on the line through two points `a`, `b` of a sphere,
then `⟪a - p, b - p⟫` is the power of `p` with respect to that sphere. -/
lemma inner_vsub_vsub_eq_power {s : Sphere Pt} {a b p : Pt} (ha : a ∈ s) (hb : b ∈ s)
    (hp : p ∈ line[ℝ, a, b]) : ⟪a -ᵥ p, b -ᵥ p⟫_ℝ = s.power p := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp
  rw [mem_sphere, dist_eq_norm_vsub V] at ha hb
  rw [Sphere.power, dist_eq_norm_vsub V, AffineMap.left_vsub_lineMap, AffineMap.right_vsub_lineMap,
    ← vsub_add_vsub_cancel _ a s.center, AffineMap.lineMap_vsub_left,
    ← vsub_sub_vsub_cancel_right a b s.center, ← vsub_sub_vsub_cancel_right b a s.center,
    ← ha, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hv := real_inner_self_eq_norm_sq (b -ᵥ s.center)
  rw [hb, ← ha, ← real_inner_self_eq_norm_sq] at hv
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (b -ᵥ s.center)]
  linear_combination (-r) * hv

variable (V Pt)

snip end

snip end

problem imo2023_p1
  -- Points
  (A B C D E L S P : Pt)
  -- Circles
  (Ω ω : Sphere Pt)
  -- Lines
  (perp_A_BC prll_D_BC tang_P_ω : AffineSubspace ℝ Pt)
  -- Let ABC be an acute-angled triangle
  (h_ABC : AffineIndependent ℝ ![A, B, C])
  (h_acute_ABC : (⟨![A, B, C], h_ABC⟩ :Affine.Triangle _ _).AcuteAngled)
  -- with AB < AC.
  (h_AB_lt_BC : dist A B < dist A C)
  -- Let Ω be the circumcircle of ABC.
  (h_Ω : {A, B, C} ⊆ (Ω : Set Pt))
  -- Let S be the midpoint of the arc CB of Ω
  (h_S_Ω : dist S C = dist S B ∧ S ∈ (Ω : Set Pt))
  -- ... containing A.
  (h_S_A : (∡ C B S).sign = (∡ C B A).sign)
  -- The perpendicular from A to BC ...
  (h_perp_A_BC : perp_A_BC.direction ⟂ line[ℝ, B, C].direction ∧ A ∈ perp_A_BC)
  -- ... meets BS at D
  (h_D : D ∈ (perp_A_BC : Set Pt) ∩ line[ℝ, B, S])
  -- ... and meets Ω again at E ...
  (h_E : E ∈ (perp_A_BC : Set Pt) ∩ Ω)
  -- ... E ≠ A.
  (h_E_ne_A : E ≠ A)
  -- The line through D parallel to BC ...
  (h_prll_D_BC : D ∈ prll_D_BC ∧ prll_D_BC ∥ line[ℝ, B, C])
  --- ... meets line BE at L.
  (h_L : L ∈ (prll_D_BC : Set Pt) ∩ line[ℝ, B, E])
  -- Denote the circumcircle of triangle BDL by ω.
  (h_ω : {B, D, L} ⊆ (ω : Set Pt))
  -- Let ω meet Ω again at P ...
  (h_P : P ∈ (ω : Set Pt) ∩ Ω)
  -- P ≠ B.
  (h_P_ne_B : P ≠ B)
  -- Prove that the line tangent to ω at P ...
  (h_rank_tang_P_ω : Module.finrank ℝ tang_P_ω.direction = 1)
  (h_tang_P_ω : Sphere.IsTangentAt ω P tang_P_ω) :
  -- meets line BS on the internal angle bisector of ∠BAC.
  ∃ X : Pt,
    X ∈ (tang_P_ω : Set Pt) ∩ line[ℝ, B, S]
    ∧ ∠ B A X = ∠ X A C
    ∧ ∠ B A X < π / 2 := by
  obtain ⟨hAΩ, hBΩ, hCΩ⟩ : A ∈ Ω ∧ B ∈ Ω ∧ C ∈ Ω := by
    simpa [Set.insert_subset_iff] using h_Ω
  obtain ⟨hBω, hDω, hLω⟩ : B ∈ ω ∧ D ∈ ω ∧ L ∈ ω := by
    simpa [Set.insert_subset_iff] using h_ω
  obtain ⟨hSCB, hSΩ⟩ := h_S_Ω
  obtain ⟨hPω, hPΩ⟩ := h_P
  obtain ⟨hEperp, hEΩ⟩ := h_E
  have hAB : A ≠ B := h_ABC.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hAC : A ≠ C := h_ABC.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hBC : B ≠ C := h_ABC.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have hSB : S ≠ B := by
    rintro rfl
    rw [dist_self, dist_eq_zero] at hSCB
    exact hBC hSCB
  -- We work with vectors based at the centre `O` of `Ω`. Let `w` be the direction of `BC`
  -- and `n = S - O` the direction perpendicular to it.
  set O := Ω.center
  set R := Ω.radius
  set w : V := C -ᵥ B with hw
  set n : V := S -ᵥ O with hn
  set a : V := A -ᵥ O with ha
  set b : V := B -ᵥ O with hb
  have hna : ‖a‖ = R := by rw [ha, ← dist_eq_norm_vsub]; exact hAΩ
  have hnb : ‖b‖ = R := by rw [hb, ← dist_eq_norm_vsub]; exact hBΩ
  have hnn : ‖n‖ = R := by rw [hn, ← dist_eq_norm_vsub]; exact hSΩ
  have haa : ⟪a, a⟫_ℝ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hna]
  have hbb : ⟪b, b⟫_ℝ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hnb]
  have hnn' : ⟪n, n⟫_ℝ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hnn]
  have hw0 : w ≠ 0 := vsub_ne_zero.2 hBC.symm
  have hww : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.2 hw0
  have hRpos : 0 < R := by
    refine lt_of_le_of_ne (dist_nonneg.trans_eq (show dist B O = R from hBΩ)) fun h0 ↦
      hBC (dist_le_zero.1 ?_)
    calc dist B C ≤ dist B O + dist C O := dist_triangle_right _ _ _
      _ = 0 := by rw [show dist B O = R from hBΩ, show dist C O = R from hCΩ, ← h0, add_zero]
  have hn0 : n ≠ 0 := by rw [← norm_pos_iff, hnn]; exact hRpos
  have hAB' : A -ᵥ B = a - b := (vsub_sub_vsub_cancel_right A B O).symm
  have hSB' : S -ᵥ B = n - b := (vsub_sub_vsub_cancel_right S B O).symm
  have hwn : ⟪w, n⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_vsub_vsub_of_dist_eq_of_dist_eq (hBΩ.trans hCΩ.symm)
      (by rw [dist_comm B, dist_comm C, hSCB])
  -- `S` and `O` project to the midpoint of `BC`.
  have hwS : 2 * ⟪w, S -ᵥ B⟫_ℝ = ⟪w, w⟫_ℝ := by
    have h := congrArg (· ^ 2) hSCB
    simp only [dist_eq_norm_vsub V] at h
    rw [← vsub_sub_vsub_cancel_right S C B, ← hw, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq w, real_inner_comm] at h
    linarith
  have hwb : 2 * ⟪w, b⟫_ℝ = -⟪w, w⟫_ℝ := by
    rw [hSB', inner_sub_right, hwn] at hwS
    linarith
  -- `A` projects strictly between `B` and the midpoint of `BC`.
  have hwA : 0 < ⟪w, A -ᵥ B⟫_ℝ := by
    have h := h_acute_ABC 0 1 2 (by decide) (by decide) (by decide)
    rw [real_inner_comm]
    exact not_le.1 fun hle ↦
      (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.1 hle).not_gt h
  have hwA' : 2 * ⟪w, A -ᵥ B⟫_ℝ < ⟪w, w⟫_ℝ := by
    have h := pow_lt_pow_left₀ h_AB_lt_BC dist_nonneg two_ne_zero
    simp only [dist_eq_norm_vsub V] at h
    rw [← vsub_sub_vsub_cancel_right A C B, ← hw, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq w, real_inner_comm] at h
    linarith
  -- The altitude from `A` is orthogonal to `w`.
  have hperp : ∀ Y ∈ perp_A_BC, ⟪w, Y -ᵥ A⟫_ℝ = 0 := fun Y hY ↦ by
    rw [real_inner_comm]
    exact Submodule.isOrtho_iff_inner_eq.1 h_perp_A_BC.1 _
      (AffineSubspace.vsub_mem_direction hY h_perp_A_BC.2) _
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ B C)
        (left_mem_affineSpan_pair ℝ B C))
  -- `D` lies strictly between `B` and `S`, hence strictly inside `Ω`.
  obtain ⟨t, hDt⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h_D.2
  have hDB : D -ᵥ B = t • (S -ᵥ B) := by rw [← hDt, AffineMap.lineMap_vsub_left]
  have hwD : ⟪w, D -ᵥ B⟫_ℝ = ⟪w, A -ᵥ B⟫_ℝ := by
    rw [← vsub_add_vsub_cancel D A B, inner_add_right, hperp D h_D.1, zero_add]
  have ht : t * ⟪w, w⟫_ℝ = 2 * ⟪w, A -ᵥ B⟫_ℝ := by
    rw [← hwD, hDB, real_inner_smul_right, ← hwS]; ring
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  have hBDS : Sbtw ℝ B D S := hDt ▸ sbtw_lineMap_iff.2 ⟨hSB.symm, ht0, ht1⟩
  have hDin : dist D O < R := by
    have h := hBDS.dist_lt_max_dist O
    rwa [show dist B O = R from hBΩ, show dist S O = R from hSΩ, max_self] at h
  
  -- `S` lies above `B` (in the direction `n`), hence so does `A`, as `A` and `S` are on the
  -- same side of `BC`.
  have hnS : 0 < ⟪n, S -ᵥ B⟫_ℝ := by
    have h : 0 < ⟪S -ᵥ B, S -ᵥ B⟫_ℝ := real_inner_self_pos.2 (vsub_ne_zero.2 hSB)
    rw [hSB'] at h ⊢
    simp only [inner_sub_left, inner_sub_right, hnn', hbb, real_inner_comm n b] at h ⊢
    linarith
  obtain ⟨β, hβ⟩ := exists_eq_smul_add_smul hw0 hn0 hwn (A -ᵥ B)
  set α : ℝ := ⟪w, A -ᵥ B⟫_ℝ / ⟪w, w⟫_ℝ with hα
  have hβ0 : 0 < β := by
    obtain ⟨γ, hγ⟩ := exists_eq_smul_add_smul hw0 hn0 hwn (S -ᵥ B)
    have hγ0 : 0 < γ := by
      rw [hγ, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w n,
        hwn, hnn'] at hnS
      nlinarith
    have hne : (o.oangle w (A -ᵥ B)).sign ≠ 0 := fun h0 ↦
      affineIndependent_iff_not_collinear_set.1 h_ABC (by
        convert oangle_sign_eq_zero_iff_collinear.1 h0 using 1
        ext x; simp; tauto)
    have hs : (o.oangle w (S -ᵥ B)).sign = (o.oangle w (A -ᵥ B)).sign := h_S_A
    rw [hβ, o.oangle_sign_smul_add_smul_right] at hne
    rw [hβ, hγ, o.oangle_sign_smul_add_smul_right, o.oangle_sign_smul_add_smul_right,
      sign_pos hγ0, one_mul] at hs
    have key : ∀ s σ : SignType, σ = s * σ → s * σ ≠ 0 → s = 1 := by decide
    exact sign_eq_one_iff.1 (key _ _ hs hne)
  have hnA : 0 < ⟪n, A -ᵥ B⟫_ℝ := by
    rw [hβ, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w n,
      hwn, hnn']
    positivity
  -- `A` lies above the centre `O`.
  have hna0 : 0 < ⟪n, a⟫_ℝ := by
    have hα0 : 0 < α := div_pos hwA hww
    have hα1 : α < 1 := by rw [hα, div_lt_one hww]; linarith
    have hαw : α * ⟪w, w⟫_ℝ = ⟪w, A -ᵥ B⟫_ℝ := div_mul_cancel₀ _ hww.ne'
    have h1 : a = b + (α • w + β • n) := by rw [← hβ, hAB']; abel
    have h2 := haa
    rw [h1] at h2
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hbb,
      hnn', hwn, real_inner_comm w b, real_inner_comm n b, real_inner_comm w n] at h2
    have h3 : 0 < β * (2 * ⟪n, b⟫_ℝ + β * R ^ 2) := by
      nlinarith [mul_pos (mul_pos hα0 (sub_pos.2 hα1)) hww]
    have h4 := (pos_iff_pos_of_mul_pos h3).1 hβ0
    rw [h1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm w n, hwn, hnn']
    nlinarith [mul_pos hβ0 (pow_pos hRpos 2)]
  -- `D` lies below `A`.
  obtain ⟨d, hd⟩ := exists_eq_smul_add_smul hw0 hn0 hwn (D -ᵥ A)
  rw [hperp D h_D.1, zero_div, zero_smul, zero_add] at hd
  have hDO : D -ᵥ O = a + d • n := by rw [← vsub_add_vsub_cancel D A O, hd, add_comm]
  have hd0 : d < 0 := by
    have h : ⟪a + d • n, a + d • n⟫_ℝ < R ^ 2 := by
      rw [← hDO, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub]
      exact pow_lt_pow_left₀ hDin dist_nonneg two_ne_zero
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa,
      hnn', real_inner_comm n a] at h
    by_contra! hd'
    nlinarith [mul_nonneg hd' hna0.le, mul_nonneg (mul_nonneg hd' hd') (sq_nonneg R)]
  -- Let `M` be the point of `Ω` opposite to `S`, and let `X` be the centre of the homothety
  -- taking `S` to `D` and `M` to `A`.
  set M : Pt := -n +ᵥ O
  have hMO : M -ᵥ O = -n := vadd_vsub _ _
  have hMΩ : M ∈ Ω := by rw [mem_sphere, dist_eq_norm_vsub V, hMO, norm_neg]; exact hnn
  set ρ : ℝ := 2 / (2 - d) with hρ
  have hρd : ρ * (2 - d) = 2 := div_mul_cancel₀ _ (by linarith)
  have hρ0 : 0 < ρ := div_pos two_pos (by linarith)
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  set X : Pt := AffineMap.lineMap S D ρ with hX
  have hXM : X = AffineMap.lineMap M A ρ := by
    apply vsub_left_injective O
    simp only
    rw [hX, AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_assoc, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right D S O, ← vsub_sub_vsub_cancel_right A M O, hDO, hMO]
    match_scalars <;> first | ring1 | linear_combination (-1 : ℝ) * hρd
  have hXBS : X ∈ line[ℝ, B, S] := AffineMap.lineMap_mem ρ (right_mem_affineSpan_pair ℝ B S) h_D.2
  have hDX : D -ᵥ X = (d / 2) • (S -ᵥ X) := by
    rw [hX, AffineMap.right_vsub_lineMap, AffineMap.left_vsub_lineMap, ← neg_vsub_eq_vsub_rev D S]
    match_scalars
    linear_combination (-1 / 2 : ℝ) * hρd
  have hAX : A -ᵥ X = (d / 2) • (M -ᵥ X) := by
    rw [hXM, AffineMap.right_vsub_lineMap, AffineMap.left_vsub_lineMap, ← neg_vsub_eq_vsub_rev A M]
    match_scalars
    linear_combination (-1 / 2 : ℝ) * hρd
  
  -- By power of a point (twice in `Ω`, once in `ω`), the power of `X` in `ω` is `XA²`.
  have hpow : ω.power X = dist X A ^ 2 := by
    have hXBD : X ∈ line[ℝ, B, D] :=
      (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ B S) h_D.2
        hXBS).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBDS.left_ne
    have hXAM : X ∈ line[ℝ, A, M] := by
      rw [hXM]
      exact AffineMap.lineMap_mem ρ (right_mem_affineSpan_pair ℝ A M)
        (left_mem_affineSpan_pair ℝ A M)
    rw [← inner_vsub_vsub_eq_power hBω hDω hXBD, hDX, real_inner_smul_right,
      inner_vsub_vsub_eq_power hBΩ hSΩ hXBS, ← inner_vsub_vsub_eq_power hAΩ hMΩ hXAM,
      ← real_inner_smul_right, ← hAX, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, dist_comm]
  -- Angle chase: `∠APD = 90°`, since `∠APB = ∠AEB`, `∠BPD = ∠BLD` and `AE ⟂ DL`.
  have hAPD : ⟪A -ᵥ P, D -ᵥ P⟫_ℝ = 0 := by
    by_cases hPA : P = A
    · rw [hPA, vsub_self, inner_zero_left]
    have hPD : P ≠ D := fun h ↦ hDin.ne (h ▸ hPΩ)
    have hwE : ⟪w, E -ᵥ B⟫_ℝ = ⟪w, A -ᵥ B⟫_ℝ := by
      rw [← vsub_add_vsub_cancel E A B, inner_add_right, hperp E hEperp, zero_add]
    have hEB : E ≠ B := fun h ↦ by
      rw [h, vsub_self, inner_zero_right] at hwE
      exact hwA.ne hwE
    obtain ⟨j, hj⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h_L.2
    have hLB' : L -ᵥ B = j • (E -ᵥ B) := by rw [← hj, AffineMap.lineMap_vsub_left]
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k • w = L -ᵥ D := by
      have h := AffineSubspace.vsub_mem_direction h_L.1 h_prll_D_BC.1
      rwa [h_prll_D_BC.2.direction_eq, direction_affineSpan, mem_vectorSpan_pair_rev] at h
    have hLD : L ≠ D := by
      intro hLD
      have h1 : j * ⟪w, A -ᵥ B⟫_ℝ = 1 * ⟪w, A -ᵥ B⟫_ℝ := by
        rw [one_mul, ← hwE, ← real_inner_smul_right, ← hLB', hLD, hwD, hwE]
      have h2 : D = E := by
        rw [← hLD, ← hj, mul_right_cancel₀ hwA.ne' h1, AffineMap.lineMap_apply_one]
      exact hDin.ne (h2 ▸ hEΩ)
    have hLB : L ≠ B := by
      intro hLB
      have h1 : ⟪n, D -ᵥ B⟫_ℝ = 0 := by
        rw [← hLB, ← neg_vsub_eq_vsub_rev, ← hk, inner_neg_right, real_inner_smul_right,
          real_inner_comm, hwn, mul_zero, neg_zero]
      rw [hDB, real_inner_smul_right] at h1
      exact (mul_pos ht0 hnS).ne' h1
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [zero_smul, vsub_eq_zero_iff_eq] at hLB'
      exact hLB hLB'
    have h1 := Sphere.two_zsmul_oangle_eq hAΩ hPΩ hEΩ hBΩ hPA h_P_ne_B h_E_ne_A hEB
    have h2 := Sphere.two_zsmul_oangle_eq hBω hPω hLω hDω h_P_ne_B hPD hLB hLD
    have h3 : (2 : ℤ) • ∡ A P D = π := by
      have h4 : B -ᵥ L = j • (B -ᵥ E) := by
        rw [← neg_vsub_eq_vsub_rev, hLB', ← smul_neg, neg_vsub_eq_vsub_rev]
      have h5 : ⟪A -ᵥ E, D -ᵥ L⟫_ℝ = 0 := by
        rw [← neg_vsub_eq_vsub_rev L D, ← hk, inner_neg_right, real_inner_smul_right,
          real_inner_comm, ← neg_vsub_eq_vsub_rev E A, inner_neg_right, hperp E hEperp]
        simp
      rw [← oangle_add (Ne.symm hPA) h_P_ne_B.symm (Ne.symm hPD), smul_add, h1, h2, oangle, oangle,
        h4, o.two_zsmul_oangle_smul_left_of_ne_zero _ _ hj0, ← smul_add,
        o.oangle_add (vsub_ne_zero.2 h_E_ne_A.symm) (vsub_ne_zero.2 hEB.symm)
          (vsub_ne_zero.2 hLD.symm), Real.Angle.two_zsmul_eq_pi_iff]
      simpa [vsub_eq_zero_iff_eq, h_E_ne_A.symm, hLD.symm] using
        o.eq_zero_or_oangle_eq_iff_inner_eq_zero.2 h5
    rcases Real.Angle.two_zsmul_eq_pi_iff.1 h3 with h | h
    · exact o.inner_eq_zero_of_oangle_eq_pi_div_two h
    · exact o.inner_eq_zero_of_oangle_eq_neg_pi_div_two h
  -- Hence the midpoint `N` of `AD` is equidistant from `A` and `P`. So is `O`, and `X` lies on
  -- the line `ON` (the homothety at `X` takes the midpoint `O` of `SM` to `N`), so `XA = XP`.
  have hXAP : dist X A = dist X P := by
    rw [← AffineSubspace.mem_perpBisector_iff_dist_eq]
    have hO' : O ∈ AffineSubspace.perpBisector A P :=
      AffineSubspace.mem_perpBisector_iff_dist_eq'.2 (hAΩ.trans hPΩ.symm)
    have hN : midpoint ℝ A D ∈ AffineSubspace.perpBisector A P := by
      rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero, midpoint_vsub_midpoint, vsub_self,
        midpoint_eq_smul_add, zero_add, real_inner_smul_left, ← neg_vsub_eq_vsub_rev A P,
        inner_neg_right, real_inner_comm, hAPD, neg_zero, mul_zero]
    have hXN : X = AffineMap.lineMap O (midpoint ℝ A D) ρ := by
      apply vsub_left_injective O
      simp only
      rw [hX, AffineMap.lineMap_apply, vadd_vsub_assoc, AffineMap.lineMap_vsub_left,
        ← vsub_sub_vsub_cancel_right D S O, ← vsub_add_vsub_cancel (midpoint ℝ A D) A O,
        midpoint_vsub_left, invOf_eq_inv, hDO, hd]
      match_scalars <;> first | ring1 | linear_combination (-1 / 2 : ℝ) * hρd
    rw [hXN]
    exact AffineMap.lineMap_mem ρ hO' hN
  -- Therefore `XP² = XA²` is the power of `X` in `ω`, so `XP` is tangent to `ω`.
  have hT : ω.IsTangentAt P line[ℝ, X, P] :=
    Sphere.isTangentAt_of_dist_sq_eq_power hPω (by rw [hpow, hXAP])
  have hωr : ω.radius ≠ 0 := fun h0 ↦ hBDS.left_ne
    ((dist_eq_zero.1 (hBω.trans h0)).trans (dist_eq_zero.1 (hDω.trans h0)).symm)
  have htang : tang_P_ω = ω.orthRadius P :=
    h_tang_P_ω.eq_orthRadius_of_finrank_add_one_eq hωr (by rw [h_rank_tang_P_ω, hd2.out])
  refine ⟨X, ⟨htang ▸ hT.le_orthRadius (left_mem_affineSpan_pair ℝ X P), hXBS⟩, ?_⟩
  
  -- It remains to show that `X` lies on the internal bisector of `∠BAC`. Since `X` lies on
  -- the ray `AM`, it suffices to show that `∠BAM = ∠MAC` and that both are acute.
  have hXA : (1 - ρ) • (M -ᵥ A) = X -ᵥ A := by rw [hXM, AffineMap.lineMap_vsub_right]
  have hBAX : ∠ B A X = ∠ B A M := angle_smul_right_of_pos B (sub_pos.2 hρ1) hXA
  have hXAC : ∠ X A C = ∠ M A C := by
    rw [angle_comm, angle_smul_right_of_pos C (sub_pos.2 hρ1) hXA, angle_comm]
  have hacute : ∀ Y ∈ Ω, 0 < ⟪n, A -ᵥ Y⟫_ℝ → ∠ Y A M < π / 2 := by
    intro Y hY hnY
    refine lt_of_not_ge fun h ↦ (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.2
      h).not_gt ?_
    have hyy : ⟪Y -ᵥ O, Y -ᵥ O⟫_ℝ = R ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub]
      exact congrArg (· ^ 2) hY
    have h0 := real_inner_self_nonneg (x := A -ᵥ Y)
    rw [← vsub_sub_vsub_cancel_right A Y O, ← ha] at h0 hnY
    rw [← vsub_sub_vsub_cancel_right Y A O, ← vsub_sub_vsub_cancel_right M A O, hMO, ← ha]
    simp only [inner_sub_left, inner_sub_right, inner_neg_right, haa, hyy,
      real_inner_comm a (Y -ᵥ O), real_inner_comm n (Y -ᵥ O), real_inner_comm n a] at h0 hnY ⊢
    linarith
  have hBAM : ∠ B A M < π / 2 := hacute B hBΩ hnA
  have hCAM : ∠ C A M < π / 2 := hacute C hCΩ (by
    rw [← vsub_sub_vsub_cancel_right A C B, inner_sub_right, ← hw, real_inner_comm w n, hwn,
      sub_zero]
    exact hnA)
  refine ⟨?_, hBAX ▸ hBAM⟩
  rw [hBAX, hXAC]
  -- `M` is equidistant from `B` and `C`, so `∠BAM = ∠BCM = ∠MBC = ∠MAC` as angles mod `π`.
  have hMBC : dist M B = dist M C := by
    rw [← AffineSubspace.mem_perpBisector_iff_dist_eq,
      AffineSubspace.mem_perpBisector_iff_inner_eq_zero, ← vsub_add_vsub_cancel M O,
      inner_add_left, hMO, inner_neg_left, real_inner_comm, hwn, neg_zero, zero_add]
    exact AffineSubspace.mem_perpBisector_iff_inner_eq_zero.1
      (AffineSubspace.mem_perpBisector_iff_dist_eq'.2 (hBΩ.trans hCΩ.symm))
  have hMA : M ≠ A := by
    rintro h
    rw [h, angle_self_right] at hBAM
    exact lt_irrefl _ hBAM
  have hMB : M ≠ B := fun h ↦ hBC (by rwa [h, dist_self, eq_comm, dist_eq_zero] at hMBC)
  have hMC : M ≠ C := fun h ↦ hBC (by rwa [h, dist_self, dist_eq_zero, eq_comm] at hMBC)
  have h2 : (2 : ℤ) • ∡ B A M = (2 : ℤ) • ∡ M A C := by
    rw [Sphere.two_zsmul_oangle_eq hBΩ hAΩ hCΩ hMΩ hAB hMA.symm hBC.symm hMC.symm,
      ← oangle_eq_oangle_of_dist_eq hMBC]
    exact Sphere.two_zsmul_oangle_eq hMΩ hBΩ hAΩ hCΩ hMB.symm hBC hMA.symm hAC
  have hcos := Real.Angle.abs_cos_eq_of_two_zsmul_eq h2
  rw [angle_comm] at hCAM
  rw [cos_oangle_eq_cos_angle hAB.symm hMA, cos_oangle_eq_cos_angle hMA hAC.symm,
    abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg B A M], hBAM⟩),
    abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg M A C], hCAM⟩)] at hcos
  exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos


end Imo2023P2
