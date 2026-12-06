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
# International Mathematical Olympiad 2013, Problem 3

Let the excircle of triangle ABC opposite the vertex A be tangent to the side BC at the
point A₁. Define the points B₁ on CA and C₁ on AB analogously, using the excircles opposite
B and C, respectively. Suppose that the circumcentre of triangle A₁B₁C₁ lies on the
circumcircle of triangle ABC. Prove that triangle ABC is right-angled.
-/

namespace Imo2013P3

open EuclideanGeometry

snip begin

/-
# Solution

Let `u = s - a`, `v = s - b`, `w = s - c`, where `a`, `b`, `c` are the side lengths and `s` is
the semiperimeter. Then `BA₁ = w`, `A₁C = v`, `CB₁ = u`, `B₁A = w`, `AC₁ = v`, `C₁B = u`.

We work in the coordinates given by `U = B - A` and `V = C - A`. The circumcentre
`A + x U + y V` of `A₁B₁C₁` is determined by two linear equations, and substituting the
solution into the equation of the circumcircle of `ABC` gives

  `u v w (u + v) (u + w) (v + w) (u + v + w) g f₁ f₂ f₃ = 0`,

where `g = u (v - w)² + u² v + u² w + v² w + v w² > 0` and
`f₁ = u² + uv + uw - vw = (b² + c² - a²) / 2`, and similarly for `f₂` and `f₃`.
So one of the angles is a right angle.
-/

/-- The squared norm of `α U + β V`, where `U = B - A`, `V = C - A` and the triangle `ABC` has
sides `BC = v + w`, `CA = u + w`, `AB = u + v`. -/
def N (u v w α β : ℝ) : ℝ :=
  (u + v) ^ 2 * α ^ 2 + (u + w) ^ 2 * β ^ 2 + 2 * (u ^ 2 + u * v + u * w - v * w) * α * β

/-- The algebraic core. The point `A + x U + y V` is equidistant from `A₁`, `B₁`, `C₁`
and lies on the circumcircle of `ABC`. -/
lemma core {u v w x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h1 : N u v w (x - v / (v + w)) (y - w / (v + w)) = N u v w x (y - w / (u + w)))
    (h2 : N u v w x (y - w / (u + w)) = N u v w (x - v / (u + v)) y)
    (h3 : N u v w x y = (u + v) ^ 2 * x + (u + w) ^ 2 * y) :
    u ^ 2 + u * v + u * w - v * w = 0 ∨ v ^ 2 + u * v + v * w - u * w = 0 ∨
      w ^ 2 + u * w + v * w - u * v = 0 := by
  -- The perpendicular bisectors of `A₁B₁` and `B₁C₁`.
  have L1 : 2*(u^3*v + u^3*w + 2*u^2*v^2 + u^2*v*w + u^2*w^2 + u*v^3 + u*v^2*w - 2*u*v*w^2 + v^3*w +
      v^2*w^2) * x +
      2*(u + w)*(u^2*v + u^2*w + u*v^2 + u*w^2 - v^2*w - v*w^2) * y +
      -(u + w)*(u^2*v + u^2*w + 2*u*v^2 + 2*u*w^2 + v^3 - v^2*w - 2*v*w^2) = 0 := by
    have e : ∀ n₁ n₂ : ℝ, n₁ = n₂ → -((v + w) * (u + w)) * (n₁ - n₂) = 0 := by
      rintro _ _ rfl; ring
    rw [← e _ _ h1]
    simp only [N]
    field_simp
    ring
  have L2 : 2*(u + v)*(u^2*v - u^2*w + u*v^2 - u*w^2 + v^2*w + v*w^2) * x +
      2*(u + w)*(u^2*v - u^2*w + u*v^2 - u*w^2 - v^2*w - v*w^2) * y +
      -(u + v)*(u + w)*(v - w)*(v + w) = 0 := by
    have e : ∀ n₁ n₂ : ℝ, n₁ = n₂ → (u + w) * (u + v) * (n₁ - n₂) = 0 := by
      rintro _ _ rfl; ring
    rw [← e _ _ h2]
    simp only [N]
    field_simp
    ring
  -- Solve for `x` and `y`.
  set D : ℝ := -16 * u ^ 2 * v ^ 2 * w ^ 2 * (u + v + w) with hD
  set X : ℝ := (u + w) * (u^4*v^2 - u^4*w^2 + 2*u^3*v^3 - 2*u^3*v^2*w + 2*u^3*v*w^2 - 2*u^3*w^3
    + u^2*v^4 -
      4*u^2*v^3*w - 2*u^2*v^2*w^2 + 2*u^2*v*w^3 - u^2*w^4 - 2*u*v^4*w - 4*u*v^3*w^2 -
      2*u*v^2*w^3 + v^4*w^2 + 2*v^3*w^3 + v^2*w^4) with hX
  set Y : ℝ := -(u + v) * (u^4*v^2 - u^4*w^2 + 2*u^3*v^3 - 2*u^3*v^2*w + 2*u^3*v*w^2 - 2*u^3*w^3
    + u^2*v^4 -
      2*u^2*v^3*w + 2*u^2*v^2*w^2 + 4*u^2*v*w^3 - u^2*w^4 + 2*u*v^3*w^2 + 4*u*v^2*w^3 +
      2*u*v*w^4 - v^4*w^2 - 2*v^3*w^3 - v^2*w^4) with hY
  have hg : 2 * (u + w) ≠ 0 := by positivity
  have hx : D * x = X := by
    refine sub_eq_zero.1 (mul_left_cancel₀ hg ?_)
    rw [mul_zero]
    linear_combination (2*(u + w)*(u^2*v - u^2*w + u*v^2 - u*w^2 - v^2*w - v*w^2)) * L1 -
      (2*(u + w)*(u^2*v + u^2*w + u*v^2 + u*w^2 - v^2*w - v*w^2)) * L2
  have hy : D * y = Y := by
    refine sub_eq_zero.1 (mul_left_cancel₀ hg ?_)
    rw [mul_zero]
    linear_combination (2*(u^3*v + u^3*w + 2*u^2*v^2 + u^2*v*w + u^2*w^2 + u*v^3 + u*v^2*w -
      2*u*v*w^2 + v^3*w + v^2*w^2)) * L2 -
      (2*(u + v)*(u^2*v - u^2*w + u*v^2 - u*w^2 + v^2*w + v*w^2)) * L1
  have h4 : N u v w X Y = D * ((u + v) ^ 2 * X + (u + w) ^ 2 * Y) := by
    rw [← hx, ← hy]
    simp only [N] at h3 ⊢
    linear_combination D ^ 2 * h3
  have h5 : -4 * u * v * w * (u + v) * (u + w) * (v + w) * (u + v + w) *
      (u * (v - w) ^ 2 + u ^ 2 * v + u ^ 2 * w + v ^ 2 * w + v * w ^ 2) *
      ((u ^ 2 + u * v + u * w - v * w) * ((v ^ 2 + u * v + v * w - u * w) *
        (w ^ 2 + u * w + v * w - u * v))) = 0 := by
    simp only [N, hD, hX, hY] at h4
    linear_combination h4
  have hK : -4 * u * v * w * (u + v) * (u + w) * (v + w) * (u + v + w) *
      (u * (v - w) ^ 2 + u ^ 2 * v + u ^ 2 * w + v ^ 2 * w + v * w ^ 2) ≠ 0 := by
    have h6 : 0 < u * (v - w) ^ 2 + u ^ 2 * v + u ^ 2 * w + v ^ 2 * w + v * w ^ 2 := by
      positivity
    have h7 : 0 < 4 * u * v * w * (u + v) * (u + w) * (v + w) * (u + v + w) := by positivity
    refine mul_ne_zero ?_ h6.ne'
    rw [show -4 * u * v * w * (u + v) * (u + w) * (v + w) * (u + v + w) =
      -(4 * u * v * w * (u + v) * (u + w) * (v + w) * (u + v + w)) by ring]
    exact neg_ne_zero.2 h7.ne'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hK) with h | h
  · exact Or.inl h
  · exact Or.inr (mul_eq_zero.1 h)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]

/-- The volume of a side of a triangle. -/
lemma volume_faceOpposite (t : Affine.Triangle ℝ P) {m p q : Fin 3} (hp : p ≠ m) (hq : q ≠ m)
    (hpq : p ≠ q) : (t.faceOpposite m).volume = dist (t.points p) (t.points q) := by
  rw [Affine.Simplex.volume_eq_dist, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  fin_cases m <;> fin_cases p <;> fin_cases q <;>
    first
    | exact absurd rfl hp
    | exact absurd rfl hq
    | exact absurd rfl hpq
    | rfl
    | exact dist_comm _ _

/-- The position of the point where an excircle touches the opposite side. -/
lemma touchpoint_eq (t : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    t.touchpoint {i} i = AffineMap.lineMap (t.points j) (t.points k)
      ((dist (t.points j) (t.points k) + dist (t.points i) (t.points k) -
        dist (t.points i) (t.points j)) / (2 * dist (t.points j) (t.points k))) ∧
      dist (t.points j) (t.points k) < dist (t.points i) (t.points k) +
        dist (t.points i) (t.points j) := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    clear t
    decide +revert
  obtain ⟨l, -, hl⟩ := (t.sbtw_touchpoint_singleton hij.symm hjk hik).wbtw
  have horth : inner ℝ (t.touchpoint {i} i -ᵥ t.excenter {i}) (t.points k -ᵥ t.points j) = 0 := by
    have h := orthogonalProjection_vsub_mem_direction_orthogonal
      (affineSpan ℝ (Set.range (t.faceOpposite i).points)) (t.excenter {i})
    refine Submodule.inner_left_of_mem_orthogonal ?_ h
    rw [Affine.Simplex.range_faceOpposite_points]
    exact AffineSubspace.vsub_mem_direction
      (mem_affineSpan ℝ (Set.mem_image_of_mem _ hik.symm))
      (mem_affineSpan ℝ (Set.mem_image_of_mem _ hij.symm))
  have ha := volume_faceOpposite t hij.symm hik.symm hjk
  have hb := volume_faceOpposite t hij hjk.symm hik
  have hc := volume_faceOpposite t hik hjk hij
  set a := dist (t.points j) (t.points k)
  set b := dist (t.points i) (t.points k)
  set c := dist (t.points i) (t.points j)
  have hsum : ∑ m, t.excenterWeightsFace {i} m = -a + b + c := by
    rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    simp only [Affine.Simplex.excenterWeightsFace, Finset.mem_singleton, ite_true, hij.symm,
      hik.symm, ite_false, ha, hb, hc]
    ring
  have hexc : t.excenter {i} -ᵥ t.points j =
      (-a / (-a + b + c)) • (t.points i -ᵥ t.points j) +
        (c / (-a + b + c)) • (t.points k -ᵥ t.points j) := by
    rw [Affine.Simplex.excenter_eq_affineCombination,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (t.excenterExists_singleton i).sum_excenterWeights_eq_one (t.points j),
      vadd_vsub, Finset.weightedVSubOfPoint_apply, huniv,
      Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, vsub_self, smul_zero, zero_add]
    simp only [Affine.Simplex.excenterWeights_eq_excenterWeightsFace_div, hsum]
    simp only [Affine.Simplex.excenterWeightsFace, Finset.mem_singleton, ite_true, hik.symm,
      ite_false, ha, hc]
    ring_nf
  have hS : 0 < -a + b + c := by
    rw [← hsum]
    simp_rw [Affine.Simplex.excenterWeightsFace_eq_volume_mul_excenterWeightsUnnorm,
      ← Finset.mul_sum]
    exact mul_pos (mul_pos (by norm_num) t.volume_pos) (t.sum_excenterWeightsUnnorm_singleton_pos i)
  have ha0 : 0 < a := dist_pos.2 (t.independent.injective.ne hjk)
  have hin : inner ℝ (t.points i -ᵥ t.points j) (t.points k -ᵥ t.points j) =
      (c ^ 2 + a ^ 2 - b ^ 2) / 2 := by
    have h1 : b ^ 2 = ‖(t.points i -ᵥ t.points j) - (t.points k -ᵥ t.points j)‖ ^ 2 := by
      rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub]
    rw [@norm_sub_sq_real, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (t.points k)] at h1
    change b ^ 2 = c ^ 2 - 2 * _ + a ^ 2 at h1
    linear_combination h1 / 2
  rw [← hl, ← vsub_sub_vsub_cancel_right _ _ (t.points j), hexc, AffineMap.lineMap_vsub_left,
    inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hin, real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub,
    dist_comm (t.points k)] at horth
  change l * a ^ 2 - (-a / (-a + b + c) * ((c ^ 2 + a ^ 2 - b ^ 2) / 2) +
    c / (-a + b + c) * a ^ 2) = 0 at horth
  have key : l * a ^ 2 * (-a + b + c) = -a * ((c ^ 2 + a ^ 2 - b ^ 2) / 2) + c * a ^ 2 := by
    have e : (-a / (-a + b + c)) * ((c ^ 2 + a ^ 2 - b ^ 2) / 2) + c / (-a + b + c) * a ^ 2 =
        (-a * ((c ^ 2 + a ^ 2 - b ^ 2) / 2) + c * a ^ 2) / (-a + b + c) := by
      field_simp
    rw [e, sub_eq_zero, eq_div_iff hS.ne'] at horth
    exact horth
  refine ⟨?_, by linarith⟩
  rw [← hl]
  congr 1
  rw [eq_div_iff (by positivity)]
  exact mul_right_cancel₀ (mul_pos ha0 hS).ne' (by linear_combination 2 * key)

/-- Squared distances in the coordinates given by `U` and `W`. -/
lemma dist_sq_comb {A : P} {U W : V} {u v w : ℝ} (hU : inner ℝ U U = (u + v) ^ 2)
    (hW : inner ℝ W W = (u + w) ^ 2) (hUW : inner ℝ U W = u ^ 2 + u * v + u * w - v * w)
    (α₁ β₁ α₂ β₂ : ℝ) :
    dist ((α₁ • U + β₁ • W) +ᵥ A) ((α₂ • U + β₂ • W) +ᵥ A) ^ 2 =
      N u v w (α₁ - α₂) (β₁ - β₂) := by
  have e : (α₁ • U + β₁ • W) - (α₂ • U + β₂ • W) = (α₁ - α₂) • U + (β₁ - β₂) • W := by module
  rw [dist_eq_norm_vsub V, vadd_vsub_vadd_cancel_right, ← real_inner_self_eq_norm_sq, e]
  simp only [N, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm U W, hU, hW, hUW]
  ring

/-- The equation of a sphere through `A`, `A + U`, `A + W`. -/
lemma dist_sq_of_mem_sphere {A O : P} {U W : V} {R x y : ℝ} (hA : dist A O = R)
    (hB : dist (U +ᵥ A) O = R) (hC : dist (W +ᵥ A) O = R)
    (hX : dist ((x • U + y • W) +ᵥ A) O = R) :
    dist ((x • U + y • W) +ᵥ A) A ^ 2 = x * inner ℝ U U + y * inner ℝ W W := by
  have h (T : V) (hT : dist (T +ᵥ A) O = R) : inner ℝ T T = 2 * inner ℝ T (O -ᵥ A) := by
    have h1 : ‖T - (O -ᵥ A)‖ ^ 2 = ‖O -ᵥ A‖ ^ 2 := by
      rw [← dist_eq_norm_vsub V O A, dist_comm O A, hA, ← hT, dist_eq_norm_vsub V (T +ᵥ A) O,
        vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev O A, sub_eq_add_neg]
    rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq] at h1
    linarith
  have h1 := h U hB
  have h2 := h W hC
  have h3 := h _ hX
  rw [dist_eq_norm_vsub V, vadd_vsub, ← real_inner_self_eq_norm_sq, h3, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  linear_combination -x * h1 - y * h2

snip end

problem imo2013_p3 {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (A B C A₁ B₁ C₁ : P)
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hA₁ : A₁ = (⟨_, hABC⟩ : Affine.Triangle ℝ P).touchpoint {0} 0)
    (hB₁ : B₁ = (⟨_, hABC⟩ : Affine.Triangle ℝ P).touchpoint {1} 1)
    (hC₁ : C₁ = (⟨_, hABC⟩ : Affine.Triangle ℝ P).touchpoint {2} 2)
    (hA₁B₁C₁ : AffineIndependent ℝ ![A₁, B₁, C₁])
    (hO : (⟨_, hA₁B₁C₁⟩ : Affine.Triangle ℝ P).circumcenter ∈
      (⟨_, hABC⟩ : Affine.Triangle ℝ P).circumsphere) :
    ∠ B A C = Real.pi / 2 ∨ ∠ A B C = Real.pi / 2 ∨ ∠ A C B = Real.pi / 2 := by
  set t : Affine.Triangle ℝ P := ⟨_, hABC⟩
  set T : Affine.Triangle ℝ P := ⟨_, hA₁B₁C₁⟩
  -- The positions of the touchpoints.
  obtain ⟨hA₁', ha⟩ : A₁ = AffineMap.lineMap B C
      ((dist B C + dist A C - dist A B) / (2 * dist B C)) ∧ dist B C < dist A C + dist A B :=
    hA₁ ▸ touchpoint_eq t (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨hB₁', hb⟩ : B₁ = AffineMap.lineMap C A
      ((dist C A + dist B A - dist B C) / (2 * dist C A)) ∧ dist C A < dist B A + dist B C :=
    hB₁ ▸ touchpoint_eq t (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  obtain ⟨hC₁', hc⟩ : C₁ = AffineMap.lineMap A B
      ((dist A B + dist C B - dist C A) / (2 * dist A B)) ∧ dist A B < dist C B + dist C A :=
    hC₁ ▸ touchpoint_eq t (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  rw [dist_comm C A, dist_comm B A] at hB₁' hb
  rw [dist_comm C B, dist_comm C A] at hC₁' hc
  -- Ravi substitution.
  obtain ⟨u, v, w, hu, hv, hw, hBC, hAC, hAB⟩ : ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      dist B C = v + w ∧ dist A C = u + w ∧ dist A B = u + v :=
    ⟨(dist A C + dist A B - dist B C) / 2, (dist A B + dist B C - dist A C) / 2,
      (dist B C + dist A C - dist A B) / 2, by linarith, by linarith, by linarith, by ring,
      by ring, by ring⟩
  rw [hBC, hAC, hAB] at hA₁' hB₁' hC₁'
  have e1 : (v + w + (u + w) - (u + v)) / (2 * (v + w)) = w / (v + w) := by field_simp; ring
  have e2 : (u + w + (u + v) - (v + w)) / (2 * (u + w)) = u / (u + w) := by field_simp; ring
  have e3 : (u + v + (v + w) - (u + w)) / (2 * (u + v)) = v / (u + v) := by field_simp; ring
  rw [e1] at hA₁'
  rw [e2] at hB₁'
  rw [e3] at hC₁'
  -- Coordinates.
  have hU : inner ℝ (B -ᵥ A) (B -ᵥ A) = (u + v) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, dist_comm, hAB]
  have hW : inner ℝ (C -ᵥ A) (C -ᵥ A) = (u + w) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub V, dist_comm, hAC]
  have hUW : inner ℝ (B -ᵥ A) (C -ᵥ A) = u ^ 2 + u * v + u * w - v * w := by
    have h1 : dist B C ^ 2 = ‖(B -ᵥ A) - (C -ᵥ A)‖ ^ 2 := by
      rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub]
    rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hU, hW,
      hBC] at h1
    linear_combination h1 / 2
  have cA : A = ((0 : ℝ) • (B -ᵥ A) + (0 : ℝ) • (C -ᵥ A)) +ᵥ A := by simp
  have cA₁ : A₁ = ((v / (v + w)) • (B -ᵥ A) + (w / (v + w)) • (C -ᵥ A)) +ᵥ A := by
    have e : v / (v + w) = 1 - w / (v + w) := by field_simp; ring
    rw [hA₁', AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right C B A, e]
    module
  have cB₁ : B₁ = ((0 : ℝ) • (B -ᵥ A) + (w / (u + w)) • (C -ᵥ A)) +ᵥ A := by
    have e : w / (u + w) = 1 - u / (u + w) := by field_simp; ring
    rw [hB₁', AffineMap.lineMap_apply, eq_vadd_iff_vsub_eq, vadd_vsub_assoc,
      ← neg_vsub_eq_vsub_rev C A, e]
    module
  have cC₁ : C₁ = ((v / (u + v)) • (B -ᵥ A) + (0 : ℝ) • (C -ᵥ A)) +ᵥ A := by
    rw [hC₁', AffineMap.lineMap_apply, zero_smul, add_zero]
  obtain ⟨x, y, cO⟩ : ∃ x y : ℝ, T.circumcenter = (x • (B -ᵥ A) + y • (C -ᵥ A)) +ᵥ A := by
    obtain ⟨wt, hwt, hO'⟩ :=
      eq_affineCombination_of_mem_affineSpan_of_fintype T.circumcenter_mem_affineSpan
    refine ⟨wt 0 * (v / (v + w)) + wt 2 * (v / (u + v)),
      wt 0 * (w / (v + w)) + wt 1 * (w / (u + w)), ?_⟩
    rw [hO', eq_vadd_iff_vsub_eq,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hwt A, vadd_vsub,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    change wt 0 • (A₁ -ᵥ A) + wt 1 • (B₁ -ᵥ A) + wt 2 • (C₁ -ᵥ A) = _
    rw [cA₁, cB₁, cC₁, vadd_vsub, vadd_vsub, vadd_vsub]
    module
  -- The circumcentre of `A₁B₁C₁` is equidistant from `A₁`, `B₁`, `C₁`.
  have d1 : dist T.circumcenter A₁ = dist T.circumcenter B₁ :=
    (T.dist_circumcenter_eq_circumradius' 0).trans (T.dist_circumcenter_eq_circumradius' 1).symm
  have d2 : dist T.circumcenter B₁ = dist T.circumcenter C₁ :=
    (T.dist_circumcenter_eq_circumradius' 1).trans (T.dist_circumcenter_eq_circumradius' 2).symm
  have h1 : dist T.circumcenter A₁ ^ 2 = dist T.circumcenter B₁ ^ 2 := by rw [d1]
  have h2 : dist T.circumcenter B₁ ^ 2 = dist T.circumcenter C₁ ^ 2 := by rw [d2]
  rw [cO, cA₁, cB₁, dist_sq_comb hU hW hUW, dist_sq_comb hU hW hUW] at h1
  rw [cO, cB₁, cC₁, dist_sq_comb hU hW hUW, dist_sq_comb hU hW hUW] at h2
  simp only [sub_zero] at h1 h2
  -- It lies on the circumcircle of `ABC`.
  have h3 : N u v w x y = (u + v) ^ 2 * x + (u + w) ^ 2 * y := by
    have h := dist_sq_of_mem_sphere (A := A) (O := t.circumcenter) (U := B -ᵥ A) (W := C -ᵥ A)
      (R := t.circumradius) (x := x) (y := y) (t.dist_circumcenter_eq_circumradius 0)
      (by rw [vsub_vadd]; exact t.dist_circumcenter_eq_circumradius 1)
      (by rw [vsub_vadd]; exact t.dist_circumcenter_eq_circumradius 2)
      (by rw [← cO]; exact hO)
    have h' := dist_sq_comb (A := A) hU hW hUW x y 0 0
    rw [← cA] at h'
    simp only [sub_zero] at h'
    rw [← h', h, hU, hW]
    ring
  rcases core hu hv hw h1 h2 h3 with h | h | h
  · left
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      hUW, h]
  · right; left
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      ← neg_vsub_eq_vsub_rev B A, ← vsub_sub_vsub_cancel_right C B A, inner_neg_left,
      inner_sub_right, hUW, hU]
    linear_combination h
  · right; right
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      ← neg_vsub_eq_vsub_rev C A, ← vsub_sub_vsub_cancel_right B C A, inner_neg_left,
      inner_sub_right, real_inner_comm, hUW, hW]
    linear_combination h

end Imo2013P3
