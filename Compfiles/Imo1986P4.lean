/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1986, Problem 4

Let A,B be successive vertices of a regular n-gon, n ≥ 5, with center O.
A rigid triangle XYZ, initially OAB, moves with Y and Z each tracing
the entire boundary, while X stays inside. Find the locus of X.

Normalize the circumradius to one in the complex plane, with O = 0,
A = 1 and B at argument 2π/n. A direct rigid motion is a translation
by X together with multiplication by a unit complex number.
-/

namespace Imo1986P4

open scoped Real ComplexConjugate

noncomputable section

def dir (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

def polygon (n : ℕ) : Polygon ℂ n :=
  ⟨fun i ↦ dir (i.val * (2*(π/n)))⟩

/-- Y starts at 1, Z at the next vertex. The multiplier g is the current
rotation of the rigid triangle. -/
def Motion (n : ℕ) (X Y Z : ℝ → ℂ) : Prop :=
  Continuous X ∧ Continuous Y ∧ Continuous Z ∧ X 0 = 0 ∧ Y 0 = 1 ∧
  Set.range Y = (polygon n).boundary ℝ ∧ Set.range Z = (polygon n).boundary ℝ ∧
  ∀ t, X t ∈ interior (convexHull ℝ (Set.range (polygon n).vertices)) ∧
    ∃ g : ℂ, ‖g‖ = 1 ∧ Y t = X t + g ∧ Z t = X t + g * dir (2*(π/n))

/-- A star of n segments, each pointing away from one vertex. -/
noncomputable determine solution (n : ℕ) : Set ℂ :=
  {z | ∃ i : Fin n, ∃ r ∈ Set.Icc 0 ((Real.cos (π/n))⁻¹ - 1),
    z = -(r : ℂ) * polygon n i}

variable {n : ℕ} [NeZero n]

snip begin

-- The projection argument is adapted from https://eulersolve.org/imo/1986/4/.
-- For the converse we use uniqueness of the configuration given Y, so that
-- tracing the boundary suffices regardless of the speed of the motion.

lemma dir_add (s t : ℝ) : dir (s+t) = dir s * dir t := by
  rw [dir, dir, dir, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] lemma dir_norm (t : ℝ) : ‖dir t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

@[simp] lemma dir_re (t : ℝ) : (dir t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t

@[simp] lemma dir_im (t : ℝ) : (dir t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

@[simp] lemma dir_conj (t : ℝ) : conj (dir t) = dir (-t) := by
  rw [dir, dir, ← Complex.exp_conj]
  simp

@[simp] lemma dir_zero : dir 0 = 1 := by simp [dir]

omit [NeZero n] in
@[simp] lemma norm_vertex (i : Fin n) : ‖polygon n i‖ = 1 := dir_norm _

lemma vertex_add (i j : Fin n) : polygon n (i+j) = polygon n i * polygon n j := by
  simp only [polygon,Fin.val_add_eq_ite]
  rw [← dir_add]
  split
  · rename_i h
    rw [Nat.cast_sub h]
    have hπ : (n : ℝ)*(π/n) = π := by field_simp; exact div_self (by exact_mod_cast NeZero.ne n)
    have hp : dir (2*π) = 1 := by rw [dir]; push_cast; exact Complex.exp_two_pi_mul_I
    rw [← mul_one (dir _), ← hp, ← dir_add]
    push_cast
    congr 1
    linear_combination -2 * hπ
  · push_cast
    rw [add_mul]

lemma vertex_next (hn : 5 ≤ n) (i : Fin n) :
    polygon n (i+1) = polygon n i * dir (2*(π/n)) := by
  rw [vertex_add]
  simp [polygon, Nat.mod_eq_of_lt (show 1 < n by omega)]

def edge (i : Fin n) (u : ℝ) : ℂ :=
  (1-(u:ℂ)) * polygon n i + u * polygon n (i+1)

lemma boundary (z : ℂ) :
    z ∈ (polygon n).boundary ℝ ↔ ∃ i : Fin n, ∃ u ∈ Set.Icc (0:ℝ) 1, edge i u = z := by
  simp [Polygon.boundary, Polygon.edgeSet, affineSegment, AffineMap.lineMap_apply_module,
    Complex.real_smul, edge]

omit [NeZero n] in
lemma inside {z : ℂ} (hz : z ∈ interior (convexHull ℝ (Set.range (polygon n).vertices))) :
    ‖z‖ < 1 := by
  have h : Set.range (polygon n).vertices ⊆ Metric.closedBall (0:ℂ) 1 := by
    rintro _ ⟨i,rfl⟩
    simp
  have hz' := interior_mono (convexHull_min h (convex_closedBall _ _)) hz
  simpa [interior_closedBall, Metric.mem_ball] using hz'

omit [NeZero n] in
lemma theta (hn : 5 ≤ n) : 0 < π/n ∧ 2*(π/n) < π/2 := by
  have h : (4:ℝ) < n := by exact_mod_cast (show 4 < n by omega)
  refine ⟨by positivity, ?_⟩
  field_simp
  linarith

omit [NeZero n] in
lemma side_length (hn : 5 ≤ n) : ‖dir (2*(π/n)) - 1‖ = 2 * Real.sin (π/n) := by
  obtain ⟨h₁,h₂⟩ := theta hn
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi h₁.le (by linarith)))).mp
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, dir_norm]
  simp [Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (π/n)]

omit [NeZero n] in
lemma w_ne (hn : 5 ≤ n) : dir (2*(π/n)) ≠ 1 := by
  obtain ⟨h₁,h₂⟩ := theta hn
  apply sub_ne_zero.mp
  rw [← norm_ne_zero_iff, side_length hn]
  exact (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h₁ (by linarith))).ne'

lemma sin_large {s t : ℝ} (hs : 0 < s) (ht : s < t) (ht' : t < π - s) :
    Real.sin s < Real.sin t := by
  rcases le_total t (π/2) with h|h
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h ht
  rw [← Real.sin_pi_sub t]
  apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith

/-- Rotate the bisector of two sides onto the real axis, and project
the segment joining their points onto the imaginary axis. -/
lemma projection (hn : 5 ≤ n) (i k : Fin n) (u v : ℝ) :
    (1-u+v) * Real.sin ((k.val+1:ℝ)*(π/n)) +
      (1-v+u) * Real.sin ((k.val-1:ℝ)*(π/n)) ≤ ‖edge (i+k) v - edge i u‖ := by
  let t := π/n
  let R := conj (polygon n i) * dir (-((k.val+1:ℝ)*t))
  have hR : ‖R‖ = 1 := by simp [R]
  have h₀ : R * polygon n i = dir (-((k.val+1:ℝ)*t)) := by
    have h : polygon n i * conj (polygon n i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
    unfold R
    rw [mul_comm, ← mul_assoc, h, one_mul]
  have h₁ : R * polygon n (i+1) = dir (-((k.val-1:ℝ)*t)) := by
    rw [vertex_next hn, ← mul_assoc, h₀, ← dir_add]; unfold t; congr 1; ring
  have h₂ : R * polygon n (i+k) = dir ((k.val-1:ℝ)*t) := by
    rw [vertex_add, ← mul_assoc, h₀]
    change dir _ * dir (k.val * (2*t)) = _
    rw [← dir_add]; congr 1; ring
  have h₃ : R * polygon n (i+k+1) = dir ((k.val+1:ℝ)*t) := by
    rw [vertex_next hn, ← mul_assoc, h₂, ← dir_add]; unfold t; congr 1; ring
  have e (j : Fin n) (a : ℝ) : R * edge j a =
      ↑(1-a) * (R * polygon n j) + (a:ℂ) * (R * polygon n (j+1)) := by
    unfold edge; push_cast; ring
  have h := Complex.im_le_norm (R * (edge (i+k) v - edge i u))
  rw [norm_mul,hR,one_mul,mul_sub,e,e,h₀,h₁,h₂,h₃] at h
  simp only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, dir_im, Real.sin_neg,t] at h
  linarith

lemma equality_cases (hn : 5 ≤ n) (i k : Fin n) (hk : 2 ≤ k.val) (hk' : k.val+2 ≤ n)
    {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hd : ‖edge (i+k) v - edge i u‖ = 2 * Real.sin (π/n)) :
    (k.val = 2 ∧ v = 0) ∨ (k.val+2 = n ∧ v = 1) := by
  let t := π/n
  have ht : 0 < t := (theta hn).1
  have hπ : (n : ℝ)*t = π := by unfold t; field_simp
  have h := projection hn i k u v
  rw [hd] at h
  have ha : 0 ≤ 1-u+v := by linarith [hu.2,hv.1]
  have hb : 0 ≤ 1-v+u := by linarith [hv.2,hu.1]
  by_cases he : k.val = 2
  · left
    refine ⟨he, ?_⟩
    rw [he] at h
    norm_num at h
    have hf : 4*t < π := by linarith [(theta hn).2]
    have hs := sin_large ht (show t < 3*t by linarith) (by linarith)
    change (1-u+v) * Real.sin (3*t) + (1-v+u) * Real.sin t ≤ 2 * Real.sin t at h
    by_contra hne
    have hp : 0 < 1-u+v := by linarith [hu.2,lt_of_le_of_ne hv.1 (Ne.symm hne)]
    linarith [mul_lt_mul_of_pos_left hs hp]
  have h₁ : (2:ℝ) < k.val := by exact_mod_cast (show 2 < k.val by omega)
  have h₂ : (k.val:ℝ)+2 ≤ n := by exact_mod_cast hk'
  have hs := sin_large ht (show t < (k.val-1:ℝ)*t by nlinarith)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ ht.le])
  have e : k.val+2 = n := by
    by_contra hne
    have h₃ : (k.val:ℝ)+2 < n := by exact_mod_cast (show k.val+2 < n by omega)
    have hs' := sin_large ht (show t < (k.val+1:ℝ)*t by nlinarith)
      (by nlinarith [mul_lt_mul_of_pos_right h₃ ht])
    change (1-u+v) * Real.sin ((k.val+1:ℝ)*t) +
      (1-v+u)*Real.sin ((k.val-1:ℝ)*t) ≤ 2*Real.sin t at h
    rcases ha.eq_or_lt with ha|ha
    · have hp : 0 < 1-v+u := by linarith
      linarith [mul_lt_mul_of_pos_left hs hp, mul_le_mul_of_nonneg_left hs'.le ha.le]
    linarith [mul_lt_mul_of_pos_left hs' ha, mul_le_mul_of_nonneg_left hs.le hb]
  right
  refine ⟨e,?_⟩
  change (1-u+v) * Real.sin ((k.val+1:ℝ)*t) +
    (1-v+u)*Real.sin ((k.val-1:ℝ)*t) ≤ 2*Real.sin t at h
  have h₃ : (k.val:ℝ)+2 = n := by exact_mod_cast e
  rw [show (k.val+1:ℝ)*t = π-t by nlinarith, Real.sin_pi_sub] at h
  by_contra hne
  have hp : 0 < 1-v+u := by linarith [hu.1,lt_of_le_of_ne hv.2 hne]
  linarith [mul_lt_mul_of_pos_left hs hp]

@[simp] lemma edge_zero (i : Fin n) : edge i 0 = polygon n i := by simp [edge]
@[simp] lemma edge_one (i : Fin n) : edge i 1 = polygon n (i+1) := by simp [edge]

lemma adjacent (hn : 5 ≤ n) (i : Fin n) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ (polygon n).boundary ℝ) (hd : ‖z - edge i u‖ = 2 * Real.sin (π/n)) :
    (∃ v ∈ Set.Icc (0:ℝ) 1, z = edge (i+1) v) ∨
    (∃ j : Fin n, j+1 = i ∧ ∃ v ∈ Set.Icc (0:ℝ) 1, z = edge j v) := by
  obtain ⟨j,v,hv,rfl⟩ := (boundary z).mp hz
  obtain ⟨k,rfl⟩ := (Equiv.addLeft i).surjective j
  change ‖edge (i+k) v - edge i u‖ = _ at hd
  change (∃ w ∈ Set.Icc (0:ℝ) 1, edge (i+k) v = _) ∨ _
  have one : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
  rcases Nat.eq_zero_or_pos k.val with he|he
  · have : k = 0 := Fin.ext he
    subst k
    simp only [add_zero, Equiv.coe_addLeft] at hd ⊢
    have e : edge i v - edge i u = ↑(v-u)*polygon n i*(dir (2*(π/n))-1) := by
      unfold edge; rw [vertex_next hn]; push_cast; ring
    rw [e,norm_mul,norm_mul,norm_vertex,mul_one,Complex.norm_real,Real.norm_eq_abs,
      ← side_length hn] at hd
    have he := mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (w_ne hn)))
      (hd.trans (one_mul _).symm)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h|h
    · exact Or.inl ⟨0,by simp,by rw [show v = 1 by linarith [hu.1,hv.2]]; simp⟩
    exact Or.inr ⟨i-1,sub_add_cancel _ _,1,by simp,
      by rw [show v = 0 by linarith [hu.2,hv.1]]; simp⟩
  by_cases h₁ : k.val = 1
  · have : k = 1 := Fin.ext (h₁.trans one.symm)
    subst k
    exact Or.inl ⟨v,hv,rfl⟩
  by_cases h₂ : k.val+1 = n
  · have h : k+1 = 0 := by apply Fin.ext; rw [Fin.val_add,one,h₂,Nat.mod_self];rfl
    exact Or.inr ⟨i+k,by simp [add_assoc,h],v,hv,rfl⟩
  rcases equality_cases hn i k (by omega) (by omega) hu hv hd with ⟨hk,rfl⟩|⟨hk,rfl⟩
  · have h : k = 1+1 := by
      apply Fin.ext
      rw [Fin.val_add, one, Nat.mod_eq_of_lt (by omega), hk]
    exact Or.inl ⟨1,by simp,by simp [h,add_assoc]⟩
  have h : k+1+1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_add,one,Nat.mod_eq_of_lt (show k.val+1 < n by omega),show k.val+1+1=n by omega,
      Nat.mod_self];rfl
  exact Or.inr ⟨i+k+1,by rw [add_assoc i k 1,add_assoc,h,add_zero],0,by simp,by simp⟩

omit [NeZero n] in
lemma cos_pos (hn : 5 ≤ n) : 0 < Real.cos (2*(π/n)) := by
  obtain ⟨h₁,h₂⟩ := theta hn
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith,h₂⟩

lemma entering (hn : 5 ≤ n) (i : Fin n) (u : ℝ) :
    edge i u = polygon n (i+1) * (u + ↑(1-u) * conj (dir (2*(π/n)))) := by
  have h : dir (2*(π/n)) * conj (dir (2*(π/n))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  rw [edge, vertex_next hn]
  push_cast
  linear_combination ((u:ℂ)-1)*polygon n i*h

lemma leaving (hn : 5 ≤ n) (i : Fin n) (v : ℝ) :
    edge i v = polygon n i * (1-v + v*dir (2*(π/n))) := by
  rw [edge, vertex_next hn];ring

lemma forward (hn : 5 ≤ n) (i : Fin n) {u v : ℝ}
    {z g : ℂ} (hg : ‖g‖ = 1)
    (hy : edge i (1-u) = z+g) (hz : edge (i+1) v = z+g*dir (2*(π/n))) :
    z = ↑(1-u-v) * polygon n (i+1) ∧
    u^2+v^2+2*u*v*Real.cos (2*(π/n)) = 1 := by
  rw [entering hn, sub_sub_cancel] at hy
  rw [leaving hn] at hz
  have h : dir (2*(π/n)) * conj (dir (2*(π/n))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  push_cast at hy
  have he : z = ↑(1-u-v) * polygon n (i+1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (w_ne hn))
    push_cast
    linear_combination hz - dir (2*(π/n))*hy + (u:ℂ)*polygon n (i+1)*h
  refine ⟨he,?_⟩
  have hge : g = polygon n (i+1) * ((v:ℂ) + u*conj (dir (2*(π/n)))) := by
    push_cast at he
    linear_combination -hy - he
  rw [hge, norm_mul, norm_vertex, one_mul] at hg
  have hsq := congrArg (· ^ 2) hg
  rw [Complex.sq_norm,Complex.normSq_add,map_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq] at hsq
  simp only [Complex.norm_conj, dir_norm, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    Complex.re_ofReal_mul, dir_re] at hsq
  linarith

lemma no_reverse (hn : 5 ≤ n) (i : Fin n) {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) {z g : ℂ} (hin : ‖z‖ < 1)
    (hy : edge (i+1) u = z+g) (hz : edge i v = z+g*dir (2*(π/n))) : False := by
  rw [entering hn] at hz
  rw [leaving hn] at hy
  have h : dir (2*(π/n)) * conj (dir (2*(π/n))) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  have he : z = polygon n (i+1) *
      (1 + ↑(1-v)*conj (dir (2*(π/n))) + u * dir (2*(π/n))) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (w_ne hn))
    push_cast at hz ⊢
    linear_combination hz - dir (2*(π/n))*hy + ((v:ℂ)-1)*polygon n (i+1)*h
  rw [he,norm_mul,norm_vertex,one_mul] at hin
  have hlt := lt_of_le_of_lt (Complex.re_le_norm _) hin
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.conj_re,dir_re] at hlt
  linarith [mul_nonneg (sub_nonneg.mpr hv.2) (cos_pos hn).le, mul_nonneg hu.1 (cos_pos hn).le]

lemma config (hn : 5 ≤ n) (i : Fin n) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {z g : ℂ} (hin : ‖z‖ < 1) (hg : ‖g‖ = 1) (hy : edge i (1-u) = z+g)
    (hz : z+g*dir (2*(π/n)) ∈ (polygon n).boundary ℝ) :
    ∃ v ∈ Set.Icc (0:ℝ) 1, z = ↑(1-u-v) * polygon n (i+1) ∧
      u^2+v^2+2*u*v*Real.cos (2*(π/n)) = 1 := by
  have hu' : 1-u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have hd : ‖z+g*dir (2*(π/n)) - edge i (1-u)‖ = 2 * Real.sin (π/n) := by
    rw [hy,add_sub_add_left_eq_sub,← mul_sub_one,norm_mul,hg,one_mul,side_length hn]
  rcases adjacent hn i hu' hz hd with ⟨v,hv,he⟩|⟨j,rfl,v,hv,he⟩
  · exact ⟨v,hv,forward hn i hg hy he.symm⟩
  exact (no_reverse hn j hu' hv hin hy he.symm).elim

omit [NeZero n] in
lemma cos_theta (hn : 5 ≤ n) : 0 < Real.cos (π/n) := by
  obtain ⟨h₁,h₂⟩ := theta hn
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩

omit [NeZero n] in
lemma bounds (hn : 5 ≤ n) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : u^2+v^2+2*u*v*Real.cos (2*(π/n)) = 1) :
    u+v-1 ∈ Set.Icc 0 ((Real.cos (π/n))⁻¹ - 1) := by
  have h : 1 ≤ (u+v)^2 := by
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (2*(π/n))) (mul_nonneg hu hv)]
  constructor
  · nlinarith
  rw [sub_le_sub_iff_right]
  rw [inv_eq_one_div, le_div_iff₀ (cos_theta hn)]
  have hsq : ((u+v)*Real.cos (π/n))^2 ≤ 1 := by
    have hc := Real.sin_sq_add_cos_sq (π/n)
    rw [Real.cos_two_mul] at he
    linear_combination he + (u-v)^2 * hc + neg_nonpos.mpr (sq_nonneg ((u-v)*Real.sin (π/n)))
  nlinarith

omit [NeZero n] in
lemma attain (hn : 5 ≤ n) {r : ℝ} (hr : r ∈ Set.Icc 0 ((Real.cos (π/n))⁻¹ - 1)) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ v ∈ Set.Icc (0:ℝ) 1, u+v = 1+r ∧
      u^2+v^2+2*u*v*Real.cos (2*(π/n)) = 1 := by
  let s := 1+r
  have hs : 1 ≤ s := by unfold s; linarith [hr.1]
  let f (u : ℝ) := u^2+(s-u)^2+2*u*(s-u)*Real.cos (2*(π/n))
  have he : s*Real.cos (π/n) ≤ 1 := by
    rw [← le_div_iff₀ (cos_theta hn), one_div]
    unfold s; linarith [hr.2]
  have h₀ : 1 ≤ f 0 := by unfold f; nlinarith
  have h₁ : f (s/2) ≤ 1 := by
    have eq : f (s/2) = (s*Real.cos (π/n))^2 := by unfold f;rw [Real.cos_two_mul];ring
    have hp := mul_nonneg (show 0 ≤ s by linarith) (cos_theta hn).le
    rw [eq]
    nlinarith
  obtain ⟨u,hu,h⟩ := intermediate_value_Icc' (f := f) (show 0 ≤ s/2 by linarith)
    (by unfold f; fun_prop) (show (1:ℝ) ∈ Set.Icc _ _ from ⟨h₁,h₀⟩)
  have hv : 0 ≤ s-u := by linarith [hu.2]
  refine ⟨u,⟨hu.1,?_⟩,s-u,⟨hv,?_⟩,by change u+(s-u) = s; ring,h⟩
  all_goals
    unfold f at h
    nlinarith [mul_nonneg (mul_nonneg hu.1 hv) (cos_pos hn).le]

snip end

problem imo1986_p4 (hn : 5 ≤ n) (X Y Z : ℝ → ℂ) (hm : Motion n X Y Z) :
    Set.range X = solution n := by
  obtain ⟨_,_,_,_,_,hy,hz,hm⟩ := hm
  have e (i : Fin n) (u t : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (he : edge i (1-u) = Y t) :
      ∃ v ∈ Set.Icc (0:ℝ) 1, X t = ↑(1-u-v) * polygon n (i+1) ∧
        u^2+v^2+2*u*v*Real.cos (2*(π/n)) = 1 := by
    obtain ⟨hin,g,hg,ey,ez⟩ := hm t
    apply config hn i hu (inside hin) hg (he.trans ey)
    rw [← ez, ← hz]
    exact Set.mem_range_self t
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨i,s,hs,he⟩ := (boundary (Y t)).mp (hy ▸ Set.mem_range_self t)
    let u := 1-s
    have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    obtain ⟨v,hv,he',hf⟩ := e i u t hu (by simpa [u] using he)
    refine ⟨i+1,u+v-1,bounds hn hu.1 hv.1 hf,?_⟩
    rw [he']; push_cast; ring
  · rintro ⟨j,r,hr,rfl⟩
    let i := j-1
    obtain ⟨u,hu,v,hv,hs,h⟩ := attain hn hr
    have hy' : edge i (1-u) ∈ Set.range Y := by
      rw [hy,boundary]
      exact ⟨i,1-u,⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩,rfl⟩
    obtain ⟨t,ht⟩ := hy'
    obtain ⟨w,hw,he,hf⟩ := e i u t hu ht.symm
    have heq : w = v := by
      have eq : (w-v)*(w+v+2*u*Real.cos (2*(π/n))) = 0 := by linear_combination hf - h
      rcases mul_eq_zero.mp eq with h₁|h₁
      · exact sub_eq_zero.mp h₁
      linarith [hw.1,hv.1,mul_nonneg hu.1 (cos_pos hn).le]
    refine ⟨t,?_⟩
    rw [he,heq,show i+1 = j from sub_add_cancel _ _, show 1-u-v = -r by linarith,
      Complex.ofReal_neg]

end
end Imo1986P4
