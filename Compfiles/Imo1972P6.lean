/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1972, Problem 6

Given four distinct parallel planes, prove that there exists a regular
tetrahedron with a vertex on each plane.

We allow the planes to lie in any real inner product space.
-/

namespace Imo1972P6

open scoped Affine

snip begin

section

/- Let V be the common direction of the planes. Each plane is specified by
its point qᵢ in Vᗮ. Starting with a regular tetrahedron in ℝ³, we map its
vertices to the qᵢ by an affine map with linear part D.

In a suitable orthonormal basis, D sends the three axes to orthogonal
vectors. We can lengthen the two shorter images to match the longest by
adding vectors along the two axes of V. This keeps each vertex in its
plane and makes the map scale all distances by the same factor. -/

open scoped RealInnerProductSpace

abbrev W := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restricting to the range lets us take the adjoint even when the ambient
space is infinite-dimensional. The spectral theorem orders the eigenvalues
of the Gram operator from largest to smallest. -/
lemma principal_axes (D : W →ₗ[ℝ] E) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ W) (a : Fin 3 → ℝ), Antitone a ∧
      ∀ i j, ⟪D (e i), D (e j)⟫ = a i * ⟪e i, e j⟫ := by
  let A := D.rangeRestrict
  have h := A.isSymmetric_adjoint_comp_self
  have hw : Module.finrank ℝ W = 3 := by simp [W]
  let e := h.eigenvectorBasis hw
  refine ⟨e, h.eigenvalues hw, h.eigenvalues_antitone hw, fun i j => ?_⟩
  change ⟪A (e i), A (e j)⟫ = _
  rw [← LinearMap.adjoint_inner_left]
  change ⟪(A.adjoint ∘ₗ A) (e i), e j⟫ = _
  rw [h.apply_eigenvectorBasis hw i, real_inner_smul_left]
  rfl

/-- The longest axis needs no correction. Along the other two axes we can
supply the missing squared lengths using orthogonal vectors in the plane. -/
lemma correction (V : Submodule ℝ E) (hdim : Module.finrank ℝ V = 2)
    (a : Fin 3 → ℝ) (ha : Antitone a) :
    ∃ u : Fin 3 → V, ∀ i j, ⟪u i, u j⟫ = (a 0 - a i) * (if i = j then 1 else 0) := by
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  refine ⟨Fin.cons 0 (fun i => √(a 0 - a i.succ) • b i), ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ, real_inner_smul_left, real_inner_smul_right,
      b.inner_eq_ite, Fin.succ_inj] <;> simp
  rename_i i j
  by_cases hij : i = j
  · subst j
    simp [← sq, Real.sq_sqrt (sub_nonneg.mpr (ha (Fin.zero_le i.succ)))]
  · simp [hij]

lemma scaled_norm (F : W →ₗ[ℝ] E) (e : OrthonormalBasis (Fin 3) ℝ W) (c : ℝ)
    (h : ∀ i j, ⟪F (e i), F (e j)⟫ = c * ⟪e i, e j⟫) (x : W) :
    ‖F x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← e.sum_repr x]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Add a linear map into V so that all squared norms scale by the same factor. -/
lemma complete_map (V : Submodule ℝ E) (hdim : Module.finrank ℝ V = 2)
    (D : W →ₗ[ℝ] Vᗮ) :
    ∃ (F : W →ₗ[ℝ] E) (c : ℝ), (∀ x, F x - (D x : E) ∈ V) ∧
      ∀ x, ‖F x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  obtain ⟨e, a, ha, he⟩ := principal_axes D
  obtain ⟨u, hu⟩ := correction V hdim a ha
  let B := e.toBasis.constr ℝ u
  let F := Vᗮ.subtype ∘ₗ D + V.subtype ∘ₗ B
  refine ⟨F, a 0, ?_, scaled_norm F e (a 0) ?_⟩
  · intro x
    change (D x : E) + (B x : E) - (D x : E) ∈ V
    rw [add_sub_cancel_left]
    exact (B x).property
  · intro i j
    have hB (k) : B (e k) = u k := e.toBasis.constr_basis ℝ u k
    have horth (k l) : ⟪(u k : E), (D (e l) : E)⟫ = 0 :=
      (V.mem_orthogonal _).mp (D (e l)).property _ (u k).property
    change ⟪(D (e i) : E) + (B (e i) : E), (D (e j) : E) + (B (e j) : E)⟫ = _
    rw [hB, hB, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (u j : E) (D (e i) : E), horth, horth, ← Submodule.coe_inner,
      ← Submodule.coe_inner, he, hu, e.inner_eq_ite]
    ring

noncomputable def vertex : Fin 4 → W :=
  ![0, !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]]

/-- Three edges of a regular tetrahedron based at the origin. -/
noncomputable def edges : Fin 3 → W := fun i => vertex i.succ

lemma edges_independent : LinearIndependent ℝ edges := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h (j : Fin 3) := congrArg (fun x : W => x j) hg
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp [Fin.sum_univ_three, edges, vertex] at h₀ h₁ h₂
  fin_cases i <;> simp <;> linarith

lemma edge_length (i j : Fin 4) (h : i ≠ j) : ‖vertex i - vertex j‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [vertex]

lemma interpolate (q : Fin 4 → E) :
    ∃ D : W →ₗ[ℝ] E, ∀ i, D (vertex i) = q i - q 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank edges_independent
    (by simp [W])
  have hb : ⇑b = edges := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b.constr ℝ (fun i => q i.succ - q 0), ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [vertex]
  | succ i =>
    rw [show vertex i.succ = edges i from rfl, ← hb, Module.Basis.constr_basis]

lemma independent (F : W →ₗ[ℝ] E) (hF : F.ker = ⊥) (p : E) :
    AffineIndependent ℝ (fun i => F (vertex i) + p) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
  convert edges_independent.map' F hF using 1
  funext i
  change (F (vertex i.succ) + p) - (F (vertex 0) + p) = F (edges i)
  simp [edges, show vertex 0 = 0 from rfl]

/-- Each plane has a representative perpendicular to its direction. -/
lemma representative (V : Submodule ℝ E) (hdim : Module.finrank ℝ V = 2)
    (P : AffineSubspace ℝ E) (hP : P.direction = V) :
    ∃ q : Vᗮ, (q : E) ∈ P := by
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
  have hne : P ≠ ⊥ := by
    intro h
    rw [← hP, h, AffineSubspace.direction_bot] at hdim
    simp at hdim
  obtain ⟨p, hp⟩ := P.nonempty_iff_ne_bot.mpr hne
  refine ⟨⟨p - V.starProjection p, Submodule.sub_starProjection_mem_orthogonal p⟩, ?_⟩
  change p - V.starProjection p ∈ P
  rw [sub_eq_neg_add]
  apply AffineSubspace.vadd_mem_of_mem_direction _ hp
  rw [hP]
  exact V.neg_mem (V.starProjection_apply_mem p)

end

snip end

problem imo1972_p6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Fin 4 → AffineSubspace ℝ E) (hd : Function.Injective P)
    (hpar : ∀ i, P i ∥ P 0)
    (hdim : Module.finrank ℝ (P 0).direction = 2) :
    ∃ T : Affine.Simplex ℝ E 3, T.Equilateral ∧
      ∀ i : Fin 4, T.points i ∈ P i := by
  let V := (P 0).direction
  choose q hq using fun i => representative V hdim (P i) (hpar i).direction_eq
  obtain ⟨D, hD⟩ := interpolate q
  obtain ⟨F, c, hV, hF⟩ := complete_map V hdim D
  have hp (i) : F (vertex i) + (q 0 : E) ∈ P i := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (hq i), (hpar i).direction_eq]
    simpa only [hD, Submodule.coe_sub, sub_sub_eq_add_sub, vsub_eq_sub] using hV (vertex i)
  -- If the scale vanished, the first two planes would share a point.
  have hc : c ≠ 0 := by
    intro hz
    have hf (x) : F x = 0 := by simpa [hz] using hF x
    have hp' (i) : (q 0 : E) ∈ P i := by simpa [hf] using hp i
    exact one_ne_zero (hd ((AffineSubspace.eq_iff_direction_eq_of_mem
      (hp' 1) (hp' 0)).mpr (hpar 1).direction_eq))
  have hker : F.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    simpa [hx, hc] using (hF x).symm
  refine ⟨⟨_, independent F hker (q 0)⟩, ⟨√(c * 2), ?_⟩, hp⟩
  intro i j hij
  change dist (F (vertex i) + (q 0 : E)) (F (vertex j) + (q 0 : E)) = _
  rw [dist_add_right, dist_eq_norm, ← map_sub, ← edge_length i j hij, ← hF,
    Real.sqrt_sq (norm_nonneg _)]

end Imo1972P6
