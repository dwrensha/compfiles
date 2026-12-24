/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Tactic.Module
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1963, Problem 3

The interior angles of an n-gon are all equal. Its successive side
lengths satisfy a₁ ≥ a₂ ≥ ⋯ ≥ aₙ. Prove that they are all equal.
-/

namespace Imo1963P3

open Module
open scoped RealInnerProductSpace Real

variable {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt]

variable [Fact (finrank ℝ V = 2)]

snip begin

omit [Fact (finrank ℝ V = 2)] in
lemma next {n : ℕ} (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := by
  rw [finRotate_apply]
  simp

omit [Fact (finrank ℝ V = 2)] in
lemma constant {n : ℕ} {α : Type*} (f : Fin (n+1) → α)
    (h : ∀ i : Fin n, f (finRotate (n+1) i.castSucc) = f i.castSucc) :
    ∀ i, f i = f 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← next, h, ih]

/-- Compare a closed broken line with its rotation by one turn. The
projection of F onto the first unit edge is nonincreasing at every step,
including the step from the last vertex back to the first. -/
lemma equal_lengths {n : ℕ} (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle)
    (x u : Fin (n+1) → V) (a : Fin (n+1) → ℝ)
    (hx : Function.Injective x) (h₀ : x 0 = 0)
    (hu : ∀ i, ‖u i‖ = 1) (ha : ∀ i, 0 < a i) (hm : Antitone a)
    (he : ∀ i, x (finRotate (n+1) i) - x i = a i • u i)
    (hr : ∀ i, o.rotation θ (u i) = u (finRotate (n+1) i)) :
    ∀ i, a i = a 0 := by
  let σ := finRotate (n+1)
  have hθ : θ ≠ 0 := by
    intro h
    have hc := constant u (fun i ↦ by rw [← hr, h]; simp)
    have hs : ∑ i, (x (σ i) - x i) = 0 := by rw [Finset.sum_sub_distrib, Equiv.sum_comp σ, sub_self]
    have hpos := Finset.sum_pos (s := Finset.univ) (fun i _ ↦ ha i) Finset.univ_nonempty
    have hsum : (∑ i, a i) • u 0 = 0 := by
      rw [Finset.sum_smul, ← hs]
      exact Finset.sum_congr rfl fun i _ ↦ by unfold σ; rw [he, hc i]
    have hz := (smul_eq_zero.mp hsum).resolve_left hpos.ne'
    simpa [hz] using hu 0
  let F (i) := o.rotation θ (x i) - x i - a i • (u i - u 0)
  have step (i) : F (σ i) - F i = (a i - a (σ i)) • (u (σ i) - u 0) := by
    have hi : x (σ i) = a i • u i + x i := sub_eq_iff_eq_add.mp (he i)
    unfold F
    rw [hi, map_add, map_smul, hr]
    unfold σ
    module
  have proj (i) : ⟪F (σ i) - F i, u 0⟫ =
      (a i - a (σ i)) * (⟪u (σ i), u 0⟫ - 1) := by
    rw [step, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow]
  have le (i) : ⟪F (σ i) - F i, u 0⟫ ≤ 0 := by
    rw [proj]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · unfold σ
      rw [next]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm i.castSucc_le_succ))
        (sub_nonpos.mpr (by simpa [hu] using real_inner_le_norm (u i.succ) (u 0)))
    · simp [σ, hu]
  have zero (i) : ⟪F (σ i) - F i, u 0⟫ = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ) (fun j _ ↦ le j)).mp _
      i (Finset.mem_univ _)
    rw [← sum_inner, Finset.sum_sub_distrib, Equiv.sum_comp σ, sub_self, inner_zero_left]
  have either (i) : a i = a (σ i) ∨ u (σ i) = u 0 := by
    have h := zero i
    rw [proj, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
    exact h.imp_right fun hi ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real, hi, hu, hu]; norm_num)))
  have hf : ∀ i, F i = F 0 := by
    apply constant
    intro i
    apply sub_eq_zero.mp
    change F (σ _) - _ = 0
    rw [step]
    rcases either i.castSucc with h | h
    · rw [h, sub_self, zero_smul]
    · rw [h, sub_self, smul_zero]
  apply constant
  intro i
  rcases either i.castSucc with h | h
  · exact h.symm
  -- A strict drop would complete a closed initial subpolygon.
  have hfix := hf (σ i.castSucc)
  unfold F at hfix
  rw [h, sub_self, smul_zero, sub_zero, h₀, map_zero, sub_self, smul_zero,
    sub_zero, sub_eq_zero, o.rotation_eq_self_iff] at hfix
  have heq := hx ((hfix.resolve_right hθ).trans h₀.symm)
  rw [show σ i.castSucc = i.succ from next _] at heq
  exact (Fin.succ_ne_zero _ heq).elim

snip end

/-- Comparing directed angles at the vertices distinguishes reflex angles.
In fact distinct vertices suffice, without a simplicity assumption. -/
problem imo1963_p3 (n : ℕ) (_hn : 3 ≤ n) (p : Polygon Pt n)
    (hp : Function.Injective p.vertices) (o : Orientation ℝ V (Fin 2))
    (α : Real.Angle) (ha : ∀ i, o.oangle (p i -ᵥ p (finRotate n i))
      (p (finRotate n (finRotate n i)) -ᵥ p (finRotate n i)) = α)
    (hm : Antitone fun i ↦ dist (p i) (p (finRotate n i))) :
    ∀ i j, dist (p i) (p (finRotate n i)) = dist (p j) (p (finRotate n j)) := by
  obtain _ | n := n
  · omega
  let σ := finRotate (n+1)
  let e i := p (σ i) -ᵥ p i
  let u i := NormedSpace.normalize (e i)
  have hn (i) : e i ≠ 0 := by
    have : NeZero n := ⟨by omega⟩
    exact vsub_ne_zero.mpr (hp.ne (by simp [σ, finRotate_apply]))
  have hu (i) : ‖u i‖ = 1 := NormedSpace.norm_normalize (hn i)
  have he (i) : dist (p i) (p (σ i)) • u i = e i := by
    rw [dist_comm, dist_eq_norm_vsub V]
    exact NormedSpace.norm_smul_normalize _
  have hd (i) := norm_pos_iff.mpr (hn i)
  have h (i) : o.rotation (α - π) (u i) = u (σ i) := by
    have hα : o.oangle (u i) (u (σ i)) = α - π := by
      have h' : o.oangle (-(e i)) (e (σ i)) = α := by
        unfold e
        rw [neg_vsub_eq_vsub_rev]
        exact ha i
      rw [o.oangle_neg_left (hn _) (hn _)] at h'
      unfold u NormedSpace.normalize
      rw [o.oangle_smul_left_of_pos _ _ (inv_pos.mpr (hd _)),
        o.oangle_smul_right_of_pos _ _ (inv_pos.mpr (hd _))]
      exact eq_sub_of_add_eq h'
    rw [← hα, o.rotation_oangle_eq_iff_norm_eq, hu, hu]
  have hconst := equal_lengths o (α - π) (fun i ↦ p i -ᵥ p 0) u _
    (fun i j h ↦ hp (vsub_left_cancel h)) (vsub_self _) hu
    (fun i ↦ dist_pos.mpr (vsub_ne_zero.mp (hn i)).symm) hm
    (fun i ↦ by rw [vsub_sub_vsub_cancel_right]; exact (he i).symm) h
  exact fun i j ↦ (hconst i).trans (hconst j).symm

end Imo1963P3
