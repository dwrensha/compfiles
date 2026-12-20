/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Geometry] }

/-!
# International Mathematical Olympiad 1971, Problem 2

A convex polyhedron has nine vertices A₁, …, A₉. For each i, translate the
polyhedron by the vector from A₁ to Aᵢ. Prove that two of the nine resulting
polyhedra have a common interior point.
-/

namespace Imo1971P2

open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

snip begin

-- Based on the solution in John Scholes’ IMO collection.
-- https://mathwo.github.io/assets/files/IMO-1959-2003-Problems-Solutions.pdf

/-- The midpoint of a vertex and an interior point is interior. Thus all
nine interiors fit in a copy of the polyhedron dilated by a factor of two. -/
lemma containment {K : Set V} (hc : Convex ℝ K) {a : V} (ha : a ∈ K) (b : V) :
    interior ((a - b) +ᵥ K) ⊆ (-b) +ᵥ ((2 : ℝ) • interior K) := by
  rw [interior_vadd]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
  have hm := hc.combo_self_interior_mem_interior ha hy
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine Set.mem_vadd_set.mpr ⟨_, Set.mem_smul_set.mpr ⟨_, hm, rfl⟩, ?_⟩
  rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_smul, one_smul, vadd_eq_add, vadd_eq_add]
  abel

open MeasureTheory

snip end

problem imo1971_p2 (hd : Module.finrank ℝ V = 3)
    (A : Fin 9 → V) (_ha : Function.Injective A) (K : Set V)
    (hk : K = convexHull ℝ (Set.range A)) (_hv : K.extremePoints ℝ = Set.range A)
    (hi : (interior K).Nonempty) :
    let P := fun i => (A i - A 0) +ᵥ K
    ∃ i j, i ≠ j ∧ (interior (P i) ∩ interior (P j)).Nonempty := by
  intro P
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ V by omega)
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ := Measure.addHaar (G := V)
  have hpos := isOpen_interior.measure_pos μ hi
  have hfin : μ (interior K) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono interior_subset)
    rw [hk]
    exact ((Set.finite_range A).isCompact_convexHull ℝ).measure_lt_top
  by_contra! h
  have hdisj : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))) :=
    fun i j hij => Set.disjoint_iff_inter_eq_empty.mpr (h i j hij)
  have hsub : (⋃ i, interior (P i)) ⊆ (-A 0) +ᵥ ((2 : ℝ) • interior K) := by
    refine Set.iUnion_subset fun i => containment (by rw [hk]; exact convex_convexHull _ _) ?_ _
    rw [hk]
    exact subset_convexHull ℝ _ (Set.mem_range_self i)
  have hvol := measure_mono (μ := μ) hsub
  rw [measure_iUnion hdisj (fun _ => isOpen_interior.measurableSet), tsum_fintype,
    measure_vadd, Measure.addHaar_smul, hd] at hvol
  have htrans (i) : μ (interior (P i)) = μ (interior K) := by
    unfold P
    rw [interior_vadd, measure_vadd]
  norm_num [htrans, Finset.sum_const, nsmul_eq_mul] at hvol
  exact (ENNReal.mul_lt_mul_left hpos.ne' hfin.ne (by norm_num : (8 : ENNReal) < 9)).not_ge hvol

end Imo1971P2
