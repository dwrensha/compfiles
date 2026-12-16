/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors:
-/

module

public import Mathlib

public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2016, Problem 2

Find all positive integers $n$ for which each cell of an $n \times n$ table can
be filled with one of the letters $I$, $M$ and $O$ in such a way that:

* in each row and each column, one third of the entries are $I$, one third are
  $M$ and one third are $O$; and
* in any diagonal, if the number of entries on the diagonal is a multiple of
  three, then one third of the entries are $I$, one third are $M$ and one third
  are $O$.

Note. The rows and columns of an $n \times n$ table are each labelled $1$ to $n$
in a natural order. Thus each cell corresponds to a pair of positive integers
$(i, j)$ with $1 \le i, j \le n$. For $n > 1$, the table has $4n - 2$ diagonals
of two types. A diagonal of the first type consists of all cells $(i, j)$ for
which $i + j$ is a constant, and a diagonal of the second type consists of all
cells $(i, j)$ for which $i - j$ is constant.
-/

namespace Imo2016P2

/-- The three letters `I`, `M`, `O`. -/
abbrev Letter := Fin 3

variable {n : ℕ}

/-- A finite set of cells is *balanced* under the coloring `f` if each of the
three letters occurs on exactly one third of its cells. -/
def Balanced (f : Fin n → Fin n → Letter) (cells : Finset (Fin n × Fin n)) : Prop :=
  ∀ c : Letter, (cells.filter (fun p ↦ f p.1 p.2 = c)).card = cells.card / 3

/-- The cells of row `r`. -/
def row (r : Fin n) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 = r)

/-- The cells of column `k`. -/
def col (k : Fin n) : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 = k)

/-- A diagonal of the first type: the cells `(i, j)` with `i + j = s`. -/
def diagSum (s : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ (p.1 : ℕ) + (p.2 : ℕ) = s)

/-- A diagonal of the second type: the cells `(i, j)` with `i - j = d`. -/
def diagDiff (d : ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p ↦ ((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) = d)

/-- The coloring `f` of the `n × n` table satisfies all the required conditions:
every row and column is balanced, and every diagonal whose length is a multiple
of three is balanced. -/
def MODTable (f : Fin n → Fin n → Letter) : Prop :=
  (∀ r : Fin n, Balanced f (row r)) ∧
  (∀ k : Fin n, Balanced f (col k)) ∧
  (∀ s : ℕ, 3 ∣ (diagSum (n := n) s).card → Balanced f (diagSum s)) ∧
  (∀ d : ℤ, 3 ∣ (diagDiff (n := n) d).card → Balanced f (diagDiff d))

determine solution : Set ℕ := { n | 9 ∣ n }

snip begin

private lemma Balanced.three_mul_filter_card {f : Fin n → Fin n → Letter}
    {cells : Finset (Fin n × Fin n)} (h : Balanced f cells) (c : Letter) :
    3 * (cells.filter (fun p ↦ f p.1 p.2 = c)).card = cells.card := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := cells) (t := (Finset.univ : Finset Letter))
    (f := fun p ↦ f p.1 p.2) (by simp)
  rw [h c, hsum]
  simp [show ∀ b, (cells.filter (fun p ↦ f p.1 p.2 = b)).card = cells.card / 3 from h]

/-- If an order-3 permutation `τ` of `cells` shifts the color of every cell by `+1 (mod 3)`,
then `cells` is balanced. -/
private lemma balanced_of_shift {f : Fin n → Fin n → Letter}
    {cells : Finset (Fin n × Fin n)} (τ : Fin n × Fin n → Fin n × Fin n)
    (hmem : ∀ p ∈ cells, τ p ∈ cells)
    (hinv : ∀ p ∈ cells, τ (τ (τ p)) = p)
    (hcol : ∀ p ∈ cells, f (τ p).1 (τ p).2 = f p.1 p.2 + 1) :
    Balanced f cells := by
  have hshift (c : Letter) :
      (cells.filter (fun p ↦ f p.1 p.2 = c)).card =
        (cells.filter (fun p ↦ f p.1 p.2 = c + 1)).card := by
    apply Finset.card_bij (fun p _ ↦ τ p)
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hmem p hp.1, by rw [hcol p hp.1, hp.2]⟩
    · intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp hp).1
      have hq' := (Finset.mem_filter.mp hq).1
      have := congrArg (fun x ↦ τ (τ x)) hpq
      simpa [hinv p hp', hinv q hq'] using this
    · intro q hq
      simp only [Finset.mem_filter] at hq
      have hτq : τ q ∈ cells := hmem q hq.1
      refine ⟨τ (τ q), Finset.mem_filter.mpr ⟨hmem _ hτq, ?_⟩, hinv q hq.1⟩
      rw [hcol _ hτq, hcol _ hq.1, hq.2]
      fin_cases c <;> decide
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := cells) (t := (Finset.univ : Finset Letter))
    (f := fun p ↦ f p.1 p.2) (by simp)
  have h01 := hshift 0
  have h12 := hshift 1
  intro c
  rw [hsum, Fin.sum_univ_three]
  fin_cases c <;> dsimp at h01 h12 ⊢ <;> omega

/-- If every `g`-fiber of `cells` is balanced, then each letter occupies one third of `cells`. -/
private lemma three_mul_card_of_fibers {κ : Type*} [DecidableEq κ]
    {f : Fin n → Fin n → Letter} {cells : Finset (Fin n × Fin n)}
    (g : Fin n × Fin n → κ)
    (hbal : ∀ x ∈ cells.image g, Balanced f (cells.filter (fun p ↦ g p = x)))
    (c : Letter) :
    3 * (cells.filter (fun p ↦ f p.1 p.2 = c)).card = cells.card := by
  have h1 : (cells.filter (fun p ↦ f p.1 p.2 = c)).card =
      ∑ x ∈ cells.image g,
        ((cells.filter (fun p ↦ g p = x)).filter (fun p ↦ f p.1 p.2 = c)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := cells.image g)
      (fun p hp ↦ Finset.mem_image_of_mem g (Finset.mem_filter.mp hp).1)]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card (Finset.filter_comm _ _ _)
  rw [h1, Finset.mul_sum, Finset.card_eq_sum_card_fiberwise (f := g) (t := cells.image g)
    (fun p hp ↦ Finset.mem_image_of_mem g hp)]
  exact Finset.sum_congr rfl fun x hx ↦ (hbal x hx).three_mul_filter_card c

private lemma diagSum_card_eq (n s : ℕ) :
    (diagSum (n := n) s).card = min n (s + 1) - (s + 1 - n) := by
  rw [← Nat.card_Ico]
  apply Finset.card_bij (fun p _ ↦ (p.2 : ℕ))
  · intro p hp
    simp only [diagSum, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_Ico]
    omega
  · intro p hp q hq hpq
    simp only [diagSum, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hpq)
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ⟨(⟨s - j, by omega⟩, ⟨j, by omega⟩), by simp [diagSum]; omega, rfl⟩

private lemma diagDiff_card_eq (n : ℕ) (d : ℤ) :
    (diagDiff (n := n) d).card = n - d.natAbs := by
  rw [← Finset.card_range (n - d.natAbs)]
  apply Finset.card_bij (fun p _ ↦ min (p.1 : ℕ) (p.2 : ℕ))
  · intro p hp
    simp only [diagDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_range]
    omega
  · intro p hp q hq hpq
    simp only [diagDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨(⟨t + d.toNat, by omega⟩, ⟨t + (-d).toNat, by omega⟩), ?_, by dsimp; omega⟩
    simp only [diagDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma three_dvd_diagSum_card {n s : ℕ} (hn : 3 ∣ n) (hs : s % 3 = 2) :
    3 ∣ (diagSum (n := n) s).card := by
  rw [diagSum_card_eq]
  omega

private lemma three_dvd_diagDiff_card {n : ℕ} {d : ℤ} (hn : 3 ∣ n) (hd : (3 : ℤ) ∣ d) :
    3 ∣ (diagDiff (n := n) d).card := by
  rw [diagDiff_card_eq]
  omega

/-! ### Sufficiency: `9 ∣ n` -/

private def periodicColor (i j : Fin n) : Letter :=
  Fin.ofNat 3 (i.val + j.val / 3)

private lemma exists_modTable_of_nine_dvd (n : ℕ) (h9 : 9 ∣ n) :
    ∃ f : Fin n → Fin n → Letter, MODTable f := by
  have h3 : 3 ∣ n := dvd_trans (by decide) h9
  refine ⟨periodicColor, ?_, ?_, ?_, ?_⟩
  · -- Rows: shift `j` by `+3 (mod 9)` within each block of 9 columns.
    intro r
    refine balanced_of_shift
      (fun p ↦ (p.1, ⟨9 * (p.2.val / 9) + (p.2.val % 9 + 3) % 9, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      simpa [row] using hp
    · intro p _
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · intro p _
      apply Fin.ext
      simp only [periodicColor, Fin.ofNat, Fin.val_add]
      omega
  · -- Columns: shift `i` by `+1 (mod 3)` within each block of 3 rows.
    intro k
    refine balanced_of_shift
      (fun p ↦ (⟨3 * (p.1.val / 3) + (p.1.val + 1) % 3, by omega⟩, p.2)) ?_ ?_ ?_
    · intro p hp
      simpa [col] using hp
    · intro p _
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · intro p _
      apply Fin.ext
      simp only [periodicColor, Fin.ofNat, Fin.val_add]
      omega
  · -- Anti-diagonals `i + j = s` of length divisible by 3: if nonempty, `s % 3 = 2`,
    -- so each `3 × 3` block met by the diagonal contains all 3 anti-diagonal cells.
    intro s hs
    by_cases hne : (diagSum (n := n) s).Nonempty
    · have hsmod : s % 3 = 2 := by
        have hpos : 0 < (diagSum (n := n) s).card := hne.card_pos
        rw [diagSum_card_eq] at hpos hs
        omega
      refine balanced_of_shift
        (fun p ↦ (⟨3 * (p.1.val / 3) + (p.1.val + 1) % 3, by omega⟩,
                  ⟨3 * (p.2.val / 3) + (p.2.val + 2) % 3, by omega⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [diagSum, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p _
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · intro p _
        apply Fin.ext
        simp only [periodicColor, Fin.ofNat, Fin.val_add]
        omega
    · simp [Balanced, Finset.not_nonempty_iff_eq_empty.mp hne]
  · -- Main diagonals `i - j = d` of length divisible by 3: if nonempty, `3 ∣ d`,
    -- so each `3 × 3` block met by the diagonal contains all 3 main-diagonal cells.
    intro d hd
    by_cases hne : (diagDiff (n := n) d).Nonempty
    · have hd3 : (3 : ℤ) ∣ d := by
        have hpos : 0 < (diagDiff (n := n) d).card := hne.card_pos
        rw [diagDiff_card_eq] at hpos hd
        omega
      refine balanced_of_shift
        (fun p ↦ (⟨3 * (p.1.val / 3) + (p.1.val + 1) % 3, by omega⟩,
                  ⟨3 * (p.2.val / 3) + (p.2.val + 1) % 3, by omega⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [diagDiff, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      · intro p _
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · intro p _
        apply Fin.ext
        simp only [periodicColor, Fin.ofNat, Fin.val_add]
        omega
    · simp [Balanced, Finset.not_nonempty_iff_eq_empty.mp hne]

/-! ### Necessity: `9 ∣ n` -/

private lemma nine_dvd_of_modTable (n : ℕ) (hn : 0 < n)
    (f : Fin n → Fin n → Letter) (hf : MODTable f) : 9 ∣ n := by
  -- First, row `0` is balanced, so `3 ∣ n`.
  have hn3 : 3 ∣ n := by
    have h0 := (hf.1 ⟨0, hn⟩).three_mul_filter_card 0
    have hrow : (row (⟨0, hn⟩ : Fin n)).card = n := by
      have : row (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} ×ˢ Finset.univ := by
        ext ⟨i, j⟩; simp [row, eq_comm]
      simp [this]
    omega
  obtain ⟨k, rfl⟩ := hn3
  rcases hf with ⟨hrows, hcols, hsums, hdiffs⟩
  -- Partition the `3k × 3k` grid into `3 × 3` blocks; consider the four families of
  -- balanced lines passing through the center `(1, 1) mod 3` of every `3 × 3` block.
  let U : Finset (Fin (3 * k) × Fin (3 * k)) := Finset.univ
  let R := U.filter (fun p ↦ p.1.val % 3 = 1)
  let C := U.filter (fun p ↦ p.2.val % 3 = 1)
  let S := U.filter (fun p ↦ (p.1.val + p.2.val) % 3 = 2)
  let D := U.filter (fun p ↦ p.1.val % 3 = p.2.val % 3)
  let M := U.filter (fun p ↦ p.1.val % 3 = 1 ∧ p.2.val % 3 = 1)
  -- Each of `U, R, C, S, D` is a disjoint union of balanced lines, so letter `0`
  -- occupies exactly one third of each set.
  have hU : 3 * (U.filter (fun p ↦ f p.1 p.2 = 0)).card = U.card :=
    three_mul_card_of_fibers Prod.fst (fun r _ ↦ by simpa [U, row] using hrows r) 0
  have hR : 3 * (R.filter (fun p ↦ f p.1 p.2 = 0)).card = R.card := by
    refine three_mul_card_of_fibers Prod.fst (fun r hr ↦ ?_) 0
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have hmod : p.1.val % 3 = 1 := (Finset.mem_filter.mp hp).2
    convert hrows p.1 using 1
    ext ⟨i, j⟩
    simp only [R, U, row, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hmod, h⟩⟩
  have hC : 3 * (C.filter (fun p ↦ f p.1 p.2 = 0)).card = C.card := by
    refine three_mul_card_of_fibers Prod.snd (fun j hj ↦ ?_) 0
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hmod : p.2.val % 3 = 1 := (Finset.mem_filter.mp hp).2
    convert hcols p.2 using 1
    ext ⟨i, l⟩
    simp only [C, U, col, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hmod, h⟩⟩
  have hS : 3 * (S.filter (fun p ↦ f p.1 p.2 = 0)).card = S.card := by
    refine three_mul_card_of_fibers (fun p ↦ p.1.val + p.2.val) (fun s hs ↦ ?_) 0
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    have hmod : (p.1.val + p.2.val) % 3 = 2 := (Finset.mem_filter.mp hp).2
    convert hsums _ (three_dvd_diagSum_card ⟨k, rfl⟩ hmod) using 1
    ext ⟨i, j⟩
    simp only [S, U, diagSum, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hmod, h⟩⟩
  have hD : 3 * (D.filter (fun p ↦ f p.1 p.2 = 0)).card = D.card := by
    refine three_mul_card_of_fibers (fun p ↦ (p.1.val : ℤ) - p.2.val) (fun d hd ↦ ?_) 0
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hmod : p.1.val % 3 = p.2.val % 3 := (Finset.mem_filter.mp hp).2
    have hd3 : (3 : ℤ) ∣ (p.1.val : ℤ) - p.2.val := by omega
    convert hdiffs _ (three_dvd_diagDiff_card ⟨k, rfl⟩ hd3) using 1
    ext ⟨i, j⟩
    simp only [D, U, diagDiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩
  -- Pointwise incidence identity: every center cell in `M` lies in all 4 sets `R, C, S, D`,
  -- while every non-center cell lies in exactly 1 of them.
  have hinc (A : Finset (Fin (3 * k) × Fin (3 * k))) :
      (R ∩ A).card + (C ∩ A).card + (S ∩ A).card + (D ∩ A).card =
        A.card + 3 * (M ∩ A).card := by
    have hcard (X : Finset (Fin (3 * k) × Fin (3 * k))) :
        (X ∩ A).card = ∑ p ∈ A, if p ∈ X then 1 else 0 := by
      rw [Finset.inter_comm, Finset.card_eq_sum_ite (t := A) Finset.inter_subset_left]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
    rw [hcard R, hcard C, hcard S, hcard D, hcard M, Finset.card_eq_sum_ones,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [R, C, S, D, M, U, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  -- Comparing the incidence identity on `U` and on `U.filter (f · = 0)` shows `3 ∣ M.card`.
  have hincAll := hinc U
  have hincZero := hinc (U.filter (fun p ↦ f p.1 p.2 = 0))
  have hinter (X : Finset (Fin (3 * k) × Fin (3 * k))) (hX : X ⊆ U) :
      X ∩ U.filter (fun p ↦ f p.1 p.2 = 0) = X.filter (fun p ↦ f p.1 p.2 = 0) := by
    ext p; simp only [Finset.mem_inter, Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hX h.1, h.2⟩⟩
  have hinterAll (X : Finset (Fin (3 * k) × Fin (3 * k))) (hX : X ⊆ U) : X ∩ U = X :=
    Finset.inter_eq_left.mpr hX
  simp only [hinterAll R (Finset.filter_subset _ _), hinterAll C (Finset.filter_subset _ _),
    hinterAll S (Finset.filter_subset _ _), hinterAll D (Finset.filter_subset _ _),
    hinterAll M (Finset.filter_subset _ _), hinter R (Finset.filter_subset _ _),
    hinter C (Finset.filter_subset _ _), hinter S (Finset.filter_subset _ _),
    hinter D (Finset.filter_subset _ _), hinter M (Finset.filter_subset _ _)] at hincAll hincZero
  have hM3 : 3 ∣ M.card := ⟨(M.filter (fun p ↦ f p.1 p.2 = 0)).card, by omega⟩
  -- Since `M` has one center cell per `3 × 3` block, `M.card = k ^ 2`, so `3 ∣ k`.
  have hMcard : M.card = k ^ 2 := by
    have : M.card = (Finset.univ : Finset (Fin k × Fin k)).card := by
      symm
      apply Finset.card_bij
        (fun p _ ↦ (⟨3 * p.1.val + 1, by omega⟩, ⟨3 * p.2.val + 1, by omega⟩))
      · intro p _
        simp only [M, U, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro p _ q _ hpq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro p hp
        simp only [M, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(⟨p.1.val / 3, by omega⟩, ⟨p.2.val / 3, by omega⟩), Finset.mem_univ _, ?_⟩
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    simpa [sq] using this
  rw [hMcard] at hM3
  obtain ⟨q, hq⟩ := Nat.prime_three.dvd_of_dvd_pow hM3
  exact ⟨q, by omega⟩

snip end

problem imo2016_p2 (n : ℕ) (hn : 0 < n) :
    n ∈ solution ↔ ∃ f : Fin n → Fin n → Letter, MODTable f := by
  constructor
  · exact exists_modTable_of_nine_dvd n
  · rintro ⟨f, hf⟩
    exact nine_dvd_of_modTable n hn f hf

end Imo2016P2
