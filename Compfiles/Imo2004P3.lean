/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Tactic
public import ProblemExtraction

@[expose] public section

problem_file { tags := [.Combinatorics] }

/-!
# International Mathematical Olympiad 2004, Problem 3

Define a "hook" to be a figure made up of six unit squares as shown below
in the picture (a 3 × 3 square with the centre square, the middle square
of one side, and a corner square adjacent to that middle square removed),
or any of the figures obtained by applying rotations and reflections to
this figure.

Which m × n rectangles can be tiled by hooks?
-/

namespace Imo2004P3

/-- The cells of an `m × n` rectangle, as a finite subset of `ℤ × ℤ`. -/
def rect (m n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range m) ×ˢ (Finset.range n)).image fun p => ((p.1 : ℤ), (p.2 : ℤ))

/-- The eight orientations of the hook (rotations and reflections of the
figure in the problem statement). Each orientation is a `3 × 3` square with
three cells removed: the centre cell, the middle cell of one side, and a
corner cell adjacent to that middle cell. -/
def hookShapes : Finset (Finset (ℤ × ℤ)) :=
  { {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0)},
    {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 2)},
    {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1)},
    {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (2, 2)},
    {(0, 0), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)},
    {(0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)},
    {(0, 1), (0, 2), (1, 2), (2, 0), (2, 1), (2, 2)},
    {(0, 0), (0, 1), (0, 2), (1, 2), (2, 1), (2, 2)} }

/-- A hook is a translate of one of the eight orientations. -/
def IsHook (s : Finset (ℤ × ℤ)) : Prop := ∃ σ ∈ hookShapes, ∃ t, s = σ.image (· + t)

/-- `R` can be tiled by hooks: there is a finite family of pairwise
disjoint hooks whose union is `R`. -/
def Tileable (R : Finset (ℤ × ℤ)) : Prop :=
  ∃ 𝒯 : Finset (Finset (ℤ × ℤ)), (∀ H ∈ 𝒯, IsHook H) ∧
    (∀ H₁ ∈ 𝒯, ∀ H₂ ∈ 𝒯, H₁ ≠ H₂ → Disjoint H₁ H₂) ∧ R = 𝒯.biUnion id

snip begin

/-!
### Conceptual overview

1. **Sufficiency**: Two hooks tile a `3 × 4` rectangle, and `Tileable` is closed under
   translation, transposition, and disjoint union. This immediately tiles any `3k × 4l`
   or `4k × 3l` rectangle, as well as any `12k × n` (or `m × 12k`) rectangle when
   `n ∉ {1, 2, 5}` (since every such `n` is of the form `3a + 4b`).

2. **Pairing into two-hook tiles**: Every hook has a central "hole" `hole H` (the centre
   of its `3 × 3` bounding box) which lies inside any containing rectangle. Because each
   cell of a hook has an orthogonal neighbour in the hook, whenever a disjoint hook `H₂`
   covers `hole H₁`, either `hole H₂` is surrounded on all four sides by `H₁ ∪ H₂`
   (impossible in a tiling) or `H₁` covers `hole H₂` and `H₁ ∪ H₂` is one of six 12-cell
   two-hook tiles (`3 × 4`, `4 × 3`, or four zigzags). Thus any hook-tiling of a rectangle
   partitions into 12-cell tiles, immediately giving `12 ∣ m * n` (hence `3 ∣ m ∨ 3 ∣ n`).

3. **Divisibility by 4**: Assign each cell `c = (x, y)` the `ZMod 2` weight
   `[4 ∣ x] + [4 ∣ y]`. Every 12-cell tile has total weight `1`, so the total weight of
   `rect m n` equals `Tiles.card (mod 2)`. If `4 ∤ m` and `4 ∤ n`, then `4 ∣ m * n` forces
   both `m` and `n` to be even, making the rectangle's weight `0`, so `2 ∣ Tiles.card` and
   hence `8 ∣ m * n`, contradicting `m % 4 = n % 4 = 2`.

4. **Excluded dimensions (`1, 2, 5`)**: Every hook spans 3 rows and 3 columns, ruling out
   `m ≤ 2` and `n ≤ 2`. For `rect 5 n`, assign cells in row `2` weight `+1` and cells in
   rows `0` and `4` weight `-1`: every 12-cell tile fitting in rows `0..4` has nonnegative
   weight, whereas `rect 5 n` has total weight `-n < 0`.
-/

/-- The six orientations of the two-hook "tiles" (pairs of interlocking hooks):
the `3 × 4` rectangle, the `4 × 3` rectangle, and the four orientations of the zigzag. -/
def tileShapes : Finset (Finset (ℤ × ℤ)) :=
  { {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)},
    {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)},
    {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)},
    {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)},
    {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3)},
    {(0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1)} }

/-- A tile is a translate of one of the six two-hook tile shapes. -/
def IsTile (s : Finset (ℤ × ℤ)) : Prop := ∃ τ ∈ tileShapes, ∃ t, s = τ.image (· + t)

/-- The lower-left corner of the bounding box of a set of cells. -/
def lo (s : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  (((s.image Prod.fst).min).getD 0, ((s.image Prod.snd).min).getD 0)

/-- The "hole" (centre cell of its `3 × 3` bounding box) of a hook. -/
def hole (s : Finset (ℤ × ℤ)) : ℤ × ℤ := lo s + (1, 1)

/-- The four orthogonal unit steps. -/
def orthoDirs : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-! ### Basic properties of rectangles, translations, and symmetries -/

lemma mem_rect {m n : ℕ} {c : ℤ × ℤ} :
    c ∈ rect m n ↔ 0 ≤ c.1 ∧ c.1 < m ∧ 0 ≤ c.2 ∧ c.2 < n := by
  simp only [rect, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨Nat.cast_nonneg a, Int.ofNat_lt.mpr ha, Nat.cast_nonneg b, Int.ofNat_lt.mpr hb⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(c.1.toNat, c.2.toNat), ⟨(Int.toNat_lt h1).mpr h2, (Int.toNat_lt h3).mpr h4⟩,
      by ext <;> simp [h1, h3]⟩

lemma natPair_inj : Function.Injective (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simpa [Prod.mk.injEq] using h

lemma card_rect (m n : ℕ) : (rect m n).card = m * n := by
  rw [rect, Finset.card_image_of_injective _ natPair_inj, Finset.card_product,
    Finset.card_range, Finset.card_range]

lemma image_add_image (s : Finset (ℤ × ℤ)) (t u : ℤ × ℤ) :
    (s.image (· + t)).image (· + u) = s.image (· + (t + u)) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => add_assoc x t u

lemma hookShapes_swap : ∀ σ ∈ hookShapes, σ.image Prod.swap ∈ hookShapes := by decide

lemma isHook_translate {s : Finset (ℤ × ℤ)} (h : IsHook s) (u : ℤ × ℤ) :
    IsHook (s.image (· + u)) := by
  obtain ⟨σ, hσ, t, rfl⟩ := h
  exact ⟨σ, hσ, t + u, image_add_image σ t u⟩

lemma isHook_swap {s : Finset (ℤ × ℤ)} (h : IsHook s) : IsHook (s.image Prod.swap) := by
  obtain ⟨σ, hσ, t, rfl⟩ := h
  refine ⟨σ.image Prod.swap, hookShapes_swap σ hσ, Prod.swap t, ?_⟩
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun _ _ => rfl

lemma disjoint_image_iff {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} :
    Disjoint (s.image f) (t.image f) ↔ Disjoint s t := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  constructor
  · intro h x hxs hxt
    exact h ⟨x, hxs, rfl⟩ ⟨x, hxt, rfl⟩
  · rintro h _ ⟨x, hxs, rfl⟩ ⟨y, hyt, hxy⟩
    exact h hxs (hf hxy ▸ hyt)

lemma tileable_image {R : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℤ × ℤ}
    (hf : Function.Injective f) (hH : ∀ H, IsHook H → IsHook (H.image f))
    (hR : Tileable R) : Tileable (R.image f) := by
  obtain ⟨𝒯, hh, hd, rfl⟩ := hR
  refine ⟨𝒯.image (Finset.image f), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ H hmem rfl; exact hH H (hh H hmem)
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ H₁ h1 rfl _ H₂ h2 rfl hne
    exact (disjoint_image_iff hf).mpr (hd H₁ h1 H₂ h2 fun h => hne (by rw [h]))
  · ext x
    simp only [Finset.mem_image, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨y, ⟨H, hH, hy⟩, rfl⟩
      exact ⟨H.image f, ⟨H, hH, rfl⟩, Finset.mem_image_of_mem f hy⟩
    · rintro ⟨_, ⟨H, hH, rfl⟩, hx⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, ⟨H, hH, hy⟩, rfl⟩

lemma tileable_translate {R : Finset (ℤ × ℤ)} (hR : Tileable R) (u : ℤ × ℤ) :
    Tileable (R.image (· + u)) :=
  tileable_image (fun _ _ h => add_right_cancel h) (fun _ h => isHook_translate h u) hR

lemma tileable_transpose {m n : ℕ} (h : Tileable (rect m n)) : Tileable (rect n m) := by
  have hswap : (rect m n).image Prod.swap = rect n m := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, mem_rect, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩; exact ⟨h3, h4, h1, h2⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨b, a, ⟨h3, h4, h1, h2⟩, rfl, rfl⟩
  rw [← hswap]
  exact tileable_image Prod.swap_injective (fun _ => isHook_swap) h

lemma tileable_union {R₁ R₂ : Finset (ℤ × ℤ)} (hd : Disjoint R₁ R₂)
    (h1 : Tileable R₁) (h2 : Tileable R₂) : Tileable (R₁ ∪ R₂) := by
  obtain ⟨𝒯₁, hh1, hd1, hU1⟩ := h1
  obtain ⟨𝒯₂, hh2, hd2, hU2⟩ := h2
  refine ⟨𝒯₁ ∪ 𝒯₂, ?_, ?_, ?_⟩
  · rintro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · exact hh1 H hH
    · exact hh2 H hH
  · rintro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_union.mp hH₁ with h1' | h1' <;>
      rcases Finset.mem_union.mp hH₂ with h2' | h2'
    · exact hd1 H₁ h1' H₂ h2' hne
    · exact Disjoint.mono (hU1 ▸ Finset.subset_biUnion_of_mem id h1')
        (hU2 ▸ Finset.subset_biUnion_of_mem id h2') hd
    · exact Disjoint.mono (hU2 ▸ Finset.subset_biUnion_of_mem id h1')
        (hU1 ▸ Finset.subset_biUnion_of_mem id h2') hd.symm
    · exact hd2 H₁ h1' H₂ h2' hne
  · rw [Finset.union_biUnion, ← hU1, ← hU2]

/-! ### Part 1: Sufficiency (constructions from `3 × 4`) -/

lemma tileable_add_rows {m₁ m₂ n : ℕ}
    (h1 : Tileable (rect m₁ n)) (h2 : Tileable (rect m₂ n)) :
    Tileable (rect (m₁ + m₂) n) := by
  have hunion : rect (m₁ + m₂) n = rect m₁ n ∪ (rect m₂ n).image (· + ((m₁ : ℤ), 0)) := by
    ext ⟨x, y⟩
    simp only [mem_rect, Finset.mem_union, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hx : x < (m₁ : ℤ)
      · exact Or.inl ⟨h0, hx, h2, h3⟩
      · exact Or.inr ⟨x - m₁, y, ⟨by omega, by omega, h2, h3⟩, by ext <;> simp⟩
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨a, b, ⟨h0, h1, h2, h3⟩, heq⟩)
      · exact ⟨h0, by omega, h2, h3⟩
      · cases heq; simp only [add_zero]; omega
  have hdisj : Disjoint (rect m₁ n) ((rect m₂ n).image (· + ((m₁ : ℤ), 0))) := by
    rw [Finset.disjoint_left]
    rintro c hc1 hc2
    rw [mem_rect] at hc1
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc2
    rw [mem_rect] at hab
    simp only [Prod.fst_add] at hc1
    omega
  rw [hunion]
  exact tileable_union hdisj h1 (tileable_translate h2 _)

lemma tileable_add_cols {m n₁ n₂ : ℕ}
    (h1 : Tileable (rect m n₁)) (h2 : Tileable (rect m n₂)) :
    Tileable (rect m (n₁ + n₂)) :=
  tileable_transpose (tileable_add_rows (tileable_transpose h1) (tileable_transpose h2))

lemma tileable_mul_rows {a n : ℕ} (h : Tileable (rect a n)) (k : ℕ) :
    Tileable (rect (k * a) n) := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp [rect]⟩
  | succ k ih => rw [Nat.succ_mul]; exact tileable_add_rows ih h

lemma tileable_mul {a b : ℕ} (h : Tileable (rect a b)) (k l : ℕ) :
    Tileable (rect (k * a) (l * b)) :=
  tileable_transpose (tileable_mul_rows (tileable_transpose (tileable_mul_rows h k)) l)

/-- Two hooks tile a `3 × 4` rectangle. -/
lemma tileable_3_4 : Tileable (rect 3 4) := by
  let H₁ : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0)}
  let H₂ : Finset (ℤ × ℤ) := {(0, 3), (1, 1), (1, 3), (2, 1), (2, 2), (2, 3)}
  refine ⟨{H₁, H₂}, ?_, ?_, by decide⟩
  · intro H hH
    fin_cases hH
    · exact ⟨H₁, by decide, (0, 0), by decide⟩
    · exact ⟨{(0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)}, by decide, (0, 1), by decide⟩
  · intro A hA B hB hne
    fin_cases hA <;> fin_cases hB <;> first | contradiction | decide

/-- A `12j × n` rectangle with `n ∉ {1, 2, 5}` is tileable (since `n = 3a + 4b`). -/
lemma tileable_12_mul (j : ℕ) {n : ℕ} (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) :
    Tileable (rect (12 * j) n) := by
  have h34 : ∃ a b, n = 3 * a + 4 * b := by
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact ⟨n / 3, 0, by omega⟩
    · exact ⟨n / 3 - 1, 1, by omega⟩
    · exact ⟨n / 3 - 2, 2, by omega⟩
  obtain ⟨a, b, rfl⟩ := h34
  have h12_3 : Tileable (rect 12 3) := by
    simpa using tileable_transpose (tileable_mul tileable_3_4 1 3)
  have h12_4 : Tileable (rect 12 4) := by
    simpa using tileable_mul tileable_3_4 4 1
  refine tileable_add_cols ?_ ?_
  · simpa [mul_comm] using tileable_mul h12_3 j a
  · simpa [mul_comm] using tileable_mul h12_4 j b

lemma tileable_of_conditions {m n : ℕ}
    (hm : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 5) (hn : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5)
    (h3 : 3 ∣ m ∨ 3 ∣ n) (h4 : 4 ∣ m ∨ 4 ∣ n) :
    Tileable (rect m n) := by
  rcases h3 with ⟨k, rfl⟩ | ⟨l, rfl⟩ <;> rcases h4 with ⟨p, hp⟩ | ⟨q, hq⟩
  · have h12 : 12 ∣ 3 * k := by
      have : 4 ∣ k := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 4 3) ⟨p, hp⟩
      obtain ⟨j, rfl⟩ := this; exact ⟨j, by ring⟩
    obtain ⟨j, hj⟩ := h12; rw [hj]; exact tileable_12_mul j hn
  · rw [hq, mul_comm 3 k, mul_comm 4 q]; exact tileable_mul tileable_3_4 k q
  · rw [hp, mul_comm 4 p, mul_comm 3 l]; exact tileable_transpose (tileable_mul tileable_3_4 l p)
  · have h12 : 12 ∣ 3 * l := by
      have : 4 ∣ l := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 4 3) ⟨q, hq⟩
      obtain ⟨j, rfl⟩ := this; exact ⟨j, by ring⟩
    obtain ⟨j, hj⟩ := h12; rw [hj]; exact tileable_transpose (tileable_12_mul j hm)

/-! ### Part 2: Pairing hooks into two-hook tiles -/

lemma lo_translate {s : Finset (ℤ × ℤ)} (hs : s.Nonempty) (t : ℤ × ℤ) :
    lo (s.image (· + t)) = lo s + t := by
  have hget : ∀ (u : Finset ℤ) (hu : u.Nonempty), u.min.getD 0 = u.min' hu := fun u hu => by
    rw [← Finset.coe_min' hu]; rfl
  have h1 : (s.image (· + t)).image Prod.fst = (s.image Prod.fst).image (· + t.1) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  have h2 : (s.image (· + t)).image Prod.snd = (s.image Prod.snd).image (· + t.2) := by
    rw [Finset.image_image, Finset.image_image]; rfl
  simp only [lo, hget _ ((hs.image _).image _), hget _ (hs.image _)]
  ext
  · convert Finset.min'_image (monotone_id.add_const t.1) (s.image Prod.fst)
      ((hs.image Prod.fst).image _) using 2
    · exact h1
    · rfl
  · convert Finset.min'_image (monotone_id.add_const t.2) (s.image Prod.snd)
      ((hs.image Prod.snd).image _) using 2
    · exact h2
    · rfl

lemma shape_extremes : ∀ σ ∈ hookShapes,
    (∃ c ∈ σ, c.1 = 0) ∧ (∃ c ∈ σ, c.1 = 2) ∧ (∃ c ∈ σ, c.2 = 0) ∧ (∃ c ∈ σ, c.2 = 2) := by
  decide

lemma hole_shape : ∀ σ ∈ hookShapes, hole σ = (1, 1) := by decide
lemma hole_not_mem_shape : ∀ σ ∈ hookShapes, (1, 1) ∉ σ := by decide
lemma card_hook_shape : ∀ σ ∈ hookShapes, σ.card = 6 := by decide

/-- Every cell of a hook has an orthogonal neighbour in the same hook. -/
lemma hook_has_nbr : ∀ σ ∈ hookShapes, ∀ c ∈ σ, ∃ d ∈ orthoDirs, c + d ∈ σ := by decide

/-- Key local pairing lemma: if disjoint hooks `σ₁` and `σ₂ + t` are such that `σ₂ + t`
covers `hole σ₁ = (1, 1)`, then either `hole (σ₂ + t)` is covered by `σ₁` and their union
is one of the six tiles, or all four orthogonal neighbours of `hole (σ₂ + t)` already lie
in `σ₁ ∪ (σ₂ + t)` (forming an isolated 1×1 hole that no third hook can cover). -/
lemma pair_check :
    ∀ σ₁ ∈ hookShapes, ∀ σ₂ ∈ hookShapes,
      ∀ t ∈ σ₂.image (fun c => (1, 1) - c),
        Disjoint σ₁ (σ₂.image (· + t)) →
          ((1, 1) + t ∈ σ₁ ∧
            ∃ τ ∈ tileShapes,
              σ₁ ∪ σ₂.image (· + t) = τ.image (· + lo (σ₁ ∪ σ₂.image (· + t)))) ∨
          ((1, 1) + t ∉ σ₁ ∧
            ∀ d ∈ orthoDirs, (1, 1) + t + d ∈ σ₁ ∪ σ₂.image (· + t)) := by
  decide

lemma hole_image {σ : Finset (ℤ × ℤ)} (hσ : σ ∈ hookShapes) (t : ℤ × ℤ) :
    hole (σ.image (· + t)) = (1, 1) + t := by
  have hne : σ.Nonempty := Finset.card_pos.mp (by rw [card_hook_shape σ hσ]; omega)
  simp only [hole, lo_translate hne t]
  rw [add_right_comm, show lo σ + (1, 1) = hole σ from rfl, hole_shape σ hσ]

lemma hole_not_mem_of_hook {H : Finset (ℤ × ℤ)} (hH : IsHook H) : hole H ∉ H := by
  obtain ⟨σ, hσ, t, rfl⟩ := hH
  rw [hole_image hσ, Finset.mem_image]
  rintro ⟨c, hc, hct⟩
  exact hole_not_mem_shape σ hσ (add_right_cancel hct ▸ hc)

lemma isHook_card {H : Finset (ℤ × ℤ)} (hH : IsHook H) : H.card = 6 := by
  obtain ⟨σ, hσ, t, rfl⟩ := hH
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  exact card_hook_shape σ hσ

lemma isHook_has_nbr {H : Finset (ℤ × ℤ)} (hH : IsHook H) {c : ℤ × ℤ} (hc : c ∈ H) :
    ∃ d ∈ orthoDirs, c + d ∈ H := by
  obtain ⟨σ, hσ, t, rfl⟩ := hH
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d, hd, hxd⟩ := hook_has_nbr σ hσ x hx
  exact ⟨d, hd, Finset.mem_image.mpr ⟨x + d, hxd, by ext <;> simp <;> ring⟩⟩

lemma hole_mem_rect_of_hook {m n : ℕ} {H : Finset (ℤ × ℤ)} (hH : IsHook H)
    (hsub : H ⊆ rect m n) : hole H ∈ rect m n := by
  obtain ⟨σ, hσ, t, rfl⟩ := hH
  rw [hole_image hσ, mem_rect]
  obtain ⟨⟨c₁, hc₁, e₁⟩, ⟨c₂, hc₂, e₂⟩, ⟨c₃, hc₃, e₃⟩, ⟨c₄, hc₄, e₄⟩⟩ := shape_extremes σ hσ
  have m₁ := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₁, hc₁, rfl⟩))
  have m₂ := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₂, hc₂, rfl⟩))
  have m₃ := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₃, hc₃, rfl⟩))
  have m₄ := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₄, hc₄, rfl⟩))
  simp only [Prod.fst_add, Prod.snd_add] at m₁ m₂ m₃ m₄ ⊢
  omega

/-- If two disjoint hooks `H₁, H₂` have `hole H₁ ∈ H₂` and `hole H₂` is covered either
by `H₁` or by a third disjoint hook `H₃`, then `hole H₂ ∈ H₁` and `H₁ ∪ H₂` is a tile. -/
lemma pair_general {H₁ H₂ : Finset (ℤ × ℤ)} (h1 : IsHook H₁) (h2 : IsHook H₂)
    (hd : Disjoint H₁ H₂) (hh : hole H₁ ∈ H₂)
    (h3 : hole H₂ ∈ H₁ ∨ ∃ H₃, IsHook H₃ ∧ Disjoint H₃ (H₁ ∪ H₂) ∧ hole H₂ ∈ H₃) :
    hole H₂ ∈ H₁ ∧ IsTile (H₁ ∪ H₂) := by
  obtain ⟨σ₁, hσ₁, t₁, rfl⟩ := h1
  obtain ⟨σ₂, hσ₂, t₂, rfl⟩ := h2
  set t := t₂ - t₁
  have hshift2 : σ₂.image (· + t₂) = (σ₂.image (· + t)).image (· + t₁) := by
    rw [image_add_image]
    exact Finset.image_congr fun _ _ => by simp [t]
  have hunion : σ₁.image (· + t₁) ∪ σ₂.image (· + t₂) =
      (σ₁ ∪ σ₂.image (· + t)).image (· + t₁) := by
    rw [Finset.image_union, ← hshift2]
  have ht_mem : t ∈ σ₂.image (fun c => (1, 1) - c) := by
    rw [hole_image hσ₁, Finset.mem_image] at hh
    obtain ⟨c, hc, hct⟩ := hh
    refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
    have e1 := congrArg Prod.fst hct
    have e2 := congrArg Prod.snd hct
    ext <;> simp [t] at e1 e2 ⊢ <;> omega
  have hdisj : Disjoint σ₁ (σ₂.image (· + t)) := by
    rw [hshift2] at hd
    exact (disjoint_image_iff (fun _ _ h => add_right_cancel h)).mp hd
  rcases pair_check σ₁ hσ₁ σ₂ hσ₂ t ht_mem hdisj with ⟨hin, τ, hτ, hτeq⟩ | ⟨hnot, hnbrs⟩
  · refine ⟨?_, τ, hτ, lo (σ₁ ∪ σ₂.image (· + t)) + t₁, ?_⟩
    · rw [hole_image hσ₂, Finset.mem_image]
      exact ⟨(1, 1) + t, hin, by ext <;> simp [t] <;> ring⟩
    · calc σ₁.image (· + t₁) ∪ σ₂.image (· + t₂)
          = (σ₁ ∪ σ₂.image (· + t)).image (· + t₁) := hunion
        _ = (τ.image (· + lo (σ₁ ∪ σ₂.image (· + t)))).image (· + t₁) := by
              conv_lhs => rw [hτeq]
        _ = τ.image (· + (lo (σ₁ ∪ σ₂.image (· + t)) + t₁)) := image_add_image _ _ _
  · exfalso
    rcases h3 with h3l | ⟨H₃, hh3, hd3, hmem3⟩
    · rw [hole_image hσ₂, Finset.mem_image] at h3l
      obtain ⟨c, hc, hct⟩ := h3l
      have hceq : c = (1, 1) + t := by
        have e1 := congrArg Prod.fst hct
        have e2 := congrArg Prod.snd hct
        ext <;> simp [t] at e1 e2 ⊢ <;> omega
      exact hnot (hceq ▸ hc)
    · obtain ⟨d, hd_dir, hnbr3⟩ := isHook_has_nbr hh3 hmem3
      have hnbr12 : hole (σ₂.image (· + t₂)) + d ∈ σ₁.image (· + t₁) ∪ σ₂.image (· + t₂) := by
        rw [hunion, hole_image hσ₂, Finset.mem_image]
        exact ⟨(1, 1) + t + d, hnbrs d hd_dir, by ext <;> simp [t] <;> ring⟩
      exact Finset.disjoint_left.mp hd3 hnbr3 hnbr12

/-- Any hook-tiling of a rectangle partitions into 12-cell two-hook tiles. -/
lemma tile_decomposition {m n : ℕ} (h : Tileable (rect m n)) :
    ∃ Tiles : Finset (Finset (ℤ × ℤ)),
      (∀ T ∈ Tiles, IsTile T ∧ T.card = 12) ∧
      (∀ T₁ ∈ Tiles, ∀ T₂ ∈ Tiles, T₁ ≠ T₂ → Disjoint T₁ T₂) ∧
      rect m n = Tiles.biUnion id := by
  obtain ⟨𝒯, hh, hd, hU⟩ := h
  have hcov : ∀ x ∈ rect m n, ∃ H ∈ 𝒯, x ∈ H := fun x hx =>
    Finset.mem_biUnion.mp (hU ▸ hx)
  have huniq : ∀ H₁ ∈ 𝒯, ∀ H₂ ∈ 𝒯, ∀ x, x ∈ H₁ → x ∈ H₂ → H₁ = H₂ := by
    intro H₁ h1 H₂ h2 x hx1 hx2
    by_contra hne
    exact Finset.disjoint_left.mp (hd H₁ h1 H₂ h2 hne) hx1 hx2
  have hhole : ∀ H ∈ 𝒯, hole H ∈ rect m n := fun H hH =>
    hole_mem_rect_of_hook (hh H hH) (hU ▸ Finset.subset_biUnion_of_mem id hH)
  let φ : Finset (ℤ × ℤ) → Finset (ℤ × ℤ) := fun H =>
    if hex : ∃ H' ∈ 𝒯, hole H ∈ H' then Classical.choose hex else H
  have hφ_mem : ∀ H ∈ 𝒯, φ H ∈ 𝒯 := fun H hH => by
    have hex := hcov (hole H) (hhole H hH)
    simpa [φ, hex] using (Classical.choose_spec hex).1
  have hφ_hole : ∀ H ∈ 𝒯, hole H ∈ φ H := fun H hH => by
    have hex := hcov (hole H) (hhole H hH)
    simpa [φ, hex] using (Classical.choose_spec hex).2
  have hφ_ne : ∀ H ∈ 𝒯, φ H ≠ H := fun H hH heq => by
    have h := hφ_hole H hH
    rw [heq] at h
    exact hole_not_mem_of_hook (hh H hH) h
  have hpair : ∀ H ∈ 𝒯, hole (φ H) ∈ H ∧ IsTile (H ∪ φ H) := by
    intro H hH
    have h1 := hφ_mem H hH
    apply pair_general (hh H hH) (hh (φ H) h1) (hd H hH (φ H) h1 (hφ_ne H hH).symm)
      (hφ_hole H hH)
    obtain ⟨K, hK, hKm⟩ := hcov (hole (φ H)) (hhole (φ H) h1)
    by_cases hKH : K = H
    · exact Or.inl (hKH ▸ hKm)
    · have hKφ : K ≠ φ H := fun heq => hole_not_mem_of_hook (hh (φ H) h1) (heq ▸ hKm)
      exact Or.inr ⟨K, hh K hK, Disjoint.sup_right (hd K hK H hH hKH) (hd K hK (φ H) h1 hKφ),
        hKm⟩
  have hφ_inv : ∀ H ∈ 𝒯, φ (φ H) = H := fun H hH =>
    (huniq H hH (φ (φ H)) (hφ_mem _ (hφ_mem H hH)) (hole (φ H))
      (hpair H hH).1 (hφ_hole _ (hφ_mem H hH))).symm
  refine ⟨𝒯.image (fun H => H ∪ φ H), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ H hH rfl
    refine ⟨(hpair H hH).2, ?_⟩
    rw [Finset.card_union_of_disjoint (hd H hH (φ H) (hφ_mem H hH) (hφ_ne H hH).symm),
      isHook_card (hh H hH), isHook_card (hh (φ H) (hφ_mem H hH))]
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ H₁ h1 rfl _ H₂ h2 rfl hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_union.mp hx1 with hx1 | hx1 <;>
      rcases Finset.mem_union.mp hx2 with hx2 | hx2
    · exact hne (by rw [huniq H₁ h1 H₂ h2 x hx1 hx2])
    · have e := huniq H₁ h1 (φ H₂) (hφ_mem H₂ h2) x hx1 hx2
      exact hne (by rw [e, hφ_inv H₂ h2, Finset.union_comm])
    · have e := huniq (φ H₁) (hφ_mem H₁ h1) H₂ h2 x hx1 hx2
      exact hne (by rw [← e, hφ_inv H₁ h1, Finset.union_comm])
    · have e := huniq (φ H₁) (hφ_mem H₁ h1) (φ H₂) (hφ_mem H₂ h2) x hx1 hx2
      exact hne (by rw [← hφ_inv H₁ h1, e, hφ_inv H₂ h2])
  · rw [hU]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨H, hH, hx⟩
      exact ⟨H ∪ φ H, ⟨H, hH, rfl⟩, Finset.mem_union_left _ hx⟩
    · rintro ⟨_, ⟨H, hH, rfl⟩, hx⟩
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨H, hH, hx⟩
      · exact ⟨φ H, hφ_mem H hH, hx⟩

/-! ### Part 3: Necessity of divisibility by 3 and 4 -/

/-- The `ZMod 2` weight `[4 ∣ x] + [4 ∣ y]` on cells `(x, y)`. -/
def cellWeight (c : ℤ × ℤ) : ZMod 2 :=
  (if (c.1 : ZMod 4) = 0 then 1 else 0) + (if (c.2 : ZMod 4) = 0 then 1 else 0)

lemma tileShapes_weight :
    ∀ τ ∈ tileShapes, ∀ a b : ZMod 4,
      ∑ c ∈ τ, ((if (c.1 : ZMod 4) + a = 0 then (1 : ZMod 2) else 0) +
                (if (c.2 : ZMod 4) + b = 0 then 1 else 0)) = 1 := by
  decide

lemma isTile_weight {T : Finset (ℤ × ℤ)} (hT : IsTile T) :
    ∑ c ∈ T, cellWeight c = 1 := by
  obtain ⟨τ, hτ, t, rfl⟩ := hT
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
  simpa [cellWeight] using tileShapes_weight τ hτ (t.1 : ZMod 4) (t.2 : ZMod 4)

lemma rect_weight (m n : ℕ) :
    ∑ c ∈ rect m n, cellWeight c =
      (n : ZMod 2) * (∑ i ∈ Finset.range m, if ((i : ℤ) : ZMod 4) = 0 then (1 : ZMod 2) else 0) +
      (m : ZMod 2) * (∑ j ∈ Finset.range n, if ((j : ℤ) : ZMod 4) = 0 then (1 : ZMod 2) else 0) := by
  rw [rect, Finset.sum_image (fun _ _ _ _ h => natPair_inj h), Finset.sum_product]
  simp [cellWeight, Finset.sum_add_distrib, Finset.sum_ite]
  ring

lemma tile_divisibility {m n : ℕ} (h : Tileable (rect m n)) :
    (3 ∣ m ∨ 3 ∣ n) ∧ (4 ∣ m ∨ 4 ∣ n) := by
  obtain ⟨Tiles, hT, hd, hU⟩ := tile_decomposition h
  have hmn : m * n = 12 * Tiles.card := by
    have hc : (rect m n).card = ∑ T ∈ Tiles, T.card := by rw [hU]; exact Finset.card_biUnion hd
    rw [card_rect, Finset.sum_congr rfl (fun T hT' => (hT T hT').2), Finset.sum_const,
      smul_eq_mul] at hc
    omega
  refine ⟨?_, ?_⟩
  · have h3 : 3 ∣ m * n := ⟨4 * Tiles.card, by omega⟩
    exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3
  · by_contra h4
    obtain ⟨h4m, h4n⟩ := not_or.mp h4
    have h4mn : 4 ∣ m * n := ⟨3 * Tiles.card, by omega⟩
    have hprime2 : Nat.Prime 2 := by decide
    have even_of_not_four : ∀ a b, 4 ∣ a * b → ¬ 4 ∣ b → 2 ∣ a := by
      intro a b hab hb
      by_contra ha
      have h2b : 2 ∣ b := (hprime2.dvd_mul.mp (dvd_trans (by decide : 2 ∣ 4) hab)).resolve_left ha
      obtain ⟨b', rfl⟩ := h2b
      obtain ⟨k, hk⟩ := hab
      have h2ab' : 2 ∣ a * b' := ⟨k, by nlinarith⟩
      obtain ⟨q, hq⟩ := (hprime2.dvd_mul.mp h2ab').resolve_left ha
      exact hb ⟨q, by nlinarith⟩
    have hm_even : 2 ∣ m := even_of_not_four m n h4mn h4n
    have hn_even : 2 ∣ n := even_of_not_four n m (mul_comm m n ▸ h4mn) h4m
    -- Summing `cellWeight` shows `Tiles.card` is even, so `8 ∣ m * n`, contradicting `m ≡ n ≡ 2 (mod 4)`.
    have hwt : (Tiles.card : ZMod 2) = 0 := by
      calc (Tiles.card : ZMod 2)
          = ∑ T ∈ Tiles, (1 : ZMod 2) := by simp
        _ = ∑ T ∈ Tiles, ∑ c ∈ T, cellWeight c :=
            Finset.sum_congr rfl fun T hT' => (isTile_weight (hT T hT').1).symm
        _ = ∑ c ∈ rect m n, cellWeight c := by
            rw [hU, Finset.sum_biUnion (t := id) hd]; rfl
        _ = 0 := by
            rw [rect_weight]
            have hm0 : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff m 2).mpr hm_even
            have hn0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr hn_even
            simp [hm0, hn0]
    have h2T : 2 ∣ Tiles.card := (ZMod.natCast_eq_zero_iff Tiles.card 2).mp hwt
    obtain ⟨s, hs⟩ := h2T
    obtain ⟨a, rfl⟩ := hm_even
    obtain ⟨b, rfl⟩ := hn_even
    have ha : ¬ 2 ∣ a := fun ⟨x, hx⟩ => h4m ⟨x, by omega⟩
    have hb : ¬ 2 ∣ b := fun ⟨x, hx⟩ => h4n ⟨x, by omega⟩
    have h2ab : 2 ∣ a * b := ⟨3 * s, by nlinarith⟩
    rcases hprime2.dvd_mul.mp h2ab with h | h
    · exact ha h
    · exact hb h

/-! ### Part 4: Excluded dimensions (`m ≤ 2` and `m = 5`) -/

/-- No hook fits in a rectangle of height at most `2`. -/
lemma not_tileable_of_le_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hm2 : m ≤ 2) :
    ¬ Tileable (rect m n) := by
  rintro ⟨𝒯, hh, _, hU⟩
  have h00 : (0, 0) ∈ rect m n := mem_rect.mpr ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨H, hH, _⟩ := Finset.mem_biUnion.mp (hU ▸ h00)
  have hsub : H ⊆ rect m n := hU ▸ Finset.subset_biUnion_of_mem id hH
  obtain ⟨σ, hσ, t, rfl⟩ := hh H hH
  obtain ⟨⟨c₁, hc₁, e₁⟩, ⟨c₂, hc₂, e₂⟩, _, _⟩ := shape_extremes σ hσ
  have m₁ := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₁, hc₁, rfl⟩))
  have m₂ := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₂, hc₂, rfl⟩))
  simp only [Prod.fst_add] at m₁ m₂
  omega

/-- Row weight on a 5-row strip: `+1` on row 2, `-1` on rows 0 and 4, `0` on rows 1 and 3. -/
def row5Weight (c : ℤ × ℤ) : ℤ :=
  if c.1 = 2 then 1 else if c.1 = 0 ∨ c.1 = 4 then -1 else 0

lemma tileShapes_row5_nonneg :
    ∀ τ ∈ tileShapes, ∀ t₁ ∈ ({0, 1, 2, 3, 4} : Finset ℤ),
      (∀ c ∈ τ, c.1 + t₁ < 5) →
      0 ≤ ∑ c ∈ τ, row5Weight (c.1 + t₁, c.2) := by
  decide

lemma tileShapes_min_row : ∀ τ ∈ tileShapes, ∃ c ∈ τ, c.1 = 0 := by decide

/-- No `5 × n` rectangle (`n > 0`) can be tiled: every 12-cell tile fitting in rows `0..4`
has nonnegative `row5Weight`, whereas `rect 5 n` has total weight `-n < 0`. -/
lemma not_tileable_5 {n : ℕ} (hn : 0 < n) : ¬ Tileable (rect 5 n) := by
  intro h
  obtain ⟨Tiles, hT, hd, hU⟩ := tile_decomposition h
  have htile_nonneg : ∀ T ∈ Tiles, 0 ≤ ∑ c ∈ T, row5Weight c := by
    intro T hT'
    have hsub : T ⊆ rect 5 n := hU ▸ Finset.subset_biUnion_of_mem id hT'
    obtain ⟨τ, hτ, t, rfl⟩ := (hT T hT').1
    obtain ⟨c₀, hc₀, e₀⟩ := tileShapes_min_row τ hτ
    have h0 := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c₀, hc₀, rfl⟩))
    simp only [Prod.fst_add, e₀, zero_add] at h0
    have ht1_mem : t.1 ∈ ({0, 1, 2, 3, 4} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hbound : ∀ c ∈ τ, c.1 + t.1 < 5 := fun c hc => by
      have hm := mem_rect.mp (hsub (Finset.mem_image.mpr ⟨c, hc, rfl⟩))
      exact hm.2.1
    rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
    simpa [row5Weight] using tileShapes_row5_nonneg τ hτ t.1 ht1_mem hbound
  have hsum_nonneg : 0 ≤ ∑ c ∈ rect 5 n, row5Weight c := by
    rw [hU, Finset.sum_biUnion (t := id) hd]
    exact Finset.sum_nonneg htile_nonneg
  have hsum_neg : ∑ c ∈ rect 5 n, row5Weight c = -(n : ℤ) := by
    rw [rect, Finset.sum_image (fun _ _ _ _ h => natPair_inj h), Finset.sum_product]
    simp [row5Weight, Finset.sum_range_succ]
  omega

/-- The predicate characterising the rectangles that can be tiled by hooks. -/
def GoodRect (m n : ℕ) : Prop :=
  m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 5 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5 ∧ (3 ∣ m ∨ 3 ∣ n) ∧ (4 ∣ m ∨ 4 ∣ n)

snip end

determine answer : Set (ℕ × ℕ) := {p | GoodRect p.1 p.2}

problem imo2004_p3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Tileable (rect m n) ↔ (m, n) ∈ answer := by
  constructor
  · intro h
    obtain ⟨h3, h4⟩ := tile_divisibility h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h3, h4⟩
    · rintro rfl; exact not_tileable_of_le_two hm hn (by omega) h
    · rintro rfl; exact not_tileable_of_le_two hm hn (by omega) h
    · rintro rfl; exact not_tileable_5 hn h
    · rintro rfl; exact not_tileable_of_le_two hn hm (by omega) (tileable_transpose h)
    · rintro rfl; exact not_tileable_of_le_two hn hm (by omega) (tileable_transpose h)
    · rintro rfl; exact not_tileable_5 hm (tileable_transpose h)
  · rintro ⟨h1, h2, h5, h1', h2', h5', h3, h4⟩
    exact tileable_of_conditions ⟨h1, h2, h5⟩ ⟨h1', h2', h5'⟩ h3 h4

end Imo2004P3
