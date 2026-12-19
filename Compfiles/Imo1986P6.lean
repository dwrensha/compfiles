/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Find
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
}

/-!
# International Mathematical Olympiad 1986, Problem 6

Given a finite set of points in the plane, each with integer coordinates,
is it always possible to color the points red or white so that for any
straight line L parallel to one of the coordinate axes the difference
(in absolute value) between the numbers of white and red points on L
is not greater than 1?
-/

namespace Imo1986P6

open Finset

snip begin

/-!
We view `S : Finset (ℤ × ℤ)` as the edge set of a bipartite graph on `V = ℤ ⊕ ℤ`,
where `Sum.inl x` is the vertical line `p.1 = x` and `Sum.inr y` is the horizontal
line `p.2 = y`. Every vertex (row or column) is treated uniformly.
-/

/-- Incidence of a point `p ∈ ℤ × ℤ` with a line `v : ℤ ⊕ ℤ`. -/
private def inc (p : ℤ × ℤ) : ℤ ⊕ ℤ → Prop
  | .inl x => p.1 = x
  | .inr y => p.2 = y

private instance (p : ℤ × ℤ) (v : ℤ ⊕ ℤ) : Decidable (inc p v) := by
  cases v <;> dsimp [inc] <;> infer_instance

/-- Adjacency in the bipartite graph associated with `S`. -/
private def adj (S : Finset (ℤ × ℤ)) : ℤ ⊕ ℤ → ℤ ⊕ ℤ → Prop
  | .inl x, .inr y => (x, y) ∈ S
  | .inr y, .inl x => (x, y) ∈ S
  | _, _ => False

/-- The point of `ℤ × ℤ` corresponding to an edge between `u` and `v`. -/
private def edgePt : ℤ ⊕ ℤ → ℤ ⊕ ℤ → ℤ × ℤ
  | .inl x, .inr y => (x, y)
  | .inr y, .inl x => (x, y)
  | _, _ => (0, 0)

private lemma adj_symm {S : Finset (ℤ × ℤ)} {u v : ℤ ⊕ ℤ} (h : adj S u v) : adj S v u := by
  cases u <;> cases v <;> exact h

private lemma edgePt_mem {S : Finset (ℤ × ℤ)} {u v : ℤ ⊕ ℤ} (h : adj S u v) : edgePt u v ∈ S := by
  cases u <;> cases v <;> first | exact h | exact False.elim h

private lemma inc_edgePt_iff {S : Finset (ℤ × ℤ)} {u v w : ℤ ⊕ ℤ} (h : adj S u v) :
    inc (edgePt u v) w ↔ w = u ∨ w = v := by
  cases u <;> cases v <;> cases w <;> simp [adj, edgePt, inc, eq_comm] at h ⊢

private lemma edgePt_inj {S : Finset (ℤ × ℤ)} {u₁ v₁ u₂ v₂ : ℤ ⊕ ℤ}
    (h₁ : adj S u₁ v₁) (h₂ : adj S u₂ v₂) (heq : edgePt u₁ v₁ = edgePt u₂ v₂) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;> simp [adj, edgePt] at h₁ h₂ heq ⊢ <;> tauto

/-- A signing `ε : ℤ × ℤ → ℤ` is balanced on `S` if every point of `S` gets `±1` and
every line (vertical or horizontal) has signed sum in `[-1, 1]`. -/
private def Balanced (S : Finset (ℤ × ℤ)) (ε : ℤ × ℤ → ℤ) : Prop :=
  (∀ p ∈ S, ε p = 1 ∨ ε p = -1) ∧
  (∀ v : ℤ ⊕ ℤ, |∑ p ∈ S.filter (inc · v), ε p| ≤ 1)

/-- Case 1: if some line `v` contains a unique point `P ∈ S`, then any balanced signing
of `S.erase P` extends to `S` by choosing `ε P` to balance the other line through `P`. -/
private lemma balanced_of_unique_on_line {S : Finset (ℤ × ℤ)} {v : ℤ ⊕ ℤ} {P : ℤ × ℤ}
    (hP : P ∈ S) (huniq : ∀ Q ∈ S, inc Q v → Q = P) (hinc : inc P v)
    {ε' : ℤ × ℤ → ℤ} (hε' : Balanced (S.erase P) ε') :
    ∃ ε, Balanced S ε := by
  -- Let `w` be the other line through `P`.
  let w : ℤ ⊕ ℤ := match v with | .inl _ => .inr P.2 | .inr _ => .inl P.1
  have hvw : v ≠ w := by cases v <;> simp [w]
  have hinc_w : inc P w := by cases v <;> simp [w, inc]
  have hinc_iff : ∀ u, inc P u ↔ u = v ∨ u = w := fun u => by
    cases v <;> cases u <;> simp [w, inc] at hinc ⊢ <;> first | rw [hinc, eq_comm] | exact eq_comm
  set d := ∑ p ∈ (S.erase P).filter (inc · w), ε' p
  have hd : |d| ≤ 1 := hε'.2 w
  let s : ℤ := if d = 1 then -1 else 1
  refine ⟨Function.update ε' P s, fun p hp => ?_, fun u => ?_⟩
  · by_cases hpp : p = P
    · subst hpp; rw [Function.update_self]; dsimp only [s]; split_ifs <;> simp
    · rw [Function.update_of_ne hpp]; exact hε'.1 p (Finset.mem_erase.2 ⟨hpp, hp⟩)
  · have hsum_erase : ∀ z, ∑ p ∈ (S.erase P).filter (inc · z), Function.update ε' P s p =
        ∑ p ∈ (S.erase P).filter (inc · z), ε' p := fun z =>
      Finset.sum_congr rfl fun p hp =>
        Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_filter.1 hp).1).1 _ _
    by_cases huv : u = v
    · subst huv
      have hf : S.filter (inc · u) = {P} := by
        ext Q; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hQ, hi⟩ => huniq Q hQ hi, fun h => h ▸ ⟨hP, hinc⟩⟩
      rw [hf, Finset.sum_singleton, Function.update_self]
      dsimp only [s]; split_ifs <;> decide
    · by_cases huw : u = w
      · subst huw
        have hPmem : P ∈ S.filter (inc · w) := Finset.mem_filter.2 ⟨hP, hinc_w⟩
        rw [← Finset.insert_erase hPmem, Finset.sum_insert (Finset.notMem_erase P _),
          Function.update_self, ← Finset.filter_erase, hsum_erase]
        rw [abs_le] at hd ⊢
        dsimp only [s]; split_ifs <;> omega
      · have hnot : P ∉ S.filter (inc · u) := fun hm =>
          ((hinc_iff u).1 (Finset.mem_filter.1 hm).2).elim huv huw
        rw [← Finset.erase_eq_of_notMem hnot, ← Finset.filter_erase, hsum_erase]
        exact hε'.2 u

/-- Case 2: if every line meeting `S` contains at least two points of `S`, then the
bipartite graph on `ℤ ⊕ ℤ` contains an even-length simple cycle. -/
private lemma exists_cycle {S : Finset (ℤ × ℤ)} (hne : S.Nonempty)
    (hdeg2 : ∀ v : ℤ ⊕ ℤ, ∀ P ∈ S, inc P v → ∃ Q ∈ S, Q ≠ P ∧ inc Q v) :
    ∃ C : List (ℤ ⊕ ℤ), C.Nodup ∧ 4 ≤ C.length ∧ C.length % 2 = 0 ∧
      ∀ i : Fin C.length,
        adj S (C[i]) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) := by
  classical
  have hnb : ∀ u v : ℤ ⊕ ℤ, adj S u v → ∃ w, w ≠ u ∧ adj S v w := by
    intro u v huv
    have hP : edgePt u v ∈ S := edgePt_mem huv
    have hinc_v : inc (edgePt u v) v := (inc_edgePt_iff huv).2 (Or.inr rfl)
    obtain ⟨Q, hQS, hQne, hQinc⟩ := hdeg2 v (edgePt u v) hP hinc_v
    cases v with
    | inl x =>
        have hQ1 : Q.1 = x := hQinc
        refine ⟨.inr Q.2, ?_, ?_⟩
        · rintro rfl; simp only [edgePt] at hQne
          exact hQne (Prod.ext hQ1 rfl)
        · show (x, Q.2) ∈ S; rwa [← hQ1]
    | inr y =>
        have hQ2 : Q.2 = y := hQinc
        refine ⟨.inl Q.1, ?_, ?_⟩
        · rintro rfl; simp only [edgePt] at hQne
          exact hQne (Prod.ext rfl hQ2)
        · show (Q.1, y) ∈ S; rwa [← hQ2]
  -- Define valid simple paths in `adj S` of length ≥ 2.
  let IsPath (L : List (ℤ ⊕ ℤ)) : Prop :=
    L.Nodup ∧ 2 ≤ L.length ∧ ∀ i : ℕ, (h : i + 1 < L.length) → adj S (L[i]'(by omega)) (L[i + 1]'h)
  -- Every vertex on a path belongs to the finite set of lines meeting `S`.
  let verts : Finset (ℤ ⊕ ℤ) := S.image (Sum.inl ∘ Prod.fst) ∪ S.image (Sum.inr ∘ Prod.snd)
  have hlen_le : ∀ L, IsPath L → L.length ≤ verts.card := by
    intro L ⟨hnodup, h2, hstep⟩
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hv)
    have hmem_v : ∀ {a b}, adj S a b → a ∈ verts := by
      intro a b hab
      cases a with
      | inl x =>
        cases b with
        | inl _ => cases hab
        | inr y => exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, y), hab, rfl⟩)
      | inr y =>
        cases b with
        | inl x => exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), hab, rfl⟩)
        | inr _ => cases hab
    by_cases hi1 : i + 1 < L.length
    · exact hmem_v (hstep i hi1)
    · have h1 := hstep (i - 1) (by omega)
      have h2 : L[i - 1 + 1]'(by omega) = L[i]'hi := by congr 1; omega
      exact hmem_v (adj_symm (h2 ▸ h1))
  -- Start with a path of length 2 from any point in `S`.
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hne
  have hbase : IsPath [.inl x₀, .inr y₀] := by
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hxy₀
  -- Take a path `L` of maximal length.
  let P (n : ℕ) : Prop := ∃ L, IsPath L ∧ L.length = n
  have hmax := Nat.findGreatest_spec (P := P) (m := 2) (hlen_le _ hbase) ⟨_, hbase, rfl⟩
  obtain ⟨L, ⟨hnodup, hL2, hstep⟩, hLlen⟩ := hmax
  have hLmax : ∀ L', IsPath L' → L'.length ≤ L.length := fun L' hL' =>
    hLlen ▸ Nat.le_findGreatest (hlen_le L' hL') ⟨L', hL', rfl⟩
  -- The last vertex of `L` has a neighbor `w` different from the penultimate vertex.
  set k := L.length - 1
  have hlast_adj : adj S (L[k - 1]'(by omega)) (L[k]'(by omega)) := by
    have := hstep (k - 1) (by omega)
    simpa [show k - 1 + 1 = k by omega] using this
  obtain ⟨w, hwne, hlast_w⟩ := hnb _ _ hlast_adj
  -- By maximality of `L`, `w` must already appear in `L`.
  have hw_mem : w ∈ L := by
    by_contra hnot
    have hsnoc : IsPath (L ++ [w]) := by
      refine ⟨List.nodup_append.2 ⟨hnodup, List.nodup_singleton _, fun a ha b hb => ?_⟩,
        by simp; omega, fun i hi => ?_⟩
      · rw [List.mem_singleton] at hb; rintro rfl; exact hnot (hb ▸ ha)
      · rw [List.length_append, List.length_singleton] at hi
        by_cases hi' : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
          exact hstep i hi'
        · have hik : i = k := by omega
          subst hik
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simpa [show k + 1 - L.length = 0 by omega] using hlast_w
    have := hLmax _ hsnoc
    simp at this
    omega
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw_mem
  have hj_lt : j < k - 1 := by
    by_contra hge
    have : j = k - 1 ∨ j = k := by omega
    rcases this with rfl | rfl
    · exact hwne rfl
    · have hirr : ∀ u, ¬ adj S u u := fun u => by cases u <;> simp [adj]
      exact hirr _ hlast_w
  -- `C = L.drop j` is a simple cycle of length `≥ 3`, hence even and `≥ 4` by bipartiteness.
  let C := L.drop j
  have hCnodup : C.Nodup := (List.drop_sublist j L).nodup hnodup
  have hClen3 : 3 ≤ C.length := by simp [C]; omega
  have hCadj : ∀ i : Fin C.length,
      adj S (C[i]) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) := by
    intro ⟨i, hi⟩
    by_cases hi1 : i + 1 < C.length
    · have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1
      simp only [C, hm, List.getElem_drop]
      have := hstep (j + i) (by simp [C] at hi1; omega)
      simpa [Nat.add_assoc] using this
    · have hi_last : i + 1 = C.length := by omega
      have hm : (i + 1) % C.length = 0 := by rw [hi_last, Nat.mod_self]
      simp only [C, hm, List.getElem_drop]
      have e1 : j + i = k := by simp [C] at hi_last; omega
      simpa [e1] using hlast_w
  -- Bipartiteness forces `C.length` to be even (hence `≥ 4`).
  have hflip : ∀ {a b : ℤ ⊕ ℤ}, adj S a b → b.isLeft = !a.isLeft := by
    intro a b hab; cases a <;> cases b <;> simp [adj] at hab ⊢
  have hpar : ∀ t (ht : t < C.length), (C[t].isLeft) = xor (C[0]'(by omega)).isLeft (t % 2 == 1) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := hCadj ⟨t, by omega⟩
      have hm : (t + 1) % C.length = t + 1 := Nat.mod_eq_of_lt ht
      simp only [hm, Fin.getElem_fin] at h1
      rw [hflip h1, ih (by omega)]
      cases (C[0]'(by omega)).isLeft <;> (rcases Nat.mod_two_eq_zero_or_one t with h | h) <;>
        simp [h, Nat.add_mod]
  have hlast_flip : (C[0]'(by omega)).isLeft = !(C[C.length - 1]'(by omega)).isLeft := by
    have h1 := hCadj ⟨C.length - 1, by omega⟩
    dsimp only at h1
    have hm0 : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h2 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[0]'(by omega) := by
      congr 1
    exact hflip (h2 ▸ h1)
  have hodd : (C.length - 1) % 2 = 1 := by
    have h1 := hpar (C.length - 1) (by omega)
    rw [h1] at hlast_flip
    rcases Nat.mod_two_eq_zero_or_one (C.length - 1) with h | h
    · rw [h] at hlast_flip
      cases h0 : C[0]'(by omega) <;> simp [h0] at hlast_flip
    · exact h
  exact ⟨C, hCnodup, by omega, by omega, hCadj⟩

/-- Main induction on `S.card`: every finite set of points admits a balanced signing. -/
private lemma exists_balanced : ∀ n : ℕ, ∀ S : Finset (ℤ × ℤ), S.card ≤ n → ∃ ε, Balanced S ε := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS
    rw [Nat.le_zero, Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => 1, fun _ h => by simp at h, fun _ => by simp⟩
  | succ n ih =>
    intro S hS
    by_cases hne : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ => 1, fun _ h => by simp at h, fun _ => by simp⟩
    by_cases huniq : ∃ v : ℤ ⊕ ℤ, ∃ P ∈ S, inc P v ∧ ∀ Q ∈ S, inc Q v → Q = P
    · obtain ⟨v, P, hP, hinc, hu⟩ := huniq
      obtain ⟨ε', hε'⟩ := ih (S.erase P) (by rw [Finset.card_erase_of_mem hP]; omega)
      exact balanced_of_unique_on_line hP hu hinc hε'
    · have hdeg2 : ∀ v : ℤ ⊕ ℤ, ∀ P ∈ S, inc P v → ∃ Q ∈ S, Q ≠ P ∧ inc Q v := by
        intro v P hP hinc
        by_contra hno
        exact huniq ⟨v, P, hP, hinc, fun Q hQ hQi => by_contra fun hne => hno ⟨Q, hQ, hne, hQi⟩⟩
      obtain ⟨C, hCnodup, hC4, hCeven, hCadj⟩ := exists_cycle hne hdeg2
      let m := C.length
      let e : Fin m → ℤ × ℤ := fun i => edgePt (C[i]) (C[(i.val + 1) % m]'(Nat.mod_lt _ (by omega)))
      have he_inj : Function.Injective e := by
        intro i j hij
        have h := edgePt_inj (hCadj i) (hCadj j) hij
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (hCnodup.getElem_inj_iff.1 h1)
        · have hi := hCnodup.getElem_inj_iff.1 h1
          have hj := hCnodup.getElem_inj_iff.1 h2
          by_cases hi1 : i.val + 1 < m <;> by_cases hj1 : j.val + 1 < m
          · rw [Nat.mod_eq_of_lt hj1] at hi; rw [Nat.mod_eq_of_lt hi1] at hj; omega
          · have hjm : j.val + 1 = m := by omega
            rw [hjm, Nat.mod_self] at hi; rw [Nat.mod_eq_of_lt hi1] at hj; omega
          · have him : i.val + 1 = m := by omega
            rw [Nat.mod_eq_of_lt hj1] at hi; rw [him, Nat.mod_self] at hj; omega
          · have him : i.val + 1 = m := by omega
            have hjm : j.val + 1 = m := by omega
            rw [hjm, Nat.mod_self] at hi; rw [him, Nat.mod_self] at hj; omega
      let E : Finset (ℤ × ℤ) := Finset.univ.image e
      have hEsub : E ⊆ S := fun p hp => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
        exact edgePt_mem (hCadj i)
      have hEpos : 0 < E.card := by
        rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
        omega
      have hcard : (S \ E).card ≤ n := by
        rw [Finset.card_sdiff_of_subset hEsub]
        have := Finset.card_le_card hEsub
        omega
      obtain ⟨ε', hε'1, hε'2⟩ := ih (S \ E) hcard
      let εC : ℤ × ℤ → ℤ := fun p => if ∃ i : Fin m, e i = p ∧ i.val % 2 = 0 then 1 else -1
      have hεC_apply : ∀ i : Fin m, εC (e i) = if i.val % 2 = 0 then 1 else -1 := fun i => by
        dsimp only [εC]
        by_cases hev : i.val % 2 = 0
        · rw [ite_eq_left hev, ite_eq_left ⟨i, rfl, hev⟩]
        · rw [ite_eq_right hev, ite_eq_right fun ⟨j, hji, hj⟩ => hev (he_inj hji ▸ hj)]
      have hεC_zero : ∀ v : ℤ ⊕ ℤ, ∑ p ∈ E.filter (inc · v), εC p = 0 := by
        intro v
        have hf : E.filter (inc · v) = (Finset.univ.filter fun i : Fin m => inc (e i) v).image e := by
          rw [Finset.filter_image]
        rw [hf, Finset.sum_image (he_inj.injOn)]
        by_cases hv : v ∈ C
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
          let j₁ : Fin m := ⟨j, hj⟩
          let j₀ : Fin m := ⟨(j + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hj_ne : j₀ ≠ j₁ := by
            intro h
            have := congr_arg Fin.val h
            dsimp only [j₀, j₁] at this
            by_cases hj0 : j = 0
            · subst hj0; simp at this; omega
            · rw [show j + m - 1 = m + (j - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at this
              omega
          have hfilt : (Finset.univ.filter fun i : Fin m => inc (e i) (C[j]'hj)) = {j₀, j₁} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rw [show inc (e i) (C[j]'hj) ↔ C[j]'hj = C[i] ∨ C[j]'hj = C[(i.val + 1) % m]'(Nat.mod_lt _ (by omega))
              from inc_edgePt_iff (hCadj i)]
            constructor
            · rintro (h | h)
              · exact Or.inr (Fin.ext (hCnodup.getElem_inj_iff.1 h.symm))
              · left
                have hi := hCnodup.getElem_inj_iff.1 h.symm
                apply Fin.ext
                dsimp only [j₀]
                by_cases hi1 : i.val + 1 < m
                · rw [Nat.mod_eq_of_lt hi1] at hi
                  rw [show j + m - 1 = m + i.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
                · have him : i.val + 1 = m := by omega
                  rw [him, Nat.mod_self] at hi
                  subst hi
                  simp; omega
            · rintro (rfl | rfl)
              · right
                congr 1
                dsimp only [j₀]
                by_cases hj0 : j = 0
                · subst hj0
                  simp [show m - 1 + 1 = m by omega]
                · rw [show j + m - 1 = m + (j - 1) by omega, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (show j - 1 < m by omega), show j - 1 + 1 = j by omega,
                    Nat.mod_eq_of_lt hj]
              · exact Or.inl rfl
          rw [hfilt, Finset.sum_pair hj_ne, hεC_apply j₀, hεC_apply j₁]
          have hpar : j₀.val % 2 ≠ j₁.val % 2 := by
            change ((j + m - 1) % m) % 2 ≠ j % 2
            by_cases hj0 : j = 0
            · subst hj0
              rw [zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
              omega
            · rw [show j + m - 1 = m + (j - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (show j - 1 < m by omega)]
              omega
          split_ifs <;> omega
        · have hemp : (Finset.univ.filter fun i : Fin m => inc (e i) v) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hinc
            rcases (inc_edgePt_iff (hCadj i)).1 hinc with rfl | rfl
            · exact hv (List.getElem_mem _)
            · exact hv (List.getElem_mem _)
          rw [hemp, Finset.sum_empty]
      refine ⟨fun p => if p ∈ E then εC p else ε' p, fun p hp => ?_, fun v => ?_⟩
      · dsimp only
        by_cases hpE : p ∈ E
        · rw [ite_eq_left hpE]; dsimp only [εC]; split_ifs <;> simp
        · rw [ite_eq_right hpE]; exact hε'1 p (Finset.mem_sdiff.2 ⟨hp, hpE⟩)
      · have hsplit : S.filter (inc · v) = (S \ E).filter (inc · v) ∪ E.filter (inc · v) := by
          rw [← Finset.filter_union, Finset.sdiff_union_of_subset hEsub]
        have hdisj : Disjoint ((S \ E).filter (inc · v)) (E.filter (inc · v)) :=
          Finset.disjoint_filter_filter Finset.sdiff_disjoint
        rw [hsplit, Finset.sum_union hdisj,
          Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_sdiff.1 (Finset.mem_filter.1 hp).1).2,
          Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).1,
          hεC_zero v, add_zero]
        exact hε'2 v

snip end

determine does_exist : Bool := true

/-- **IMO 1986, Problem 6.**  Given a finite set `S` of points in the plane with
integer coordinates, the points can be colored red or white so that on every
line parallel to one of the coordinate axes the numbers of white and red points
differ by at most one.

We encode the coloring by a sign function `ε : ℤ × ℤ → ℤ` with values in
`{1, -1}` (`1` = white, `-1` = red); the sum of `ε` over the points of `S` on a
line is then exactly the difference between the numbers of white and red points
on that line. -/
problem imo1986_p6 (S : Finset (ℤ × ℤ)) :
    if does_exist then
      ∃ ε : ℤ × ℤ → ℤ,
        (∀ p ∈ S, ε p = 1 ∨ ε p = -1) ∧
        (∀ x : ℤ, |∑ p ∈ S.filter (fun p => p.1 = x), ε p| ≤ 1) ∧
        (∀ y : ℤ, |∑ p ∈ S.filter (fun p => p.2 = y), ε p| ≤ 1)
    else
      ¬ ∃ ε : ℤ × ℤ → ℤ,
        (∀ p ∈ S, ε p = 1 ∨ ε p = -1) ∧
        (∀ x : ℤ, |∑ p ∈ S.filter (fun p => p.1 = x), ε p| ≤ 1) ∧
        (∀ y : ℤ, |∑ p ∈ S.filter (fun p => p.2 = y), ε p| ≤ 1) := by
  simp only [ite_true]
  obtain ⟨ε, h1, h2⟩ := exists_balanced S.card S le_rfl
  exact ⟨ε, h1, fun x => h2 (.inl x), fun y => h2 (.inr y)⟩

end Imo1986P6
