/-
Copyright (c) 2026 The Compfiles Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kimi K3
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import ProblemExtraction

@[expose] public section

problem_file {
  tags := [.Combinatorics]
}

/-!
# International Mathematical Olympiad 2019, Problem 3

A social network has 2019 users, some pairs of which are friends (friendship is
symmetric). If A, B, C are three users such that AB are friends and AC are friends
but BC is not, then the administrator may perform the following operation: change
the friendships such that BC are friends, but AB and AC are no longer friends.
Initially, 1009 users have 1010 friends and 1010 users have 1009 friends. Prove
that the administrator can make a sequence of operations such that all users have
at most 1 friend.
-/

namespace Imo2019P3

open SimpleGraph Finset

attribute [local instance] Classical.propDecidable

attribute [-instance] SimpleGraph.Sup.adjDecidable SimpleGraph.Inf.adjDecidable
  SimpleGraph.Sdiff.adjDecidable SimpleGraph.Bot.adjDecidable
  SimpleGraph.Top.adjDecidable SimpleGraph.Compl.adjDecidable
  SimpleGraph.fintypeEdgeSetSup SimpleGraph.fintypeEdgeSetInf
  SimpleGraph.fintypeEdgeSetSdiff SimpleGraph.fintypeEdgeSetBot

/-- The operation of the problem: if `a` is friends with both `b` and `c`, but `b` and
`c` are not friends, then the friendships `ab` and `ac` are deleted and the friendship
`bc` is created.  `Toggle G G'` says that `G'` is obtained from `G` by one such
operation. -/
def Toggle {V : Type*} (G G' : SimpleGraph V) : Prop :=
  ∃ a b c : V, b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ ¬ G.Adj b c ∧
    G' = (G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}

snip begin

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma toggle_adj {G : SimpleGraph V} {a b c x y : V} :
    ((G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(a, c)) ∨ (s(x, y) = s(b, c) ∧ x ≠ y) := by
  rw [sup_adj, deleteEdges_adj, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

/-- A toggle preserves the parity of every degree. -/
private lemma Toggle.degree_parity {G G' : SimpleGraph V} (hT : Toggle G G') (v : V) :
    G'.degree v % 2 = G.degree v % 2 := by
  obtain ⟨a, b, c, hbc, hab, hac, hnbc, rfl⟩ := hT
  have hab' : a ≠ b := G.ne_of_adj hab
  have hac' : a ≠ c := G.ne_of_adj hac
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hva : v = a
  · subst hva
    have hN : ((G.deleteEdges {s(v, b), s(v, c)}) ⊔ fromEdgeSet {s(b, c)}).neighborFinset v =
        ((G.neighborFinset v).erase b).erase c := by
      ext w
      simp only [mem_neighborFinset, toggle_adj, Finset.mem_erase, Sym2.eq_iff]
      aesop
    have hb : b ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).2 hab
    have hc : c ∈ (G.neighborFinset v).erase b := Finset.mem_erase.2 ⟨hbc.symm, (mem_neighborFinset _ _ _).2 hac⟩
    have h2 : 2 ≤ (G.neighborFinset v).card :=
      Finset.one_lt_card_iff.2 ⟨b, c, hb, (mem_neighborFinset _ _ _).2 hac, hbc⟩
    rw [hN, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb]
    omega
  · by_cases hvb : v = b
    · subst hvb
      have hN : ((G.deleteEdges {s(a, v), s(a, c)}) ⊔ fromEdgeSet {s(v, c)}).neighborFinset v =
          insert c ((G.neighborFinset v).erase a) := by
        ext w
        simp only [mem_neighborFinset, toggle_adj, Finset.mem_insert, Finset.mem_erase, Sym2.eq_iff]
        aesop
      have ha : a ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).2 hab.symm
      have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.2 ⟨a, ha⟩
      rw [hN, Finset.card_insert_of_notMem (by simp [Finset.mem_erase, mem_neighborFinset, hnbc]),
        Finset.card_erase_of_mem ha]
      omega
    · by_cases hvc : v = c
      · subst hvc
        have hN : ((G.deleteEdges {s(a, b), s(a, v)}) ⊔ fromEdgeSet {s(b, v)}).neighborFinset v =
            insert b ((G.neighborFinset v).erase a) := by
          ext w
          simp only [mem_neighborFinset, toggle_adj, Finset.mem_insert, Finset.mem_erase, Sym2.eq_iff]
          aesop
        have ha : a ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).2 hac.symm
        have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.2 ⟨a, ha⟩
        rw [hN, Finset.card_insert_of_notMem (by simp [Finset.mem_erase, mem_neighborFinset,
            show ¬ G.Adj v b from fun h => hnbc h.symm]), Finset.card_erase_of_mem ha]
        omega
      · have hN : ((G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}).neighborFinset v =
            G.neighborFinset v := by
          ext w
          simp only [mem_neighborFinset, toggle_adj, Sym2.eq_iff]
          aesop
        rw [hN]

private lemma Toggle.exists_odd_degree {G G' : SimpleGraph V} (hT : Toggle G G') :
    (∃ v, Odd (G.degree v)) → ∃ v, Odd (G'.degree v) := by
  rintro ⟨v, hv⟩
  exact ⟨v, by rwa [Nat.odd_iff, hT.degree_parity v, ← Nat.odd_iff]⟩

omit [DecidableEq V] in
/-- A toggle removes exactly one edge. -/
private lemma Toggle.edgeFinset_card {G G' : SimpleGraph V} (hT : Toggle G G') :
    G'.edgeFinset.card + 1 = G.edgeFinset.card := by
  obtain ⟨a, b, c, hbc, hab, hac, hnbc, rfl⟩ := hT
  have h12 : s(a, b) ≠ s(a, c) := by simp [hbc, G.ne_of_adj hac]
  have hsub : ({s(a, b), s(a, c)} : Set (Sym2 V)) ⊆ G.edgeSet :=
    Set.pair_subset ((mem_edgeSet _).2 hab) ((mem_edgeSet _).2 hac)
  have hedge : ((G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}).edgeSet =
      (G.edgeSet \ {s(a, b), s(a, c)}) ∪ {s(b, c)} := by
    rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by simp [Sym2.diagSet, Sym2.mk_isDiag_iff, hbc]⟩
  have conv : ∀ H : SimpleGraph V, H.edgeFinset.card = H.edgeSet.ncard := fun H =>
    (Set.ncard_eq_toFinset_card' H.edgeSet).symm
  rw [conv, conv, hedge]
  rw [Set.ncard_union_eq (by
      rw [Set.disjoint_singleton_right]
      rintro ⟨h1, _⟩
      exact hnbc ((mem_edgeSet _).1 h1)),
    Set.ncard_singleton, Set.ncard_sdiff hsub, Set.ncard_pair h12]
  have hcard2 : 2 ≤ G.edgeSet.ncard := by
    have := Set.ncard_le_ncard hsub
    rwa [Set.ncard_pair h12] at this
  omega

omit [Fintype V] [DecidableEq V] in
/-- A graph obtained by a toggle is never complete: `a` and `b` are no longer friends. -/
private lemma Toggle.ne_top {G G' : SimpleGraph V} (hT : Toggle G G') : G' ≠ ⊤ := by
  obtain ⟨a, b, c, hbc, hab, hac, -, rfl⟩ := hT
  intro hG'
  have hadj : ((G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}).Adj a b := by
    rw [hG']; exact (top_adj _ _).2 (G.ne_of_adj hab)
  rw [toggle_adj] at hadj
  rcases hadj with ⟨-, h1, -⟩ | ⟨h1, -⟩
  · exact h1 rfl
  · rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact G.ne_of_adj hab h1
    · exact G.ne_of_adj hac h1

omit [Fintype V] in
/-- If `a` and `c` remain reachable after deleting `ab` and `ac`, then toggling `(a, b, c)`
preserves connectedness. -/
private lemma connected_toggle {G : SimpleGraph V} {a b c : V} (hbc : b ≠ c)
    (hconn : G.Connected)
    (hr : (G.deleteEdges {s(a, b), s(a, c)}).Reachable a c) :
    ((G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}).Connected := by
  let H := (G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}
  have hr' : H.Reachable a c := hr.mono le_sup_left
  have hbc' : H.Adj b c :=
    (sup_adj _ _ _ _).2 (Or.inr ((fromEdgeSet_adj _).2 ⟨Set.mem_singleton _, hbc⟩))
  have hab' : H.Reachable a b := hr'.trans hbc'.reachable.symm
  have hlift : ∀ x y : V, G.Adj x y → H.Reachable x y := fun x y hxy => by
    by_cases h1 : s(x, y) = s(a, b)
    · rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab'; exact hab'.symm]
    · by_cases h2 : s(x, y) = s(a, c)
      · rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hr'; exact hr'.symm]
      · exact ((sup_adj _ _ _ _).2 (Or.inl (deleteEdges_adj.2
          ⟨hxy, by simp [h1, h2]⟩))).reachable
  have hwalk : ∀ {u w : V}, G.Walk u w → H.Reachable u w := by
    intro u w p
    induction p with
    | nil => exact .refl _
    | cons hxy _ ih => exact (hlift _ _ hxy).trans ih
  exact (connected_iff_exists_forall_reachable _).2 ⟨a, fun w => let ⟨p⟩ := hconn.preconnected a w; hwalk p⟩

omit [Fintype V] [DecidableEq V] in
/-- A walk from outside `S` to inside `S` crosses the boundary of `S`. -/
private lemma exists_adj_crossing {G : SimpleGraph V} (S : Set V) {u v : V} (p : G.Walk u v) :
    u ∉ S → v ∈ S → ∃ b a : V, b ∉ S ∧ a ∈ S ∧ G.Adj b a := by
  induction p with
  | nil => intro hu hv; exact absurd hv hu
  | @cons u' w' _ hxy _ ih =>
    intro hu hv
    by_cases hw : w' ∈ S
    · exact ⟨u', w', hu, hw, hxy⟩
    · exact ih hw hv

omit [Fintype V] in
/-- A cycle of length equal to the girth is chordless. -/
private lemma IsCycle.mem_edges_of_adj {G : SimpleGraph V} {v : V} {C : G.Walk v v}
    (hC : C.IsCycle) (hg : G.girth = C.length) {x y : V}
    (hx : x ∈ C.support) (hy : y ∈ C.support) (hxy : G.Adj x y) :
    s(x, y) ∈ C.edges := by
  by_contra hcontra
  have hxy' : x ≠ y := G.ne_of_adj hxy
  have hγ : (C.rotate x hx).IsCycle := hC.rotate hx
  have hy₁ : y ∈ (C.rotate x hx).support := by rwa [Walk.mem_support_rotate_iff]
  set q := (C.rotate x hx).takeUntil y hy₁
  set r := (C.rotate x hx).dropUntil y hy₁
  have hspec := (C.rotate x hx).take_spec hy₁
  have hlen : q.length + r.length = C.length := by
    have := congr_arg Walk.length hspec
    rwa [Walk.length_append, Walk.length_rotate] at this
  have hq_edges : ∀ e ∈ q.edges, e ∈ C.edges := fun e he => by
    have h2 := congr_arg Walk.edges hspec
    rw [Walk.edges_append] at h2
    exact (C.rotate_edges x hx).perm.mem_iff.1 (h2 ▸ List.mem_append_left _ he)
  have hr_edges : ∀ e ∈ r.edges, e ∈ C.edges := fun e he => by
    have h2 := congr_arg Walk.edges hspec
    rw [Walk.edges_append] at h2
    exact (C.rotate_edges x hx).perm.mem_iff.1 (h2 ▸ List.mem_append_right _ he)
  have hlen1 : ∀ {u w : V} (p : G.Walk u w), u ≠ w → p.length = 1 → s(u, w) ∈ p.edges := by
    intro u w p huw hl
    have hnnil : ¬ p.Nil := Walk.not_nil_of_ne huw
    have ht0 : p.tail.length = 0 := by have := Walk.length_tail_add_one hnnil; omega
    have hsnd : p.snd = w := Walk.exists_length_eq_zero_iff.1 ⟨p.tail, ht0⟩
    have h := p.mk_start_snd_mem_edges hnnil
    rwa [hsnd] at h
  have hq2 : 2 ≤ q.length := by
    by_contra hlt
    have hqne : q.length ≠ 0 := fun hz => Walk.not_nil_of_ne hxy' (Walk.length_eq_zero_iff.1 hz)
    exact hcontra (hq_edges _ (hlen1 q hxy' (by omega)))
  have hr2 : 2 ≤ r.length := by
    by_contra hlt
    have hrne : r.length ≠ 0 := fun hz => Walk.not_nil_of_ne hxy'.symm (Walk.length_eq_zero_iff.1 hz)
    exact hcontra (hr_edges _ (Sym2.eq_swap ▸ hlen1 r hxy'.symm (by omega)))
  have hnew : (Walk.cons hxy.symm q).IsCycle :=
    (Walk.cons_isCycle_iff _ _).2 ⟨hγ.isPath_takeUntil hy₁, fun hm => hcontra (hq_edges _ (Sym2.eq_swap ▸ hm))⟩
  have hle := hnew.girth_le_length
  rw [Walk.length_cons, hg] at hle
  omega

/-- **Phase 1 step**: a connected graph that is not a tree, has a vertex of odd degree,
and is not complete admits a toggle preserving connectedness. -/
private lemma exists_toggle_connected (G : SimpleGraph V) (hconn : G.Connected) (htree : ¬ G.IsTree)
    (hodd : ∃ v, Odd (G.degree v)) (hne : G ≠ ⊤) :
    ∃ G', Toggle G G' ∧ G'.Connected := by
  by_cases htri : ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
  · -- Case 1: `G` has a triangle, so take a maximal clique `K` of size `≥ 3`.
    obtain ⟨x, y, z, hxy, hyz, hzx⟩ := htri
    have hcl3 : G.IsClique ({x, y, z} : Finset V) := by
      rw [SimpleGraph.isClique_iff]
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption | exact ‹G.Adj _ _›.symm
    have hcard3 : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hxy, (G.ne_of_adj hzx).symm]),
        Finset.card_pair (G.ne_of_adj hyz)]
    obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image
      (Finset.univ.filter fun K : Finset V => G.IsClique (K : Set V)) Finset.card
      ⟨{x, y, z}, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcl3⟩⟩
    have hK : G.IsClique (K : Set V) := (Finset.mem_filter.1 hK_mem).2
    have hK3 : 3 ≤ K.card := hcard3 ▸ hK_max _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcl3⟩)
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ K := by
      by_contra hall; push Not at hall
      apply hne
      rw [← SimpleGraph.isClique_univ, ← Finset.coe_univ, ← Finset.eq_univ_of_forall hall]
      exact hK
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (by omega : 0 < K.card)
    obtain ⟨p⟩ := hconn.preconnected z₀ k₀
    obtain ⟨b, a, hb, ha, hba⟩ := exists_adj_crossing (K : Set V) p hz₀ hk₀
    obtain ⟨c, hcK, hnbc⟩ : ∃ c ∈ K, ¬ G.Adj b c := by
      by_contra hall; push Not at hall
      have hcl : G.IsClique ((insert b K : Finset V) : Set V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        exact ⟨hK, fun c hc _ => hall c hc⟩
      have hle := hK_max (insert b K) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcl⟩)
      rw [Finset.card_insert_of_notMem hb] at hle
      omega
    have hac' : a ≠ c := fun h => hnbc (h ▸ hba)
    obtain ⟨d, hdK, hda, hdc⟩ : ∃ d ∈ K, d ≠ a ∧ d ≠ c := by
      by_contra hall; push Not at hall
      have hsub : K ⊆ {a, c} := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hda : w = a
        · exact Or.inl hda
        · exact Or.inr (hall w hw hda)
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      omega
    have hbc : b ≠ c := fun h => hb (h ▸ hcK)
    have hdb : d ≠ b := fun h => hb (h ▸ hdK)
    refine ⟨_, ⟨a, b, c, hbc, hba.symm, hK ha hcK hac', hnbc, rfl⟩, connected_toggle hbc hconn ?_⟩
    have e1 : (G.deleteEdges {s(a, b), s(a, c)}).Adj a d := deleteEdges_adj.2
      ⟨hK ha hdK hda.symm, by simp [hdb, hdc, G.ne_of_adj hba.symm, hac']⟩
    have e2 : (G.deleteEdges {s(a, b), s(a, c)}).Adj d c := deleteEdges_adj.2
      ⟨hK hdK hcK hdc, by simp [hda, hdb, hdc]⟩
    exact ⟨Walk.cons e1 (Walk.cons e2 Walk.nil)⟩
  · -- Case 2: `G` is triangle-free; take a girth-realizing cycle `C`.
    push Not at htri
    have hacyc : ¬ G.IsAcyclic := fun hA => htree ⟨hconn, hA⟩
    obtain ⟨v₀, C, hC, hg⟩ := SimpleGraph.exists_girth_eq_length.2 hacyc
    -- `C` cannot span all vertices, because every vertex of a spanning chordless cycle has degree 2.
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ C.support := by
      by_contra hall; push Not at hall
      obtain ⟨z, hz⟩ := hodd
      have hγ := hC.rotate (hall z)
      have hnnil := hγ.not_nil
      have hpn : ¬ (C.rotate z (hall z)).tail.Nil :=
        Walk.not_nil_of_isCycle_cons ((Walk.cons_tail_eq _ hnnil).symm ▸ hγ)
      have hp : (C.rotate z (hall z)).penultimate = (C.rotate z (hall z)).tail.penultimate := by
        conv_lhs => rw [← Walk.cons_tail_eq _ hnnil]
        exact Walk.penultimate_cons_of_not_nil _ _ hpn
      have hN : G.neighborFinset z = {(C.rotate z (hall z)).snd, (C.rotate z (hall z)).penultimate} := by
        ext w
        rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hw
          have hmem : s(z, w) ∈ (C.rotate z (hall z)).edges :=
            (C.rotate_edges z (hall z)).perm.mem_iff.2 (IsCycle.mem_edges_of_adj hC hg (hall z) (hall w) hw)
          have hedges : (C.rotate z (hall z)).edges =
              s(z, (C.rotate z (hall z)).snd) :: (C.rotate z (hall z)).tail.edges := by
            conv_lhs => rw [← Walk.cons_tail_eq _ hnnil]; rw [Walk.edges_cons]
          rw [hedges, List.mem_cons] at hmem
          rcases hmem with h1 | h1
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨-, rfl⟩ | ⟨h2, -⟩
            · exact Or.inl rfl
            · exact absurd h2 (G.ne_of_adj (Walk.adj_snd hnnil))
          · exact Or.inr (hp ▸ hγ.isPath_tail.eq_penultimate_of_mem_edges h1)
        · rintro (rfl | rfl)
          · exact Walk.adj_snd hnnil
          · exact (Walk.adj_penultimate hnnil).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hN, Finset.card_pair hγ.snd_ne_penultimate] at hz
      exact (by decide : ¬ Odd 2) hz
    obtain ⟨p⟩ := hconn.preconnected z₀ v₀
    obtain ⟨b, a, hb, ha, hba⟩ :=
      exists_adj_crossing {x | x ∈ C.support} p hz₀ (Walk.start_mem_support _)
    have hγ : (C.rotate a ha).IsCycle := hC.rotate ha
    have hnnil : ¬ (C.rotate a ha).Nil := hγ.not_nil
    set c := (C.rotate a ha).snd
    have hac : G.Adj a c := Walk.adj_snd hnnil
    have hnbc : ¬ G.Adj b c := fun hbc' => htri a b c hba.symm hbc' hac.symm
    have hc_mem : c ∈ C.support :=
      C.snd_mem_support_of_mem_edges ((C.rotate_edges a ha).perm.mem_iff.1 ((C.rotate a ha).mk_start_snd_mem_edges hnnil))
    have hbc : b ≠ c := fun h => hb (h ▸ hc_mem)
    refine ⟨_, ⟨a, b, c, hbc, hba.symm, hac, hnbc, rfl⟩, connected_toggle hbc hconn ?_⟩
    -- The rest of the cycle (`γ.tail.reverse`) connects `a` and `c` while avoiding `ab` and `ac`.
    obtain ⟨_, hnot_ac⟩ := (Walk.cons_isCycle_iff _ _).1 ((Walk.cons_tail_eq _ hnnil).symm ▸ hγ)
    have havoid : ∀ e ∈ (C.rotate a ha).tail.reverse.edges, e ∉ ({s(a, b), s(a, c)} : Set (Sym2 V)) := by
      intro e he
      rw [Walk.edges_reverse, List.mem_reverse] at he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ne_of_mem_of_not_mem he hnot_ac⟩
      rintro rfl
      have heC : s(a, b) ∈ C.edges := (C.rotate_edges a ha).perm.mem_iff.1 (by
        rw [← Walk.cons_tail_eq _ hnnil, Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
      exact hb (C.snd_mem_support_of_mem_edges heC)
    exact ⟨(C.rotate a ha).tail.reverse.toDeleteEdges {s(a, b), s(a, c)} havoid⟩

/-- **Phase 1**: any connected graph with a vertex of odd degree that is not complete
can be toggled to a tree. -/
private lemma exists_isTree_of_connected (G : SimpleGraph V) (hconn : G.Connected)
    (hodd : ∃ v, Odd (G.degree v)) (hne : G ≠ ⊤) :
    ∃ G', Relation.ReflTransGen Toggle G G' ∧ G'.IsTree := by
  have aux : ∀ n : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card ≤ n → G.Connected →
      (∃ v, Odd (G.degree v)) → G ≠ ⊤ →
      ∃ G', Relation.ReflTransGen Toggle G G' ∧ G'.IsTree := by
    intro n
    induction n with
    | zero =>
      intro G hcard _ ⟨v, hv⟩ _
      have h0 : G.degree v = 0 := by have := G.degree_le_card_edgeFinset (v := v); omega
      exact absurd (h0 ▸ hv) (by decide)
    | succ n ih =>
      intro G hcard hconn hodd hne
      by_cases htree : G.IsTree
      · exact ⟨G, .refl, htree⟩
      · obtain ⟨G', hT, hconn'⟩ := exists_toggle_connected G hconn htree hodd hne
        obtain ⟨G'', hseq, htree''⟩ := ih G' (by have := hT.edgeFinset_card; omega)
          hconn' (hT.exists_odd_degree hodd) hT.ne_top
        exact ⟨G'', .head hT hseq, htree''⟩
  exact aux _ G le_rfl hconn hodd hne

omit [DecidableEq V] in
/-- **Phase 2**: any forest can be toggled to a graph in which every vertex has degree at most `1`.
At each step, take a longest path starting from a vertex of degree `≥ 2`: its endpoint `b` is a
leaf adjacent to a vertex `a` of degree `≥ 2`. Toggling `(a, b, c)` moves the leaf `b` onto `c`,
so `b` still has degree `1` and cannot lie on any cycle, keeping the graph acyclic. -/
private lemma exists_matching_of_isAcyclic (G : SimpleGraph V) (hacyc : G.IsAcyclic) :
    ∃ G', Relation.ReflTransGen Toggle G G' ∧ ∀ v, G'.degree v ≤ 1 := by
  have aux : ∀ n : ℕ, ∀ G : SimpleGraph V, G.edgeFinset.card ≤ n → G.IsAcyclic →
      ∃ G', Relation.ReflTransGen Toggle G G' ∧ ∀ v, G'.degree v ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro G hcard _
      exact ⟨G, .refl, fun v => by have := G.degree_le_card_edgeFinset (v := v); omega⟩
    | succ n ih =>
      intro G hcard hacyc
      by_cases hmax : ∀ v, G.degree v ≤ 1
      · exact ⟨G, .refl, hmax⟩
      · push Not at hmax
        obtain ⟨v, hv⟩ := hmax
        -- Pick a longest path starting at `v`.
        let lens := (Finset.range (Fintype.card V + 1)).filter fun m =>
          ∃ (b : V) (p : G.Walk v b), p.IsPath ∧ p.length = m
        have hne_lens : lens.Nonempty := ⟨0, Finset.mem_filter.2
          ⟨Finset.mem_range.2 (Nat.succ_pos _), v, Walk.nil, Walk.IsPath.nil, rfl⟩⟩
        obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image lens id hne_lens
        obtain ⟨b, p, hp, hlen⟩ := (Finset.mem_filter.1 hm_mem).2
        have hm1 : 1 ≤ m := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv
          obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (G.neighborFinset v).card)
          have hvw : G.Adj v w := (mem_neighborFinset _ _ _).1 hw
          have h1_path : (Walk.cons hvw Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hvw])
          have h1_lt : 1 < Fintype.card V + 1 := by have := h1_path.length_lt; simp at this; omega
          exact hm_max 1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1_lt, w, _, h1_path, rfl⟩)
        have hnnil : ¬ p.Nil := fun hn => by have := Walk.length_eq_zero_iff.2 hn; omega
        set a := p.penultimate
        have hab : G.Adj a b := Walk.adj_penultimate hnnil
        -- `a` is the unique neighbor of `b` in `G`.
        have hleaf : ∀ w, G.Adj b w → w = a := by
          intro w hbw
          by_contra hwa
          by_cases hw : w ∈ p.support
          · have hdrop := hp.dropUntil hw
            have hcycle : (Walk.cons hbw (p.dropUntil w hw)).IsCycle := by
              rw [Walk.cons_isCycle_iff]
              refine ⟨hdrop, fun hmem => ?_⟩
              have heq := hdrop.eq_penultimate_of_mem_edges hmem
              have hdrop_nnil : ¬ (p.dropUntil w hw).Nil := Walk.not_nil_of_ne (G.ne_of_adj hbw).symm
              have hpen : (p.dropUntil w hw).penultimate = a := by
                have haux : ∀ {u₁ u₂ u₃ : V} (q₁ : G.Walk u₁ u₂) (q₂ : G.Walk u₂ u₃),
                    ¬ q₂.Nil → (q₁.append q₂).penultimate = q₂.penultimate := by
                  intro u₁ u₂ u₃ q₁ q₂ hq₂
                  induction q₁ with
                  | nil => rfl
                  | cons _ q₁ ih =>
                    rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ (by simp [hq₂]), ih q₂ hq₂]
                have hspec := p.take_spec hw
                rw [← haux _ _ hdrop_nnil, hspec]
              exact hwa (heq.trans hpen)
            exact hacyc _ hcycle
          · have hp' : (p.concat hbw).IsPath := hp.concat hw hbw
            have hlt' : m + 1 < Fintype.card V + 1 := by
              have := hp'.length_lt; rw [Walk.length_concat, hlen] at this; omega
            have hle := hm_max (m + 1) (Finset.mem_filter.2
              ⟨Finset.mem_range.2 hlt', w, p.concat hbw, hp', by rw [Walk.length_concat, hlen]⟩)
            dsimp only [id] at hle
            omega
        -- `a` has another neighbor `c ≠ b`.
        obtain ⟨c, hac, hcb⟩ : ∃ c, G.Adj a c ∧ c ≠ b := by
          by_cases hm2 : m = 1
          · have hav : a = v := by
              cases p with
              | nil => exact absurd Walk.Nil.nil hnnil
              | cons _ p' =>
                cases p' with
                | nil => rfl
                | cons _ _ => simp at hlen; omega
            have h1 : 1 < (G.neighborFinset a).card := by rw [hav, SimpleGraph.card_neighborFinset_eq_degree]; omega
            obtain ⟨c₁, c₂, hc₁, hc₂, hc12⟩ := Finset.one_lt_card_iff.1 h1
            by_cases h1b : c₁ = b
            · exact ⟨c₂, (mem_neighborFinset _ _ _).1 hc₂, fun h => hc12 (h1b.trans h.symm)⟩
            · exact ⟨c₁, (mem_neighborFinset _ _ _).1 hc₁, h1b⟩
          · have hrev_nnil : ¬ p.reverse.Nil := fun hn => hnnil (by simpa using hn)
            have hrev_tail_nnil : ¬ p.reverse.tail.Nil := fun hn => by
              have h1 := Walk.length_tail_add_one hrev_nnil
              have h2 := Walk.length_eq_zero_iff.2 hn
              rw [Walk.length_reverse, hlen] at h1
              omega
            have ha_eq : p.reverse.snd = a := by rw [Walk.snd_reverse]
            have hc_mem : p.reverse.tail.snd ∈ p.reverse.tail.support :=
              p.reverse.tail.snd_mem_support_of_mem_edges (p.reverse.tail.mk_start_snd_mem_edges hrev_tail_nnil)
            have hcb' : p.reverse.tail.snd ≠ b := by
              have hnodup : p.reverse.support.Nodup := hp.reverse.support_nodup
              rw [← Walk.cons_tail_eq p.reverse hrev_nnil, Walk.support_cons, List.nodup_cons] at hnodup
              exact ne_of_mem_of_not_mem hc_mem hnodup.1
            exact ⟨p.reverse.tail.snd, ha_eq ▸ Walk.adj_snd hrev_tail_nnil, hcb'⟩
        have hbc : b ≠ c := hcb.symm
        have hnbc : ¬ G.Adj b c := fun h => G.ne_of_adj hac (hleaf c h).symm
        let G' := (G.deleteEdges {s(a, b), s(a, c)}) ⊔ fromEdgeSet {s(b, c)}
        have hT : Toggle G G' := ⟨a, b, c, hbc, hab, hac, hnbc, rfl⟩
        -- In `G'`, `b` still has unique neighbor `c`, so no cycle in `G'` uses `s(b, c)`.
        have hleaf' : ∀ w, G'.Adj b w → w = c := by
          intro w hw
          rw [toggle_adj] at hw
          rcases hw with ⟨hadj, h1, -⟩ | ⟨h1, -⟩
          · exact absurd (hleaf w hadj) fun h => h1 (h ▸ Sym2.eq_swap)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨-, rfl⟩ | ⟨h2, -⟩
            · rfl
            · exact absurd h2 hbc
        have hacyc' : G'.IsAcyclic := by
          intro u γ hγ
          have hnot_bc : s(b, c) ∉ γ.edges := fun hmem => by
            have hb_mem : b ∈ γ.support := γ.fst_mem_support_of_mem_edges hmem
            have hγ' := hγ.rotate hb_mem
            have hnn := hγ'.not_nil
            have h1 := hleaf' _ (Walk.adj_snd hnn)
            have h2 := hleaf' _ (Walk.adj_penultimate hnn).symm
            exact hγ'.snd_ne_penultimate (h1.trans h2.symm)
          have hsub : ∀ e ∈ γ.edges, e ∈ G.edgeSet := fun e he => by
            have h1 := γ.edges_subset_edgeSet he
            rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet] at h1
            rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact h1
            · exact absurd (Set.mem_singleton_iff.1 h1 ▸ he) hnot_bc
          exact hacyc _ ((Walk.isCycle_transfer hsub).2 hγ)
        obtain ⟨G'', hseq, hmatch⟩ := ih G' (by have := hT.edgeFinset_card; omega) hacyc'
        exact ⟨G'', .head hT hseq, hmatch⟩
  exact aux _ G le_rfl hacyc

snip end

problem imo2019_p3 (G : SimpleGraph (Fin 2019))
    (h1009 : (Finset.univ.filter (fun v => G.degree v = 1009)).card = 1010)
    (h1010 : (Finset.univ.filter (fun v => G.degree v = 1010)).card = 1009) :
    ∃ G' : SimpleGraph (Fin 2019), Relation.ReflTransGen Toggle G G' ∧
      ∀ v, G'.degree v ≤ 1 := by
  have hdeg : ∀ v : Fin 2019, G.degree v = 1009 ∨ G.degree v = 1010 := by
    intro v
    have hdisj : Disjoint (Finset.univ.filter (fun v => G.degree v = 1009))
        (Finset.univ.filter (fun v => G.degree v = 1010)) :=
      Finset.disjoint_left.2 fun x hx hy => by
        simp only [Finset.mem_filter] at hx hy; omega
    have hunion : Finset.univ.filter (fun v => G.degree v = 1009) ∪
        Finset.univ.filter (fun v => G.degree v = 1010) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, h1009, h1010, Fintype.card_fin])
    have hv : v ∈ Finset.univ.filter (fun v => G.degree v = 1009) ∪
        Finset.univ.filter (fun v => G.degree v = 1010) := by rw [hunion]; exact Finset.mem_univ v
    simpa [Finset.mem_union, Finset.mem_filter] using hv
  obtain ⟨z, hz⟩ : ∃ z, G.degree z = 1009 := by
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun v => G.degree v = 1009)).card)
    exact ⟨z, (Finset.mem_filter.1 hz).2⟩
  have hodd : ∃ z, Odd (G.degree z) := ⟨z, hz ▸ ⟨504, rfl⟩⟩
  have hnetop : G ≠ ⊤ := by
    intro htop
    have hN : (⊤ : SimpleGraph (Fin 2019)).neighborFinset z = Finset.univ.erase z := by
      ext w; simp [mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase, ne_comm]
    have h2018 : G.degree z = 2018 := by
      rw [htop, ← SimpleGraph.card_neighborFinset_eq_degree, hN,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    omega
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨0⟩⟩
    by_cases huv : u = v
    · exact huv ▸ .refl _
    · by_cases hadj : G.Adj u v
      · exact hadj.reachable
      · have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
          intro x hx
          simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
          rcases hx with h | h
          · exact ⟨fun hxv => hadj (hxv ▸ h), (G.ne_of_adj h).symm⟩
          · exact ⟨(G.ne_of_adj h).symm, fun hxu => hadj (hxu ▸ h.symm)⟩
        have hcard : ((Finset.univ.erase u).erase v).card = 2017 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm huv, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        have hcu := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        have hu : 1009 ≤ (G.neighborFinset u).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; rcases hdeg u with h | h <;> omega
        have hv : 1009 ≤ (G.neighborFinset v).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; rcases hdeg v with h | h <;> omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card)
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
        exact ⟨Walk.cons hw.1 (Walk.cons hw.2.symm Walk.nil)⟩
  obtain ⟨T, hGT, hTtree⟩ := exists_isTree_of_connected G hconn hodd hnetop
  obtain ⟨M, hTM, hM⟩ := exists_matching_of_isAcyclic T hTtree.isAcyclic
  exact ⟨M, hGT.trans hTM, hM⟩

end Imo2019P3
