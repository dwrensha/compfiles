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
# International Mathematical Olympiad 1993, Problem 6

There are n > 1 lamps L₀, L₁, ..., Lₙ₋₁ in a circle. We use L_{n+k} to mean L_k.
A lamp is at all times either on or off. Initially they are all on.
Perform steps s₀, s₁, ... as follows: at step sᵢ, if L_{i-1} is lit, then switch Lᵢ
from on to off or vice versa, otherwise do nothing. Show that:

(a) There is a positive integer M(n) such that after M(n) steps all the lamps are
    on again;
(b) If n = 2ᵏ, then we can take M(n) = n² - 1.
(c) If n = 2ᵏ + 1, then we can take M(n) = n² - n + 1.
-/

namespace Imo1993P6

open scoped Fin.NatCast

/-- The state of the system: the on/off states of the lamps (`true` = on), together
with the position of the lamp that may be switched at the next step. Positions are
taken modulo `n`, i.e. in `Fin n`. -/
abbrev State (n : ℕ) := (Fin n → Bool) × Fin n

/-- One step of the process, performed at the current position `s.2`: if lamp
`s.2 - 1` is on then lamp `s.2` is switched, otherwise nothing happens to the lamps;
in any case the position advances by one (modulo `n`). -/
def step {n : ℕ} [NeZero n] (s : State n) : State n :=
  (Function.update s.1 s.2 (if s.1 (s.2 - 1) then !s.1 s.2 else s.1 s.2), s.2 + 1)

/-- The initial state: all lamps on, and the next step happens at lamp `0`. -/
abbrev initial (n : ℕ) [NeZero n] : State n := (fun _ => true, 0)

/-- The lamp states after `t` steps of the process. -/
abbrev lampsAfter (n : ℕ) [NeZero n] (t : ℕ) : Fin n → Bool :=
  (step^[t] (initial n)).1

snip begin

/-!
### Conceptual overview

For part (a), `step` is an injective (hence bijective) self-map of the finite state
space `State n`, so it has finite positive order as a permutation and returns to
`initial n`.

For parts (b) and (c), we unroll the circular process into a single 1D Boolean
sequence `seq n : ℕ → Bool` defined by `seq n m = true` for `m < n` and the
GF(2)-linear recurrence
  `seq n (m + n) = seq n m ^^ seq n (m + (n - 1))`.
After `t` steps, the `n` lamps are precisely the sliding window
`seq n t, seq n (t + 1), ..., seq n (t + n - 1)`. In particular, whenever `seq n`
is periodic with period `M`, all lamps are on after `M` steps.

Rewriting the recurrence as `seq n (m + n) ^^ seq n (m + (n - 1)) = seq n m`,
repeated doubling in characteristic 2 (Frobenius) yields
  `seq n (m + 2 ^ k * n) ^^ seq n (m + 2 ^ k * (n - 1)) = seq n m`
for every `k`. Combining this with one more application of the recurrence gives
period `n ^ 2 - 1` when `n = 2 ^ k`, and period `n ^ 2 - n + 1` when `n = 2 ^ k + 1`.
-/

/-- The step map is injective for `1 < n`: the new position identifies which lamp was
just updated, and its predecessor (a distinct lamp) determines whether it was toggled. -/
lemma step_injective {n : ℕ} [NeZero n] (hn : 1 < n) :
    Function.Injective (step (n := n)) := by
  rintro ⟨L, p⟩ ⟨M, q⟩ h
  simp only [step, Prod.mk.injEq, add_right_cancel_iff] at h
  obtain ⟨hLM, rfl⟩ := h
  have hne : p - 1 ≠ p := by
    intro hc
    have h1 : (1 : Fin n) = 0 := by simpa [sub_eq_self] using hc
    have := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt hn] at this
  have hprev : L (p - 1) = M (p - 1) := by
    simpa [Function.update_of_ne hne] using congrFun hLM (p - 1)
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i = p
  · subst hi
    have hp := congrFun hLM i
    simp only [Function.update_self, hprev] at hp
    by_cases h : M (i - 1) = true <;> simp_all
  · simpa [Function.update_of_ne hi] using congrFun hLM i

/-- After `t` steps, the current position is `t` modulo `n`. -/
lemma pos_after (n : ℕ) [NeZero n] (t : ℕ) :
    (step^[t] (initial n)).2 = ((t : ℕ) : Fin n) := by
  induction t with
  | zero => simp
  | succ t ih => simp [Function.iterate_succ_apply', step, ih]

/-- Lamp update rule for a single step, expressed with `xor`. -/
lemma lampsAfter_succ {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    lampsAfter n (t + 1) i =
      if i = (t : Fin n) then
        xor (lampsAfter n t (t : Fin n)) (lampsAfter n t ((t : Fin n) - 1))
      else lampsAfter n t i := by
  simp only [lampsAfter, Function.iterate_succ_apply', step, pos_after]
  by_cases h : i = (t : Fin n)
  · subst h
    rw [Function.update_self, ite_eq_left rfl]
    cases (step^[t] (initial n)).1 (t : Fin n) <;>
      cases (step^[t] (initial n)).1 ((t : Fin n) - 1) <;> rfl
  · rw [Function.update_of_ne h, ite_eq_right h]

/-- The unrolled 1D Boolean sequence recording every lamp value produced by the process. -/
def seq (n : ℕ) [NeZero n] : ℕ → Bool
  | m =>
    if m < n then true
    else xor (seq n (m - n)) (seq n (m - 1))
termination_by m => m
decreasing_by
  · have := NeZero.pos n; omega
  · have := NeZero.pos n; omega

lemma seq_lt {n : ℕ} [NeZero n] {m : ℕ} (hm : m < n) : seq n m = true := by
  rw [seq, ite_eq_left hm]

lemma seq_rec {n : ℕ} [NeZero n] (m : ℕ) :
    seq n (m + n) = xor (seq n m) (seq n (m + (n - 1))) := by
  have hn := NeZero.pos n
  rw [seq, ite_eq_right (by omega)]
  have h1 : m + n - n = m := by omega
  have h2 : m + n - 1 = m + (n - 1) := by omega
  rw [h1, h2]

lemma seq_xor {n : ℕ} [NeZero n] (m : ℕ) :
    xor (seq n (m + n)) (seq n (m + (n - 1))) = seq n m := by
  rw [seq_rec]
  cases seq n m <;> cases seq n (m + (n - 1)) <;> rfl

lemma seq_xor' {n : ℕ} [NeZero n] (m : ℕ) :
    xor (seq n (m + n)) (seq n m) = seq n (m + (n - 1)) := by
  rw [seq_rec]
  cases seq n m <;> cases seq n (m + (n - 1)) <;> rfl

/-- After `t` steps, the `n` lamps form the sliding window `seq n (t + j)` for `0 ≤ j < n`. -/
lemma lampsAfter_eq_seq {n : ℕ} [NeZero n] (t : ℕ) (j : Fin n) :
    lampsAfter n t ((t + j.val : ℕ) : Fin n) = seq n (t + j.val) := by
  induction t generalizing j with
  | zero =>
    simpa [lampsAfter] using (seq_lt j.isLt).symm
  | succ t ih =>
    rw [lampsAfter_succ]
    by_cases hj : j.val + 1 < n
    · have hne : ((t + 1 + j.val : ℕ) : Fin n) ≠ (t : Fin n) := by
        intro hc
        have h0 : (((j.val + 1 : ℕ) : Fin n)) = 0 := by
          have : (t : Fin n) + ((j.val + 1 : ℕ) : Fin n) = (t : Fin n) + 0 := by
            simpa [Nat.cast_add, add_assoc, add_comm 1] using hc
          exact add_left_cancel this
        have hv := congrArg Fin.val h0
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hj, Fin.val_zero] at hv
        omega
      rw [ite_eq_right hne]
      have hidx : t + 1 + j.val = t + (j.val + 1) := by omega
      rw [hidx]
      exact ih ⟨j.val + 1, hj⟩
    · have hj_eq : j.val = n - 1 := by have := j.isLt; omega
      have htn : t + 1 + j.val = t + n := by have := NeZero.pos n; omega
      have hcast : ((t + n : ℕ) : Fin n) = (t : Fin n) := by
        simp [Nat.cast_add]
      have hpred : (t : Fin n) - 1 = ((t + (n - 1) : ℕ) : Fin n) := by
        symm
        rw [eq_sub_iff_add_eq]
        have hn := NeZero.pos n
        have : t + (n - 1) + 1 = t + n := by omega
        rw [← Nat.cast_add_one, this, hcast]
      rw [htn, hcast, ite_eq_left rfl]
      have h0 := ih ⟨0, NeZero.pos n⟩
      have hlast := ih ⟨n - 1, by have := NeZero.pos n; omega⟩
      simp only [Nat.add_zero] at h0
      dsimp only at hlast
      rw [← hpred] at hlast
      rw [h0, hlast, ← seq_rec]

/-- If `seq n` is periodic with period `M`, then all lamps are on after `M` steps. -/
lemma all_on_of_period {n : ℕ} [NeZero n] {M : ℕ}
    (hM : ∀ m, seq n (m + M) = seq n m) :
    ∀ i : Fin n, lampsAfter n M i = true := by
  intro i
  let j : Fin n := i - (M : Fin n)
  have hij : ((M + j.val : ℕ) : Fin n) = i := by
    simp [j, Nat.cast_add]
  rw [← hij, lampsAfter_eq_seq M j, add_comm M j.val, hM, seq_lt j.isLt]

/-- Repeated doubling (Frobenius in characteristic 2) for a 2-term XOR recurrence:
if `xor (a (m + p)) (a (m + q)) = a m` for all `m`, then
`xor (a (m + 2 ^ k * p)) (a (m + 2 ^ k * q)) = a m` for all `k` and `m`. -/
lemma xor_rec_two_pow {a : ℕ → Bool} {p q : ℕ}
    (h : ∀ m, xor (a (m + p)) (a (m + q)) = a m) :
    ∀ k m, xor (a (m + 2 ^ k * p)) (a (m + 2 ^ k * q)) = a m := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro m
    have h0 := ih m
    have h1 := ih (m + 2 ^ k * p)
    have h2 := ih (m + 2 ^ k * q)
    have hp : m + 2 ^ k * p + 2 ^ k * p = m + 2 ^ (k + 1) * p := by ring
    have hq : m + 2 ^ k * q + 2 ^ k * q = m + 2 ^ (k + 1) * q := by ring
    have hmid : m + 2 ^ k * p + 2 ^ k * q = m + 2 ^ k * q + 2 ^ k * p := by ring
    rw [hp, hmid] at h1
    rw [hq] at h2
    rw [← h0, ← h1, ← h2]
    generalize a (m + 2 ^ (k + 1) * p) = x
    generalize a (m + 2 ^ k * q + 2 ^ k * p) = y
    generalize a (m + 2 ^ (k + 1) * q) = z
    cases x <;> cases y <;> cases z <;> rfl

snip end

problem imo1993_p6_a (n : ℕ) [NeZero n] (hn : 1 < n) :
    ∃ M : ℕ, 0 < M ∧ ∀ i : Fin n, lampsAfter n M i = true := by
  let σ : Equiv.Perm (State n) := Equiv.ofBijective _ (step_injective hn).bijective_of_finite
  refine ⟨orderOf σ, orderOf_pos σ, fun i => ?_⟩
  have h : step^[orderOf σ] (initial n) = initial n := by
    have h1 : (σ ^ orderOf σ) (initial n) = initial n := by rw [pow_orderOf_eq_one]; rfl
    rw [Equiv.Perm.coe_pow] at h1
    exact h1
  show (step^[orderOf σ] (initial n)).1 i = true
  rw [h]

problem imo1993_p6_b (n k : ℕ) [NeZero n] (hn : n = 2 ^ k) (hk : 0 < k) :
    ∀ i : Fin n, lampsAfter n (n ^ 2 - 1) i = true := by
  have _ := hk
  apply all_on_of_period
  intro m
  have hn1 : 1 ≤ n := NeZero.one_le
  have h := xor_rec_two_pow (seq_xor (n := n)) k m
  rw [← hn] at h
  have h1 : m + n * n = (m + n * (n - 1)) + n := by
    zify [hn1]; ring
  have h2 : (m + n * (n - 1)) + (n - 1) = m + (n ^ 2 - 1) := by
    have hsq : 1 ≤ n ^ 2 := one_le_pow₀ hn1
    zify [hn1, hsq]; ring
  rw [h1, seq_xor', h2] at h
  exact h

problem imo1993_p6_c (n k : ℕ) [NeZero n] (hn : n = 2 ^ k + 1) (hk : 0 < k) :
    ∀ i : Fin n, lampsAfter n (n ^ 2 - n + 1) i = true := by
  have _ := hk
  apply all_on_of_period
  intro m
  have h := xor_rec_two_pow (seq_xor (n := n)) k m
  have hq : n - 1 = 2 ^ k := by rw [hn]; simp
  have h1 : m + 2 ^ k * n = (m + 2 ^ k * (n - 1)) + (n - 1) := by
    rw [hq, hn]; ring
  have h2 : (m + 2 ^ k * (n - 1)) + n = m + (n ^ 2 - n + 1) := by
    have hle : n ≤ n ^ 2 := by nlinarith
    zify [hle]; rw [hq, hn]; push_cast; ring
  rw [h1, Bool.xor_comm, ← seq_rec, h2] at h
  exact h

end Imo1993P6
