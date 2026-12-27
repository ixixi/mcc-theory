module

public import MCCTheory.Reuse.Greedy

/-!
A final greedy choice over the remainder of a slot budget. Full rounds may
use fewer slots than their batch limit. The last choice still has the
guaranteed allowance `k % b`.
-/

@[expose] public section
namespace MCCTheory.Reuse

open Finset

variable {α ι R : Type*} [DecidableEq α] [Field R] [LinearOrder R]

private theorem run_size {F : Finset α → R} {b n : ℕ} {S : Finset α}
    (run : GreedyRun F b n S) : S.card ≤ n * b := by
  induction run with
  | start => simp
  | @next n X Y _ step ih =>
    obtain ⟨A, _, hA, rfl, _⟩ := step
    rw [Nat.succ_mul]
    exact (card_union_le X A).trans (Nat.add_le_add ih hA)

variable [IsStrictOrderedRing R]

/-- Adding a best fresh batch of at most `k % b` names stays within budget and
multiplies the residual gap bound by `1 - choose (k % b) r / choose k r`.
For `k % b < r`, the binomial numerator vanishes and the full-round
guarantee is unchanged. -/
theorem batch_greedy_remainder {tasks : Finset ι} {w : ι → R} {f : ι → Finset α → R}
    {k b r : ℕ} {O S T : Finset α}
    (hw : ∀ i ∈ tasks, 0 ≤ w i) (hf : ∀ i ∈ tasks, Monotone (f i))
    (hf0 : ∀ i ∈ tasks, f i ∅ = 0)
    (hr : ∀ i ∈ tasks, ∀ t, 0 < t → ∀ W : Finset α,
      W.card ≤ k → Witness (f i) t W → W.card ≤ r)
    (hrb : r ≤ b) (hbk : b ≤ k) (hOk : O.card ≤ k)
    (run : GreedyRun (weightedGain tasks w f) b (k / b) S)
    (last : GreedyStep (weightedGain tasks w f) (k % b) S T) :
    T.card ≤ k ∧
      (1 - (1 - (b.choose r : R) / k.choose r) ^ (k / b) *
        (1 - ((k % b).choose r : R) / k.choose r)) *
        weightedGain tasks w f O ≤ weightedGain tasks w f T := by
  let F := weightedGain tasks w f
  have hsize := run_size run
  constructor
  · obtain ⟨A, _, hA, rfl, _⟩ := last
    refine (card_union_le S A).trans ((Nat.add_le_add hsize hA).trans_eq ?_)
    rw [Nat.mul_comm, Nat.div_add_mod]
  · have hS : GreedySelection F k b S :=
      ⟨hsize.trans (Nat.div_mul_le_self k b), S, run, Finset.Subset.refl _⟩
    have first := batch_greedy_guarantee hw hf hf0 hr hrb hbk hOk hS
    rw [sub_mul, one_mul, sub_le_comm] at first
    have gain : (((k % b).choose r : R) / k.choose r) * (F O - F S) ≤ F T - F S := by
      rcases lt_or_ge (k % b) r with h | h
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div, zero_mul]
        obtain ⟨_, _, _, _, best⟩ := last
        simpa using best ∅ (by simp) (by simp)
      · exact greedy_step_gain hw hf hf0 hr h (Nat.mod_le k b) hOk last
    have hp : ((k % b).choose r : R) / k.choose r ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.mod_le k b)))
        (Nat.cast_nonneg _)
    rw [sub_mul, one_mul, sub_le_comm, mul_comm (_ ^ _), mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hp))
    rw [sub_mul, one_mul, le_sub_comm, sub_sub_sub_cancel_left]
    exact gain

end MCCTheory.Reuse
