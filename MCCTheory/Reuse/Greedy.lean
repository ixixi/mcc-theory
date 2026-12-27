module

public import MCCTheory.Reuse.Witness
public import MCCTheory.Reuse.Batch
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic

/-!
The approximation guarantee of Theorem 6.1. A trial batch is drawn from
the comparison set only in the proof. Each actual step maximizes the true
weighted marginal over all fresh batches of size at most the batch limit.
-/

@[expose] public section
namespace MCCTheory.Reuse

open Finset

variable {α ι R : Type*} [DecidableEq α] [Field R] [LinearOrder R]

/-- Total gain of a set of names over the specified tasks. -/
def weightedGain (tasks : Finset ι) (w : ι → R) (f : ι → Finset α → R) (S : Finset α) : R :=
  ∑ i ∈ tasks, w i * f i S

/-- One optimal fresh batch, allowing ties and fewer than `b` additions. -/
def GreedyStep (F : Finset α → R) (b : ℕ) (S T : Finset α) : Prop :=
  ∃ A : Finset α, Disjoint A S ∧ A.card ≤ b ∧ T = S ∪ A ∧
    ∀ B : Finset α, Disjoint B S → B.card ≤ b →
      F (S ∪ B) - F S ≤ F T - F S

/-- All possible outcomes after exactly `n` greedy rounds from the empty set. -/
inductive GreedyRun (F : Finset α → R) (b : ℕ) : ℕ → Finset α → Prop
  | start : GreedyRun F b 0 ∅
  | next {n : ℕ} {S T : Finset α} (prior : GreedyRun F b n S)
      (step : GreedyStep F b S T) : GreedyRun F b (n + 1) T

/-- A greedy run always exists on a finite name universe and adds at most
`n * b` distinct names. The empty batch is admissible even after saturation. -/
theorem exists_greedy_run [Fintype α] (F : Finset α → R) (b n : ℕ) :
    ∃ S, GreedyRun F b n S ∧ S.card ≤ n * b := by
  classical
  induction n with
  | zero => exact ⟨∅, .start, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, hcard⟩ := ih
    let pool := (univ : Finset α).powerset.filter (fun B => Disjoint B S ∧ B.card ≤ b)
    have hmem (B : Finset α) : B ∈ pool ↔ Disjoint B S ∧ B.card ≤ b := by
      simp [pool]
    have hne : pool.Nonempty := ⟨∅, (hmem _).mpr (by simp)⟩
    obtain ⟨A, ha, hmax⟩ := pool.exists_max_image (fun B => F (S ∪ B) - F S) hne
    obtain ⟨hdisj, hsize⟩ := (hmem A).mp ha
    refine ⟨S ∪ A, .next hS ⟨A, hdisj, hsize, rfl, ?_⟩, ?_⟩
    · exact fun B hd hc => hmax B ((hmem B).mpr ⟨hd, hc⟩)
    · rw [Nat.succ_mul]
      exact (card_union_le S A).trans (Nat.add_le_add hcard hsize)

private theorem step_dominates {F : Finset α → R} {b : ℕ} {S T B : Finset α}
    (step : GreedyStep F b S T) (hB : B.card ≤ b) :
    F (S ∪ B) - F S ≤ F T - F S := by
  obtain ⟨_, _, _, _, best⟩ := step
  have h := best (B \ S) sdiff_disjoint ((card_le_card sdiff_subset).trans hB)
  rwa [union_sdiff_self_eq_union] at h

variable [IsStrictOrderedRing R]

omit [DecidableEq α] in
private theorem score_mono {tasks : Finset ι} {w : ι → R} {f : ι → Finset α → R}
    (hw : ∀ i ∈ tasks, 0 ≤ w i) (hf : ∀ i ∈ tasks, Monotone (f i)) :
    Monotone (weightedGain tasks w f) := by
  intro S T h
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi h) (hw i hi)

private theorem task_sum_bound {g : Finset α → R} {k b r : ℕ} {O : Finset α}
    (hg : Monotone g) (hg0 : g ∅ = 0)
    (hr : ∀ t, 0 < t → ∀ W : Finset α, W.card ≤ k → Witness g t W → W.card ≤ r)
    (hrb : r ≤ b) (hbO : b ≤ O.card) (hOk : O.card ≤ k) (S : Finset α) :
    ((O.powersetCard b).card : R) * ((b.choose r : R) / k.choose r) * (g O - g S) ≤
      ∑ B ∈ O.powersetCard b, (g (S ∪ B) - g S) := by
  have hnonneg (B : Finset α) : 0 ≤ g (S ∪ B) - g S :=
    sub_nonneg.mpr (hg subset_union_left)
  rcases le_total (g O) (g S) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (sub_nonpos.mpr h)).trans (sum_nonneg fun B _ => hnonneg B)
  have hsmall := (witness_bound_iff hg k r).mp (by rwa [hg0])
  obtain ⟨W, hWO, hWr, hval⟩ := hsmall O hOk
  let hits := (O.powersetCard b).filter (W ⊆ ·)
  have hcount : ((O.powersetCard b).card : R) * ((b.choose r : R) / k.choose r)
      ≤ (hits.card : R) := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos
      (hrb.trans (hbO.trans hOk)))), mul_comm (hits.card : R),
      ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    exact (batch_containment_bound hWO hWr hrb hbO).trans
      (Nat.mul_le_mul_right _ (Nat.choose_le_choose r hOk))
  calc
    _ ≤ (hits.card : R) * (g O - g S) :=
      mul_le_mul_of_nonneg_right hcount (sub_nonneg.mpr h)
    _ = ∑ _ ∈ hits, (g O - g S) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      unfold hits
      rw [sum_filter]
      apply sum_le_sum
      intro B _
      split
      · next hWB =>
          have hle : g W ≤ g (S ∪ B) := hg (hWB.trans subset_union_right)
          rw [hval] at hle
          exact sub_le_sub hle le_rfl
      · exact hnonneg B

private theorem total_sum_bound {tasks : Finset ι} {w : ι → R} {f : ι → Finset α → R}
    {k b r : ℕ} {O : Finset α}
    (hw : ∀ i ∈ tasks, 0 ≤ w i) (hf : ∀ i ∈ tasks, Monotone (f i))
    (hf0 : ∀ i ∈ tasks, f i ∅ = 0)
    (hr : ∀ i ∈ tasks, ∀ t, 0 < t → ∀ W : Finset α,
      W.card ≤ k → Witness (f i) t W → W.card ≤ r)
    (hrb : r ≤ b) (hbO : b ≤ O.card) (hOk : O.card ≤ k) (S : Finset α) :
    ((O.powersetCard b).card : R) * ((b.choose r : R) / k.choose r) *
        (weightedGain tasks w f O - weightedGain tasks w f S) ≤
      ∑ B ∈ O.powersetCard b,
        (weightedGain tasks w f (S ∪ B) - weightedGain tasks w f S) := by
  unfold weightedGain
  simp only [← sum_sub_distrib, ← mul_sub]
  rw [mul_sum, sum_comm]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (task_sum_bound (hf i hi) (hf0 i hi) (hr i hi) hrb hbO hOk S) (hw i hi)

/-- A true best batch closes at least the stated fraction of the gap to
any comparison set within budget. No dummy names are needed for small sets. -/
theorem greedy_step_gain {tasks : Finset ι} {w : ι → R} {f : ι → Finset α → R}
    {k b r : ℕ} {O S T : Finset α}
    (hw : ∀ i ∈ tasks, 0 ≤ w i) (hf : ∀ i ∈ tasks, Monotone (f i))
    (hf0 : ∀ i ∈ tasks, f i ∅ = 0)
    (hr : ∀ i ∈ tasks, ∀ t, 0 < t → ∀ W : Finset α,
      W.card ≤ k → Witness (f i) t W → W.card ≤ r)
    (hrb : r ≤ b) (hbk : b ≤ k) (hOk : O.card ≤ k)
    (step : GreedyStep (weightedGain tasks w f) b S T) :
    ((b.choose r : R) / k.choose r) * (weightedGain tasks w f O - weightedGain tasks w f S) ≤
      weightedGain tasks w f T - weightedGain tasks w f S := by
  let F := weightedGain tasks w f
  rcases le_total b O.card with hbO | hOb
  · have hpos : (0 : R) < (O.powersetCard b).card := by
      rw [card_powersetCard]
      exact Nat.cast_pos.mpr (Nat.choose_pos hbO)
    apply le_of_mul_le_mul_left _ hpos
    rw [← mul_assoc]
    refine (total_sum_bound hw hf hf0 hr hrb hbO hOk S).trans ?_
    calc
      _ ≤ ∑ _ ∈ O.powersetCard b, (F T - F S) := by
        exact sum_le_sum fun B hB => step_dominates step (mem_powersetCard.mp hB).2.le
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · have hmono : Monotone F := score_mono hw hf
    have hle : (b.choose r : R) / k.choose r ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose r hbk)) (Nat.cast_nonneg _)
    refine le_trans ?_ (step_dominates step hOb)
    have hinc : 0 ≤ F (S ∪ O) - F S := sub_nonneg.mpr (hmono subset_union_left)
    calc
      _ ≤ ((b.choose r : R) / k.choose r) * (F (S ∪ O) - F S) :=
        mul_le_mul_of_nonneg_left (sub_le_sub (hmono subset_union_right) le_rfl)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ _ := (mul_le_mul_of_nonneg_right hle hinc).trans_eq (one_mul _)

/-- A feasible final selection may fill any unused slots after the full rounds. -/
def GreedySelection (F : Finset α → R) (k b : ℕ) (T : Finset α) : Prop :=
  T.card ≤ k ∧ ∃ S, GreedyRun F b (k / b) S ∧ S ⊆ T

omit [IsStrictOrderedRing R] in
/-- A finite name universe admits a feasible greedy selection for every budget. -/
theorem exists_greedy_selection [Fintype α] (F : Finset α → R) (k b : ℕ) :
    ∃ T, GreedySelection F k b T := by
  obtain ⟨S, run, hsize⟩ := exists_greedy_run F b (k / b)
  exact ⟨S, hsize.trans (Nat.div_mul_le_self k b), S, run, Finset.Subset.refl _⟩

private theorem iterate_gap {F : Finset α → R} {b n : ℕ} {O S : Finset α} {p : R}
    (hzero : F ∅ = 0) (hp : p ≤ 1)
    (hgain : ∀ X Y, GreedyStep F b X Y → p * (F O - F X) ≤ F Y - F X)
    (run : GreedyRun F b n S) :
    F O - F S ≤ (1 - p) ^ n * F O := by
  induction run with
  | start => simp [hzero]
  | @next n X Y _ step ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp))
    rw [sub_mul, one_mul, le_sub_comm, sub_sub_sub_cancel_left]
    exact hgain X Y step

/-- Theorem 6.1, approximation guarantee. For normalized monotone tasks with
nonnegative weights and all feasible witnesses of size at most `r`, every
greedy selection attains the stated fraction of the gain of **every** feasible
comparison set `O`, in particular of an optimum. The bound includes arbitrary
tie choices and arbitrary feasible extensions after the last full round. -/
theorem batch_greedy_guarantee {tasks : Finset ι} {w : ι → R} {f : ι → Finset α → R}
    {k b r : ℕ} {O T : Finset α}
    (hw : ∀ i ∈ tasks, 0 ≤ w i) (hf : ∀ i ∈ tasks, Monotone (f i))
    (hf0 : ∀ i ∈ tasks, f i ∅ = 0)
    (hr : ∀ i ∈ tasks, ∀ t, 0 < t → ∀ W : Finset α,
      W.card ≤ k → Witness (f i) t W → W.card ≤ r)
    (hrb : r ≤ b) (hbk : b ≤ k) (hOk : O.card ≤ k)
    (hT : GreedySelection (weightedGain tasks w f) k b T) :
    (1 - (1 - (b.choose r : R) / k.choose r) ^ (k / b)) *
        weightedGain tasks w f O ≤ weightedGain tasks w f T := by
  obtain ⟨_, S, run, hST⟩ := hT
  have hzero : weightedGain tasks w f ∅ = 0 := by
    exact sum_eq_zero fun i hi => by rw [hf0 i hi, mul_zero]
  have hp : (b.choose r : R) / k.choose r ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_le_choose r hbk)) (Nat.cast_nonneg _)
  refine le_trans ?_ (score_mono hw hf hST)
  rw [sub_mul, one_mul, sub_le_comm]
  exact iterate_gap hzero hp
    (fun _ _ step => greedy_step_gain hw hf hf0 hr hrb hbk hOk step) run

end MCCTheory.Reuse
