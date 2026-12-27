module

public import MCCTheory.Circuit.Characterization
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-! The prefix example of Section 4. Write the number of rows as `n + 2`
so the family includes the two-row endpoint without truncated budgets. -/

@[expose] public section
namespace MCCTheory.Circuit.Prefix
open Finset MCCTheory.Tree

/-- The first `l` edge inputs on a line with `m` edges. -/
def initial (m l : ℕ) : Finset (Fin m) := univ.filter fun e => e.val < l

private theorem initial_card {m l : ℕ} (h : l ≤ m) : (initial m l).card = l := by
  have he : (initial m l).image Fin.val = range l := by
    ext j
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2
    · intro hj
      exact ⟨⟨j, hj.trans_le h⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, he, card_range]

private theorem initial_mono {m l k : ℕ} (h : l ≤ k) : initial m l ⊆ initial m k :=
  fun _ he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.trans_le h⟩

private theorem initial_step {m : ℕ} (e : Fin m) :
    initial m (e.val + 1) = insert e (initial m e.val) := by
  ext i
  simp only [initial, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem initial_path {m l : ℕ} (h : l ≤ m) :
    initial m l = ∅ ∨ ∃ e : Fin m, initial m l = insert e (initial m e.val) := by
  cases l with
  | zero => left; simp [initial]
  | succ l => exact Or.inr ⟨⟨l, h⟩, initial_step (m := m) ⟨l, h⟩⟩

private def line (m : ℕ) : Rooted (Fin m) where
  before e := initial m e.val
  fresh e := by simp [initial]
  parent e := initial_path e.isLt.le

/-- The common input accounts for the first term, including in row zero. -/
def rows (n : ℕ) (i : Fin (n + 2)) := initial (n + 1) i.val

private theorem rows_path {n : ℕ} (i : Fin (n + 2)) :
    (line (n + 1)).Vertex (rows n i) :=
  initial_path (Nat.le_of_lt_succ i.isLt)

private theorem rows_card {n : ℕ} (i : Fin (n + 2)) : (rows n i).card = i.val :=
  initial_card (Nat.le_of_lt_succ i.isLt)

private theorem sum_index (m : ℕ) : (∑ i : Fin m, i.val) = m.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

variable (K : Type*) [Field K] [DecidableEq K] (n : ℕ)

/-- The exact minimum number of gates when the format permits no exports. -/
theorem no_exports :
    IsLeast {t | ∃ h g, TwoStage K (rows n) 0 h g 0 ∧ t = h + ∑ i, g i}
      ((n + 2).choose 2) := by
  constructor
  · refine ⟨0, Fin.val, (twoStage_iff_centers K rows_path _ _ _ _).mpr ?_, ?_⟩
    · refine ⟨∅, ⟨by simp, fun i => ⟨∅, by simp, ?_⟩⟩, by simp, by simp⟩
      rw [gap_comm, gap_empty, rows_card]
      simp
    · rw [zero_add, sum_index]
  · rintro t ⟨h, g, hrun, rfl⟩
    obtain ⟨C, hcov, hs, -⟩ := (twoStage_iff_centers K rows_path _ _ _ _).mp hrun
    have : C = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst C
    rw [← sum_index]
    refine le_trans (sum_le_sum ?_) (Nat.le_add_left _ h)
    intro i _
    obtain ⟨c, hc, hd⟩ := hcov.2 i
    simp only [mem_insert, notMem_empty, or_false] at hc
    subst c
    rw [gap_comm, gap_empty, rows_card] at hd
    simpa using hd

/-- Only the last row needs a private gate. -/
def lastGate (n : ℕ) (i : Fin (n + 2)) : ℕ := if i = Fin.last (n + 1) then 1 else 0

theorem scan : TwoStage K (rows n) n n (lastGate n) 0 := by
  let C := (univ : Finset (Fin n)).image fun i => initial (n + 1) (i.val + 1)
  have hmem (l : ℕ) (hl : l ≤ n) : initial (n + 1) l ∈ insert ∅ C := by
    cases l with
    | zero => simp [initial]
    | succ l => exact mem_insert_of_mem (mem_image.mpr ⟨⟨l, hl⟩, mem_univ _, rfl⟩)
  apply (twoStage_iff_centers K rows_path _ _ _ _).mpr
  refine ⟨C, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, -, rfl⟩ := mem_image.mp hc
    have hi : i.val + 1 ≤ n + 1 := by omega
    refine ⟨initial_path hi, fun he => ?_⟩
    have := initial_card hi
    rw [he, card_empty] at this
    omega
  · intro i
    refine ⟨_, hmem (min n i.val) (min_le_left ..), ?_⟩
    have hd := gap_of_subset (initial_mono (m := n + 1) (min_le_right n i.val))
    rw [initial_card (by omega), initial_card (by omega)] at hd
    simp only [rows, Pi.zero_apply, add_zero, lastGate, Fin.ext_iff, Fin.val_last]
    split <;> omega
  · exact card_image_le.trans (by simp)
  · have hsub : C.biUnion id ⊆ initial (n + 1) n := by
      intro e he
      obtain ⟨c, hc, h⟩ := mem_biUnion.mp he
      obtain ⟨i, -, rfl⟩ := mem_image.mp hc
      exact initial_mono i.isLt h
    exact (card_le_card hsub).trans (initial_card (Nat.le_succ n)).le

/-- Even unlimited exports cannot beat the shared scan in total gate count. -/
theorem total_gates :
    IsLeast {t | ∃ s h g, TwoStage K (rows n) s h g 0 ∧ t = h + ∑ i, g i} (n + 1) := by
  constructor
  · exact ⟨n, n, lastGate n, scan K n, by simp [lastGate]⟩
  · rintro t ⟨s, h, g, hrun, rfl⟩
    have hl := hrun.shared_bound {Fin.last (n + 1)}
    have hl : n + 1 ≤ h + g (Fin.last (n + 1)) := by simpa [rows_card] using hl
    exact hl.trans (Nat.add_le_add_left
      (single_le_sum (fun j _ => Nat.zero_le (g j)) (mem_univ _)) h)

/-- Jointly attainable prices with unit charges per base word, export and gate. -/
def prices : Set ℕ :=
  {t | ∃ s h g, TwoStage K (rows n) s h g 0 ∧ t = n + 2 + s + (h + ∑ i, g i)}

/-- The best price after first minimizing the number of words. -/
theorem size_first :
    IsLeast {t | ∃ s h g, TwoStage K (rows n) s h g 0 ∧ n + 2 + s ≤ n + 2 ∧
      t = n + 2 + s + (h + ∑ i, g i)} (n + 2 + (n + 2).choose 2) := by
  constructor
  · obtain ⟨h, g, hr, ht⟩ := (no_exports K n).1
    exact ⟨0, h, g, hr, le_rfl, by rw [ht, add_zero]⟩
  · rintro t ⟨s, h, g, hr, hs, rfl⟩
    have : s = 0 := by omega
    subst s
    exact Nat.add_le_add_left ((no_exports K n).2 ⟨h, g, hr, rfl⟩) _

/-- The ratio of the size-first price to the joint optimum has the advertised
lower bound. The latter grows at least linearly in the number of rows. -/
theorem price_separation :
    ∃ J, IsLeast (prices K n) J ∧ 0 < J ∧
      let N : ℚ := n + 2
      let A : ℚ := N + (n + 2).choose 2
      N / 6 ≤ A / (3 * N - 3) ∧ A / (3 * N - 3) ≤ A / J := by
  classical
  have hs : n + 2 + n + (n + 1) ∈ prices K n :=
    ⟨n, n, lastGate n, scan K n, by simp [lastGate]⟩
  have hex : ∃ t, t ∈ prices K n := ⟨_, hs⟩
  let J := Nat.find hex
  have hJ : IsLeast (prices K n) J := ⟨Nat.find_spec hex, fun _ => Nat.find_min' hex⟩
  have hj : 0 < J := by
    obtain ⟨s, h, g, -, he⟩ := hJ.1
    omega
  refine ⟨J, hJ, hj, ?_⟩
  dsimp
  have hn : 0 ≤ (n : ℚ) := Nat.cast_nonneg _
  have hp : 0 < 3 * ((n : ℚ) + 2) - 3 := by linarith
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 6) hp]
    have hc : 2 * ((n + 2).choose 2 : ℚ) = ((n : ℚ) + 2) * (n + 1) := by
      exact_mod_cast Nat.two_mul_choose_two (n + 2)
    nlinarith
  · apply div_le_div_of_nonneg_left
    · exact add_nonneg (add_nonneg hn (by norm_num)) (Nat.cast_nonneg _)
    · exact_mod_cast hj
    · have hb : (J : ℚ) ≤ n + 2 + (n : ℚ) + (n + 1) := by exact_mod_cast hJ.2 hs
      linarith

end MCCTheory.Circuit.Prefix
