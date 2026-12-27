module

public import MCCTheory.Reuse.Greedy
public import MCCTheory.Reuse.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Weighted fixed traces in Proposition 5.1. An instance gives every eligible
occurrence of each name on each trace. The saving and coverage objectives
share these occurrences but only the former requires disjoint calls.
-/

@[expose] public section
namespace MCCTheory.Reuse

open Finset

variable {α ι R : Type*} [Field R]

/-- Weighted maximum token saving from separate optimal parses of each trace. -/
def corpusSaving (traces : Finset ι) (w : ι → R) (occ : ι → α → Finset (ℕ × ℕ))
    (L : Finset α) : R :=
  ∑ i ∈ traces, w i * (bestSaving (L.biUnion (occ i)) : R)

/-- Weighted number of different covered gaps, counted per trace. -/
def corpusCoverage (traces : Finset ι) (w : ι → R) (occ : ι → α → Finset (ℕ × ℕ))
    (L : Finset α) : R :=
  ∑ i ∈ traces, w i * ((gaps (L.biUnion (occ i))).card : R)

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Proposition 5.1 on a weighted corpus. Summing the single-trace bounds
preserves both inequalities because all trace weights are nonnegative. -/
theorem corpus_saving_bounds {traces : Finset ι} {w : ι → R} (hw : ∀ i ∈ traces, 0 ≤ w i)
    (occ : ι → α → Finset (ℕ × ℕ)) (L : Finset α) :
    corpusSaving traces w occ L ≤ corpusCoverage traces w occ L ∧
    corpusCoverage traces w occ L ≤ 2 * corpusSaving traces w occ L := by
  unfold corpusSaving corpusCoverage
  constructor
  · exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (interval_saving_bounds _).1) (hw i hi)
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    simpa using (Nat.cast_le (α := R)).mpr (interval_saving_bounds (L.biUnion (occ i))).2

private def gapGain (occ : ι → α → Finset (ℕ × ℕ)) (x : Σ _ : ι, ℕ)
    (L : Finset α) : R :=
  if x.2 ∈ gaps (L.biUnion (occ x.1)) then 1 else 0

private theorem gap_mono (occ : ι → α → Finset (ℕ × ℕ)) (x : Σ _ : ι, ℕ) :
    Monotone (gapGain (R := R) occ x) := by
  intro S T hST
  have hh : gaps (S.biUnion (occ x.1)) ⊆ gaps (T.biUnion (occ x.1)) :=
    biUnion_subset_biUnion_of_subset_left _ (biUnion_subset_biUnion_of_subset_left _ hST)
  unfold gapGain
  split
  · next h => rw [ite_eq_left (hh h)]
  · split <;> simp

variable [DecidableEq α]

omit [IsStrictOrderedRing R] in
private theorem gap_rank (occ : ι → α → Finset (ℕ × ℕ)) (x : Σ _ : ι, ℕ)
    {t : R} (ht : 0 < t) {W : Finset α} (hW : Witness (gapGain occ x) t W) : W.card ≤ 1 := by
  have hh : x.2 ∈ gaps (W.biUnion (occ x.1)) := by
    by_contra hn
    have hzero : gapGain (R := R) occ x W = 0 := ite_eq_right hn
    exact ht.not_ge (hW.1.trans_eq hzero)
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hh
  obtain ⟨s, hs, has⟩ := mem_biUnion.mp ha
  have hhit : x.2 ∈ gaps (({s} : Finset α).biUnion (occ x.1)) :=
    mem_biUnion.mpr ⟨a, mem_biUnion.mpr ⟨s, mem_singleton_self _, has⟩, hxa⟩
  have heq : gapGain (R := R) occ x W = gapGain occ x {s} := by
    unfold gapGain
    rw [ite_eq_left hh, ite_eq_left hhit]
  have hsub : W ⊆ {s} := by
    by_contra h
    exact (hW.2 _ ⟨singleton_subset_iff.mpr hs, h⟩).not_ge (hW.1.trans_eq heq)
  exact (card_le_card hsub).trans_eq (card_singleton s)

variable [Fintype α]

private def events (traces : Finset ι) (occ : ι → α → Finset (ℕ × ℕ)) : Finset (Σ _ : ι, ℕ) :=
  traces.sigma (fun i => gaps (univ.biUnion (occ i)))

omit [DecidableEq α] [LinearOrder R] [IsStrictOrderedRing R] in
private theorem coverage_as_gain (traces : Finset ι) (w : ι → R) (occ : ι → α → Finset (ℕ × ℕ)) :
    corpusCoverage traces w occ =
      weightedGain (events traces occ) (fun x => w x.1) (gapGain occ) := by
  funext L
  unfold corpusCoverage weightedGain events
  rw [sum_sigma]
  apply sum_congr rfl
  intro i _
  have hsub : gaps (L.biUnion (occ i)) ⊆ gaps (univ.biUnion (occ i)) :=
    biUnion_subset_biUnion_of_subset_left _ (biUnion_subset_biUnion_of_subset_left _ (subset_univ L))
  unfold gapGain
  dsimp only
  rw [← mul_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]

/-- Greedy maximization of newly covered gaps is the singleton case of
the batch theorem, applied to the indicators of individual gaps. -/
theorem greedy_coverage_bound {traces : Finset ι} {w : ι → R} (hw : ∀ i ∈ traces, 0 ≤ w i)
    {occ : ι → α → Finset (ℕ × ℕ)} {k : ℕ} (hk : 1 ≤ k)
    {O T : Finset α} (hO : O.card ≤ k)
    (hT : GreedySelection (corpusCoverage traces w occ) k 1 T) :
    (1 - (1 - 1 / (k : R)) ^ k) * corpusCoverage traces w occ O ≤
      corpusCoverage traces w occ T := by
  rw [coverage_as_gain] at hT ⊢
  have hw' : ∀ x ∈ events traces occ, 0 ≤ w x.1 :=
    fun _ hx => hw _ (mem_sigma.mp hx).1
  have hz : ∀ x ∈ events traces occ, gapGain (R := R) occ x ∅ = 0 :=
    fun _ _ => by simp [gapGain, gaps]
  simpa using batch_greedy_guarantee hw' (fun x _ => gap_mono occ x) hz
    (fun x _ _ ht _ _ h => gap_rank occ x ht h) le_rfl hk hO hT

/-- Proposition 5.1. The saving of a greedy gap cover is at least half the
usual coverage factor times the saving of any feasible comparison library. -/
theorem greedy_saving_bound {traces : Finset ι} {w : ι → R} (hw : ∀ i ∈ traces, 0 ≤ w i)
    {occ : ι → α → Finset (ℕ × ℕ)} {k : ℕ} (hk : 1 ≤ k)
    {O T : Finset α} (hO : O.card ≤ k)
    (hT : GreedySelection (corpusCoverage traces w occ) k 1 T) :
    ((1 - (1 - 1 / (k : R)) ^ k) / 2) * corpusSaving traces w occ O ≤
      corpusSaving traces w occ T := by
  have hpos : 0 ≤ 1 - (1 - 1 / (k : R)) ^ k := by
    have hle : 1 / (k : R) ≤ 1 :=
      div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hle)
      (sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _))))
  rw [div_mul_eq_mul_div, div_le_iff₀ two_pos, mul_comm (corpusSaving _ _ _ T)]
  exact (mul_le_mul_of_nonneg_left (corpus_saving_bounds hw occ O).1 hpos).trans
    ((greedy_coverage_bound hw hk hO hT).trans (corpus_saving_bounds hw occ T).2)

end MCCTheory.Reuse
