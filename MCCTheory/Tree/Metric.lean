module

public import MCCTheory.Tree.Basic

/-! The Hamming metric on binary root paths. -/

@[expose] public section
namespace MCCTheory.Tree
variable {E : Type*} [DecidableEq E]

theorem gap_comm (p q : Finset E) : gap p q = gap q p := Nat.add_comm _ _

private theorem diff_triangle (p q s : Finset E) :
    (p \ s).card ≤ (p \ q).card + (q \ s).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  obtain ⟨hp, hs⟩ := Finset.mem_sdiff.mp he
  by_cases hq : e ∈ q <;> simp [hp, hq, hs]

theorem gap_triangle (p q s : Finset E) : gap p s ≤ gap p q + gap q s := by
  unfold gap
  have := diff_triangle p q s
  have := diff_triangle s q p
  omega

@[simp] theorem gap_empty (p : Finset E) : gap p ∅ = p.card := by simp [gap]

@[simp] theorem gap_self (p : Finset E) : gap p p = 0 := by simp [gap]

theorem gap_of_subset {p q : Finset E} (h : p ⊆ q) : gap p q + p.card = q.card := by
  rw [gap, Finset.sdiff_eq_empty_iff_subset.mpr h, Finset.card_empty, zero_add,
      Finset.card_sdiff_add_card_eq_card h]

theorem gap_tip (T : Rooted E) (e : E) : gap (T.before e) (T.tip e) = 1 := by
  have h := gap_of_subset (show T.before e ⊆ T.tip e from Finset.subset_insert ..)
  rw [Rooted.tip, Finset.card_insert_of_notMem (T.fresh e)] at h
  unfold Rooted.tip
  omega

end MCCTheory.Tree
