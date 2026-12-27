module

public import MCCTheory.Tree.Paths
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Simultaneous covering and packing of closed balls, with a bound on the
number of edges needed to reach the chosen vertices. -/

@[expose] public section
namespace MCCTheory.Tree
open Finset

variable {E I : Type*} [DecidableEq E] {T : Rooted E}
variable {p a : I → Finset E} {r : I → ℕ}

/-- Selected rows avoid the root and their closed balls are disjoint. -/
def Packed (p : I → Finset E) (r : I → ℕ) (S : Finset I) : Prop :=
  (∀ i ∈ S, r i < (p i).card) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i + r j < gap (p i) (p j)

/-- The top is a prefix of the terminal at the smallest depth in the ball. -/
def Top (T : Rooted E) (p : Finset E) (r : ℕ) (a : Finset E) : Prop :=
  T.Vertex a ∧ a ⊆ p ∧ a.card = p.card - r

private theorem select_aux (hp : ∀ i, T.Vertex (p i)) (ha : ∀ i, Top T (p i) (r i) (a i))
    (S : Finset I) (hS : ∀ i ∈ S, r i < (p i).card) :
    ∃ R ⊆ S, Packed p r R ∧ ∀ i ∈ S, ∃ j ∈ R, gap (a j) (p i) ≤ r i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨∅, by simp [Packed]⟩
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j => (a j).card) h
    have hsize : (a i).card + r i = (p i).card :=
      (congrArg (· + r i) (ha i).2.2).trans (Nat.sub_add_cancel (hS i hi).le)
    let U := S.filter fun j => r i + r j < gap (p i) (p j)
    have hU : U ⊂ S := by
      refine ⟨filter_subset _ _, fun h' => ?_⟩
      have hf := (mem_filter.mp (h' hi)).2
      simp at hf
    obtain ⟨R, hR, hsep, hcov⟩ := ih U hU (fun j hj => hS j (hU.1 hj))
    have hsub : insert i R ⊆ S := insert_subset hi (hR.trans hU.1)
    refine ⟨insert i R, hsub, ⟨fun j hj => hS j (hsub hj), ?_⟩, ?_⟩
    · intro j hj k hk hjk
      rcases mem_insert.mp hj with rfl | hjR <;> rcases mem_insert.mp hk with rfl | hkR
      · contradiction
      · exact (mem_filter.mp (hR hkR)).2
      · rw [add_comm, gap_comm]
        exact (mem_filter.mp (hR hjR)).2
      · exact hsep.2 _ hjR _ hkR hjk
    · intro j hj
      by_cases hfar : r i + r j < gap (p i) (p j)
      · obtain ⟨k, hk, hd⟩ := hcov j (mem_filter.mpr ⟨hj, hfar⟩)
        exact ⟨k, mem_insert_of_mem hk, hd⟩
      · have hd := hmax j hj
        have he := (ha j).2.2
        exact ⟨i, mem_insert_self .., Rooted.top_hits (hp i) (hp j) (ha i).1
          (ha i).2.1 hsize (by omega) (le_of_not_gt hfar)⟩

/-- A packing whose tops simultaneously hit every ball missed by the root. -/
theorem select_tops [Fintype I] (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ) :
    ∃ (a : I → Finset E) (R : Finset I), (∀ i, Top T (p i) (r i) (a i)) ∧
      Packed p r R ∧ ∀ i, ∃ c ∈ insert ∅ (R.image a), gap c (p i) ≤ r i := by
  classical
  have he : ∀ i, ∃ c, Top T (p i) (r i) c :=
    fun i => Rooted.prefix_of_card (hp i) _ (Nat.sub_le ..)
  choose a ha using he
  let S := univ.filter fun i => r i < (p i).card
  obtain ⟨R, _, hs, hcov⟩ := select_aux hp ha S (fun _ h => (mem_filter.mp h).2)
  refine ⟨a, R, ha, hs, fun i => ?_⟩
  by_cases h : r i < (p i).card
  · obtain ⟨j, hj, hd⟩ := hcov i (by simp [S, h])
    exact ⟨a j, mem_insert_of_mem (mem_image_of_mem _ hj), hd⟩
  · exact ⟨∅, mem_insert_self .., by rw [gap_comm, gap_empty]; omega⟩

/-- Keep one row per maximal top. The union of the selected root paths is unchanged. -/
private theorem prune (a : I → Finset E) (R : Finset I) :
    ∃ S ⊆ R, S.biUnion a = R.biUnion a ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ a i ⊆ a j := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ a i ⊆ a j
    · obtain ⟨i, hi, j, hj, hne, hs⟩ := h
      obtain ⟨S, hS, he, hc⟩ := ih _ (erase_ssubset hi)
      refine ⟨S, hS.trans (erase_subset ..), he.trans ?_, hc⟩
      refine Finset.Subset.antisymm (biUnion_subset_biUnion_of_subset_left _ (erase_subset ..)) ?_
      intro e he
      obtain ⟨k, hk, hek⟩ := mem_biUnion.mp he
      by_cases heq : k = i
      · subst k
        exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hne.symm, hj⟩, hs hek⟩
      · exact mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨heq, hk⟩, hek⟩
    · exact ⟨R, Subset.refl _, rfl, fun i hi j hj hne hs => h ⟨i, hi, j, hj, hne, hs⟩⟩

/-- Tails of representative rows are disjoint from all selected root paths
and from each other. This is the geometric part of the shared gate bound. -/
theorem representative_rows (hp : ∀ i, T.Vertex (p i)) (ha : ∀ i, Top T (p i) (r i) (a i))
    {R : Finset I} (hR : Packed p r R) :
    ∃ S ⊆ R, (R.biUnion a).card + ∑ i ∈ S, r i ≤ (S.biUnion p).card := by
  classical
  obtain ⟨S, hS, hcover, hanti⟩ := prune a R
  let tail := fun i => p i \ a i
  have branch (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≠ j) :
      Disjoint (tail i) (p j) := by
    refine disjoint_left.mpr fun e he hej => ?_
    have ht := Rooted.below (ha i).1 (hp i) (ha i).2.1 he
    have hs := ht.1.trans (Rooted.tip_subset (hp j) hej)
    rcases Rooted.comparable (ha i).1 (ha j).1 (hp j) hs (ha j).2.1 with h | h
    · exact hanti i hi j hj hij h
    · exact hanti j hj i hi hij.symm h
  have hd : Disjoint (S.biUnion a) (S.biUnion tail) := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨j, hj, hmem⟩ := mem_biUnion.mp he
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp he'
    by_cases h : i = j
    · subst j
      exact (mem_sdiff.mp hm).2 hmem
    exact disjoint_left.mp (branch i hi j hj h) hm ((ha j).2.1 hmem)
  have hpw : (S : Set I).PairwiseDisjoint tail :=
    fun i hi j hj hij => (branch i hi j hj hij).mono_right sdiff_subset
  have ht : (S.biUnion tail).card = ∑ i ∈ S, r i := by
    rw [card_biUnion hpw]
    refine sum_congr rfl fun i hi => ?_
    unfold tail
    rw [card_sdiff_of_subset (ha i).2.1, (ha i).2.2]
    have := hR.1 i (hS hi)
    omega
  refine ⟨S, hS, ?_⟩
  rw [← hcover, ← ht, ← card_union_of_disjoint hd]
  apply card_le_card
  intro e he
  rcases mem_union.mp he with h | h
  · obtain ⟨i, hi, hm⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i, hi, (ha i).2.1 hm⟩
  · obtain ⟨i, hi, hm⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i, hi, (mem_sdiff.mp hm).1⟩

end MCCTheory.Tree
