module

public import MCCTheory.Circuit.Projection
public import MCCTheory.Tree.Optimization
public import Mathlib.Order.WellFoundedSet

/-! Additive cost certificate for deletion of arbitrary noncommon columns.
Laminarity of the retained matrix is needed to compute its minimum via
the tree problem, but the comparison itself holds for every core. -/

@[expose] public section
namespace MCCTheory.Circuit
open Finset MCCTheory.Tree

variable {E I W : Type*} [DecidableEq E] [Fintype E] [Fintype I]
variable [CommSemiring W] [LinearOrder W] [IsStrictOrderedRing W]
variable (K : Type*) [Field K] [DecidableEq K]

/-- Prices under a slot cap and a total error cap, excluding base files. -/
def costs (p : I → Finset E) (s D : ℕ) (a b : W) (w : I → W) : Set W :=
  {v | ∃ (k h : ℕ) (g ε : I → ℕ), TwoStage K p k h g ε ∧
    k ≤ s ∧ (∑ i, ε i) ≤ D ∧ budgetCost a b w k h g = v}

variable {a b : W} {w : I → W}

/-- Attainment does not require a tree. By Dickson's lemma the budget tuples
are well-quasi-ordered. Their prices inherit this property by monotonicity. -/
theorem costs_attained (p : I → Finset E) (s D : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) :
    ∃ J, IsLeast (costs K p s D a b w) J := by
  let f (x : ℕ × ℕ × (I → ℕ)) := budgetCost a b w x.1 x.2.1 x.2.2
  have hm : Monotone f :=
    fun _ _ h => budgetCost_mono ha hb hw h.1 h.2.1 h.2.2
  have hpwo := (Set.isPWO_of_wellQuasiOrderedLE Set.univ).image_of_monotone hm
  have wf : (costs K p s D a b w).IsWF := by
    apply hpwo.isWF.mono
    rintro _ ⟨k, h, g, ε, _, _, _, rfl⟩
    exact ⟨(k, h, g), Set.mem_univ _, rfl⟩
  have hn : (costs K p s D a b w).Nonempty :=
    ⟨_, 0, 0, _, 0, unshared K p, Nat.zero_le _, by simp, rfl⟩
  exact ⟨wf.min hn, wf.min_mem hn, fun _ hx => le_of_not_gt (wf.not_lt_min hn hx)⟩

/-- The full and reduced machines have the same two caps. Restoring the ones
deleted from row `i` adds at most `w i * (p i ∩ S).card` to its price. -/
theorem deletion_cost_bounds (p : I → Finset E) (S : Finset E) (s D : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i) :
    ∃ JA JT, IsLeast (costs K p s D a b w) JA ∧
      IsLeast (costs K (deleteColumns p S) s D a b w) JT ∧
      JT ≤ JA ∧ JA ≤ JT + ∑ i, w i * ((p i ∩ S).card : W) := by
  obtain ⟨JA, hA⟩ := costs_attained K p s D ha hb hw
  obtain ⟨JT, hT⟩ := costs_attained K (deleteColumns p S) s D ha hb hw
  refine ⟨JA, JT, hA, hT, ?_, ?_⟩
  · obtain ⟨k, h, g, ε, hc, hs, he, hv⟩ := hA.1
    exact hT.2 ⟨k, h, g, ε, hc.project S, hs, he, hv⟩
  · obtain ⟨k, h, g, ε, hc, hs, he, hv⟩ := hT.1
    refine hA.2 ⟨k, h, _, ε, hc.restore, hs, he, ?_⟩
    rw [← hv]
    simp [budgetCost, mul_add, sum_add_distrib, add_assoc]

end MCCTheory.Circuit
