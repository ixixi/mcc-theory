module

public import MCCTheory.Circuit.Bounds
public import MCCTheory.Tree.Centers

/-! Two simultaneous certificates. A separated packing lower-bounds the
number of exports. A subfamily of that packing certifies the cost of the
prelude. Neither certificate depends on the field. -/

@[expose] public section
namespace MCCTheory
open Finset MCCTheory.Tree
variable {I E K : Type*} [DecidableEq E] {T : Rooted E}
variable {p : I → Finset E} {r : I → ℕ} {s h : ℕ} {g ε : I → ℕ}

namespace Tree

/-- All centers are nonroot vertices. The root is available for free. -/
def Covers (T : Rooted E) (p : I → Finset E) (r : I → ℕ) (C : Finset (Finset E)) : Prop :=
  (∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) ∧ ∀ i, ∃ c ∈ insert ∅ C, gap c (p i) ≤ r i

/-- A single cover and two lower-bound witnesses, the second nested in the
first. No field, circuit or rank hypotheses enter this construction. -/
theorem exists_certified_cover [Fintype I] (hp : ∀ i, T.Vertex (p i)) (r : I → ℕ) :
    ∃ (C : Finset (Finset E)) (P J : Finset I), Covers T p r C ∧
      Packed p r P ∧ J ⊆ P ∧ C.card ≤ P.card ∧
      (C.biUnion id).card + ∑ i ∈ J, r i ≤ (J.biUnion p).card := by
  obtain ⟨a, P, ha, hP, hcov⟩ := select_tops hp r
  obtain ⟨J, hJ, he⟩ := representative_rows hp ha hP
  refine ⟨P.image a, P, J, ⟨?_, hcov⟩, hP, hJ, card_image_le, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    refine ⟨(ha i).1, Nonempty.ne_empty (card_pos.mp ?_)⟩
    rw [(ha i).2.2]
    exact Nat.sub_pos_of_lt (hP.1 i hi)
  · rw [image_biUnion]
    exact he

/-- The two tests for a pair of budgets. The second test need only be
checked on packed rows, since the selected representatives form a packing. -/
def Tests (p : I → Finset E) (r : I → ℕ) (s h : ℕ) : Prop :=
  ∀ P, Packed p r P → P.card ≤ s ∧ (P.biUnion p).card ≤ h + ∑ i ∈ P, r i

theorem Packed.subset {P J : Finset I} (hP : Packed p r P) (h : J ⊆ P) : Packed p r J :=
  ⟨fun i hi => hP.1 i (h hi), fun i hi j hj => hP.2 i (h hi) j (h hj)⟩

/-- The two families of lower bounds suffice jointly. -/
theorem cover_of_tests [Fintype I] (hp : ∀ i, T.Vertex (p i)) (ht : Tests p r s h) :
    ∃ C, Covers T p r C ∧ C.card ≤ s ∧ (C.biUnion id).card ≤ h := by
  obtain ⟨C, P, J, hc, hP, hJ, hsize, hwork⟩ := exists_certified_cover hp r
  exact ⟨C, hc, hsize.trans (ht P hP).1,
    Nat.le_of_add_le_add_right (hwork.trans (ht J (hP.subset hJ)).2)⟩

end Tree

namespace Circuit
variable [Fintype E] [Field K] [DecidableEq K]

/-- Every packing of nonroot balls gives a lower bound on the number of exports. -/
theorem TwoStage.export_bound (hc : TwoStage K p s h g ε)
    (hp : ∀ i, T.Vertex (p i)) {P : Finset I}
    (hP : Packed p (fun i => g i + ε i) P) : P.card ≤ s := by
  obtain ⟨q, hq, herr⟩ := hc.approximation
  exact hq P (separated_independent T (fun i : P => p i.val) (fun i => hp i.val)
    (fun i => g i.val + ε i.val) _ (fun i => herr i.val) (fun i => hP.1 _ i.property)
    (fun i j hn => hP.2 _ i.property _ j.property (fun h => hn (Subtype.ext h))))

/-- Necessity in Theorem 3.1, simultaneously for both resource budgets. -/
theorem TwoStage.centers [Fintype I] (hc : TwoStage K p s h g ε)
    (hp : ∀ i, T.Vertex (p i)) :
    ∃ C, Covers T p (fun i => g i + ε i) C ∧ C.card ≤ s ∧ (C.biUnion id).card ≤ h :=
  cover_of_tests hp fun P hP => ⟨hc.export_bound hp hP, hc.shared_bound P⟩

end Circuit
end MCCTheory
