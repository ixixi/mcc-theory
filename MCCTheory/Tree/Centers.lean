module

public import MCCTheory.Tree.Piercing
public import MCCTheory.Tree.Separation

/-! The rank and work consequences of the packing argument. -/

@[expose] public section
namespace MCCTheory.Tree
open Finset
variable {E I K : Type*} [DecidableEq E] [Fintype E]

/-- Hamming error of a binary copy is exactly the tree distance. -/
theorem errors_incidence (K : Type*) [Field K] [DecidableEq K] (p q : Finset E) :
    errors p (incidence K q) = gap q p := by
  have h : univ.filter (fun e => incidence K q e ≠ incidence K p e) = (q \ p) ∪ (p \ q) := by
    ext e
    rw [Finset.mem_filter]
    by_cases hp : e ∈ p <;> by_cases hq : e ∈ q <;> simp [incidence, hp, hq]
  rw [errors, h, card_union_of_disjoint, gap]
  exact disjoint_left.mpr fun _ he hf => (mem_sdiff.mp he).2 (mem_sdiff.mp hf).1

variable [Fintype I] [Field K] [DecidableEq K]
variable {p : I → Finset E} {q : I → E → K} {s : ℕ} {r : I → ℕ} {T : Rooted E}

/-- Lemma 3.3 with the indices of the packed balls retained, so that the
selected tops can also account for the cost of the prelude. -/
theorem packed_centers (hp : ∀ i, T.Vertex (p i))
    (hdim : ∀ R : Finset I, LinearIndependent K (fun i : R => q i.val) → R.card ≤ s)
    (hq : ∀ i, errors (p i) (q i) ≤ r i) :
    ∃ (a : I → Finset E) (R : Finset I), (∀ i, Top T (p i) (r i) (a i)) ∧ Packed p r R ∧
      (∀ c ∈ R.image a, T.Vertex c ∧ c ≠ ∅) ∧ (R.image a).card ≤ s ∧
      ∀ i, ∃ c ∈ insert ∅ (R.image a), gap c (p i) ≤ r i := by
  obtain ⟨a, R, ha, hR, hcov⟩ := select_tops hp r
  refine ⟨a, R, ha, hR, ?_, card_image_le.trans (hdim R ?_), hcov⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact ⟨(ha i).1, card_pos.mp (by rw [(ha i).2.2]; exact Nat.sub_pos_of_lt (hR.1 i hi))
      |>.ne_empty⟩
  · exact separated_independent T (fun i : R => p i.val) (fun i => hp i.val)
      (fun i => r i.val) _ (fun i => hq i.val) (fun i => hR.1 _ i.property)
      (fun i j h => hR.2 _ i.property _ j.property (fun he => h (Subtype.ext he)))

/-- Approximate rows in a space of dimension at most s admit a cover by the
root and at most s nonroot vertices. -/
theorem centers_of_approx (hp : ∀ i, T.Vertex (p i))
    (hdim : ∀ R : Finset I, LinearIndependent K (fun i : R => q i.val) → R.card ≤ s)
    (hq : ∀ i, errors (p i) (q i) ≤ r i) :
    ∃ C : Finset (Finset E), (∀ c ∈ C, T.Vertex c ∧ c ≠ ∅) ∧ C.card ≤ s ∧
      ∀ i, ∃ c ∈ insert ∅ C, gap c (p i) ≤ r i := by
  obtain ⟨a, R, _, _, hc, hn, hd⟩ := packed_centers hp hdim hq
  exact ⟨R.image a, hc, hn, hd⟩

end MCCTheory.Tree
