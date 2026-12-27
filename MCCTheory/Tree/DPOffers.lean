module

public import MCCTheory.Tree.DPCorrect

/-! A finite reference construction for the local tables assumed in Section 4.
It enumerates allocations and retains a minimum per label and credit count.
This construction is independent of the sorting optimization. -/

@[expose] public section
namespace MCCTheory.Tree.DP
open Finset
variable {E I W : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
variable [CommSemiring W] [LinearOrder W]

/-- Enumerate exact per-row error allocations at a vertex with label at most `H`. -/
def candidates (p : I → Finset E) (w : I → W) (H D : ℕ) (x : Finset E) :
    Finset (Offer W) :=
  (range (H+1)).biUnion fun d =>
    ((Fintype.piFinset (fun i : I => range (if p i = x then d + 1 else 1))).filter
      (fun ε => (∑ i with p i = x, ε i) ≤ D)).image
      (fun ε => ⟨d, (∑ i with p i = x, ε i), ∑ i with p i = x, w i * ((d - ε i : ℕ) : W)⟩)

/-- Keep the least feasible price at each pair of label and credit count. -/
def cheapest (A : Finset (Offer W)) : Finset (Offer W) :=
  A.filter fun z => ∀ z' ∈ A, z'.label = z.label → z'.credits = z.credits → z.price ≤ z'.price

omit [DecidableEq E] [Fintype I] [DecidableEq I] [CommSemiring W] in
private theorem cheapest_le {A : Finset (Offer W)} {d e : ℕ} {v : W}
    (h : ⟨d, e, v⟩ ∈ A) : ∃ c, ⟨d, e, c⟩ ∈ cheapest A ∧ c ≤ v := by
  let B := A.filter fun z => z.label = d ∧ z.credits = e
  have hmem : ⟨d, e, v⟩ ∈ B := mem_filter.mpr ⟨h, rfl, rfl⟩
  obtain ⟨⟨d', e', c⟩, hc, hmin⟩ := B.exists_min_image Offer.price ⟨_, hmem⟩
  obtain ⟨hc, h₁, h₂⟩ := mem_filter.mp hc
  change d' = d at h₁
  change e' = e at h₂
  subst d' e'
  exact ⟨c, mem_filter.mpr ⟨hc, fun z hz hd he => hmin z (mem_filter.mpr ⟨hz, hd, he⟩)⟩,
    hmin _ hmem⟩

/-- A concrete model with one local price per attainable label and credit count. -/
def reference (p : I → Finset E) (w : I → W) (H s D : ℕ) (a b : W) : Model (Finset E) W :=
  ⟨H, s, D, a, b, fun x => cheapest (candidates p w H D x)⟩

/-- The local table hypothesis of `optimal_root` is satisfied by finite
enumeration, for arbitrary row multiplicities and all budgets. -/
theorem reference_local (T : Rooted E) (p : I → Finset E) (w : I → W)
    (H s D : ℕ) (a b : W) : LocalTables (reference p w H s D a b) T p w := by
  constructor
  · intro x _ z hz
    obtain ⟨d, _, hmem⟩ := mem_biUnion.mp (mem_filter.mp hz).1
    obtain ⟨ε, hε, rfl⟩ := mem_image.mp hmem
    refine ⟨fun i => d - ε i, ε, fun i hi => ?_, rfl, rfl⟩
    have he := Fintype.mem_piFinset.mp (mem_filter.mp hε).1 i
    exact Nat.sub_add_cancel (by simpa [hi] using he)
  · intro x _ d hd g ε hrow hD
    let e : I → ℕ := fun i => if p i = x then ε i else 0
    have hm : e ∈ Fintype.piFinset (fun i : I => range (if p i = x then d+1 else 1)) := by
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases h : p i = x
      · have := hrow i h
        simp only [e, mem_range, ite_eq_left h]
        omega
      · simp [e, h]
    have hc : (∑ i with p i = x, e i) = ∑ i with p i = x, ε i :=
      sum_congr rfl fun i hi => by simp [e, (mem_filter.mp hi).2]
    apply cheapest_le
    refine mem_biUnion.mpr ⟨d, mem_range.mpr (Nat.lt_succ_of_le hd),
      mem_image.mpr ⟨e, mem_filter.mpr ⟨hm, hc.le.trans hD⟩, ?_⟩⟩
    rw [hc]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have he := (mem_filter.mp hi).2
    simp [e, he, ← hrow i he]

/-- At most one offer per label and exact local error budget is retained. -/
theorem reference_card (p : I → Finset E) (w : I → W)
    (H s D : ℕ) (a b : W) (x : Finset E) :
    ((reference p w H s D a b).offers x).card ≤ (H + 1) * (D + 1) := by
  rw [← card_range (H+1), ← card_range (D+1), ← card_product]
  apply card_le_card_of_injOn (fun z => (z.label, z.credits))
  · intro z hz
    obtain ⟨d, hd, hmem⟩ := mem_biUnion.mp (mem_filter.mp hz).1
    obtain ⟨ε, hε, rfl⟩ := mem_image.mp hmem
    exact mem_product.mpr ⟨hd, mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hε).2)⟩
  · rintro ⟨d,e,c⟩ h₁ ⟨d',e',c'⟩ h₂ heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨h₁, hm₁⟩ := mem_filter.mp h₁
    obtain ⟨h₂, hm₂⟩ := mem_filter.mp h₂
    have he : c = c' := (hm₁ _ h₂ rfl rfl).antisymm (hm₂ _ h₁ rfl rfl)
    rw [he]

end MCCTheory.Tree.DP
