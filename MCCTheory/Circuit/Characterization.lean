module

public import MCCTheory.Circuit.Certificates
public import MCCTheory.Circuit.Construction

/-! Two exact descriptions of the feasible budgets, by covers and by packings. -/

@[expose] public section
namespace MCCTheory.Circuit
open Finset MCCTheory.Tree
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
variable {p : I → Finset E} {T : Rooted E}
variable (K : Type*) [Field K] [DecidableEq K]

/-- Theorem 3.1. Arbitrary two-stage linear circuits meet the budgets
precisely when a single set of centers meets all the corresponding bounds. -/
theorem twoStage_iff_centers (hp : ∀ i, T.Vertex (p i)) (s h : ℕ) (g ε : I → ℕ) :
    TwoStage K p s h g ε ↔
      ∃ C, Covers T p (fun i => g i + ε i) C ∧ C.card ≤ s ∧ (C.biUnion id).card ≤ h := by
  constructor
  · exact fun hc => hc.centers hp
  · rintro ⟨C, hc, hs, hh⟩
    exact twoStage_of_centers K hp hc.1 hs hh hc.2

/-- The dual test involves only subsets of rows, with no circuit or center variables. -/
theorem twoStage_iff_tests (hp : ∀ i, T.Vertex (p i)) (s h : ℕ) (g ε : I → ℕ) :
    TwoStage K p s h g ε ↔ Tests p (fun i => g i + ε i) s h := by
  constructor
  · exact fun hc P hP => ⟨hc.export_bound hp hP, hc.shared_bound P⟩
  · exact fun ht => (twoStage_iff_centers K hp s h g ε).mpr (cover_of_tests hp ht)

/-- For fixed private and mismatch budgets, one cover minimizes both prelude
resources. A packed family P certifies its size and a subfamily J certifies
the number of shared gates. The same choices work over every field. -/
theorem simultaneous_minima (hp : ∀ i, T.Vertex (p i)) (g ε : I → ℕ) :
    let r := fun i => g i + ε i
    ∃ (C : Finset (Finset E)) (P J : Finset I),
      Covers T p r C ∧ Packed p r P ∧ J ⊆ P ∧ C.card = P.card ∧
      (C.biUnion id).card + ∑ i ∈ J, r i = (J.biUnion p).card ∧
      ∀ s h, TwoStage K p s h g ε ↔ C.card ≤ s ∧ (C.biUnion id).card ≤ h := by
  intro r
  obtain ⟨C, P, J, hc, hpck, hj, hs, hh⟩ := exists_certified_cover hp r
  have hrun : TwoStage K p C.card (C.biUnion id).card g ε :=
    (twoStage_iff_centers K hp _ _ _ _).mpr ⟨C, hc, le_rfl, le_rfl⟩
  refine ⟨C, P, J, hc, hpck, hj, hs.antisymm (hrun.export_bound hp hpck),
    hh.antisymm (hrun.shared_bound J), ?_⟩
  intro s h
  constructor
  · exact fun hx => ⟨hs.trans (hx.export_bound hp hpck),
      Nat.le_of_add_le_add_right (hh.trans (hx.shared_bound J))⟩
  · exact fun hx => (twoStage_iff_centers K hp _ _ _ _).mpr ⟨C, hc, hx.1, hx.2⟩

/-- The two-stage language can be restricted to signed gates and path sums
without changing feasibility. -/
theorem twoStage_iff_signed (hp : ∀ i, T.Vertex (p i)) (s h : ℕ) (g ε : I → ℕ) :
    TwoStage K p s h g ε ↔ SignedTwoStage K T p s h g ε := by
  refine ⟨fun hx => ?_, fun hx => hx.toTwoStage⟩
  obtain ⟨C, hc, hs, hh⟩ := hx.centers hp
  exact signedTwoStage_of_centers K hp hc.1 hs hh hc.2

/-- Maxima of packing size and work deficit are achieved by nested sets.
For the work maximum one may even compare against all row subsets. -/
theorem nested_maxima (hp : ∀ i, T.Vertex (p i)) (g ε : I → ℕ) :
    let r := fun i => g i + ε i
    let work := fun J : Finset I => (J.biUnion p).card - ∑ i ∈ J, r i
    ∃ P J : Finset I, Packed p r P ∧ J ⊆ P ∧
      (∀ R, Packed p r R → R.card ≤ P.card) ∧ (∀ R, work R ≤ work J) ∧
      ∀ s h, TwoStage K p s h g ε ↔ P.card ≤ s ∧ work J ≤ h := by
  intro r work
  obtain ⟨C, P, J, _, hP, hJ, hsize, heq, he⟩ := simultaneous_minima K hp g ε
  have hw : work J = (C.biUnion id).card := by
    change (J.biUnion p).card - ∑ i ∈ J, r i = _
    rw [← heq, Nat.add_sub_cancel]
  have hx := (he C.card (C.biUnion id).card).mpr ⟨le_rfl, le_rfl⟩
  refine ⟨P, J, hP, hJ, fun R hR => (hx.export_bound hp hR).trans_eq hsize,
    fun R => ?_, ?_⟩
  · rw [hw]
    exact Nat.sub_le_iff_le_add.mpr (hx.shared_bound R)
  · rw [hw, ← hsize]
    exact he

end MCCTheory.Circuit
