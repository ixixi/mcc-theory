module

public import MCCTheory.Circuit.Characterization
public import Mathlib.Algebra.Field.Rat

/-! A single pair of integral dual certificates works over every field. -/

@[expose] public section
namespace MCCTheory.Circuit
open Finset MCCTheory.Tree
variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
variable {p : I → Finset E} {T : Rooted E}

/-- Theorem 3.5 with an integer objective, explicit tops, and the field
quantified after the witnesses. The row set for work lies inside a maximum
packing yet competes against every subset of rows. -/
theorem field_independent_dual (hp : ∀ i, T.Vertex (p i)) (g ε : I → ℕ) :
    let r := fun i => g i + ε i
    let L := fun A : Finset I => ((A.biUnion p).card : ℤ) - ∑ i ∈ A, (r i : ℤ)
    ∃ (a : I → Finset E) (P J : Finset I),
      let C := P.image a
      (∀ i, Top T (p i) (r i) (a i)) ∧ Packed p r P ∧ J ⊆ P ∧ Covers T p r C ∧
      C.card = P.card ∧ ((C.biUnion id).card : ℤ) = L J ∧
      (∀ R, Packed p r R → R.card ≤ P.card) ∧ (∀ R, L R ≤ L J) ∧
      ∀ (K : Type*) [Field K] [DecidableEq K] (s h : ℕ),
        TwoStage K p s h g ε ↔ C.card ≤ s ∧ (C.biUnion id).card ≤ h := by
  intro r L
  obtain ⟨a, P, ha, hP, hcov⟩ := select_tops hp r
  obtain ⟨J, hJ, hw⟩ := representative_rows hp ha hP
  let C := P.image a
  have hc : Covers T p r C := by
    refine ⟨?_, hcov⟩
    intro c hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine ⟨(ha i).1, Nonempty.ne_empty (card_pos.mp ?_)⟩
    rw [(ha i).2.2]
    exact Nat.sub_pos_of_lt (hP.1 i hi)
  have run : TwoStage ℚ p C.card (C.biUnion id).card g ε :=
    (twoStage_iff_centers ℚ hp _ _ _ _).mpr ⟨C, hc, le_rfl, le_rfl⟩
  have hs : C.card = P.card := card_image_le.antisymm (run.export_bound hp hP)
  have hwork : (C.biUnion id).card + ∑ i ∈ J, r i = (J.biUnion p).card := by
    apply le_antisymm _ (run.shared_bound J)
    rw [show C = P.image a from rfl, image_biUnion]
    exact hw
  have he : ((C.biUnion id).card : ℤ) = L J := by
    apply eq_sub_of_add_eq
    exact_mod_cast hwork
  refine ⟨a, P, J, ha, hP, hJ, hc, hs, he, fun R hR => (run.export_bound hp hR).trans_eq hs,
    fun R => ?_, ?_⟩
  · rw [← he]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast run.shared_bound R
  · intro K _ _ s h
    constructor
    · intro hx
      exact ⟨hs.le.trans (hx.export_bound hp hP),
        Nat.le_of_add_le_add_right (hwork.le.trans (hx.shared_bound J))⟩
    · exact fun hx => (twoStage_iff_centers K hp _ _ _ _).mpr ⟨C, hc, hx.1, hx.2⟩

end MCCTheory.Circuit
