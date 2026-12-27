module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-! Finite counting for the batch guarantee in Theorem 6.1. -/

@[expose] public section
namespace MCCTheory.Reuse

/-- A uniform size-`b` subset of `O` contains a fixed witness of size at most `r`
with probability at least `choose b r / choose O.card r`, with denominators cleared. -/
theorem batch_containment_bound {α : Type*} [DecidableEq α]
    {O W : Finset α} {r b : ℕ} (hW : W ⊆ O) (hWr : W.card ≤ r)
    (hrb : r ≤ b) (hbO : b ≤ O.card) :
    (O.powersetCard b).card * b.choose r ≤
      O.card.choose r * ((O.powersetCard b).filter (W ⊆ ·)).card := by
  obtain ⟨R, hWR, hRO, hR⟩ :=
    Finset.exists_subsuperset_card_eq hW hWr (hrb.trans hbO)
  have hcount := Finset.card_filter_powersetCard_subset R O b hRO (hR.le.trans hrb)
  rw [hR] at hcount
  rw [Finset.card_powersetCard, Nat.choose_mul hrb, ← hcount]
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro B hB
  obtain ⟨hb, hRB⟩ := Finset.mem_filter.mp hB
  exact Finset.mem_filter.mpr ⟨hb, hWR.trans hRB⟩

end MCCTheory.Reuse
