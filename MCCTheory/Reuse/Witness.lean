module

public import Mathlib.Data.Finset.Card

/-! Minimal threshold witnesses for one task, as used in equation (4). -/

@[expose] public section
namespace MCCTheory.Reuse

variable {α β : Type*} [LinearOrder β]

/-- An inclusion-minimal set of names achieving level `t`. -/
def Witness (f : Finset α → β) (t : β) (W : Finset α) : Prop :=
  t ≤ f W ∧ ∀ V ⊂ W, f V < t

/-- Shrinking a successful set preserves the threshold until a witness is found. -/
theorem exists_witness {f : Finset α → β} {t : β} {S : Finset α} (h : t ≤ f S) :
    ∃ W ⊆ S, Witness f t W := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : ∃ V ⊂ S, t ≤ f V
    · obtain ⟨V, hv, ht⟩ := hs
      obtain ⟨W, hw, hmin⟩ := ih V hv ht
      exact ⟨W, hw.trans hv.1, hmin⟩
    · exact ⟨S, Finset.Subset.refl S, h, fun V hv =>
        lt_of_not_ge fun ht => hs ⟨V, hv, ht⟩⟩

/-- Equation (4) in attainment form. For a monotone gain, `f S` already
bounds all values on subsets. The baseline is `f ∅`, so normalization is optional. -/
theorem witness_bound_iff {f : Finset α → β} (hf : Monotone f) (k r : ℕ) :
    (∀ t, f ∅ < t → ∀ W, W.card ≤ k → Witness f t W → W.card ≤ r) ↔
    (∀ S : Finset α, S.card ≤ k → ∃ W ⊆ S, W.card ≤ r ∧ f W = f S) := by
  constructor
  · intro h S hs
    rcases (hf (Finset.empty_subset S)).eq_or_lt with heq | hpos
    · exact ⟨∅, Finset.empty_subset _, by simp, heq⟩
    · obtain ⟨W, hw, hmin⟩ := exists_witness (f := f) (S := S) le_rfl
      exact ⟨W, hw, h _ hpos W ((Finset.card_le_card hw).trans hs) hmin,
        le_antisymm (hf hw) hmin.1⟩
  · intro h t _ W hw hmin
    obtain ⟨V, hv, hr, heq⟩ := h W hw
    have hsub : W ⊆ V := by
      by_contra hn
      exact (hmin.2 V ⟨hv, hn⟩).not_ge (heq.symm ▸ hmin.1)
    exact (Finset.card_le_card hsub).trans hr

end MCCTheory.Reuse
