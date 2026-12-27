module

public import MCCTheory.Reuse.Switching
public import MCCTheory.Reuse.Tight

/-! The tight weighted instance can be supplied by actual priced menus.
Each task uses the same alphabet of tagged pairs, and its menu is fixed
before a library is selected. -/

@[expose] public section
namespace MCCTheory.Reuse

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A fixed baseline and finite menu realize the gain `f` on every library. -/
def MenuGain (f : Finset α → ℚ) (B : ℕ) (M : Finset (ℕ × List (α × Bool))) : Prop :=
  ∀ L, ∃ c, IsLeast (menuCosts B M L) c ∧ f L = (B : ℚ) - c

private theorem binary_menu {f : Finset α → ℚ} (hmono : Monotone f)
    (hzero : f ∅ = 0) (hbin : ∀ S, f S = 0 ∨ f S = 1) :
    ∃ B M, MenuGain f B M := by
  let g := fun S => if f S = 1 then (1 : ℕ) else 0
  have hg (S) : f S = (g S : ℚ) := by
    rcases hbin S with h | h <;> simp [g, h]
  have hmono' : Monotone g := by
    intro S T h
    exact Nat.cast_le (α := ℚ) |>.mp (by rw [← hg, ← hg]; exact hmono h)
  obtain ⟨B, M, hM⟩ := switching_universal g (by simp [g, hzero]) hmono'
  refine ⟨B, M, fun L => ⟨_, (hM L).2, ?_⟩⟩
  rw [Nat.cast_sub (hM L).1, sub_sub_cancel, hg]

/-- The sharpness family of Theorem 6.1 consists of actual finite menus.
The optimal and greedy values, witness bound, and attainment of that bound
are simultaneous for the same normalized gains and rational weights.
The greedy selection spends exactly the slots in the full batches. -/
theorem batch_greedy_tight_menus {k b r : ℕ}
    (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k) :
    ∃ (I : Finset (Finset (TightName k b) × Option (TightName k b)))
      (w : Finset (TightName k b) × Option (TightName k b) → ℚ)
      (f : Finset (TightName k b) × Option (TightName k b) → Finset (TightName k b) → ℚ)
      (O T : Finset (TightName k b)),
      (∀ i ∈ I, ∃ B M, MenuGain (f i) B M) ∧
      (∀ i ∈ I, 0 ≤ w i) ∧
      (∀ i ∈ I, Monotone (f i)) ∧
      (∀ i ∈ I, f i ∅ = 0) ∧
      (∀ i ∈ I, ∀ S, f i S = 0 ∨ f i S = 1) ∧
      (∀ i ∈ I, ∀ t, 0 < t → ∀ W, Witness (f i) t W → W.card ≤ r) ∧
      (∃ i ∈ I, 0 < w i ∧ ∃ W, W.card = r ∧ Witness (f i) 1 W) ∧
      O.card = k ∧ weightedGain I w f O = 1 ∧
      (∀ S, weightedGain I w f S ≤ weightedGain I w f O) ∧
      T.card = (k / b) * b ∧ GreedySelection (weightedGain I w f) k b T ∧
      weightedGain I w f T = 1 - (1 - (b.choose r : ℚ) / k.choose r) ^ (k / b) := by
  obtain ⟨I, w, f, O, T, hw, hmono, hzero, hbin, hrest⟩ := batch_greedy_tight hr hrb hbk
  exact ⟨I, w, f, O, T, fun i hi => binary_menu (hmono i hi) (hzero i hi) (hbin i hi),
    hw, hmono, hzero, hbin, hrest⟩

/-- The extra greedy remainder step is sharp for actual finite menus, even
when every slot is filled. The optimum is one and the largest attainable
minimal witness on a positive-weight task has exactly `r` names. -/
theorem batch_greedy_remainder_tight_menus {k b r : ℕ}
    (hr : 1 ≤ r) (hrb : r ≤ b) (hbk : b ≤ k) :
    ∃ (I : Finset (Finset (TightName k b) × Option (TightName k b)))
      (w : Finset (TightName k b) × Option (TightName k b) → ℚ)
      (f : Finset (TightName k b) × Option (TightName k b) → Finset (TightName k b) → ℚ)
      (O T : Finset (TightName k b)),
      (∀ i ∈ I, ∃ B M, MenuGain (f i) B M) ∧
      (∀ i ∈ I, 0 ≤ w i) ∧
      (∀ i ∈ I, Monotone (f i)) ∧
      (∀ i ∈ I, f i ∅ = 0) ∧
      (∀ i ∈ I, ∀ S, f i S = 0 ∨ f i S = 1) ∧
      (∀ i ∈ I, ∀ t, 0 < t → ∀ W, Witness (f i) t W → W.card ≤ r) ∧
      (∃ i ∈ I, 0 < w i ∧ ∃ W, W.card = r ∧ Witness (f i) 1 W) ∧
      O.card = k ∧ weightedGain I w f O = 1 ∧
      (∀ S, weightedGain I w f S ≤ weightedGain I w f O) ∧
      T.card = k ∧
      (∃ S, GreedyRun (weightedGain I w f) b (k / b) S ∧
        GreedyStep (weightedGain I w f) (k % b) S T) ∧
      weightedGain I w f T = 1 - (1 - (b.choose r : ℚ) / k.choose r) ^ (k / b) *
        (1 - ((k % b).choose r : ℚ) / k.choose r) := by
  obtain ⟨I, w, f, O, T, hw, hmono, hzero, hbin, hrest⟩ :=
    batch_greedy_remainder_tight hr hrb hbk
  exact ⟨I, w, f, O, T, fun i hi => binary_menu (hmono i hi) (hzero i hi) (hbin i hi),
    hw, hmono, hzero, hbin, hrest⟩

end MCCTheory.Reuse
