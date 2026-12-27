module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Finset.Card

/-!
Constructing finite menus. Name a abbreviates the two primitive symbols
(a,false), (a,true). A parse may always fall back to a single primitive.
The non-token part of the cost of every alternative is a natural number.
-/

@[expose] public section
namespace MCCTheory.Reuse
open Finset
variable {α : Type*}

/-- Unit-price parses by independently callable tagged pairs and primitives. -/
inductive PairParse (L : Finset α) : List (α × Bool) → ℕ → Prop
  | nil : PairParse L [] 0
  | prim {xs n} (x) (h : PairParse L xs n) : PairParse L (x :: xs) (n + 1)
  | pair {xs n a} (ha : a ∈ L) (h : PairParse L xs n) :
      PairParse L ((a,false) :: (a,true) :: xs) (n + 1)

variable [DecidableEq α]

/-- Charge one at every left symbol, and at right symbols whose name is missing. -/
private def charge (L : Finset α) : List (α × Bool) → ℕ
  | [] => 0
  | (a, true) :: xs => charge L xs + if a ∈ L then 0 else 1
  | (_, false) :: xs => charge L xs + 1

private theorem charge_le {L : Finset α} {xs n} (h : PairParse L xs n) :
    charge L xs ≤ n := by
  induction h with
  | nil => simp [charge]
  | prim x _ ih =>
    rcases x with ⟨a, _ | _⟩
    · simp [charge, ih]
    · rw [charge]; split <;> omega
  | pair ha _ ih => simpa [charge, ha] using ih

private def repeatPair (a : α) : ℕ → List (α × Bool) → List (α × Bool)
  | 0, xs => xs
  | n + 1, xs => (a, false) :: (a, true) :: repeatPair a n xs

private theorem repeat_cost (L : Finset α) (a : α) (m : ℕ) (xs)
    (hx : PairParse L xs (charge L xs)) :
    PairParse L (repeatPair a m xs) (charge L (repeatPair a m xs)) ∧
    charge L (repeatPair a m xs) = charge L xs + m + (if a ∈ L then 0 else m) := by
  induction m with
  | zero => simpa [charge, repeatPair] using hx
  | succ m ih =>
    obtain ⟨hp, he⟩ := ih
    rw [repeatPair, charge, charge]
    by_cases h : a ∈ L
    · simp only [ite_eq_left h, add_zero] at he ⊢
      exact ⟨.pair h hp, by omega⟩
    · simp only [ite_eq_right h] at he ⊢
      exact ⟨.prim _ (.prim _ hp), by omega⟩

/-- One fixed word for each requirement set, simultaneously for all libraries.
Missing a name raises the exact minimum length by m. -/
theorem tagged_pairs (H : Finset α) (m : ℕ) :
    ∃ xs, ∀ L : Finset α, IsLeast {n | PairParse L xs n}
      (m * H.card + m * (H \ L).card) := by
  suffices ∃ xs, ∀ L : Finset α, PairParse L xs (charge L xs) ∧
      charge L xs = m * H.card + m * (H \ L).card by
    obtain ⟨xs, hx⟩ := this
    refine ⟨xs, fun L => ?_⟩
    rw [← (hx L).2]
    exact ⟨(hx L).1, fun _ hn => charge_le hn⟩
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨[], fun L => ⟨.nil, ?_⟩⟩
    simp [charge]
  | @insert a H ha ih =>
    obtain ⟨xs, hx⟩ := ih
    refine ⟨repeatPair a m xs, fun L => ?_⟩
    obtain ⟨hp, he⟩ := repeat_cost L a m xs (hx L).1
    refine ⟨hp, ?_⟩
    rw [he, (hx L).2, card_insert_of_notMem ha, Nat.mul_succ]
    by_cases h : a ∈ L
    · have heq : insert a H \ L = H \ L := by ext; grind
      rw [heq, ite_eq_left h]
      omega
    · have heq : insert a H \ L = insert a (H \ L) := by ext; grind
      rw [heq, card_insert_of_notMem (by simp [ha]), Nat.mul_succ, ite_eq_right h]
      omega

/-- A plan specifies its fixed cost and its primitive word. The fallback
has cost B and can be used without a name. -/
def menuCosts (B : ℕ) (M : Finset (ℕ × List (α × Bool))) (L : Finset α) : Set ℕ :=
  {c | c = B ∨ ∃ z ∈ M, ∃ n, PairParse L z.2 n ∧ c = z.1 + n}

/-- Theorem 5.2. All prices, including the fixed parts of the plans, are
nonnegative. The same finite menu realizes f on every sublibrary. -/
theorem switching_universal [Fintype α] (f : Finset α → ℕ)
    (h0 : f ∅ = 0) (hf : Monotone f) :
    ∃ B M, ∀ L, f L ≤ B ∧ IsLeast (menuCosts B M L) (B - f L) := by
  let U := (univ : Finset α)
  let m := f U + 1
  let B := m * U.card + f U
  have hmax (H : Finset α) : f H ≤ f U := hf (subset_univ H)
  have hB (H : Finset α) : m * H.card + f H ≤ B :=
    Nat.add_le_add (Nat.mul_le_mul_left m (card_le_card (subset_univ H))) (hmax H)
  choose xs hx using fun H : Finset α => tagged_pairs H m
  let plan := fun H : Finset α => (B - (m * H.card + f H), xs H)
  let M := (U.powerset.erase ∅).image plan
  refine ⟨B, M, fun L => ⟨(Nat.le_add_left _ _).trans (hB L), ?_, ?_⟩⟩
  · by_cases h : L = ∅
    · exact Or.inl (by simp [h, h0])
    have hmem : L ∈ U.powerset.erase ∅ :=
      mem_erase.mpr ⟨h, mem_powerset.mpr (subset_univ L)⟩
    refine Or.inr ⟨plan L, mem_image_of_mem _ hmem, _, (hx L L).1, ?_⟩
    simp [plan]
    have := hB L
    omega
  · rintro c (rfl | ⟨z, hz, n, hn, rfl⟩)
    · exact Nat.sub_le _ _
    obtain ⟨H, _, rfl⟩ := mem_image.mp hz
    have hl : m * H.card + m * (H \ L).card ≤ n := (hx H L).2 hn
    have hb := hB H
    change B - f L ≤ B - (m * H.card + f H) + n
    by_cases h : H ⊆ L
    · have := hf h
      omega
    have hpos := card_pos.mpr (sdiff_nonempty.mpr h)
    have hmul := Nat.mul_le_mul_left m hpos
    have hsmall : f H < m := Nat.lt_succ_of_le (hmax H)
    omega

/-- A single priced alternative realizes any nonempty conjunction. -/
theorem switching_conjunction (H : Finset α) (hH : H.Nonempty) :
    ∃ B z, ∀ L : Finset α, 1 ≤ B ∧
      IsLeast (menuCosts B {z} L) (B - (if H ⊆ L then 1 else 0)) := by
  obtain ⟨xs, hx⟩ := tagged_pairs H 1
  have hc : 0 < H.card := card_pos.mpr hH
  refine ⟨H.card + 1, (0, xs), fun L => ⟨by omega, ?_, ?_⟩⟩
  · by_cases h : H ⊆ L
    · refine Or.inr ⟨_, mem_singleton_self _, _, (hx L).1, ?_⟩
      simp [h, sdiff_eq_empty_iff_subset.mpr h]
    · exact Or.inl (by simp [h])
  · rintro c (rfl | ⟨z, hz, n, hn, rfl⟩)
    · exact Nat.sub_le _ _
    obtain rfl := mem_singleton.mp hz
    have hl := (hx L).2 hn
    change H.card + 1 - _ ≤ 0 + n
    by_cases h : H ⊆ L
    · rw [ite_eq_left h]; omega
    · have := card_pos.mpr (sdiff_nonempty.mpr h)
      omega

end MCCTheory.Reuse
